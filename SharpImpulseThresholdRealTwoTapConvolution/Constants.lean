/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.Reduction
public import SharpImpulseThresholdRealTwoTapConvolution.Squeeze

/-!
# Finite-budget strictness and identification of the unrestricted real threshold parameters
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset

local notation "I" => Set.Ioo (-1 : ℝ) 1

/-- The pointwise deficit vanishes only at a single weight level. -/
theorem score_lt_one {n : ℕ} {t : Fin n → ℝ} (ht : ∀ i, |t i| ≤ 1) (c : ℝ) :
    score t c < 1 := by
  obtain ⟨s, _, hs⟩ := level_cover ht (c ^ 2)
  have hne : ∀ᵐ x ∂volume.restrict I, x ∉ s := ae_restrict_of_ae (by
    rw [ae_iff]
    simpa using s.finite_toSet.measure_zero volume)
  have hpos : ∀ᵐ x ∂volume.restrict I, 0 < weight t x - benefit c (weight t x) := by
    filter_upwards [hne, ae_restrict_mem measurableSet_Ioo] with x hx hx'
    have hw := weight_pos ht hx'
    have hdiff : Real.sqrt (weight t x) - c ≠ 0 := by
      intro he
      apply hx
      apply hs _ hx'
      rw [← sub_eq_zero.mp he, Real.sq_sqrt hw.le]
    apply sub_pos.mpr
    exact max_lt hw (by nlinarith [sq_pos_of_ne_zero hdiff, Real.sq_sqrt hw.le])
  have hn : (ae (volume.restrict I)).NeBot :=
    ae_neBot.mpr (by rw [Ne, Measure.restrict_eq_zero]; norm_num [Real.volume_Ioo])
  have hi := Integrable.sub' (weight_integrable ht) (benefit_integrable ht c)
  have hnn : 0 ≤ᵐ[volume.restrict I] (fun x => weight t x - benefit c (weight t x)) :=
    hpos.mono fun _ h => h.le
  have hlt : 0 < ∫ x in I, weight t x - benefit c (weight t x) := by
    refine lt_of_le_of_ne (integral_nonneg_of_ae hnn) fun he => ?_
    have he' := (integral_eq_zero_iff_of_nonneg_ae hnn hi).mp he.symm
    obtain ⟨x, hx, hx'⟩ := (hpos.and he').exists
    exact hx.ne' hx'
  rw [integral_sub (weight_integrable ht) (benefit_integrable ht c)] at hlt
  exact (div_lt_one (weight_total_pos ht)).mpr (sub_pos.mp hlt)

theorem overlap_strict {sizes : Set ℕ} {v : ℝ} (hv : v ∈ allValues sizes) : v < 1 := by
  obtain ⟨n, t, E, _, ht, _, he, hl, rfl⟩ := hv
  obtain ⟨c, _, hc⟩ := overlap_le_score ht he hl
  exact hc.trans_lt (score_lt_one ht c)

theorem bounded_sup_strict (N : ℕ) : sSup (allValues (Set.Iic N)) < 1 := by
  obtain ⟨v, hv⟩ := allValues_maximum N
  rw [hv.csSup_eq]
  exact overlap_strict hv.1

theorem unrestricted_bounds : 0 < sSup (allValues Set.univ) ∧ sSup (allValues Set.univ) ≤ 1 := by
  have hle : ∀ v ∈ allValues Set.univ, v ≤ 1 := fun _ h => allValues_le_one h
  have ht : ∀ i : Fin 0, |(fun _ => (0 : ℝ)) i| ≤ 1 := fun i => Fin.elim0 i
  have hmem : overlap (fun x => ∏ i : Fin 0, (1 + (0 : ℝ) * x)) I ∈ allValues Set.univ :=
    ⟨0, fun _ => 0, I, trivial, ht, measurableSet_Ioo.nullMeasurableSet,
      Set.Subset.rfl, by norm_num, rfl⟩
  exact ⟨(positive_full_overlap ht).trans_le (le_csSup ⟨1, hle⟩ hmem),
    Real.sSup_le hle zero_le_one⟩

/-- The uniform non-strict lower bound does not require a multiplicity budget. -/
theorem half_le_gamma : 1 / 2 ≤ gamma := by
  rw [gamma, ← density_reduction, one_div]
  exact inv_anti₀ (mul_pos (by norm_num) unrestricted_bounds.1) (by
    linarith [unrestricted_bounds.2])

/-- Express the real constant using the Borel set convention of the coefficient formulation. -/
theorem gamma_borel :
    gamma = (2 * sSup {v : ℝ | ∃ (n : ℕ) (t : Fin n → ℝ) (E : Set ℝ),
      (∀ i, |t i| ≤ 1) ∧ MeasurableSet E ∧ E ⊆ I ∧ 0 < volume.real E ∧
      v = overlap (fun x => ∏ i, (1 + t i * x)) E})⁻¹ := by
  rw [gamma, ← density_reduction, borel_values]
  simp only [Set.mem_univ, true_and]

/-- Identify the infimum of strict coefficient wins with the real threshold. -/
theorem coefficient_threshold (d : ℕ) :
    (sInf {k : ℕ | 2 ≤ k ∧ ∃ (L : ℕ) (a b : Fin L → ℝ) (S : Finset ℕ),
        1 ≤ L ∧ S ⊆ Finset.range (L + 1) ∧ S.card = k ∧
        (∀ i ∈ S, ∀ j ∈ S, i ≠ j → d ≤ Nat.dist i j) ∧
        (∑ j ∈ Finset.range (L + 1), ((response a b).coeff j) ^ 2) <
          (∑ j ∈ S, |(response a b).coeff j|) ^ 2}) = threshold Set.univ d := by
  unfold threshold
  congr 1
  ext k
  simp only [Set.mem_ofPred_eq, lt_gain_iff Set.univ d k zero_le_one, one_mul, sites,
    Set.mem_univ, and_self, implies_true, true_and, and_assoc]

end SharpImpulseThresholdRealTwoTapConvolution
