/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.Definitions
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Measure completion, multiplicity expansion and the overlap bound
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset

/-- Passing to a Borel representative preserves the integral and the length. -/
theorem overlap_congr {E D : Set ℝ} (h : E =ᵐ[volume] D) (F : ℝ → ℝ) :
    overlap F E = overlap F D := by
  unfold overlap
  dsimp only
  rw [setIntegral_congr_set h, measureReal_congr h]

theorem borel_values (sizes : Set ℕ) :
    allValues sizes = {v : ℝ | ∃ (n : ℕ) (t : Fin n → ℝ) (E : Set ℝ),
      n ∈ sizes ∧ (∀ i, |t i| ≤ 1) ∧ MeasurableSet E ∧ E ⊆ Set.Ioo (-1 : ℝ) 1 ∧
      0 < volume.real E ∧ v = overlap (fun x => ∏ i, (1 + t i * x)) E} := by
  ext v
  constructor
  · rintro ⟨n, t, E, hn, ht, hm, he, hp, rfl⟩
    obtain ⟨D, hd, hdm, hd'⟩ := hm.exists_measurable_subset_ae_eq
    exact ⟨n, t, D, hn, ht, hdm, hd.trans he, (measureReal_congr hd').symm ▸ hp,
      overlap_congr hd'.symm _⟩
  · rintro ⟨n, t, E, hn, ht, hm, he, hp, rfl⟩
    exact ⟨n, t, E, hn, ht, hm.nullMeasurableSet, he, hp, rfl⟩

/-- Expand every tilt into its individual copies without changing the budget. -/
theorem reduced_subset (sizes : Set ℕ) : reducedValues sizes ⊆ allValues sizes := by
  rintro v ⟨m, t, n, E, _, _, ht, hn, ⟨J, hJ, hE⟩, hs, hp, rfl⟩
  let ι := (i : Fin m) × Fin (n i)
  let e := (Fintype.equivFin ι).symm
  have hc : Fintype.card ι = ∑ i, n i := by simp [ι, Fintype.card_sigma]
  refine ⟨Fintype.card ι, fun j => t (e j).1, E, hc.symm ▸ hn,
    fun j => (ht _).2.1, ?_, hs, hp, ?_⟩
  · rw [hE]
    exact (MeasurableSet.iUnion fun i => (hJ i).measurableSet).nullMeasurableSet
  · congr 1
    funext x
    rw [Fintype.prod_equiv e _ (fun j => 1 + t j.1 * x) (fun _ => rfl)]
    simp [ι, Fintype.prod_sigma]

/-- The pointwise square used in the Cauchy–Schwarz step of Section 2. -/
theorem sqrt_average_bound (p : ℝ → ℝ) {E : Set ℝ} (hm : MeasurableSet E)
    (hf : volume E ≠ ⊤) (hl : 0 < volume.real E)
    (hp : ∀ x ∈ E, 0 ≤ p x) (hi : IntegrableOn p E)
    (hu : (∫ x in E, p x) ≤ 1) :
    (∫ x in E, Real.sqrt (p x)) ^ 2 / volume.real E ≤ 1 := by
  by_cases hq : IntegrableOn (fun x => Real.sqrt (p x)) E
  · let l := volume.real E
    let a := ∫ x in E, Real.sqrt (p x)
    have hb : (∫ x in E, 2 * a * l * Real.sqrt (p x)) ≤
        ∫ x in E, l ^ 2 * p x + a ^ 2 := by
      refine integral_mono_ae (Integrable.const_mul hq _) ((Integrable.const_mul hi _).add
        (integrableOn_const hf)) ?_
      filter_upwards [ae_restrict_mem hm] with x hx
      change 2 * a * l * Real.sqrt (p x) ≤ l ^ 2 * p x + a ^ 2
      nlinarith only [sq_nonneg (l * Real.sqrt (p x) - a),
        congrArg (fun z : ℝ => l ^ 2 * z) (Real.sq_sqrt (hp x hx))]
    rw [integral_const_mul, integral_add (Integrable.const_mul hi _) (integrableOn_const hf),
      integral_const_mul, setIntegral_const, smul_eq_mul] at hb
    change 2 * a * l * a ≤ l ^ 2 * (∫ x in E, p x) + l * a ^ 2 at hb
    apply (div_le_iff₀ hl).mpr
    apply le_of_mul_le_mul_left _ hl
    change l * a ^ 2 ≤ l * (1 * l)
    nlinarith only [hb, mul_le_mul_of_nonneg_left hu (sq_nonneg l)]
  · rw [integral_undef hq]
    simp

theorem overlap_le_one {E : Set ℝ} (hm : MeasurableSet E)
    (he : E ⊆ Set.Ioo (-1 : ℝ) 1) (hl : 0 < volume.real E)
    (F : ℝ → ℝ) (hF : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ F x) :
    overlap F E ≤ 1 := by
  let I := Set.Ioo (-1 : ℝ) 1
  let w := fun x => F x / Real.sqrt (1 - x ^ 2)
  let Z := ∫ x in I, w x
  have hw : ∀ x ∈ I, 0 ≤ w x := fun x hx => div_nonneg (hF x hx) (Real.sqrt_nonneg _)
  change (∫ x in E, Real.sqrt (w x / Z)) ^ 2 / volume.real E ≤ 1
  have hz : 0 ≤ Z := setIntegral_nonneg measurableSet_Ioo hw
  rcases hz.eq_or_lt with hz | hz
  · simp [← hz]
  have hi : IntegrableOn w I := by
    by_contra h
    exact hz.ne' (integral_undef h)
  have hf : volume E ≠ ⊤ := (measure_lt_top_mono he (by simp [Real.volume_Ioo])).ne
  refine sqrt_average_bound _ hm hf hl (fun x hx => div_nonneg (hw x (he hx)) hz.le)
    (Integrable.div_const (hi.mono_set he) _) ?_
  rw [integral_div, div_le_iff₀ hz, one_mul]
  exact setIntegral_mono_set hi ((ae_restrict_mem measurableSet_Ioo).mono hw)
    (Eventually.of_forall he)

theorem allValues_le_one {sizes : Set ℕ} {v : ℝ} (hv : v ∈ allValues sizes) : v ≤ 1 := by
  rw [borel_values] at hv
  obtain ⟨n, t, E, _, ht, hm, he, hl, rfl⟩ := hv
  refine overlap_le_one hm he hl _ fun x hx => prod_nonneg fun i _ => ?_
  have hx' : |x| ≤ 1 := (abs_lt.mpr hx).le
  have hl' : |t i * x| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (ht i) (abs_nonneg x)).trans (by simpa)
  linarith [(abs_le.mp hl').1]

end SharpImpulseThresholdRealTwoTapConvolution
