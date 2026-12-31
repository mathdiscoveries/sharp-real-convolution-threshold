/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.Gap

/-!
# Integral bounds on separated samples of a continuous envelope
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset

local notation "I" => Set.Ioo (-1 : ℝ) 1

/-- Replace each value by an average over a half-open interval to its right. -/
theorem sample_integral_bound {f : ℝ → ℝ} (hf : Continuous f) {C Δ : ℝ}
    (hC : 0 ≤ C) (hl : ∀ x y, f x - f y ≤ C * |x-y|) (hd : 0 < Δ)
    {S : Finset ℕ} {Y : ℕ → ℝ}
    (hs : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Δ ≤ |Y i - Y j|) :
    ∃ E : Set ℝ, MeasurableSet E ∧ volume E ≠ ⊤ ∧ volume.real E ≤ S.card * Δ ∧
      Δ * ∑ i ∈ S, f (Y i) ≤ (∫ x in E, f x) + S.card * C * Δ ^ 2 := by
  let J := fun i => Set.Ioc (Y i) (Y i + Δ)
  have hj (i : ℕ) : volume.real (J i) = Δ := by
    unfold J
    rw [Real.volume_real_Ioc]
    simp [max_eq_left hd.le]
  have hp : Set.Pairwise (S : Set ℕ) (fun i j => Disjoint (J i) (J j)) := by
    intro i hi j hj' h
    rcases le_abs.mp (hs i hi j hj' h) with h' | h'
    · exact (Set.Ioc_disjoint_Ioc_of_le (by linarith : Y j + Δ ≤ Y i)).symm
    · exact Set.Ioc_disjoint_Ioc_of_le (by linarith : Y i + Δ ≤ Y j)
  have hi (i : ℕ) : IntegrableOn f (J i) := hf.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have he (i : ℕ) : Δ * f (Y i) ≤ (∫ x in J i, f x) + C * Δ ^ 2 := by
    have hb : (∫ _ in J i, f (Y i) - C * Δ) ≤ ∫ x in J i, f x := by
      apply integral_mono_ae (integrableOn_const (by simp [J])) (hi i)
      filter_upwards [ae_restrict_mem (show MeasurableSet (J i) from measurableSet_Ioc)] with x hx
      have h : |Y i - x| ≤ Δ := abs_le.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
      linarith [(hl (Y i) x).trans (mul_le_mul_of_nonneg_left h hC)]
    rw [setIntegral_const, smul_eq_mul, hj] at hb
    linarith
  refine ⟨⋃ i ∈ S, J i, S.measurableSet_biUnion (fun _ _ => measurableSet_Ioc), ?_, ?_, ?_⟩
  · exact (measure_biUnion_lt_top S.finite_toSet (fun i _ => by simp [J])).ne
  · apply (measureReal_biUnion_finset_le S J).trans
    simp [hj]
  · rw [integral_biUnion_finset S (fun _ _ => measurableSet_Ioc) hp (fun i _ => hi i)]
    have hu := sum_le_sum (s := S) (fun i _ => he i)
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at hu
    linarith

/-- Cut the averaging region down to the open interval before taking the supremum. -/
theorem envelope_integral {n : ℕ} {t : Fin n → ℝ} (ht : ∀ i, |t i| ≤ 1)
    {f : ℝ → ℝ} (hf : Continuous f) (hz : ∀ x, x ∉ I → f x = 0)
    (hu : ∀ x ∈ I, f x ≤ Real.sqrt (weight t x / ∫ z in I, weight t z))
    {E : Set ℝ} (hm : MeasurableSet E) (hfin : volume E ≠ ⊤) :
    (∫ x in E, f x) ≤ Real.sqrt (sSup (allValues Set.univ) * volume.real E) := by
  let D := E ∩ I
  have he : D ⊆ E := Set.inter_subset_left
  have hd : D ⊆ I := Set.inter_subset_right
  have hdm : MeasurableSet D := hm.inter measurableSet_Ioo
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hm he (fun x hx =>
    hz x (fun h => hx.2 ⟨hx.1,h⟩))]
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := volume) (s := D)) with h | h
  · have h0 : volume D = 0 := by
      by_contra hn
      exact (measureReal_ne_zero_iff (measure_ne_top_of_subset he hfin)).mpr hn h.symm
    rw [setIntegral_measure_zero _ h0]
    exact Real.sqrt_nonneg _
  have hv : overlap (fun x => ∏ i, (1 + t i * x)) D ∈ allValues Set.univ :=
    ⟨n,t,D,trivial,ht,hdm.nullMeasurableSet,hd,h,rfl⟩
  have hc := le_csSup (show BddAbove (allValues Set.univ) from
    ⟨1,fun _ hv' => allValues_le_one hv'⟩) hv
  rw [overlap_weight ht] at hc
  have hZ := weight_total_pos ht
  have hroot : (∫ x in D, f x) ≤ (∫ x in D, Real.sqrt (weight t x)) /
      Real.sqrt (∫ z in I, weight t z) := by
    rw [← integral_div]
    apply integral_mono_ae (hf.integrableOn_Icc.mono_set (hd.trans Set.Ioo_subset_Icc_self))
      (((root_integrable ht).mono_set hd).div_const _)
    filter_upwards [ae_restrict_mem hdm] with x hx
    simpa only [Real.sqrt_div' _ hZ.le] using hu x (hd hx)
  apply hroot.trans
  refine le_trans ?_ (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
    (measureReal_mono he hfin) unrestricted_bounds.1.le))
  apply Real.le_sqrt_of_sq_le
  rw [div_pow, Real.sq_sqrt hZ.le, div_le_iff₀ hZ]
  linarith only [(div_le_iff₀ h).mp ((div_le_iff₀ hZ).mp hc)]

/-- Apply the integral bound in the original cosine coordinate to avoid rescaling the density. -/
theorem cosine_samples {n : ℕ} {t : Fin n → ℝ} (ht : ∀ i, |t i| ≤ 1)
    {f : ℝ → ℝ} (hf : Continuous f) (hz : ∀ x, x ∉ I → f x = 0)
    (hu : ∀ x ∈ I, f x ≤ Real.sqrt (weight t x / ∫ z in I, weight t z))
    {C : ℝ} (hC : 0 ≤ C) (hl : ∀ x y, f x - f y ≤ C * |x-y|)
    {S : Finset ℕ} {d : ℕ} (hd : 0 < d)
    (hs : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → d ≤ Nat.dist i j)
    {M : ℝ} (hM : M ≠ 0) (A ε : ℝ) (b : ℕ → ℝ)
    (hb : ∀ j ∈ S, |b j| ≤ Real.sqrt (2 / |M|) * f ((j - A) / M) + ε) :
    (∑ j ∈ S, |b j|) ≤ Real.sqrt ((S.card / (d : ℝ)) / gamma) +
      S.card * (ε + Real.sqrt (2 / |M|) * C * (d / |M|)) := by
  let Δ := d / |M|
  have hd' : 0 < (d : ℝ) := by positivity
  have hm := abs_pos.mpr hM
  have hΔ : 0 < Δ := div_pos hd' hm
  let Y := fun j : ℕ => ((j : ℝ) - A) / M
  have sep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Δ ≤ |Y i - Y j| := by
    intro i hi j hj hij
    unfold Y
    rw [← sub_div, sub_sub_sub_cancel_right, abs_div]
    apply div_le_div_of_nonneg_right _ hm.le
    have h := hs i hi j hj hij
    unfold Nat.dist at h
    rcases le_total i j with h' | h'
    · rw [abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr h')), neg_sub]
      rw [← Nat.cast_sub h']
      exact Nat.cast_le.mpr (by omega)
    · rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h'))]
      rw [← Nat.cast_sub h']
      exact Nat.cast_le.mpr (by omega)
  obtain ⟨E,he,he',hl',hi⟩ := sample_integral_bound hf hC hl hΔ sep
  have hroot := (envelope_integral ht hf hz hu he he').trans (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left hl' unrestricted_bounds.1.le))
  have ha : Real.sqrt (2 / |M|) * Real.sqrt (sSup (allValues Set.univ) *
      (S.card * Δ)) / Δ = Real.sqrt ((S.card / (d : ℝ)) / gamma) := by
    rw [← Real.sqrt_mul (by positivity), show ∀ u, Real.sqrt u / Δ = Real.sqrt (u / Δ^2) from
      fun u => by rw [Real.sqrt_div' _ (sq_nonneg Δ), Real.sqrt_sq hΔ.le]]
    congr 1
    rw [gamma, ← density_reduction, div_inv_eq_mul]
    unfold Δ
    field_simp
  have hj := sum_le_sum hb
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at hj
  apply hj.trans
  rw [← ha, ← mul_le_mul_iff_right₀ hΔ]
  conv_rhs => rw [mul_add, mul_div_cancel₀ _ hΔ.ne']
  change Δ * (Real.sqrt (2 / |M|) * (∑ j ∈ S, f (Y j)) + S.card * ε) ≤ Real.sqrt (2 / |M|) * Real.sqrt (sSup (allValues Set.univ) * (S.card * Δ)) + Δ * (S.card * (ε + Real.sqrt (2 / |M|) * C * Δ))
  linarith only [mul_le_mul_of_nonneg_left (hi.trans (add_le_add_left hroot _))
    (Real.sqrt_nonneg (2 / |M|))]

end SharpImpulseThresholdRealTwoTapConvolution
