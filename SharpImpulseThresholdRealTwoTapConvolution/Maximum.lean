/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.Cutoff

/-!
# Attainment with arbitrary measurable sets and a finite total multiplicity budget
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset

local notation "I" => Set.Ioo (-1 : ℝ) 1

variable {n : ℕ} {t : Fin n → ℝ} {E : Set ℝ}

/-- Expand the scalar objective on a given set before taking its positive part. -/
theorem cutoff_integral (ht : ∀ i, |t i| ≤ 1) (he : E ⊆ I) (c : ℝ) :
    (∫ x in E, 2 * c * Real.sqrt (weight t x) - c ^ 2) =
      2 * c * (∫ x in E, Real.sqrt (weight t x)) - volume.real E * c ^ 2 := by
  have hf : volume E ≠ ⊤ := (measure_lt_top_mono he (by simp)).ne
  rw [integral_sub (Integrable.const_mul ((root_integrable ht).mono_set he) _)
    (integrableOn_const hf), integral_const_mul, setIntegral_const, smul_eq_mul]

/-- For an arbitrary measurable set, test the mean of the unnormalized square root. -/
theorem overlap_le_score (ht : ∀ i, |t i| ≤ 1) (he : E ⊆ I) (hl : 0 < volume.real E) :
    ∃ c : ℝ, 0 ≤ c ∧ overlap (fun x => ∏ i, (1 + t i * x)) E ≤ score t c := by
  let a := ∫ x in E, Real.sqrt (weight t x)
  let c := a / volume.real E
  have hf : volume E ≠ ⊤ := (measure_lt_top_mono he (by simp)).ne
  refine ⟨c, div_nonneg (integral_nonneg fun _ => Real.sqrt_nonneg _) hl.le, ?_⟩
  rw [overlap_weight ht]
  apply div_le_div_of_nonneg_right _ (weight_total_pos ht).le
  calc
    _ = ∫ x in E, 2 * c * Real.sqrt (weight t x) - c ^ 2 := by
      rw [cutoff_integral ht he]
      dsimp [c, a]
      field_simp
      ring
    _ ≤ ∫ x in E, benefit c (weight t x) := by
      apply integral_mono ((Integrable.const_mul ((root_integrable ht).mono_set he) _).sub
        (integrableOn_const hf)) ((benefit_integrable ht c).mono_set he)
      exact fun _ => le_max_right _ _
    _ ≤ _ := setIntegral_mono_set (benefit_integrable ht c)
      (Eventually.of_forall fun _ => le_max_left _ _) (Eventually.of_forall he)

/-- Recover a positive-length set by selecting precisely the points of positive benefit. -/
theorem score_le_overlap (ht : ∀ i, |t i| ≤ 1) {c : ℝ} (hc : 0 < score t c) :
    ∃ E : Set ℝ, MeasurableSet E ∧ E ⊆ I ∧ 0 < volume.real E ∧
      E = I ∩ {x | 0 < 2 * c * Real.sqrt (weight t x) - c ^ 2} ∧
      score t c ≤ overlap (fun x => ∏ i, (1 + t i * x)) E := by
  let f := fun x => 2 * c * Real.sqrt (weight t x) - c ^ 2
  let D := {x | 0 < f x}
  have hm : MeasurableSet D := by
    apply measurableSet_lt measurable_const
    unfold f
    have := weight_measurable t
    fun_prop
  have heq : (fun x => benefit c (weight t x)) = D.indicator f := by
    funext x
    change max 0 (f x) = _
    by_cases h : 0 < f x
    · exact (max_eq_right h.le).trans (Set.indicator_of_mem (show x ∈ D from h) f).symm
    · exact (max_eq_left (le_of_not_gt h)).trans
        (Set.indicator_of_notMem (show x ∉ D from h) f).symm
  have he : I ∩ D ⊆ I := Set.inter_subset_left
  have hf : volume (I ∩ D) ≠ ⊤ := (measure_lt_top_mono he (by simp)).ne
  have hl : 0 < volume.real (I ∩ D) := by
    apply lt_of_le_of_ne measureReal_nonneg
    intro hz
    have hzero : volume (I ∩ D) = 0 := by
      by_contra hn
      exact (measureReal_ne_zero_iff hf).mpr hn hz.symm
    unfold score at hc
    rw [heq, setIntegral_indicator hm, setIntegral_measure_zero _ hzero] at hc
    simp at hc
  refine ⟨I ∩ D, measurableSet_Ioo.inter hm, he, hl, rfl, ?_⟩
  rw [overlap_weight ht, score, heq, setIntegral_indicator hm]
  unfold f
  rw [cutoff_integral ht he]
  apply div_le_div_of_nonneg_right _ (weight_total_pos ht).le
  rw [le_div_iff₀ hl]
  nlinarith only [sq_nonneg ((∫ x in I ∩ D, Real.sqrt (weight t x)) - volume.real (I ∩ D) * c)]

/-- The optimizing scalar gives a maximizing set at each exact list length, including zero. -/
theorem exact_size_maximum (n : ℕ) : ∃ v : ℝ, IsGreatest (allValues {n}) v := by
  obtain ⟨t, c, ht, hmax⟩ := score_maximum n
  obtain ⟨b, hb, h⟩ := overlap_le_score ht Set.Subset.rfl (by norm_num)
  have hc := (positive_full_overlap ht).trans_le (h.trans (hmax t b ht hb))
  obtain ⟨E, hm, he, hl, _, hu⟩ := score_le_overlap ht hc
  refine ⟨_, ⟨n, t, E, rfl, ht, hm.nullMeasurableSet, he, hl, rfl⟩, ?_⟩
  rintro v ⟨m, u, D, hmn, ht', _, he', hl', rfl⟩
  obtain rfl : m = n := hmn
  obtain ⟨a, ha, h'⟩ := overlap_le_score ht' he' hl'
  exact h'.trans ((hmax u a ht' ha).trans hu)

/-- Take the largest of the finitely many exact-size maxima. -/
theorem allValues_maximum (N : ℕ) : ∃ v : ℝ, IsGreatest (allValues (Set.Iic N)) v := by
  choose f hf using exact_size_maximum
  obtain ⟨n, hn, hmax⟩ := exists_max_image (range (N + 1)) f (by simp)
  refine ⟨f n, ?_, ?_⟩
  · obtain ⟨m, t, E, hm, ht, he, hs, hp, hv⟩ := (hf n).1
    obtain rfl : m = n := hm
    exact ⟨m, t, E, mem_range_succ_iff.mp hn, ht, he, hs, hp, hv⟩
  · rintro v ⟨m, t, E, hm, ht, he, hs, hp, hv⟩
    exact ((hf m).2 (show v ∈ allValues {m} from ⟨m, t, E, rfl, ht, he, hs, hp, hv⟩)).trans
      (hmax m (mem_range_succ_iff.mpr hm))

end SharpImpulseThresholdRealTwoTapConvolution
