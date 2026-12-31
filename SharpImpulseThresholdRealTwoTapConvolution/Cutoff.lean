/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.Weights

/-!
# Compact scalar optimization for the unrestricted measurable-set problem
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset

local notation "I" => Set.Ioo (-1 : ℝ) 1

/-- Positive part of the improvement on including a point at scalar level `c`. -/
def benefit (c w : ℝ) := max 0 (2 * c * Real.sqrt w - c ^ 2)

/-- Integrate the pointwise inclusion decision and normalize by the total weight. -/
def score {n : ℕ} (t : Fin n → ℝ) (c : ℝ) :=
  (∫ x in I, benefit c (weight t x)) / (∫ x in I, weight t x)

variable {n : ℕ} {t : Fin n → ℝ}

theorem benefit_bound (c : ℝ) {w : ℝ} (hw : 0 ≤ w) : ‖benefit c w‖ ≤ ‖w‖ := by
  rw [Real.norm_of_nonneg (show 0 ≤ benefit c w from le_max_left _ _),
    Real.norm_of_nonneg hw]
  exact max_le hw (by nlinarith [sq_nonneg (Real.sqrt w - c), Real.sq_sqrt hw])

theorem benefit_integrable (ht : ∀ i, |t i| ≤ 1) (c : ℝ) :
    IntegrableOn (fun x => benefit c (weight t x)) I := by
  refine Integrable.mono (weight_integrable ht) ?_ ?_
  · apply Measurable.aestronglyMeasurable
    unfold benefit
    have := weight_measurable t
    fun_prop
  · exact ae_restrict_of_forall_mem measurableSet_Ioo fun x hx =>
      benefit_bound c (weight_pos ht hx).le

/-- Compactify nonnegative scalar levels via `c = s⁻¹ - 1`. At zero the integrand
vanishes on a neighborhood of each fixed finite weight. -/
theorem benefit_continuous {X : Type} [TopologicalSpace X] (s w : X → ℝ)
    (hs : Continuous s) (hw : Continuous w) :
    Continuous (fun y => benefit ((s y)⁻¹ - 1) (w y)) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  by_cases hy : s y = 0
  · have hh : ∀ᶠ z in 𝓝 y, s z * (2 * Real.sqrt (w z) + 1) < 1 :=
      (show Continuous (fun z => s z * (2 * Real.sqrt (w z) + 1)) by
        fun_prop).continuousAt.eventually (gt_mem_nhds (by simp [hy]))
    apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [hh] with z hz
    simp only [benefit]
    have hq := Real.sqrt_nonneg (w z)
    have hl : 2 * ((s z)⁻¹ - 1) * Real.sqrt (w z) - ((s z)⁻¹ - 1) ^ 2 ≤ 0 := by
      rcases le_or_gt (s z) 0 with h | h
      · have hn := inv_nonpos.mpr h
        exact sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg (by linarith) hq).trans
          (sq_nonneg _))
      · have hh' : 2 * Real.sqrt (w z) + 1 < (s z)⁻¹ := by
          rw [← one_div, lt_div_iff₀ h, mul_comm]
          exact hz
        nlinarith [mul_nonneg (show 0 ≤ (s z)⁻¹ - 1 by linarith)
          (show 0 ≤ (s z)⁻¹ - 1 - 2 * Real.sqrt (w z) by linarith)]
    simp [max_eq_left hl]
  · unfold benefit
    fun_prop

/-- Continuity of both integrals follows from the same arcsine majorant. -/
theorem score_continuous (n : ℕ) :
    ContinuousOn (fun y : (Fin n → ℝ) × ℝ => score y.1 (y.2⁻¹ - 1))
      (Set.Icc (fun _ => -1) (fun _ => 1) ×ˢ Set.Icc 0 1) := by
  let K : Set ((Fin n → ℝ) × ℝ) :=
    Set.Icc (fun _ => -1) (fun _ => 1) ×ˢ Set.Icc 0 1
  have ht (y : (Fin n → ℝ) × ℝ) (hy : y ∈ K) (i : Fin n) : |y.1 i| ≤ 1 :=
    abs_le.mpr ⟨hy.1.1 i, hy.1.2 i⟩
  have hw (x : ℝ) : Continuous (fun y : (Fin n → ℝ) × ℝ => weight y.1 x) := by
    unfold weight
    fun_prop
  have hi := Integrable.const_mul arcsine_integrable ((2 : ℝ) ^ n)
  apply ContinuousOn.div
  · refine continuousOn_of_dominated (fun y hy =>
      (benefit_integrable (ht y hy) _).aestronglyMeasurable) ?_ hi ?_
    · intro y hy
      exact ae_restrict_of_forall_mem measurableSet_Ioo fun _ hx =>
        (benefit_bound _ (weight_pos (ht y hy) hx).le).trans (weight_bound (ht y hy) hx)
    · exact Eventually.of_forall fun x =>
        (benefit_continuous _ _ continuous_snd (hw x)).continuousOn
  · refine continuousOn_of_dominated (fun y hy =>
      (weight_integrable (ht y hy)).aestronglyMeasurable) ?_ hi ?_
    · intro y hy
      exact ae_restrict_of_forall_mem measurableSet_Ioo fun _ hx => weight_bound (ht y hy) hx
    · exact Eventually.of_forall fun x => (hw x).continuousOn
  · exact fun y hy => (weight_total_pos (ht y hy)).ne'

theorem score_maximum (n : ℕ) :
    ∃ (t : Fin n → ℝ) (c : ℝ), (∀ i, |t i| ≤ 1) ∧
      ∀ (u : Fin n → ℝ) (b : ℝ), (∀ i, |u i| ≤ 1) → 0 ≤ b → score u b ≤ score t c := by
  have hne : (Set.Icc (fun _ : Fin n => (-1 : ℝ)) (fun _ => 1) ×ˢ
      Set.Icc (0 : ℝ) 1).Nonempty :=
    ⟨(fun _ => 0, 0), ⟨fun _ => by norm_num, fun _ => by norm_num⟩, le_rfl, zero_le_one⟩
  obtain ⟨y, hy, hmax⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn hne (score_continuous n)
  refine ⟨y.1, y.2⁻¹ - 1, fun i => abs_le.mpr ⟨hy.1.1 i, hy.1.2 i⟩, ?_⟩
  intro u b hu hb
  have h := hmax (a := (u, (b + 1)⁻¹))
    ⟨⟨fun i => (abs_le.mp (hu i)).1, fun i => (abs_le.mp (hu i)).2⟩,
      by dsimp; positivity, inv_le_one_of_one_le₀ (by linarith)⟩
  simpa using h

end SharpImpulseThresholdRealTwoTapConvolution
