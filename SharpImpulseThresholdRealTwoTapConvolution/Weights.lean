/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.Overlap
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Tactic.FunProp

/-!
# Integrability, positivity and a common dominating function for a fixed number of tilts
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset

/-- Product with its arcsine weight, before division by the normalizing integral. -/
def weight {n : ℕ} (t : Fin n → ℝ) (x : ℝ) : ℝ :=
  (∏ i, (1 + t i * x)) / Real.sqrt (1 - x ^ 2)

local notation "I" => Set.Ioo (-1 : ℝ) 1

variable {n : ℕ} {t : Fin n → ℝ}

theorem arcsine_integrable :
    IntegrableOn (fun x : ℝ => 1 / Real.sqrt (1 - x ^ 2)) I := by
  apply IntegrableOn.mono_set _ Set.Ioo_subset_Ioc_self
  exact intervalIntegral.integrableOn_deriv_of_nonneg Real.continuous_arcsin.continuousOn
    (fun _ hx => Real.hasDerivAt_arcsin hx.1.ne' hx.2.ne)
    (fun _ _ => div_nonneg zero_le_one (Real.sqrt_nonneg _))

theorem weight_pos (ht : ∀ i, |t i| ≤ 1) {x : ℝ} (hx : x ∈ I) : 0 < weight t x := by
  have hx' : x ^ 2 < 1 := by nlinarith [hx.1, hx.2]
  refine div_pos (prod_pos fun i _ => ?_) (Real.sqrt_pos.mpr (by linarith))
  have h : |t i * x| < 1 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (ht i) (abs_nonneg x)).trans_lt
      (by rw [one_mul]; exact abs_lt.mpr hx)
  linarith [(abs_lt.mp h).1]

theorem weight_bound (ht : ∀ i, |t i| ≤ 1) {x : ℝ} (hx : x ∈ I) :
    ‖weight t x‖ ≤ 2 ^ n * (1 / Real.sqrt (1 - x ^ 2)) := by
  rw [Real.norm_of_nonneg (weight_pos ht hx).le, mul_one_div]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  calc
    _ ≤ ∏ _ : Fin n, (2 : ℝ) := by
      have h (i : Fin n) : |t i * x| ≤ 1 := by
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_right (ht i) (abs_nonneg x)).trans
          (by rw [one_mul]; exact (abs_lt.mpr hx).le)
      refine Finset.prod_le_prod₀ (fun i _ => ?_) (fun i _ => ?_)
      · linarith [(abs_le.mp (h i)).1]
      · linarith [(abs_le.mp (h i)).2]
    _ = _ := by simp

theorem weight_measurable (t : Fin n → ℝ) : Measurable (weight t) := by
  unfold weight
  fun_prop

theorem weight_integrable (ht : ∀ i, |t i| ≤ 1) : IntegrableOn (weight t) I :=
  Integrable.mono' (Integrable.const_mul arcsine_integrable (2 ^ n))
    (weight_measurable _).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioo fun _ hx => weight_bound ht hx)

theorem root_integrable (ht : ∀ i, |t i| ≤ 1) :
    IntegrableOn (fun x => Real.sqrt (weight t x)) I := by
  have hi : IntegrableOn (fun _ : ℝ => (1 : ℝ)) I := integrableOn_const (by simp)
  refine Integrable.mono' (hi.add (weight_integrable ht))
    (weight_measurable _).sqrt.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  change _ ≤ 1 + weight t x
  nlinarith [Real.sq_sqrt (weight_pos ht hx).le, sq_nonneg (Real.sqrt (weight t x) - 1)]

theorem integral_pos_interval {f : ℝ → ℝ} (hi : IntegrableOn f I)
    (hp : ∀ x ∈ I, 0 < f x) : 0 < ∫ x in I, f x := by
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx => (hp x hx).le) hi).mpr
  rw [Set.inter_eq_self_of_subset_right (show I ⊆ Function.support f from
    fun x hx => (hp x hx).ne')]
  norm_num [Real.volume_Ioo]

theorem weight_total_pos (ht : ∀ i, |t i| ≤ 1) : 0 < ∫ x in I, weight t x :=
  integral_pos_interval (weight_integrable ht) fun _ hx => weight_pos ht hx

/-- Pull the normalization outside the overlap. -/
theorem overlap_weight (ht : ∀ i, |t i| ≤ 1) (E : Set ℝ) :
    overlap (fun x => ∏ i, (1 + t i * x)) E =
      (∫ x in E, Real.sqrt (weight t x)) ^ 2 / volume.real E / (∫ x in I, weight t x) := by
  let Z := ∫ x in I, weight t x
  change (∫ x in E, Real.sqrt (weight t x / Z)) ^ 2 / volume.real E = _
  have hz : 0 < Z := weight_total_pos ht
  simp_rw [Real.sqrt_div' _ hz.le]
  rw [integral_div, div_pow, Real.sq_sqrt hz.le, div_right_comm]

theorem positive_full_overlap (ht : ∀ i, |t i| ≤ 1) :
    0 < overlap (fun x => ∏ i, (1 + t i * x)) I := by
  rw [overlap_weight ht]
  have hr := integral_pos_interval (root_integrable ht)
    (fun _ hx => Real.sqrt_pos.mpr (weight_pos ht hx))
  exact div_pos (div_pos (pow_pos hr _) (by norm_num)) (weight_total_pos ht)

end SharpImpulseThresholdRealTwoTapConvolution
