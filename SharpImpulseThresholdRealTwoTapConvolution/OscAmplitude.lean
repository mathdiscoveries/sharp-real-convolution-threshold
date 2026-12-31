/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.FirstDerivative

/-!
# Integration against an oscillation with a bounded primitive
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset
open scoped Real


open Set (Icc)
open Complex (I)

variable {a b A U : ℝ} {f f' g : ℝ → ℂ}

/-- Retain the total variation of the complex amplitude, so that estimates
for the phase can be applied to each localized interval. -/
theorem amplitude_bound (hab : a ≤ b) (hg : Continuous g)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x) (hi : IntervalIntegrable f' volume a b)
    (hu : ‖f b‖ + (∫ x in a..b, ‖f' x‖) ≤ U)
    (hp : ∀ y ∈ Icc a b, ‖∫ x in a..y, g x‖ ≤ A) :
    ‖∫ x in a..b, f x * g x‖ ≤ U * A := by
  let G := fun y => ∫ x in a..y, g x
  have hG (x : ℝ) : HasDerivAt G (g x) x :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := a) (b := b) (u := f) (v := G)
    (by rw [Set.uIcc_of_le hab]; exact hf) (fun x _ => hG x) hi (hg.intervalIntegrable _ _)
  have hA := (norm_nonneg _).trans (hp b ⟨hab,le_rfl⟩)
  have h₁ : ‖∫ x in a..b, f' x * G x‖ ≤ (∫ x in a..b, ‖f' x‖)*A := by
    rw [← intervalIntegral.integral_mul_const]
    apply intervalIntegral.norm_integral_le_of_norm_le hab _ (hi.norm.mul_const A)
    exact Eventually.of_forall fun x hx => (norm_mul _ _).le.trans
      (mul_le_mul_of_nonneg_left (hp x (Set.Ioc_subset_Icc_self hx)) (norm_nonneg _))
  rw [he,show G a = 0 by simp [G],mul_zero,sub_zero]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  linarith only [h₁, mul_le_mul_of_nonneg_right hu hA,
    mul_le_mul_of_nonneg_left (show ‖G b‖ ≤ A from hp b ⟨hab,le_rfl⟩) (norm_nonneg (f b))]

theorem phase_trivial {p : ℝ → ℝ} (hab : a ≤ b) :
    ‖∫ x in a..b, Complex.exp ((p x : ℂ)*I)‖ ≤ b-a := by
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1)
    (fun x _ => (Complex.norm_exp_ofReal_mul_I (p x)).le)).trans
  rw [abs_of_nonneg (sub_nonneg.mpr hab),one_mul]

end SharpImpulseThresholdRealTwoTapConvolution
