/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.Definitions
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Polynomial enclosures for the Gaussian integral and its integrand
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset

/-- The unscaled primitive in the Gaussian width calculation. -/
def gaussianU (x : ℝ) := ∫ v in (0 : ℝ)..x, Real.exp (-(v ^ 2))

/-- Pointwise Taylor enclosure used for both numerical sign tests. -/
theorem gaussian_exp_error {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    |Real.exp (-(x ^ 2)) - ∑ j ∈ range 16, (-(x ^ 2)) ^ j / (j.factorial : ℝ)| ≤
      0.00000000000006 := by
  have hx : |-(x ^ 2)| ≤ 1 := by rw [abs_neg, abs_of_nonneg (sq_nonneg _)]; nlinarith
  refine (Real.exp_bound hx (by decide : 0 < 16)).trans ?_
  have h := pow_le_pow_left₀ (abs_nonneg _) hx 16
  rw [one_pow] at h
  refine (mul_le_mul_of_nonneg_right h (by positivity)).trans ?_
  norm_num [Nat.factorial]

theorem gaussian_term (x : ℝ) (j : ℕ) :
    (∫ v in (0 : ℝ)..x, (-(v ^ 2)) ^ j / (j.factorial : ℝ)) =
      (-1 : ℝ) ^ j * x ^ (2 * j + 1) / ((j.factorial : ℝ) * (2 * j + 1)) := by
  have he (v : ℝ) : (-(v ^ 2)) ^ j / (j.factorial : ℝ) =
      ((-1 : ℝ) ^ j / (j.factorial : ℝ)) * v ^ (2 * j) := by
    rw [pow_mul, ← neg_one_mul (v ^ 2), mul_pow]
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (by omega : 2 * j + 1 ≠ 0)]
  push_cast
  rw [div_mul_eq_div_div]
  ring

theorem gaussian_int_error {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    |gaussianU x - ∑ j ∈ range 16, (-1 : ℝ) ^ j * x ^ (2 * j + 1) /
      ((j.factorial : ℝ) * (2 * j + 1))| ≤ 0.00000000000006 := by
  let p := fun j : ℕ => fun v : ℝ => (-(v ^ 2)) ^ j / (j.factorial : ℝ)
  have hp (j : ℕ) (_ : j ∈ range 16) : IntervalIntegrable (p j) volume 0 x :=
    (show Continuous (p j) by unfold p; fun_prop).intervalIntegrable _ _
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := x)
    (C := 0.00000000000006) (f := fun v => Real.exp (-(v ^ 2)) - ∑ j ∈ range 16, p j v)
    (fun v hv => by
      rw [Set.uIoc_of_le h0] at hv
      rw [Real.norm_eq_abs]
      exact gaussian_exp_error hv.1.le (hv.2.trans h1))
  rw [Real.norm_eq_abs, intervalIntegral.integral_sub
    ((show Continuous (fun v : ℝ => Real.exp (-(v ^ 2))) by fun_prop).intervalIntegrable _ _)
    (show IntervalIntegrable (fun v => ∑ j ∈ range 16, p j v) volume 0 x by
      simpa only [← Finset.sum_apply] using IntervalIntegrable.sum _ hp), intervalIntegral.integral_finsetSum hp,
    sub_zero, abs_of_nonneg h0] at h
  simp only [p, gaussian_term] at h
  exact h.trans (by linarith)

end SharpImpulseThresholdRealTwoTapConvolution
