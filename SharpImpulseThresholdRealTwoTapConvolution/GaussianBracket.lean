/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.GaussianSeries

/-!
# Rational sign and integral estimates at two Gaussian widths
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset

/-- The sign test for the derivative of the normalized squared integral. -/
def gaussianH (x : ℝ) := 2 * x * Real.exp (-(x ^ 2)) - gaussianU x

set_option maxHeartbeats 1200000 in
theorem gaussian_left :
    0 < gaussianH 0.98993908284 ∧ 0.74308556647 < gaussianU 0.98993908284 := by
  have he := abs_le.mp (gaussian_exp_error (x := 0.98993908284) (by norm_num) (by norm_num))
  have hu := abs_le.mp (gaussian_int_error (x := 0.98993908284) (by norm_num) (by norm_num))
  norm_num [sum_range_succ, Nat.factorial] at he hu
  unfold gaussianH
  constructor <;> linarith

set_option maxHeartbeats 1200000 in
theorem gaussian_right :
    gaussianH 0.98993908285 < 0 ∧ gaussianU 0.98993908285 < 0.74308556648 := by
  have he := abs_le.mp (gaussian_exp_error (x := 0.98993908285) (by norm_num) (by norm_num))
  have hu := abs_le.mp (gaussian_int_error (x := 0.98993908285) (by norm_num) (by norm_num))
  norm_num [sum_range_succ, Nat.factorial] at he hu
  unfold gaussianH
  constructor <;> linarith

end SharpImpulseThresholdRealTwoTapConvolution
