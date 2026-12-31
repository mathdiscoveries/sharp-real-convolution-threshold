/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.LinearPhase
public import SharpImpulseThresholdRealTwoTapConvolution.Endpoint
public import SharpImpulseThresholdRealTwoTapConvolution.PhaseSlope

/-!
# Uniform coefficient estimates at the angular scale
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset
open scoped Real


local notation "J" => Set.Icc (0:ℝ) π
local notation "F" t:arg x:arg => (∏ i, (1 + t i * x))

variable {n j : ℕ} {p : ℝ[X]} {y h : ℝ}

theorem peak_bound (hp : p.natDegree ≤ n)
    (he : (∑ i ∈ range (n+1), p.coeff i ^ 2) = 1)
    (hl : h / 2 * (Real.exp (-1) * ‖circleValue p y‖^2) ≤
      ∫ x in (0:ℝ)..π, ‖circleValue p x‖^2) :
    h * ‖circleValue p y‖^2 ≤ 2 * Real.exp 1 * π := by
  simp_rw [← Complex.normSq_eq_norm_sq, half_energy hp,he,mul_one,Real.exp_neg] at hl
  have hh := mul_le_mul_of_nonneg_left hl (Real.exp_pos 1).le
  have h₁ := Real.exp_pos 1
  field_simp at hh
  rw [← Complex.normSq_eq_norm_sq]
  linarith

theorem root_tail {a b x : ℝ} (hb : 0 ≤ b)
    (hu : a^2 ≤ Real.exp (1 - |x-y| / (16*h)) * b^2) :
    a ≤ Real.exp (1 - |x-y| / (16*(2*h))) * b := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq (Real.exp _),← Real.exp_add]
  exact hu.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by ring_nf; norm_num))
    (sq_nonneg _))

theorem peak_coefficient (hp : p.natDegree ≤ n) (hj : j ≤ n)
    (hy : y ∈ J) (hh : 0 < h)
    (hf : ∀ x ∈ J, ‖circleValue p x‖^2 ≤
      Real.exp (1 - |x-y| / (16*h)) * ‖circleValue p y‖^2) :
    π * |p.coeff j| ≤ 64 * Real.exp 1 * h * ‖circleValue p y‖ := by
  apply (inversion_norm hp hj).trans
  apply (intervalIntegral.norm_integral_le_integral_norm Real.pi_pos.le).trans
  have hc := circle_continuous p
  refine le_trans (b := ∫ x in (0:ℝ)..π,
    Real.exp (1 - |x-y| / (16*(2*h))) * ‖circleValue p y‖) ?_ ?_
  · apply intervalIntegral.integral_mono_on Real.pi_pos.le
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    intro x hx
    rw [norm_mul,RCLike.norm_conj,Complex.norm_exp]
    simp
    exact root_tail (norm_nonneg _) (hf x hx)
  · rw [intervalIntegral.integral_mul_const]
    exact mul_le_mul_of_nonneg_right ((exponential_area hy (by positivity : 0 < 2*h)).trans_eq
      (by ring)) (norm_nonneg _)

theorem reciprocal_peak (hp : p.natDegree ≤ n) (hj : j ≤ n)
    (hy : y ∈ J) (hh : 0 < h)
    (hf : ∀ x ∈ J, ‖circleValue p x‖^2 ≤
      Real.exp (1 - |x-y| / (16*h)) * ‖circleValue p y‖^2)
    (hu : h * ‖circleValue p y‖^2 ≤ 2 * Real.exp 1 * π)
    {g : ℝ} (hg : π * |p.coeff j| * |(j:ℝ)-g| ≤ 4 * ‖circleValue p y‖) :
    |p.coeff j| * (h⁻¹ + |(j:ℝ)-g|) ≤
      ((64 * Real.exp 1 + 4) * Real.sqrt (2 * Real.exp 1 * π) / π) * Real.sqrt h⁻¹ := by
  have hm : ‖circleValue p y‖ ≤ Real.sqrt (2 * Real.exp 1 * π) * Real.sqrt h⁻¹ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),
      ← div_eq_mul_inv,le_div_iff₀' hh]
    exact hu
  have h₁ := mul_le_mul_of_nonneg_right (peak_coefficient hp hj hy hh hf)
    (inv_nonneg.mpr hh.le)
  rw [mul_right_comm _ h _,mul_assoc _ h _,mul_inv_cancel₀ hh.ne',mul_one] at h₁
  rw [div_mul_eq_mul_div,le_div_iff₀ Real.pi_pos]
  linarith only [h₁,hg,mul_le_mul_of_nonneg_left hm
    (show 0 ≤ 64 * Real.exp 1 + 4 by positivity)]


end SharpImpulseThresholdRealTwoTapConvolution
