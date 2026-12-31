/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.GaussianMaximum

/-!
# Strict rational bounds for the reciprocal Gaussian supremum
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset

/-- Substitute the unique positive maximizer into the definition of the ternary constant. -/
theorem tau_at_max :
    ∃ b : ℝ, 0.98993908284 < b ∧ b < 0.98993908285 ∧
      tau = (Real.sqrt (2 * Real.pi) * erf b ^ 2 / b)⁻¹ := by
  obtain ⟨b, h1, h2, _, hm⟩ := gaussian_maximizer
  have hb : 0 < b := by linarith
  have he (x : ℝ) : Real.sqrt (2 * Real.pi) * erf x ^ 2 / x =
      (Real.sqrt (2 * Real.pi) * (2 / Real.sqrt Real.pi) ^ 2) * (gaussianU x ^ 2 / x) := by
    change Real.sqrt (2 * Real.pi) * (2 / Real.sqrt Real.pi * gaussianU x) ^ 2 / x = _
    rw [mul_pow]
    ring
  refine ⟨b, h1, h2, ?_⟩
  unfold tau
  congr 1
  apply IsGreatest.csSup_eq
  refine ⟨⟨b, hb, rfl⟩, ?_⟩
  rintro v ⟨x, hx, rfl⟩
  rw [he, he]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases eq_or_ne x b with rfl | hn
  · exact le_rfl
  · exact (hm x hx hn).le

theorem tau_sq_bracket :
    ∃ b : ℝ, 0.98993908284 < b ∧ b < 0.98993908285 ∧ 0 < tau ∧
      tau ^ 2 = Real.pi * b ^ 2 / (32 * gaussianU b ^ 4) := by
  obtain ⟨b, h1, h2, he⟩ := tau_at_max
  have hb : 0 < b := by linarith
  have hu := gaussianU_pos hb
  refine ⟨b, h1, h2, ?_⟩
  rw [he]
  change 0 < (Real.sqrt (2 * Real.pi) * (2 / Real.sqrt Real.pi * gaussianU b) ^ 2 / b)⁻¹ ∧
    ((Real.sqrt (2 * Real.pi) * (2 / Real.sqrt Real.pi * gaussianU b) ^ 2 / b)⁻¹) ^ 2 = _
  refine ⟨by positivity, ?_⟩
  rw [inv_pow, div_pow, mul_pow, Real.sq_sqrt (by positivity),
    mul_pow, div_pow, Real.sq_sqrt Real.pi_pos.le]
  have := Real.pi_pos
  field_simp
  ring

/-- The enclosure uses monotonicity of the primitive on the maximizing bracket. -/
theorem tau_bounds : 0.5617340 < tau ∧ tau < 0.5617341 := by
  obtain ⟨b, h1, h2, ht, he⟩ := tau_sq_bracket
  have hb : 0 < b := by linarith
  have hu := gaussianU_pos hb
  have hl := gaussian_left.2.trans (gaussianU_mono h1)
  have hr := (gaussianU_mono h2).trans gaussian_right.2
  have hlow : (0.5617340 : ℝ) ^ 2 < tau ^ 2 := by
    rw [he, lt_div_iff₀ (by positivity)]
    calc
      (0.5617340 : ℝ) ^ 2 * (32 * gaussianU b ^ 4) ≤ (0.5617340 : ℝ) ^ 2 * (32 * 0.74308556648 ^ 4) := by gcongr
      _ < (3.14159265358979323846 : ℝ) * 0.98993908284 ^ 2 := by norm_num
      _ ≤ Real.pi * b ^ 2 := by gcongr; exact Real.pi_gt_d20.le
  have hhigh : tau ^ 2 < (0.5617341 : ℝ) ^ 2 := by
    rw [he, div_lt_iff₀ (by positivity)]
    calc
      Real.pi * b ^ 2 ≤ (3.14159265358979323847 : ℝ) * 0.98993908285 ^ 2 := by gcongr; exact Real.pi_lt_d20.le
      _ < (0.5617341 : ℝ) ^ 2 * (32 * 0.74308556647 ^ 4) := by norm_num
      _ ≤ (0.5617341 : ℝ) ^ 2 * (32 * gaussianU b ^ 4) := by gcongr
  constructor <;> nlinarith

end SharpImpulseThresholdRealTwoTapConvolution
