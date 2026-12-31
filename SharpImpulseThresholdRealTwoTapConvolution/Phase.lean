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
# Single-tap identities for the phase slope and its tangent error
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset

/-- The tap parametrization separates squared magnitude from phase asymmetry. -/
theorem tap_circle {a b : ℝ} (h : a ^ 2 + b ^ 2 ≠ 0) :
    (2 * a * b / (a ^ 2 + b ^ 2)) ^ 2 +
      ((b ^ 2 - a ^ 2) / (a ^ 2 + b ^ 2)) ^ 2 = 1 := by
  field_simp
  ring

/-- Invert the parametrization with nonnegative first tap. -/
theorem realize_tilt {t : ℝ} (ht : |t| ≤ 1) :
    ∃ a b : ℝ, a ^ 2 + b ^ 2 ≠ 0 ∧ 2 * a * b / (a ^ 2 + b ^ 2) = t := by
  have h : 0 ≤ 1 - t ^ 2 := by
    have h' := pow_le_pow_left₀ (abs_nonneg _) ht 2
    rw [sq_abs, one_pow] at h'
    linarith
  let a := 1 + Real.sqrt (1 - t ^ 2)
  have ha : 0 < a := by unfold a; positivity
  have he : a ^ 2 + t ^ 2 = 2 * a := by
    unfold a
    nlinarith [Real.sq_sqrt h]
  refine ⟨a, t, by rw [he]; positivity, ?_⟩
  rw [he]
  field_simp

/-- Real part of the single-tap logarithmic derivative after removing the factor of
`i`, in the coordinates of equation (3). -/
theorem phase_fraction {a b x : ℝ} (h : a ^ 2 + b ^ 2 ≠ 0)
    (hx : a ^ 2 + b ^ 2 + 2 * a * b * x ≠ 0) :
    2 * ((b ^ 2 + a * b * x) / (a ^ 2 + b ^ 2 + 2 * a * b * x)) =
      1 + ((b ^ 2 - a ^ 2) / (a ^ 2 + b ^ 2)) / (1 + (2 * a * b / (a ^ 2 + b ^ 2)) * x) := by
  rw [show 1 + (2 * a * b / (a ^ 2 + b ^ 2)) * x =
    (a ^ 2 + b ^ 2 + 2 * a * b * x) / (a ^ 2 + b ^ 2) by field_simp]
  rw [div_div_div_cancel_right₀ h, ← mul_div_assoc, ← div_self hx, ← add_div]
  congr 1
  ring

/-- The exact single-summand residual in (8). -/
theorem phase_remainder {t x x₀ : ℝ} (e : ℝ) (h : 1 + t * x ≠ 0)
    (h₀ : 1 + t * x₀ ≠ 0) :
    (1 + e / (1 + t * x)) / 2 - (1 + e / (1 + t * x₀)) / 2 -
        (-e * t / (2 * (1 + t * x₀) ^ 2)) * (x - x₀) =
      e * (t * (x - x₀) / (1 + t * x₀)) ^ 2 / (2 * (1 + t * x)) := by
  field_simp
  ring

theorem phase_square {t e : ℝ} (h : t ^ 2 + e ^ 2 = 1) (x : ℝ) :
    (1 + t * x) ^ 2 - e ^ 2 * (1 - x ^ 2) = (x + t) ^ 2 := by
  rw [show e ^ 2 = 1 - t ^ 2 by linarith]
  ring

/-- The denominator estimate controlling each residual at the ends of the half-circle. -/
theorem phase_bound {t e x : ℝ} (h : t ^ 2 + e ^ 2 = 1) (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    |e| * Real.sqrt (1 - x ^ 2) ≤ 1 + t * x := by
  have hpos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have ht : |t| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg e]
  have hb : |t * x| < 1 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right ht (abs_nonneg _)).trans_lt
      (by rw [one_mul]; exact abs_lt.mpr hx)
  have hsq : (|e| * Real.sqrt (1 - x ^ 2)) ^ 2 ≤ (1 + t * x) ^ 2 := by
    rw [mul_pow, sq_abs, Real.sq_sqrt hpos.le]
    linarith [phase_square h x, sq_nonneg (x + t)]
  nlinarith [(abs_lt.mp hb).1]

end SharpImpulseThresholdRealTwoTapConvolution
