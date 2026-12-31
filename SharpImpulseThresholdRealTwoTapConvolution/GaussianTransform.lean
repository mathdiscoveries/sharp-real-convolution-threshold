/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.GaussianSamples
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Fourier envelope of a Gaussian with a quadratic phase
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset

open scoped Real
open Complex (I)

/-- Retain the sign convention of (17) and square the modulus before simplifying
the complex square root. -/
theorem raw_gaussian_transform {b : ℂ} (hb : 0 < b.re) (u : ℝ) :
    ‖∫ x : ℝ, Complex.exp (I * (-(u:ℂ)) * x) * Complex.exp (-b * x^2)‖ ^ 2 =
      π / ‖b‖ * Real.exp (-(b.re * u^2) / (2 * ‖b‖^2)) := by
  rw [fourierIntegral_gaussian hb, ← integral_gaussian_complex hb, norm_mul,
    mul_pow, ← norm_pow, integral_gaussian_sq_complex hb, norm_div,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_exp,
    ← Real.exp_nat_mul]
  congr 2
  rw [neg_sq, ← Complex.ofReal_pow,← Complex.ofReal_neg,
    show (-(u^2:ℝ) : ℝ) / (4 * b) = ((-(u^2:ℝ) : ℝ) : ℂ) / b / 4 by ring]
  rw [Complex.div_ofNat_re,Complex.div_re,Complex.normSq_eq_norm_sq]
  simp only [Complex.ofReal_re,Complex.ofReal_im, Nat.cast_ofNat]
  ring

theorem gaussian_scale {b : ℂ} (hb : 0 < b.re) :
    let Z := ∫ x : ℝ, Real.exp (-(2*b.re) * x^2)
    let r := Real.sqrt b.re / (2*‖b‖)
    0 < r ∧ (π / ‖b‖) / (2 * π * Z) = r * Real.sqrt (2 / π) := by
  have hn : b ≠ 0 := fun he => by rw [he] at hb; simp at hb
  have hπ := Real.pi_pos
  dsimp only
  rw [integral_gaussian]
  constructor
  · positivity
  · have h₁ : 0 < Real.sqrt (π / (2*b.re)) := by positivity
    have h₂ : 0 < Real.sqrt b.re := by positivity
    have h₃ : 0 < Real.sqrt (2/π) := by positivity
    have he : Real.sqrt (π / (2*b.re)) * Real.sqrt b.re * Real.sqrt (2/π) = 1 := by
      rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
      rw [show π / (2*b.re) * b.re * (2/π) = 1 by field_simp, Real.sqrt_one]
    field_simp
    linarith

/-- The normalization includes the Fourier factor and the squared input norm.
The width is positive even for a nonzero quadratic phase. -/
theorem gaussian_transform {b : ℂ} (hb : 0 < b.re) (u : ℝ) :
    let Z := ∫ x : ℝ, Real.exp (-(2*b.re) * x^2)
    let r := Real.sqrt b.re / (2*‖b‖)
    ‖∫ x : ℝ, Complex.exp (I * (-(u:ℂ)) * x) * Complex.exp (-b * x^2)‖ ^ 2 /
      (2 * π * Z) = r * (Real.sqrt (2/π) * Real.exp (-2*(r*u)^2)) := by
  intro Z r
  rw [raw_gaussian_transform hb, mul_div_right_comm, (gaussian_scale hb).2, mul_assoc]
  congr 2
  unfold r
  rw [mul_pow,div_pow,Real.sq_sqrt hb.le]
  ring_nf

end SharpImpulseThresholdRealTwoTapConvolution
