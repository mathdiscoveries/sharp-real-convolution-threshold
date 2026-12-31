/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.Fourier
public import SharpImpulseThresholdRealTwoTapConvolution.Phase
public import SharpImpulseThresholdRealTwoTapConvolution.Weights
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# The cosine pushforward of the energy of a two-tap product
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset

open scoped Real

/-- Use monotone substitution on the half-circle. The endpoint values have no effect. -/
theorem arcsine_substitution (F : ℝ → ℝ) :
    (∫ θ in (0 : ℝ)..π, F (Real.cos θ)) =
      ∫ x in Set.Ioo (-1 : ℝ) 1, F x / Real.sqrt (1 - x ^ 2) := by
  let g := fun x => F x / Real.sqrt (1 - x ^ 2)
  have h := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
    (a := 0) (b := π) (f := Real.cos) (f' := fun θ => -Real.sin θ) (g := g)
    Real.continuous_cos.continuousOn (fun x _ => Real.hasDerivAt_cos x)
    (fun x hx => by
      rw [min_eq_left Real.pi_pos.le, max_eq_right Real.pi_pos.le] at hx
      exact neg_nonpos.mpr (Real.sin_pos_of_mem_Ioo hx).le)
  have he : (∫ θ in (0 : ℝ)..π, (g ∘ Real.cos) θ * -Real.sin θ) =
      ∫ θ in (0 : ℝ)..π, -(F (Real.cos θ)) := by
    apply intervalIntegral.integral_congr_Ioo_of_le Real.pi_pos.le
    intro x hx
    dsimp [g]
    rw [← Real.sin_eq_sqrt_one_sub_cos_sq hx.1.le hx.2.le, mul_neg,
      div_mul_cancel₀ _ (Real.sin_pos_of_mem_Ioo hx).ne']
  rw [he, intervalIntegral.integral_neg, Real.cos_zero, Real.cos_pi,
    intervalIntegral.integral_symm (f := g), neg_inj, intervalIntegral.integral_of_le
      (by norm_num : (-1 : ℝ) ≤ 1), integral_Ioc_eq_integral_Ioo] at h
  exact h

/-- Squared modulus of a single factor, including the magnitude dropped on normalization. -/
theorem tap_energy (a b θ : ℝ) (h : a ^ 2 + b ^ 2 ≠ 0) :
    Complex.normSq ((a : ℂ) + b * Complex.exp (θ * Complex.I)) =
      (a ^ 2 + b ^ 2) * (1 + (2 * a * b / (a ^ 2 + b ^ 2)) * Real.cos θ) := by
  simp [Complex.normSq_apply]
  field_simp
  nlinarith only [congrArg (fun v : ℝ => b ^ 2 * v) (Real.sin_sq_add_cos_sq θ)]

variable {L : ℕ} {a b t : Fin L → ℝ}

theorem response_energy (hab : ∀ i, a i ^ 2 + b i ^ 2 ≠ 0)
    (ht : ∀ i, t i = 2 * a i * b i / (a i ^ 2 + b i ^ 2)) (θ : ℝ) :
    Complex.normSq (circleValue (response a b) θ) =
      (∏ i, (a i ^ 2 + b i ^ 2)) * ∏ i, (1 + t i * Real.cos θ) := by
  rw [circleValue, response, map_prod, map_prod, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  simp only [map_add, map_mul, aeval_C, aeval_X, ht]
  exact tap_energy _ _ _ (hab i)

/-- The normalizing integral equals the coefficient energy times π after restoring the
tap magnitudes. -/
theorem response_normalization (hab : ∀ i, a i ^ 2 + b i ^ 2 ≠ 0)
    (ht : ∀ i, t i = 2 * a i * b i / (a i ^ 2 + b i ^ 2)) :
    (∏ i, (a i ^ 2 + b i ^ 2)) * (∫ x in Set.Ioo (-1 : ℝ) 1, weight t x) =
      π * ∑ j ∈ range (L + 1), (response a b).coeff j ^ 2 := by
  have he := half_energy (response_degree a b)
  simp_rw [response_energy hab ht] at he
  rw [intervalIntegral.integral_const_mul, arcsine_substitution
    (fun x => ∏ i, (1 + t i * x))] at he
  exact he

/-- Equation (2) in squared form, with the energy divisor shown explicitly. -/
theorem normalized_spectrum (hab : ∀ i, a i ^ 2 + b i ^ 2 ≠ 0)
    (ht : ∀ i, t i = 2 * a i * b i / (a i ^ 2 + b i ^ 2))
    {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 π) :
    Complex.normSq (circleValue (response a b) θ) /
        (∑ j ∈ range (L + 1), (response a b).coeff j ^ 2) =
      π * Real.sin θ * (weight t (Real.cos θ) /
        (∫ x in Set.Ioo (-1 : ℝ) 1, weight t x)) := by
  have hA : (∏ i, (a i ^ 2 + b i ^ 2)) ≠ 0 := prod_ne_zero_iff.mpr fun i _ => hab i
  have hs := Real.sin_pos_of_mem_Ioo hθ
  have hπ := Real.pi_pos
  have hE := (eq_div_iff hπ.ne').mpr
    ((mul_comm _ π).trans (response_normalization hab ht).symm)
  rw [response_energy hab ht, hE]
  conv_rhs => enter [2, 1]; rw [weight, ← Real.sin_eq_sqrt_one_sub_cos_sq hθ.1.le hθ.2.le]
  field_simp
  simp [mul_comm]

end SharpImpulseThresholdRealTwoTapConvolution
