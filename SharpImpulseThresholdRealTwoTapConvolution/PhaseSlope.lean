/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.Spectrum
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.Complex.RealDeriv

/-!
# Angular phase derivative from the imaginary part of the logarithmic derivative
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset

open scoped Real

theorem factor_nonzero {a b θ : ℝ} (hab : a ^ 2 + b ^ 2 ≠ 0) (hθ : θ ∈ Set.Ioo 0 π) :
    (a : ℂ) + b * Complex.exp (θ * Complex.I) ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp at him
  have hb := him.resolve_right (Real.sin_pos_of_mem_Ioo hθ).ne'
  simp [hb] at h
  simp [hb, h] at hab

theorem factor_deriv (a b θ : ℝ) :
    HasDerivAt (fun u : ℝ => (a : ℂ) + b * Complex.exp (u * Complex.I))
      (b * (Complex.exp (θ * Complex.I) * Complex.I)) θ := by
  simpa using ((((hasDerivAt_id' θ).ofReal_comp.mul_const Complex.I).cexp.const_mul
    (b : ℂ)).const_add (a : ℂ))

/-- Compute the phase velocity directly, avoiding branch choices for the argument. -/
theorem factor_velocity {a b θ : ℝ} (hab : a ^ 2 + b ^ 2 ≠ 0) (hθ : θ ∈ Set.Ioo 0 π) :
    (logDeriv (fun u : ℝ => (a : ℂ) + b * Complex.exp (u * Complex.I)) θ).im =
      (1 + ((b ^ 2 - a ^ 2) / (a ^ 2 + b ^ 2)) /
        (1 + (2 * a * b / (a ^ 2 + b ^ 2)) * Real.cos θ)) / 2 := by
  have hn := factor_nonzero hab hθ
  have he : Complex.normSq ((a : ℂ) + b * Complex.exp (θ * Complex.I)) =
      a ^ 2 + b ^ 2 + 2 * a * b * Real.cos θ := by
    rw [tap_energy a b θ hab]
    field_simp
  have hden : a ^ 2 + b ^ 2 + 2 * a * b * Real.cos θ ≠ 0 := by
    rw [← he]
    exact mt Complex.normSq_eq_zero.mp hn
  rw [← phase_fraction hab hden, logDeriv_apply, (factor_deriv a b θ).deriv,
    Complex.div_im, he]
  simp
  have h1 := congrArg (fun z => b ^ 2 * z) (Real.sin_sq_add_cos_sq θ)
  field_simp
  congr 1
  nlinarith

theorem response_velocity {L : ℕ} {a b : Fin L → ℝ} (hab : ∀ i, a i ^ 2 + b i ^ 2 ≠ 0)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 π) :
    (logDeriv (circleValue (response a b)) θ).im =
      L / (2 : ℝ) + (∑ i, ((b i ^ 2 - a i ^ 2) / (a i ^ 2 + b i ^ 2)) /
        (1 + (2 * a i * b i / (a i ^ 2 + b i ^ 2)) * Real.cos θ)) / 2 := by
  let f := fun i : Fin L => fun u : ℝ =>
    (a i : ℂ) + b i * Complex.exp (u * Complex.I)
  have he : circleValue (response a b) = ∏ i, f i := by
    funext u
    simp only [circleValue, response, map_prod, map_add, map_mul, aeval_C, aeval_X, prod_apply]
    rfl
  have h (i : Fin L) := factor_velocity (hab i) hθ
  rw [he, logDeriv_prod (f := f) (x := θ) (fun i _ => factor_nonzero (hab i) hθ)
    (fun i _ => (factor_deriv _ _ _).differentiableAt), Complex.im_sum]
  unfold f
  simp_rw [h, ← sum_div, sum_add_distrib]
  simp [add_div]

/-- On the open half-circle, ternary taps with each tap pair nonzero (a nonzero response) give a
constant imaginary part of the logarithmic derivative. -/
theorem ternary_velocity {L : ℕ} {a b : Fin L → ℝ}
    (ht : ∀ i, a i ∈ ternary ∧ b i ∈ ternary) (hab : ∀ i, a i ^ 2 + b i ^ 2 ≠ 0)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 π) :
    (logDeriv (circleValue (response a b)) θ).im =
      L / (2 : ℝ) + (∑ i, (b i ^ 2 - a i ^ 2) / (a i ^ 2 + b i ^ 2)) / 2 := by
  rw [response_velocity hab hθ]
  congr 2
  apply sum_congr rfl
  intro i _
  obtain ⟨ha, hb⟩ := ht i
  simp [ternary] at ha hb
  rcases ha with h | h | h <;> rcases hb with h' | h' | h' <;> norm_num [h, h']

end SharpImpulseThresholdRealTwoTapConvolution
