/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.Fourier
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Real two-tap approximation of a sinusoidal phase
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset

open scoped Real ComplexConjugate

/-- Append two groups of real factors at scale `N/(2m)`. At scale zero this appends
a pure delay by `m` steps. -/
def delayed (p : ℝ[X]) (N : ℝ) (m : ℕ) : ℝ[X] :=
  p * (1 + C (N / 2 / m) * X)^m * (C (-(N / 2 / m)) + X)^m

/-- Remove the delay from the unit-circle response of the appended factors. -/
def modulation (N : ℝ) (m : ℕ) (θ : ℝ) : ℂ :=
  circleValue (delayed 1 N m) θ * Complex.exp (-(m * (θ * Complex.I)))

theorem delayed_response {L : ℕ} (a b : Fin L → ℝ) (N : ℝ) (m : ℕ) :
    ∃ a' b' : Fin (L+m+m) → ℝ, response a' b' = delayed (response a b) N m := by
  let r := N / 2 / m
  let u : Fin (L+m) → ℝ := Fin.addCases (motive := fun _ => ℝ) a (fun _ => 1)
  let v : Fin (L+m) → ℝ := Fin.addCases (motive := fun _ => ℝ) b (fun _ => r)
  refine ⟨Fin.addCases (motive := fun _ => ℝ) u (fun _ => -r),
    Fin.addCases (motive := fun _ => ℝ) v (fun _ => 1), ?_⟩
  unfold delayed response
  rw [Fin.prod_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right, u,v]
  rw [Fin.prod_univ_add]
  simp [r]

theorem modulation_eq (N : ℝ) (m : ℕ) (θ : ℝ) :
    modulation N m θ =
      (1 + ((N:ℂ) / 2 * Complex.exp (θ * Complex.I)) / m) ^ m *
      (1 + (-((N:ℂ) / 2) * Complex.exp (-(θ * Complex.I))) / m) ^ m := by
  simp only [modulation, circleValue, delayed, map_mul, map_one, map_pow, map_add, aeval_C,
    aeval_X, show ∀ x, algebraMap ℝ ℂ x = (x:ℂ) from fun _ => rfl, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_natCast,
    one_mul]
  rw [← mul_neg, Complex.exp_nat_mul, mul_assoc, ← mul_pow, add_mul,
    ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  congr 2 <;> ring

theorem modulation_limit (N θ : ℝ) :
    Tendsto (fun m => modulation N m θ) atTop
      (𝓝 (Complex.exp (((N * Real.sin θ : ℝ) : ℂ) * Complex.I))) := by
  simp_rw [modulation_eq]
  have he := (Complex.tendsto_one_add_div_pow_exp ((N:ℂ) / 2 * Complex.exp (θ * Complex.I))).mul
    (Complex.tendsto_one_add_div_pow_exp (-((N:ℂ) / 2) * Complex.exp (-(θ * Complex.I))))
  rw [← Complex.exp_add] at he
  convert he using 2
  congr 1
  rw [← neg_mul, ← Complex.ofReal_neg, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I]
  simp only [Real.cos_neg,Real.sin_neg,Complex.ofReal_neg,Complex.ofReal_mul]
  ring

theorem euler_norm (z : ℂ) (m : ℕ) : ‖(1 + z / m) ^ m‖ ≤ Real.exp ‖z‖ := by
  by_cases hm : m = 0
  · simp [hm, Real.one_le_exp_iff]
  have h : ‖1 + z / m‖ ≤ Real.exp (‖z‖ / m) := by
    apply (norm_add_le _ _).trans
    rw [norm_one,norm_div,Complex.norm_natCast,add_comm]
    exact Real.add_one_le_exp _
  rw [norm_pow]
  apply (pow_le_pow_left₀ (norm_nonneg _) h m).trans
  rw [← Real.exp_nat_mul,mul_div_cancel₀ _ (by exact_mod_cast hm)]

theorem modulation_bound (N θ : ℝ) (m : ℕ) : ‖modulation N m θ‖ ≤ Real.exp |N| := by
  rw [modulation_eq,norm_mul]
  apply (mul_le_mul (euler_norm _ m) (euler_norm _ m) (norm_nonneg _) (Real.exp_pos _).le).trans
  rw [← Real.exp_add, Real.exp_le_exp, Complex.exp_neg]
  simp [Complex.norm_exp_ofReal_mul_I]

theorem modulation_continuous (N : ℝ) (m : ℕ) : Continuous (modulation N m) := by
  unfold modulation
  exact (circle_continuous _).mul (by fun_prop)

theorem demodulate (p : ℝ[X]) (N θ : ℝ) (m : ℕ) :
    circleValue (delayed p N m) θ * Complex.exp (-(m * (θ * Complex.I))) =
      circleValue p θ * modulation N m θ := by
  simp only [modulation,circleValue,delayed,map_mul,one_mul,mul_assoc]

end SharpImpulseThresholdRealTwoTapConvolution
