/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.Padding
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Half-circle inversion and the energy identity for real polynomial responses
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset

open scoped Real ComplexConjugate

/-- Evaluation of the real coefficient polynomial on the unit circle. -/
def circleValue (p : ℝ[X]) (θ : ℝ) : ℂ := aeval (Complex.exp (θ * Complex.I)) p

theorem circle_sum {p : ℝ[X]} {L : ℕ} (hp : p.natDegree ≤ L) (θ : ℝ) :
    circleValue p θ = ∑ j ∈ range (L + 1), (p.coeff j : ℂ) *
      Complex.exp ((j : ℂ) * (θ * Complex.I)) := by
  rw [circleValue, aeval_eq_sum_range' (Nat.lt_succ_of_le hp)]
  apply sum_congr rfl
  intro i _
  rw [Complex.exp_nat_mul, Complex.real_smul]

theorem half_cos (j k : ℕ) :
    (∫ θ in (0 : ℝ)..π, Real.cos (((j : ℝ) - k) * θ)) = if j = k then π else 0 := by
  by_cases hj : j = k
  · simp [hj]
  rw [ite_eq_right hj]
  have h : (j : ℝ) - k ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hj)
  apply (mul_left_cancel₀ h)
  rw [intervalIntegral.mul_integral_comp_mul_left, integral_cos, sub_mul, Real.sin_sub]
  simp [Real.sin_nat_mul_pi]

/-- The real part combines the two conjugate halves of the circle. -/
theorem half_inversion {p : ℝ[X]} {L : ℕ} (hp : p.natDegree ≤ L)
    {k : ℕ} (hk : k ≤ L) :
    (∫ θ in (0 : ℝ)..π, (circleValue p θ *
      conj (Complex.exp ((k : ℂ) * (θ * Complex.I)))).re) = π * p.coeff k := by
  have he (θ : ℝ) : (circleValue p θ *
      conj (Complex.exp ((k : ℂ) * (θ * Complex.I)))).re =
      ∑ j ∈ range (L + 1), p.coeff j * Real.cos (((j : ℝ) - k) * θ) := by
    rw [circle_sum hp, sum_mul, Complex.re_sum]
    apply sum_congr rfl
    intro j _
    rw [mul_assoc, ← Complex.exp_conj, ← Complex.exp_add]
    have h : (j : ℂ) * (θ * Complex.I) + conj ((k : ℂ) * (θ * Complex.I)) =
        ((((j : ℝ) - k) * θ : ℝ) : ℂ) * Complex.I := by
      simp [map_mul, Complex.conj_I]
      ring
    rw [h, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum (fun i _ =>
    (show Continuous (fun θ : ℝ => p.coeff i * Real.cos (((i : ℝ) - k) * θ)) by
      fun_prop).intervalIntegrable _ _)]
  simp_rw [intervalIntegral.integral_const_mul, half_cos]
  simp [mem_range_succ_iff.mpr hk, mul_comm]

theorem circle_continuous (p : ℝ[X]) : Continuous (circleValue p) := by
  have he : circleValue p = fun θ : ℝ => ∑ j ∈ range (p.natDegree + 1), (p.coeff j : ℂ) *
      Complex.exp ((j : ℂ) * (θ * Complex.I)) := funext (circle_sum le_rfl)
  rw [he]
  fun_prop

/-- Pair inversion with the coefficient vector to obtain Parseval on the same half-circle. -/
theorem half_energy {p : ℝ[X]} {L : ℕ} (hp : p.natDegree ≤ L) :
    (∫ θ in (0 : ℝ)..π, Complex.normSq (circleValue p θ)) =
      π * ∑ j ∈ range (L + 1), p.coeff j ^ 2 := by
  have he (θ : ℝ) : Complex.normSq (circleValue p θ) =
      ∑ j ∈ range (L + 1), p.coeff j * (circleValue p θ *
        conj (Complex.exp ((j : ℂ) * (θ * Complex.I)))).re := by
    have hnorm (z : ℂ) : Complex.normSq z = (z * conj z).re := by rw [Complex.mul_conj, Complex.ofReal_re]
    rw [hnorm]
    nth_rw 2 [circle_sum hp]
    rw [map_sum, mul_sum, Complex.re_sum]
    apply sum_congr rfl
    intro i _
    rw [map_mul, Complex.conj_ofReal, mul_left_comm, Complex.re_ofReal_mul]
  simp_rw [he]
  have h := circle_continuous p
  rw [intervalIntegral.integral_finsetSum (fun i _ =>
    (show Continuous (fun θ : ℝ => p.coeff i * (circleValue p θ *
      conj (Complex.exp ((i : ℂ) * (θ * Complex.I)))).re) by fun_prop).intervalIntegrable _ _),
    mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [intervalIntegral.integral_const_mul, half_inversion hp (mem_range_succ_iff.mp hi)]
  ring

end SharpImpulseThresholdRealTwoTapConvolution
