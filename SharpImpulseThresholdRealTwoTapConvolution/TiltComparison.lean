/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.Spectrum

/-!
# Controlling tilt mass by reflected spectral measurements
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset
open scoped Real


local notation "F" t:arg x:arg => (∏ i, (1 + t i * x))
local notation "D" t:arg x:arg => (∏ i, (1 - t i ^ 2 * x ^ 2))

variable {n : ℕ} {t : Fin n → ℝ}

theorem reflected_ratio (ht : ∀ i, |t i| ≤ 1) {x y : ℝ}
    (hx : x ^ 2 ≤ 1) (hy : y ^ 2 + 1/2 ≤ x ^ 2) :
    (1 + (∑ i, t i ^ 2)/2) * D t x ≤ D t y := by
  have hv (i : Fin n) : 0 ≤ 1 - t i ^ 2 * x ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (ht i) 2
    rw [sq_abs,one_pow] at h
    nlinarith [sq_nonneg (t i)]
  suffices ∀ s : Finset (Fin n), (1 + (∑ i ∈ s, t i ^ 2)/2) *
      (∏ i ∈ s, (1-t i ^ 2*x^2)) ≤ ∏ i ∈ s, (1-t i ^ 2*y^2) from this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi,prod_insert hi,prod_insert hi]
    have h : (1+t i ^ 2/2) * (1-t i ^ 2*x^2) ≤ 1-t i ^ 2*y^2 := by
      linarith only [mul_le_mul_of_nonneg_left hy (sq_nonneg (t i)),sq_nonneg (t i^2*x)]
    have hn : 0 ≤ ∑ j ∈ s, t j ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have hp := prod_nonneg (s := s) (fun j _ => hv j)
    refine le_trans ?_ (mul_le_mul h ih (by positivity) (by nlinarith [hv i]))
    rw [mul_mul_mul_comm (1+_)]
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg (hv i) hp)
    nlinarith [sq_nonneg (t i)]

theorem reflected_energy {a b : Fin n → ℝ}
    (hab : ∀ i, a i^2 + b i^2 ≠ 0)
    (ht : ∀ i, t i = 2*a i*b i/(a i^2+b i^2)) (x : ℝ) :
    ‖circleValue (response a b) x‖^2 * ‖circleValue (response a b) (π-x)‖^2 =
      (∏ i, (a i^2+b i^2))^2 * D t (Real.cos x) := by
  rw [← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq,
    response_energy hab ht,response_energy hab ht,Real.cos_pi_sub,
    mul_mul_mul_comm,← sq,← prod_mul_distrib]
  congr 1
  exact prod_congr rfl (by intros; ring)

theorem flat_ratio {e v : ℝ} (he : 0 < e) (he' : e ≤ 1/1000)
    (hv : 0 ≤ v) (hr : (1+v/2) * (1-8*e)^4 ≤ (1+8*e)^4) :
    v ≤ 400 * e := by
  have h₁ : 9/10 ≤ (1-8*e)^4 := by
    calc
      _ ≤ (0.99:ℝ)^4 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith) _
  have h₂ : (1+8*e)^4 - (1-8*e)^4 ≤ 80*e := by
    have hx : e^2 ≤ 1/10000 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right hx he.le,he]
  linarith [mul_le_mul_of_nonneg_left h₁ hv]

end SharpImpulseThresholdRealTwoTapConvolution
