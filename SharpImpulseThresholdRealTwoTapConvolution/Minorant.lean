/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.PolynomialCertificate

/-!
# From integer coefficient tests to pointwise and integral lower bounds
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset

namespace Certificate

/-- Integrand after the substitution `x = 1 - v^4`, omitting the factor `4v²`. -/
def smooth (v : ℝ) := Real.sqrt ((1 - 0.8671 * (1 - v ^ 4) ^ 2) / Real.sqrt (2 - v ^ 4))

/-- Scaled polynomial comparison before division by its positive denominator. -/
theorem cleared {p : List ℤ} {c : ℤ} (hp : 0 ≤ floorP (difference c p))
    {y : ℝ} (hy : |y| ≤ 1) :
    let v := ((c : ℝ) + y) / 24
    (value p y / 10 ^ 12) ^ 4 * (2 - v ^ 4) ≤ (1 - 0.8671 * (1 - v ^ 4) ^ 2) ^ 2 := by
  intro v
  have h := value_nonneg _ hp hy
  simp only [difference, value_minus, value_map, value_times] at h
  have hsingle (a : ℤ) : value [a] y = a := by simp [value]
  have hc : value [c, 1] y = c + y := by simp [value]
  simp only [hc, hsingle] at h
  push_cast at h
  have hv : (c : ℝ) + y = 24 * v := by unfold v; ring
  rw [hv] at h
  linarith only [h]

theorem pointwise {p : List ℤ} {c : ℤ} (hp : 0 ≤ floorP (difference c p))
    {y : ℝ} (hy : |y| ≤ 1) {v : ℝ} (he : v = ((c : ℝ) + y) / 24)
    (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    value p y / 10 ^ 12 ≤ smooth v := by
  have h := cleared hp hy
  dsimp only at h
  rw [← he] at h
  have hv4 : v ^ 4 ≤ 1 := by simpa using pow_le_pow_left₀ hv.1 hv.2 4
  have hd : 0 < 2 - v ^ 4 := by linarith
  have ha : 0 ≤ 1 - 0.8671 * (1 - v ^ 4) ^ 2 := by
    have := pow_le_pow_left₀ (by linarith : 0 ≤ 1 - v ^ 4)
      (show 1 - v ^ 4 ≤ 1 by linarith [pow_nonneg hv.1 4]) 2
    linarith
  have h4 : smooth v ^ 4 = (1 - 0.8671 * (1 - v ^ 4) ^ 2) ^ 2 / (2 - v ^ 4) := by
    rw [smooth, show (4 : ℕ) = 2 * 2 by rfl, pow_mul,
      Real.sq_sqrt (div_nonneg ha (Real.sqrt_nonneg _)), div_pow, Real.sq_sqrt hd.le]
  have hs : 0 ≤ smooth v := Real.sqrt_nonneg _
  by_contra! hh
  exact (pow_lt_pow_left₀ hh hs (by decide : (4 : ℕ) ≠ 0)).not_ge
    (by rw [h4]; exact (le_div_iff₀ hd).mpr h)

theorem smooth_cont : ContinuousOn smooth (Set.Icc (0 : ℝ) 1) := by
  apply Real.continuous_sqrt.comp_continuousOn
  apply ContinuousOn.div (by fun_prop) (by fun_prop)
  intro x hx
  have : x ^ 4 ≤ 1 := by simpa using pow_le_pow_left₀ hx.1 hx.2 4
  exact (Real.sqrt_pos.mpr (by linarith : 0 < 2 - x ^ 4)).ne'

theorem value_cont (p : List ℤ) : Continuous (value p) := by
  induction p with
  | nil => exact continuous_const
  | cons a p ih => exact continuous_const.add (continuous_id.mul ih)

/-- Termwise integration of a polynomial multiplied by a monomial on the reference cell. -/
def moment : List ℤ → ℕ → ℝ
  | [], _ => 0
  | a :: p, j => a * ((1 - (-1 : ℝ) ^ (j + 1)) / ((j : ℝ) + 1)) + moment p (j + 1)

theorem moment_eq (p : List ℤ) (j : ℕ) :
    (∫ x in (-1 : ℝ)..1, x ^ j * value p x) = moment p j := by
  induction p generalizing j with
  | nil => simp [moment, value]
  | cons a p ih =>
    have he (x : ℝ) : x ^ j * value (a :: p) x =
        a * x ^ j + x ^ (j + 1) * value p x := by rw [value_cons]; ring
    simp_rw [he]
    rw [intervalIntegral.integral_add
      ((show Continuous (fun x : ℝ => a * x ^ j) by fun_prop).intervalIntegrable _ _)
      ((show Continuous (fun x : ℝ => x ^ (j+1) * value p x) by
        have := value_cont p; fun_prop).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, integral_pow, one_pow, ih, moment]

/-- Exact contribution of one cell, including the Jacobian of both substitutions. -/
def cellIntegral (c : ℤ) (p : List ℤ) :=
  4 / (24 ^ 3 * 10 ^ 12 : ℝ) *
    ((c : ℝ) ^ 2 * moment p 0 + 2 * c * moment p 1 + moment p 2)

end Certificate

end SharpImpulseThresholdRealTwoTapConvolution
