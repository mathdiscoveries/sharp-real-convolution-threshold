/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.Finite
public import SharpImpulseThresholdRealTwoTapConvolution.Tau

/-!
# A Gaussian minorant for a central window of an even binomial row
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset
open scoped Real


local notation "B" m:arg => (Nat.centralBinom m : ℝ)
local notation "G" x:arg => Real.exp (-(x ^ 2))

theorem row_step {m k : ℕ} {t : ℝ} (ht : 0 < t) (hk : (k:ℝ)+t^2 ≤ m) :
    Real.exp (-((2*k+1)/t^2)) * (m+k+1:ℝ) ≤ (m:ℝ)-k := by
  have hp : 0 < (m:ℝ)-k := by nlinarith
  rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)]
  have h := Real.add_one_le_exp ((2*k+1:ℝ)/t^2)
  have he : (2*k+1:ℝ)/t^2*t^2 = 2*k+1 := div_mul_cancel₀ _ (by positivity)
  nlinarith only [he,mul_le_mul_of_nonneg_right h hp.le,
    mul_le_mul_of_nonneg_left (show t^2 ≤ (m:ℝ)-k by linarith)
      (show 0 ≤ (2*k+1:ℝ)/t^2 by positivity)]

/-- Accumulate log losses from the center out to the last site to be used. -/
theorem row_lower {m k : ℕ} {t : ℝ} (ht : 0 < t) (hk : (k:ℝ)+t^2 ≤ m) :
    B m * G ((k:ℝ)/t) ≤ ((2*m).choose (m+k) : ℝ) := by
  induction k with
  | zero => simp [Nat.centralBinom]
  | succ k ih =>
    push_cast at hk
    have hk' : (k:ℝ)+t^2 ≤ m := by linarith
    have hkm : k ≤ m := by exact_mod_cast (show (k:ℝ) ≤ m by nlinarith)
    have he := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq (2*m) (m+k))
    rw [show 2*m-(m+k) = m-k by omega,Nat.cast_mul,Nat.cast_mul,
      Nat.cast_sub hkm] at he
    push_cast at he ⊢
    rw [← add_assoc m k 1]
    apply le_of_mul_le_mul_right _ (show 0 < (m:ℝ)+k+1 by positivity)
    rw [he,show -(((k:ℝ)+1)/t)^2 = -((k:ℝ)/t)^2 + -((2*k+1)/t^2) by ring,
      Real.exp_add,← mul_assoc,mul_assoc]
    exact mul_le_mul (ih hk') (row_step ht hk') (by positivity) (by positivity)

/-- The error of a right sum for the decreasing Gaussian is at most one mesh. -/
theorem gaussian_grid (l : ℕ) {s : ℝ} (hs : 0 < s) :
    gaussianU (l*s) ≤ s * ((∑ i ∈ range l, G (((i:ℝ)+1)*s)) + 1) := by
  let f := fun x : ℝ => G x
  have hi : Continuous f := by unfold f; fun_prop
  have h : gaussianU (l*s) + s * G (l*s) ≤
      s * ((∑ i ∈ range l, G (((i:ℝ)+1)*s)) + 1) := by
    induction l with
    | zero => simp [gaussianU]
    | succ l ih =>
      have hle : (l:ℝ)*s ≤ (l+1:ℝ)*s := by linarith
      have hu : gaussianU ((l+1:ℝ)*s) ≤ gaussianU (l*s) + s * f (l*s) := by
        have hm := intervalIntegral.integral_mono_on hle (hi.intervalIntegrable (μ := volume) _ _)
          (intervalIntegrable_const (c := f (l*s))) (fun x hx =>
            Real.exp_le_exp.mpr (neg_le_neg (pow_le_pow_left₀ (by positivity) hx.1 2)))
        rw [intervalIntegral.integral_const,smul_eq_mul,show ((l:ℝ)+1)*s-l*s = s by ring] at hm
        unfold gaussianU
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hi.intervalIntegrable (μ := volume) 0 (l*s)) (hi.intervalIntegrable (μ := volume) _ _)]
        exact add_le_add_right hm _
      unfold f at hu
      rw [sum_range_succ,Nat.cast_succ]
      linarith
  exact (le_add_of_nonneg_right (by positivity)).trans h

end SharpImpulseThresholdRealTwoTapConvolution
