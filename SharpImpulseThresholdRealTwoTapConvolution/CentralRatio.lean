/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.Finite
public import Mathlib.Analysis.Real.Pi.Wallis

/-!
# Wallis bounds for the squared norm relative to the central coefficient
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset
open scoped Real


local notation "B" n:arg => (Nat.centralBinom n : ℝ)

theorem wallis_central (m : ℕ) :
    Real.Wallis.W m * (2*m+1) * B m ^ 2 = 16 ^ m := by
  induction m with
  | zero => simp [Real.Wallis.W]
  | succ m ih =>
    have h : ((m:ℝ)+1) * B (m+1) = 2 * (2*m+1) * B m := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ m
    rw [Real.Wallis.W_succ, pow_succ (16:ℝ), ← ih, Nat.cast_add, Nat.cast_one]
    calc
      _ = Real.Wallis.W m * 4 / (2*m+1) * (((m:ℝ)+1) * B (m+1)) ^ 2 := by
        rw [show (2 * ((m:ℝ)+1)+1) = 2*m+3 by ring]
        field_simp
        ring
      _ = _ := by rw [h]; field_simp; ring

theorem wallis_bounds (m : ℕ) :
    π * m * B m ^ 2 ≤ 16 ^ m ∧ 16 ^ m ≤ π * (m+1) * B m ^ 2 := by
  rw [← wallis_central]
  have hp := Real.pi_pos
  constructor <;> apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  · have h := mul_le_mul_of_nonneg_right (Real.Wallis.le_W m)
      (show 0 ≤ 2*(m:ℝ)+1 by positivity)
    apply le_trans _ h
    field_simp
    nlinarith
  · apply (mul_le_mul_of_nonneg_right (Real.Wallis.W_le m) (by positivity)).trans
    linarith

/-- The extra one in the denominator absorbs finite row corrections. -/
theorem central_ratio {m : ℕ} (hm : 0 < m) :
    Real.sqrt (2/π) / (Real.sqrt m + 1) ≤ B m ^ 2 / B (2*m) := by
  have hB : 0 < B (2*m) := by exact_mod_cast Nat.centralBinom_pos _
  have hπ := Real.pi_pos
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hu := (wallis_bounds (2*m)).1
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_comm (2:ℕ),pow_mul,mul_comm m 2] at hu
  have hl := hu.trans (pow_le_pow_left₀ (by positivity) (wallis_bounds m).2 2)
  have hs : (m:ℝ)+1 ≤ Real.sqrt m * (Real.sqrt m+1) := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg m),Real.one_le_sqrt.mpr hm']
  have hh := hl.trans (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hs hπ.le) (sq_nonneg _)) 2)
  apply (div_le_div_iff₀ (by positivity) hB).mpr
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),mul_pow]
  rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)] at hh
  field_simp
  apply le_of_mul_le_mul_left _ (show 0 < π * m by positivity)
  linarith only [hh]

end SharpImpulseThresholdRealTwoTapConvolution
