/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.PeakData

/-!
# A uniform upper bound on angular width for linear phase
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset
open scoped Real


local notation "J" => Set.Icc (0:ℝ) π
local notation "A" => ((64 * Real.exp 1 + 4) * Real.sqrt (2 * Real.exp 1 * π) / π)
local notation "D" => (16 * A * 10^34)

theorem width_arithmetic {k d h C : ℝ} (hk : 0 ≤ k) (hd : 0 < d)
    (hh : 0 < h) (hc : k/d ≤ C)
    (hf : 1/10^34 < 16*A*Real.sqrt (Real.sqrt ((k/(d/2))*(h⁻¹/(d/2)^2)))) :
    k*d*h ≤ 8*C^2*D^4 := by
  let x := (k/(d/2))*(h⁻¹/(d/2)^2)
  have hx : 0 ≤ x := by unfold x; positivity
  have h₁ : 1 ≤ D*Real.sqrt (Real.sqrt x) := by
    unfold x
    linarith only [(div_lt_iff₀ (by positivity : (0:ℝ) < 10^34)).mp hf]
  have h₂ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) h₁ 4
  rw [one_pow,mul_pow,show Real.sqrt (Real.sqrt x)^4 = x by
    rw [show 4 = 2*2 by decide,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt hx]] at h₂
  calc
    _ ≤ k*d*h*(D^4*x) := le_mul_of_one_le_right (by positivity) h₂
    _ = 8*(k/d)^2*D^4 := by unfold x; field_simp; ring
    _ ≤ _ := by gcongr

theorem linear_win_width {n d k : ℕ} {a b : Fin n → ℝ} {S : Finset ℕ}
    (hd : 12 ≤ d) (hs : sites n d k S)
    (hw : (∑ i ∈ range (n+1), (response a b).coeff i ^ 2) <
        (∑ j ∈ S, |(response a b).coeff j|)^2)
    {p : ℝ[X]} (hp : p.natDegree ≤ n)
    (hn : ∀ j, |(response a b).coeff j| =
      Real.sqrt (∑ i ∈ range (n+1), (response a b).coeff i ^ 2) * |p.coeff j|)
    {y h : ℝ} (hy : y ∈ J) (hh : 0 < h)
    (hu : h * ‖circleValue p y‖^2 ≤ 2 * Real.exp 1 * π)
    (hf : ∀ x ∈ J, ‖circleValue p x‖^2 ≤
      Real.exp (1 - |x-y| / (16*h)) * ‖circleValue p y‖^2)
    {g : ℝ} (hg : ∀ j ≤ n, π * |p.coeff j| * |(j:ℝ)-g| ≤ 4 * ‖circleValue p y‖)
    {B : ℝ} (hb : k/(d:ℝ) ≤ B) :
    (k:ℝ)*d*h ≤ 8*B^2*D^4 := by
  have hd' : 0 < d := by omega
  apply width_arithmetic (Nat.cast_nonneg k) (by positivity) hh hb
  by_contra! hle
  apply hw.not_ge
  apply narrow_exclusion hd hs (inv_pos.mpr hh) (by positivity : 0 ≤ A) g hle
  intro j hj _
  have hj' := mem_range_succ_iff.mp (hs.1 hj)
  rw [hn,mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (reciprocal_peak hp hj' hy hh hf hu (hg j hj'))
    (Real.sqrt_nonneg _)


end SharpImpulseThresholdRealTwoTapConvolution
