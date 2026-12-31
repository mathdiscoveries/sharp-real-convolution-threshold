/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.PeakTail
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Angular and cosine scales at an arbitrary peak
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset

open scoped Real

local notation "J" => Set.Icc (0:ℝ) π

theorem endpoint_sine {x : ℝ} (hx : x ∈ J) :
    min x (π-x) ≤ 2 * Real.sin x := by
  have h : 1 / 2 ≤ 2 / π := (le_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_le_four])
  rcases le_total x (π-x) with h' | h'
  · rw [min_eq_left h']
    linarith [(mul_le_mul_of_nonneg_right h hx.1).trans (Real.mul_le_sin hx.1 (by linarith))]
  · rw [min_eq_right h',← Real.sin_pi_sub x]
    have hx' := sub_nonneg.mpr hx.2
    linarith [(mul_le_mul_of_nonneg_right h hx').trans (Real.mul_le_sin hx' (by linarith))]

theorem cosine_distance {x y : ℝ} (hx : x ∈ J) (hy : y ∈ J) :
    |x-y| * (Real.sin y + |x-y|) / 16 ≤ |Real.cos x - Real.cos y| ∧
    |Real.cos x - Real.cos y| ≤ |x-y| * (Real.sin y + |x-y| / 2) := by
  have h₁ : 0 ≤ (x+y)/2 := by linarith [hx.1,hy.1]
  have h₂ : (x+y)/2 ≤ π := by linarith [hx.2,hy.2]
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi h₁ h₂
  have hy' := Real.sin_nonneg_of_nonneg_of_le_pi hy.1 hy.2
  have he := endpoint_sine (x := (x+y)/2) ⟨h₁,h₂⟩
  have hl : |x-y| / 2 ≤ min ((x+y)/2) (π-(x+y)/2) := by
    apply le_min <;> rw [div_le_iff₀ (by norm_num : (0:ℝ)<2), abs_le] <;>
      constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]
  have hsy : Real.sin y ≤ 2 * Real.sin ((x+y)/2) := by
    have h := mul_le_mul_of_nonneg_left (Real.cos_le_one ((x-y)/2))
      (show 0 ≤ 2 * Real.sin ((x+y)/2) by positivity)
    rw [← Real.sin_add_sin] at h
    linarith [Real.sin_nonneg_of_nonneg_of_le_pi hx.1 hx.2]
  have hh : |(x-y)/2| = |x-y|/2 := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hu := Real.abs_sin_sub_sin_le ((x+y)/2) y
  rw [show (x+y)/2 - y = (x-y)/2 by ring,hh] at hu
  have hv : |(x-y)/2| ≤ π/2 := by
    rw [abs_le]
    constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]
  have hm : |x-y| / 4 ≤ |Real.sin ((x-y)/2)| := by
    have h : 1 / 2 ≤ 2 / π := (le_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_le_four])
    have h' := (mul_le_mul_of_nonneg_right h (abs_nonneg _)).trans (Real.mul_abs_le_abs_sin hv)
    rw [hh] at h'
    linarith
  rw [Real.cos_sub_cos, abs_mul, abs_mul,abs_neg,abs_of_nonneg hs, abs_of_pos (by norm_num : (0:ℝ)<2)]
  constructor
  · have hm' : (Real.sin y + |x-y|) / 8 ≤ 2 * Real.sin ((x+y)/2) / 2 := by linarith
    linarith only [mul_le_mul hm' hm (by positivity) (by positivity)]
  · have h' : |Real.sin ((x-y)/2)| ≤ |(x-y)/2| := Real.abs_sin_le_abs
    rw [hh] at h'
    linarith only [mul_le_mul (show Real.sin ((x+y)/2) ≤ Real.sin y + |x-y|/2 by
        linarith [(abs_le.mp hu).2]) h' (abs_nonneg _) (by positivity)]

/-- In the angular unit `h`, the sine at the maximum plus one step is comparable to `s`. -/
theorem angular_size {y δ : ℝ} (hy : y ∈ J) (hd : 0 < δ) :
    let s := Real.sqrt (1 - Real.cos y ^ 2 + δ)
    let h := δ / s
    0 < s ∧ 0 < h ∧ h ≤ s ∧ Real.sin y ≤ s ∧ s ≤ Real.sin y + h := by
  intro s h
  have ht := Real.sin_nonneg_of_nonneg_of_le_pi hy.1 hy.2
  have he := Real.sin_sq_add_cos_sq y
  have hp : 0 < 1 - Real.cos y ^ 2 + δ := by nlinarith
  have hs : 0 < s := Real.sqrt_pos.mpr hp
  have hq : s^2 = 1 - Real.cos y ^ 2 + δ := Real.sq_sqrt hp.le
  have h₁ : Real.sin y ≤ s := by nlinarith
  refine ⟨hs,div_pos hd hs,(div_le_iff₀ hs).mpr (by nlinarith),h₁,?_⟩
  have hh : h * s = δ := div_mul_cancel₀ _ hs.ne'
  nlinarith [mul_le_mul_of_nonneg_left h₁ ht]

theorem scaled_distance {x y δ s h : ℝ} (hx : x ∈ J) (hy : y ∈ J)
    (hs : 0 < s) (hh : 0 < h) (he : δ = h*s)
    (h₁ : h ≤ s) (h₂ : Real.sin y ≤ s) (h₃ : s ≤ Real.sin y + h) :
    let v := |x-y| / h
    let u := |Real.cos x - Real.cos y| / δ
    u ≤ v + v^2 / 2 ∧ (1 ≤ v → v / 16 ≤ u) := by
  intro v u
  have hd : 0 < δ := he.symm ▸ mul_pos hh hs
  have hv : 0 ≤ v := div_nonneg (abs_nonneg _) hh.le
  have hv' : v*h = |x-y| := div_mul_cancel₀ _ hh.ne'
  obtain ⟨hl,hr⟩ := cosine_distance hx hy
  rw [← hv'] at hl hr
  constructor
  · apply (div_le_iff₀ hd).mpr
    rw [he]
    linarith only [hr, mul_le_mul_of_nonneg_left h₂ (mul_nonneg hv hh.le),
      mul_le_mul_of_nonneg_left h₁ (show 0 ≤ v^2*h by positivity)]
  · intro hv1
    apply (le_div_iff₀ hd).mpr
    rw [he]
    have hs' : s ≤ Real.sin y + v*h := by nlinarith
    linarith only [hl,mul_le_mul_of_nonneg_left hs' (mul_nonneg hv hh.le)]

end SharpImpulseThresholdRealTwoTapConvolution
