/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.Angular
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The cosine coordinate in units of the local peak width
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset
open scoped Real


local notation "J" => Set.Icc (0:ℝ) π

theorem cos_error (y z : ℝ) :
    |Real.cos (y+z) - Real.cos y + z*Real.sin y| ≤ z^2 := by
  obtain ⟨c,hc,h⟩ := exists_hasDerivAt_eq_slope
    (fun r => Real.cos (y+r*z)) (fun r => -Real.sin (y+r*z)*z)
    (by norm_num : (0:ℝ) < 1) (by fun_prop) (fun r _ => by
      simpa using (((hasDerivAt_id' r).mul_const z).const_add y).cos)
  simp only [one_mul,zero_mul,add_zero,sub_zero,div_one] at h
  rw [← h,show -Real.sin (y+c*z)*z + z*Real.sin y =
    (Real.sin y-Real.sin (y+c*z))*z by ring,abs_mul,← sq_abs z,sq]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  apply (Real.abs_sin_sub_sin_le _ _).trans
  rw [show y-(y+c*z) = -(c*z) by ring,abs_neg,abs_mul,abs_of_pos hc.1]
  exact mul_le_of_le_one_left (abs_nonneg _) hc.2.le

theorem interior_window {y h v : ℝ} (hy : y ∈ J) (hh : 0 < h)
    (hv : |v| < Real.sin y/h) :
    y ∈ Set.Ioo 0 π ∧ y + h*v ∈ Set.Ioo 0 π := by
  have ht₀ := (lt_div_iff₀' hh).mp hv
  have h₁ := Real.sin_le hy.1
  have h₂ := Real.sin_le (sub_nonneg.mpr hy.2)
  rw [Real.sin_pi_sub] at h₂
  have ha : |h*v| < Real.sin y := by rwa [abs_mul,abs_of_pos hh]
  obtain ⟨hl,hu⟩ := abs_lt.mp ha
  exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

theorem tilt_small {t y δ h : ℝ} (ht : |t| ≤ 1) (hy : y ∈ J)
    (hd : 0 < δ) (he : h = δ / Real.sqrt (1 - Real.cos y ^ 2 + δ))
    (hi : 1 < Real.sin y/h) :
    |t * δ / (1 + t * Real.cos y)| ≤ 4*(Real.sin y/h)⁻¹ := by
  obtain ⟨hs,hh,_,_,hs'⟩ := angular_size hy hd
  rw [← he] at hh hs'
  have ht₀ := (lt_div_iff₀ hh).mp hi
  have hp : 0 < Real.sin y := by linarith
  have h₁ : Real.sin y^2 ≤ 2 * (1 + t * Real.cos y) := by
    have ht' : t^2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) ht 2
    nlinarith [Real.sin_sq_add_cos_sq y,sq_nonneg (Real.cos y+t)]
  have h₂ : 0 < 1 + t*Real.cos y := by nlinarith
  have h₃ := (eq_div_iff hs.ne').mp he
  have h₄ : δ ≤ 2*h*Real.sin y := by nlinarith
  rw [abs_div,abs_mul,abs_of_pos hd,abs_of_pos h₂,inv_div,div_le_iff₀ h₂,
    ← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ hp]
  linarith only [mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hd.le ht) hp.le,
    mul_le_mul_of_nonneg_right h₄ hp.le,mul_le_mul_of_nonneg_left h₁ hh.le]

theorem local_cos_limit {y δ h : ℕ → ℝ} (hy : ∀ i, y i ∈ J)
    (hd : ∀ i, 0 < δ i)
    (he : ∀ i, h i = δ i / Real.sqrt (1 - Real.cos (y i) ^ 2 + δ i))
    (hi : Tendsto (fun i => Real.sin (y i)/h i) atTop atTop) (v : ℝ) :
    Tendsto (fun i => (Real.cos (y i + h i*v)-Real.cos (y i))/δ i) atTop (𝓝 (-v)) := by
  have ht := (hi.inv_tendsto_atTop).mul_const (v^2 + |v|)
  rw [zero_mul] at ht
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ ht
  filter_upwards [hi.eventually (eventually_gt_atTop 1)] with i hi'
  obtain ⟨hs,hh,_,hl,hu⟩ := angular_size (hy i) (hd i)
  rw [← he i] at hh hu
  let s := Real.sqrt (1 - Real.cos (y i)^2 + δ i)
  change 0 < s at hs
  have he' : h i*s = δ i := (eq_div_iff hs.ne').mp (he i)
  have hp : 0 < Real.sin (y i) := by linarith [(lt_div_iff₀ hh).mp hi']
  have h₁ := cos_error (y i) (h i*v)
  have h₂ : |h i*v*(s-Real.sin (y i))| ≤ h i*|v| *h i := by
    rw [abs_mul,abs_mul,abs_of_pos hh,abs_of_nonneg (sub_nonneg.mpr hl)]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  rw [Real.dist_eq,sub_neg_eq_add,show ∀ x : ℝ, x / δ i + v = (x + v * δ i) / δ i from fun x => by have := hd i; field_simp,abs_div,
    abs_of_pos (hd i),Pi.inv_apply,inv_div]
  apply le_trans (b := h i/s * (v^2 + |v|))
  · rw [← he',div_le_iff₀ (mul_pos hh hs),show h i/s*(v^2+|v|)*(h i*s) =
      (h i*v)^2 + h i*|v| *h i by field_simp]
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp h₁).1,(abs_le.mp h₁).2,
      (abs_le.mp h₂).1,(abs_le.mp h₂).2]
  · exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hh.le hp hl) (by positivity)


end SharpImpulseThresholdRealTwoTapConvolution
