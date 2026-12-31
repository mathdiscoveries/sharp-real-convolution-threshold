/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.FlatSpectrum
public import SharpImpulseThresholdRealTwoTapConvolution.TiltComparison
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Quantitative smallness of the tilts near any delay
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset
open scoped Real


local notation "D" t:arg x:arg => (∏ i, (1 - t i ^ 2 * x ^ 2))

theorem flat_tilts {n c : ℕ} {a b t : Fin n → ℝ} {e : ℝ}
    (hab : ∀ i, a i^2 + b i^2 ≠ 0)
    (ht : ∀ i, t i = 2*a i*b i/(a i^2+b i^2))
    (hc : c ≤ n) (he : 0 < e) (he' : e ≤ 1/1000)
    (hn : (response a b).coeff c ≠ 0)
    (hu : (∑ i ∈ range (n+1), (response a b).coeff i ^ 2) ≤
      (response a b).coeff c ^ 2 * (1+e^2)) :
    (∑ i, t i ^ 2) ≤ 400*e := by
  let p := response a b
  let H := |p.coeff c|
  let f := fun x => ‖circleValue p x‖ - H
  have hp : 0 < H := abs_pos.mpr hn
  have hpi := Real.pi_pos
  have hf : Continuous f := (circle_continuous p).norm.sub continuous_const
  have hi : (∫ x in (0:ℝ)..π, f x ^ 2) ≤ π * (H*e)^2 := by
    apply (delay_defect (response_degree a b) hc).trans
    unfold H p
    rw [mul_pow,sq_abs]
    exact mul_le_mul_of_nonneg_left (by linarith) hpi.le
  obtain ⟨x,hx,h₁,h₂⟩ := reflected_test hf (mul_pos hp he) hi (a := 0)
    le_rfl (by linarith [Real.pi_gt_three])
  obtain ⟨y,hy,h₃,h₄⟩ := reflected_test hf (mul_pos hp he) hi (a := π/2)
    (by positivity) (by linarith [Real.pi_gt_three])
  have htx (i : Fin n) : |t i| ≤ 1 := by
    rw [ht,abs_le]
    constructor <;> nlinarith [tap_circle (hab i),sq_nonneg ((b i^2-a i^2)/(a i^2+b i^2))]
  have hc₁ : (Real.cos x)^2 ≤ 1 := by
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (Real.abs_cos_le_one x) 2
  have hc₂ : (Real.cos y)^2 + 1/2 ≤ (Real.cos x)^2 := by
    have hy' := Real.abs_cos_sub_cos_le y (π/2)
    rw [Real.cos_pi_div_two,sub_zero,abs_of_nonneg (sub_nonneg.mpr hy.1)] at hy'
    have hyy : |Real.cos y| ≤ 1/4 := by linarith [hy.2]
    have hxx : 9/10 ≤ Real.cos x := by
      nlinarith [hx.1,hx.2,Real.one_sub_sq_div_two_le_cos (x := x)]
    nlinarith [(abs_le.mp hyy).1,(abs_le.mp hyy).2]
  have hr := mul_le_mul_of_nonneg_left (reflected_ratio htx hc₁ hc₂)
    (sq_nonneg (∏ i, (a i^2+b i^2)))
  rw [mul_left_comm,← reflected_energy hab ht,← reflected_energy hab ht] at hr
  have hd (z : ℝ) (h : |f z| ≤ 8*(H*e)) :
      (H*(1-8*e))^2 ≤ ‖circleValue p z‖^2 ∧ ‖circleValue p z‖^2 ≤ (H*(1+8*e))^2 := by
    unfold f at h
    refine ⟨pow_le_pow_left₀ (mul_nonneg hp.le (by linarith))
      (by linarith [(abs_le.mp h).1]) _, pow_le_pow_left₀ (norm_nonneg _)
      (by linarith [(abs_le.mp h).2]) _⟩
  have hv : 0 ≤ ∑ i, t i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  apply flat_ratio he he' hv
  have hlow := mul_le_mul (hd x h₁).1 (hd _ h₂).1 (sq_nonneg _) (sq_nonneg _)
  have hhigh := mul_le_mul (hd y h₃).2 (hd _ h₄).2 (sq_nonneg _) (sq_nonneg _)
  have h := (mul_le_mul_of_nonneg_left hlow
    (show 0 ≤ 1+(∑ i, t i^2)/2 by positivity)).trans (hr.trans hhigh)
  apply le_of_mul_le_mul_left _ (show 0 < H^4 by positivity)
  linarith only [h]

end SharpImpulseThresholdRealTwoTapConvolution
