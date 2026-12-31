/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.GaussianBracket
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Uniqueness and location of the maximizing positive Gaussian width
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset

theorem gaussianU_deriv (x : ℝ) : HasDerivAt gaussianU (Real.exp (-(x ^ 2))) x := by
  have hf : Continuous (fun v : ℝ => Real.exp (-(v ^ 2))) := by fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 x)
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

theorem gaussianU_mono : StrictMono gaussianU :=
  strictMono_of_hasDerivAt_pos gaussianU_deriv fun _ => Real.exp_pos _

theorem gaussianU_pos {x : ℝ} (hx : 0 < x) : 0 < gaussianU x := by
  have h := gaussianU_mono hx
  rwa [show gaussianU 0 = 0 by simp [gaussianU]] at h

theorem gaussianH_deriv (x : ℝ) :
    HasDerivAt gaussianH ((1 - 4 * x ^ 2) * Real.exp (-(x ^ 2))) x := by
  have h : HasDerivAt (fun v : ℝ => Real.exp (-(v ^ 2)))
      (Real.exp (-(x ^ 2)) * (-(2 * x))) x := by
    simpa [Pi.pow_apply] using ((hasDerivAt_id' x).pow 2).neg.exp
  convert (((hasDerivAt_id' x).const_mul 2).mul h).sub (gaussianU_deriv x) using 1
  · rfl
  ring

theorem gaussianH_continuous : Continuous gaussianH :=
  continuous_iff_continuousAt.mpr fun x => (gaussianH_deriv x).continuousAt

theorem gaussianH_decreases : StrictAntiOn gaussianH (Set.Ici (1 / 2)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici _) gaussianH_continuous.continuousOn
  intro x hx
  rw [interior_Ici, Set.mem_Ioi] at hx
  rw [(gaussianH_deriv x).deriv]
  exact mul_neg_of_neg_of_pos (by nlinarith) (Real.exp_pos _)

theorem gaussianH_before {b : ℝ} (hb : 1 / 2 < b) (hz : gaussianH b = 0)
    {x : ℝ} (hx : 0 < x) (hxb : x < b) : 0 < gaussianH x := by
  rcases le_total (1 / 2) x with h | h
  · exact hz ▸ gaussianH_decreases h hb.le hxb
  have hinc : StrictMonoOn gaussianH (Set.Icc 0 (1 / 2)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) gaussianH_continuous.continuousOn
    intro y hy
    rw [interior_Icc] at hy
    rw [(gaussianH_deriv y).deriv]
    exact mul_pos (by nlinarith [hy.1, hy.2]) (Real.exp_pos _)
  have h' := hinc (Set.left_mem_Icc.mpr (by norm_num)) ⟨hx.le, h⟩ hx
  rwa [show gaussianH 0 = 0 by simp [gaussianH, gaussianU]] at h'

theorem gaussian_quotient_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y => gaussianU y ^ 2 / y)
      (gaussianU x * gaussianH x / x ^ 2) x := by
  convert ((gaussianU_deriv x).pow 2).div (hasDerivAt_id' x) hx.ne' using 1
  · simp only [Pi.pow_apply, gaussianH]
    ring

/-- Strict comparison against every other positive width. -/
theorem gaussian_maximizer :
    ∃ b : ℝ, 0.98993908284 < b ∧ b < 0.98993908285 ∧ gaussianH b = 0 ∧
      ∀ x : ℝ, 0 < x → x ≠ b → gaussianU x ^ 2 / x < gaussianU b ^ 2 / b := by
  obtain ⟨b, ⟨h1, h2⟩, hz⟩ := intermediate_value_Ioo' (by norm_num :
      (0.98993908284 : ℝ) ≤ 0.98993908285) gaussianH_continuous.continuousOn
      (show (0 : ℝ) ∈ Set.Ioo _ _ from ⟨gaussian_right.1, gaussian_left.1⟩)
  have hb : 1 / 2 < b := by linarith
  have hb0 : 0 < b := by linarith
  refine ⟨b, h1, h2, hz, ?_⟩
  intro x hx hn
  let q := fun y => gaussianU y ^ 2 / y
  rcases hn.lt_or_gt with h | h
  · have hi : StrictMonoOn q (Set.Icc x b) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (fun y hy => (gaussian_quotient_deriv (hx.trans_le hy.1)).continuousAt.continuousWithinAt)
      intro y hy
      rw [interior_Icc] at hy
      have hy0 := hx.trans hy.1
      rw [(gaussian_quotient_deriv hy0).deriv]
      exact div_pos (mul_pos (gaussianU_pos hy0) (gaussianH_before hb hz hy0 hy.2))
        (pow_pos hy0 _)
    exact hi (Set.left_mem_Icc.mpr h.le) (Set.right_mem_Icc.mpr h.le) h
  · have hi : StrictAntiOn q (Set.Icc b x) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
        (fun y hy => (gaussian_quotient_deriv (hb0.trans_le hy.1)).continuousAt.continuousWithinAt)
      intro y hy
      rw [interior_Icc] at hy
      have hy0 := hb0.trans hy.1
      have hn' := gaussianH_decreases hb.le (hb.trans hy.1).le hy.1
      rw [hz] at hn'
      rw [(gaussian_quotient_deriv hy0).deriv]
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (gaussianU_pos hy0) hn')
        (pow_pos hy0 _)
    exact hi (Set.left_mem_Icc.mpr h.le) (Set.right_mem_Icc.mpr h.le) h

end SharpImpulseThresholdRealTwoTapConvolution
