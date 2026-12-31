/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.Minorant
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Transfer of each reference polynomial integral to its subinterval of the unit interval
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset

namespace Certificate

theorem cell_evaluation (c : ℤ) (p : List ℤ) :
    cellIntegral c p = ∫ y in (-1 : ℝ)..1,
      4 * (((c : ℝ) + y) / 24) ^ 2 * (value p y / 10 ^ 12) * (1 / 24) := by
  have hi (j : ℕ) : IntervalIntegrable (fun x => x ^ j * value p x) volume (-1 : ℝ) 1 :=
    (show Continuous (fun x => x ^ j * value p x) by have := value_cont p; fun_prop).intervalIntegrable _ _
  have h0 := (hi 0).const_mul ((c : ℝ) ^ 2)
  have h1 := (hi 1).const_mul (2 * (c : ℝ))
  have h2 := hi 2
  have he (y : ℝ) : 4 * (((c : ℝ) + y) / 24) ^ 2 * (value p y / 10 ^ 12) * (1 / 24) =
      (4 / (24 ^ 3 * 10 ^ 12 : ℝ)) *
        ((c : ℝ) ^ 2 * (y ^ 0 * value p y) + 2 * c * (y ^ 1 * value p y) +
          y ^ 2 * value p y) := by ring
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (h0.add h1) h2,
    intervalIntegral.integral_add h0 h1, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, moment_eq, moment_eq, moment_eq, cellIntegral]

theorem cell_lower {c : ℤ} {p : List ℤ} (hc : 1 ≤ c) (hc' : c ≤ 23)
    (hp : 0 ≤ floorP (difference c p)) :
    cellIntegral c p ≤ ∫ v in ((c : ℝ) - 1) / 24..((c : ℝ) + 1) / 24, 4 * v ^ 2 * smooth v := by
  let g := fun v => 4 * v ^ 2 * smooth v
  let f := fun y : ℝ => ((c : ℝ) + y) / 24
  have hd (x : ℝ) : HasDerivAt f (1 / 24) x :=
    ((hasDerivAt_id' x).const_add (c : ℝ)).div_const 24
  have hf : Continuous f := by unfold f; fun_prop
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := -1) (b := 1) (f' := fun _ => 1 / 24) (g := g) hf.continuousOn
    (fun x _ => hd x) (fun _ _ => by norm_num)
  have h1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have h2 : (c : ℝ) ≤ 23 := by exact_mod_cast hc'
  have hm : Set.MapsTo f (Set.Icc (-1 : ℝ) 1) (Set.Icc 0 1) := by
    intro y hy
    unfold f
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  change cellIntegral c p ≤ ∫ v in ((c : ℝ) - 1) / 24..f 1, g v
  rw [sub_eq_add_neg, ← show f (-1) = ((c : ℝ) + -1) / 24 from rfl, ← hsub, cell_evaluation]
  apply intervalIntegral.integral_mono_on (by norm_num)
  · have := value_cont p
    exact Continuous.intervalIntegrable (by fun_prop) _ _
  · apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    have hg : ContinuousOn g (Set.Icc 0 1) :=
      (continuousOn_const.mul (continuousOn_id.pow 2)).mul smooth_cont
    exact (hg.comp hf.continuousOn hm).mul continuousOn_const
  · intro y hy
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pointwise hp (abs_le.mpr hy) rfl (hm hy)) (by positivity))
      (by norm_num)

end Certificate

end SharpImpulseThresholdRealTwoTapConvolution
