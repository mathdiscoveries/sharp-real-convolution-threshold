/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.Main
public import Mathlib.Tactic.NormNum

/-!
# Tests of the auxiliary definitions

Each definition used only in the proofs has one test that holds and one that fails. The
definitions of the compared statements are tested in `Sanity.lean`.
-/

@[expose] public section

namespace SharpImpulseThresholdRealTwoTapConvolution.DefinitionTests

open Filter MeasureTheory Polynomial Topology

theorem empty_weight : weight (fun _ : Fin 0 => 0) 0 = 1 := by simp [weight]

theorem weight_nonzero : weight (fun _ : Fin 0 => 0) 0 ≠ 0 := by simp [empty_weight]

theorem unit_benefit : benefit 1 1 = 1 := by norm_num [benefit]

theorem zero_benefit : benefit 0 1 ≠ 1 := by norm_num [benefit]

theorem score_zero : score (fun _ : Fin 0 => 0) 0 = 0 := by simp [score, benefit]

theorem score_not_one : score (fun _ : Fin 0 => 0) 0 ≠ 1 := by simp [score_zero]

theorem slope_origin : slope (fun _ : Fin 0 => 0) 0 = 0 := by simp [slope]

theorem slope_off_origin : slope (fun _ : Fin 0 => 0) (1 / 2) ≠ 0 := by norm_num [slope]

theorem curvature_empty : curvature (fun _ : Fin 0 => 0) 0 = 1 := by simp [curvature]

theorem curvature_nonzero : curvature (fun _ : Fin 0 => 0) 0 ≠ 0 := by simp [curvature]

theorem logProfile_origin : logProfile (fun _ : Fin 0 => 0) 0 = 0 := by simp [logProfile]

theorem logProfile_not_one : logProfile (fun _ : Fin 0 => 0) 0 ≠ 1 := by simp [logProfile]

theorem direction_zero_tilt : direction 0 (1 / 2) = 1 / 2 := by simp [direction]

theorem direction_nonzero : direction 0 (1 / 2) ≠ 0 := by norm_num [direction]

theorem samePiece_empty : samePiece ∅ 0 1 := by simp [samePiece]

theorem samePiece_separated : ¬ samePiece {0} (-1) 1 := by norm_num [samePiece]

theorem residual_unit : residual 1 1 1 = 0 := by norm_num [residual]

theorem residual_nonzero : residual 1 (1 / 2) 1 ≠ 0 := by norm_num [residual]

theorem gaussianU_zero : gaussianU 0 = 0 := by simp [gaussianU]

theorem gaussianU_one_nonzero : gaussianU 1 ≠ 0 := (gaussianU_pos zero_lt_one).ne'

theorem gaussianH_zero : gaussianH 0 = 0 := by simp [gaussianH, gaussianU_zero]

theorem gaussianH_right_nonzero : gaussianH 0.98993908285 ≠ 0 := gaussian_right.1.ne

theorem circleValue_one : circleValue 1 0 = 1 := by simp [circleValue]

theorem circleValue_not_zero : circleValue 1 0 ≠ 0 := by simp [circleValue]

theorem pair_first : pair 0 = Real.sqrt 0.8671 := rfl

theorem pair_first_nonzero : pair 0 ≠ 0 := by rw [pair_first]; positivity

open Certificate

theorem value_linear : value [1, 2] 3 = 7 := by norm_num [value]

theorem value_not_constant : value [1, 2] 3 ≠ 1 := by norm_num [value]

theorem plus_test : plus [1, 2] [3] = [4, 2] := by decide

theorem plus_not_nil : plus [1] [2] ≠ [] := by decide

theorem minus_test : minus [1, 2] [3] = [-2, 2] := by decide

theorem minus_not_nil : minus [1] [2] ≠ [] := by decide

theorem times_test : times [1, 2] [3, 4] = [3, 10, 8] := by decide

theorem times_not_nil : times [1] [2] ≠ [] := by decide

theorem floorP_test : floorP [5, -1, 2] = 2 := by decide

theorem floorP_not_constant : floorP [5, -1, 2] ≠ 5 := by decide

theorem difference_positive : 0 ≤ floorP (difference 1 [0]) := by decide +kernel

theorem difference_negative : ¬ 0 ≤ floorP (difference 1 [1000000000000]) := by decide +kernel

theorem smooth_one : smooth 1 = 1 := by norm_num [smooth]

theorem smooth_not_zero : smooth 1 ≠ 0 := by simp [smooth_one]

theorem moment_constant : moment [1] 0 = 2 := by norm_num [moment]

theorem moment_not_zero : moment [1] 0 ≠ 0 := by norm_num [moment]

theorem cellIntegral_zero : cellIntegral 1 [] = 0 := by norm_num [cellIntegral, moment]

theorem cellIntegral_nonzero : cellIntegral 1 [1] ≠ 0 := by norm_num [cellIntegral, moment]

theorem delayed_one : delayed 1 0 1 = X := by simp [delayed]

theorem delayed_ne_zero : delayed 1 0 1 ≠ 0 := by rw [delayed_one]; exact X_ne_zero

theorem modulation_one : modulation 0 1 0 = 1 := by simp [modulation, delayed_one, circleValue]

theorem modulation_ne_zero : modulation 0 1 0 ≠ 0 := by rw [modulation_one]; exact one_ne_zero

theorem phaseCoefficient_one : phaseCoefficient 1 0 0 = 1 := by
  simp [phaseCoefficient, circleValue, Real.pi_pos.ne']

theorem phaseCoefficient_ne_zero : phaseCoefficient 1 0 0 ≠ 0 := by
  rw [phaseCoefficient_one]
  exact one_ne_zero

theorem row_at_origin : row 0 1 0 = 1 := by simp [row_zero]

theorem row_below_origin : row 0 1 (-1) ≠ 1 := by norm_num [row]

theorem rowMass_at_origin : rowMass {0} 2 (fun _ => 1) = 1 := by simp [rowMass]

theorem rowMass_nonconstant : rowMass {1} 2 (fun _ => 1) ≠ 1 := by norm_num [rowMass]

theorem controlled_zero : controlled (fun _ => 0) (fun _ => 0) 1 1 0 := by
  intro a b D _ _ _ _ _ _ _ z _
  simp

theorem controlled_not_negative : ¬ controlled (fun _ => 0) (fun _ => 0) 1 1 (-1) := by
  intro h
  have h₁ := h 1 1 0 zero_lt_one le_rfl (by linarith [Real.pi_gt_three]) (by norm_num)
    (by linarith [Real.pi_gt_three]) le_rfl (fun x _ => by simp) 1 ⟨le_rfl, le_rfl⟩
  norm_num at h₁

theorem amplitude_one : amplitude 1 0 0 0 = 1 := by simp [amplitude, circleValue]

theorem amplitude_not_zero : amplitude 1 0 0 0 ≠ 0 := by simp [amplitude_one]

theorem windowCoefficient_one : windowCoefficient (fun _ => 1) 0 0 0 = 1 := by
  simp [windowCoefficient, Real.pi_pos.ne']

theorem windowCoefficient_zero_input : windowCoefficient (fun _ => 0) 0 0 0 ≠ 1 := by
  simp [windowCoefficient]

theorem windowEnvelope_zero : windowEnvelope (fun _ => 0) 0 = 0 := by simp [windowEnvelope]

theorem windowEnvelope_nonzero : windowEnvelope (fun _ => 1) 0 ≠ 0 := by
  simp [windowEnvelope, Real.pi_pos.ne', Real.sqrt_eq_zero Real.pi_pos.le]

theorem phaseProfile_inside : phaseProfile 1 1 1 0 0 = 1 := by
  have h : (1 : ℝ) + 1 * 0 ∈ Set.Ioo 0 Real.pi :=
    ⟨by norm_num, by linarith [Real.pi_gt_three]⟩
  unfold phaseProfile
  rw [Set.indicator_of_mem h]
  simp [circleValue]

theorem phaseProfile_outside : phaseProfile 1 0 1 0 0 ≠ 1 := by simp [phaseProfile]

/-- The constant response is a wave about the right angle with the largest cosine width. -/
theorem constant_wave :
    Wave 1 (fun _ : Fin 0 => 0) (Real.pi / 2) 2 (2 / Real.sqrt 3) 0 0 1 := by
  have h₃ : 0 < Real.sqrt 3 := by positivity
  have h₁ : (1 : ℝ) ≤ 2 / Real.sqrt 3 := by
    rw [le_div_iff₀ h₃, one_mul]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have h₂ : 2 / Real.sqrt 3 ≤ 2 :=
    div_le_self (by norm_num) (Real.one_le_sqrt.mpr (by norm_num))
  have hc (x : ℝ) : circleValue 1 x = 1 := by simp [circleValue]
  have hf : circleValue 1 = fun _ => 1 := funext hc
  have hp := Real.pi_gt_three
  have hp' := Real.pi_le_four
  constructor
  · simp
  · simp
  · exact fun i => Fin.elim0 i
  · constructor <;> linarith
  · norm_num
  · exact le_rfl
  · norm_num
  · simp
  · exact fun i => Fin.elim0 i
  · simp
  · simp
  · exact zero_lt_one
  · simp [hc]
  · simp [hc]
  · simp [hc]
  · rw [hc, norm_one, one_pow, mul_one]
    have := Real.add_one_le_exp (1 : ℝ)
    nlinarith
  · intro x hx
    rw [hc, hc, norm_one, one_pow, mul_one]
    apply Real.one_le_exp
    rw [sub_nonneg, div_le_one (by positivity)]
    have : |x - Real.pi / 2| ≤ 2 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    linarith
  · simp only [hc]
    exact monotoneOn_const
  · simp only [hc]
    exact antitoneOn_const
  · intro x _
    rw [hf]
    simp only [logDeriv_const, Pi.zero_apply, Complex.zero_im, zero_mul, add_zero, sub_zero,
      abs_zero]
    positivity

theorem wave_needs_width :
    ¬ Wave 1 (fun _ : Fin 0 => 0) (Real.pi / 2) 0 0 0 0 1 :=
  fun h => lt_irrefl _ h.width_pos

theorem zero_window : Window (fun _ => 0) (fun _ => 0) 1 2 1 1 2 := by
  have hp := Real.pi_gt_three
  constructor
  · norm_num
  · exact le_rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · linarith
  · intro x hx
    have h := Real.one_sub_sq_div_two_le_cos (x := x - Real.pi / 2)
    rw [Real.cos_sub_pi_div_two] at h
    have h₁ : |x - Real.pi / 2| ≤ 1 := abs_le.mpr
      ⟨by linarith [hx.1, Real.pi_le_four], by linarith [hx.2]⟩
    have h₂ := (sq_le_one_iff_abs_le_one _).mpr h₁
    exact ⟨by linarith, by linarith [Real.sin_le_one x]⟩
  · exact fun x => hasDerivAt_const x 0
  · exact continuous_const
  · exact fun _ _ => rfl
  · intro x
    simp
  · intro x
    simp

theorem window_needs_quality : ¬ Window (fun _ => 0) (fun _ => 0) 1 2 1 1 0 :=
  fun h => absurd h.one_le (by norm_num)

end SharpImpulseThresholdRealTwoTapConvolution.DefinitionTests
