/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.Cells
public import SharpImpulseThresholdRealTwoTapConvolution.Spectrum
public import SharpImpulseThresholdRealTwoTapConvolution.Constants
public import SharpImpulseThresholdRealTwoTapConvolution.Tau
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

/-!
# The symmetric pair and the upper bound for the real critical ratio
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset

open scoped Real
open Certificate

/-- Two opposite tilts realizing the quadratic numerator of the certificate. -/
def pair : Fin 2 → ℝ := ![Real.sqrt 0.8671, -Real.sqrt 0.8671]

theorem pair_admissible (i : Fin 2) : |pair i| ≤ 1 := by
  have h : Real.sqrt 0.8671 ≤ 1 := by
    rw [Real.sqrt_le_iff]
    norm_num
  fin_cases i <;> simpa [pair, abs_of_nonneg (Real.sqrt_nonneg _)] using h

theorem pair_weight (x : ℝ) :
    weight pair x = (1 - 0.8671 * x ^ 2) / Real.sqrt (1 - x ^ 2) := by
  rw [weight, Fin.prod_univ_two]
  congr 1
  simp [pair]
  nlinarith [congrArg (fun z => x ^ 2 * z) (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 0.8671))]

theorem pair_total :
    (∫ x in Set.Ioo (-1 : ℝ) 1, weight pair x) = Real.pi * (1 - 0.8671 / 2) := by
  simp_rw [pair_weight]
  rw [← arcsine_substitution (fun x => 1 - 0.8671 * x ^ 2),
    intervalIntegral.integral_sub intervalIntegrable_const
      ((show Continuous (fun θ => 0.8671 * Real.cos θ ^ 2) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, integral_cos_sq]
  simp
  ring

/-- Clear the apparent endpoint singularity in the positive half of the integral. -/
theorem smooth_substitution :
    (∫ x in (0 : ℝ)..1, Real.sqrt (weight pair x)) =
      ∫ v in (0 : ℝ)..1, 4 * v ^ 2 * smooth v := by
  let f := fun v : ℝ => 1 - v ^ 4
  let g := fun x => Real.sqrt (weight pair x)
  have hd (v : ℝ) : HasDerivAt f (-(4 * v ^ 3)) v := by
    simpa [f] using ((hasDerivAt_id' v).pow 4).const_sub 1
  have h := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
    (a := 0) (b := 1) (f := f) (f' := fun v => -(4 * v ^ 3)) (g := g)
    (by unfold f; fun_prop) (fun v _ => hd v) (by
      intro v hv
      norm_num at hv
      have := hv.1
      exact neg_nonpos.mpr (by positivity))
  have he : (∫ v in (0 : ℝ)..1, (g ∘ f) v * -(4 * v ^ 3)) =
      ∫ v in (0 : ℝ)..1, -(4 * v ^ 2 * smooth v) := by
    apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
    intro v hv
    have hv0 := hv.1
    have hfac : 1 - (1 - v ^ 4) ^ 2 = (2 - v ^ 4) * (v ^ 2) ^ 2 := by ring
    dsimp [f, g, smooth]
    rw [pair_weight, hfac, Real.sqrt_mul' _ (sq_nonneg _),
      Real.sqrt_sq (sq_nonneg v), div_mul_eq_div_div, Real.sqrt_div' _ (sq_nonneg v),
      Real.sqrt_sq hv0.le]
    field_simp
  rw [he, intervalIntegral.integral_neg, show f 0 = 1 by norm_num [f],
    show f 1 = 0 by norm_num [f], intervalIntegral.integral_symm (f := g), neg_inj] at h
  exact h.symm

theorem pair_root_lower :
    2 * 0.9396471 < ∫ x in Set.Ioo (-1 : ℝ) 1, Real.sqrt (weight pair x) := by
  let g := fun x => Real.sqrt (weight pair x)
  have hi : IntervalIntegrable g volume (-1) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mpr
      (root_integrable pair_admissible)
  have hl : IntervalIntegrable g volume (-1) 0 := hi.mono_set (by
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0), Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact Set.Icc_subset_Icc le_rfl zero_le_one)
  have hr : IntervalIntegrable g volume 0 1 := hl.symm.trans hi
  have he : (∫ x in (-1 : ℝ)..0, g x) = ∫ x in (0 : ℝ)..1, g x := by
    have h := intervalIntegral.integral_comp_neg (a := 0) (b := 1) g
    have heven (x : ℝ) : g (-x) = g x := by simp [g, pair_weight]
    simp_rw [heven, neg_zero] at h
    exact h.symm
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le
    (by norm_num : (-1 : ℝ) ≤ 1), ← intervalIntegral.integral_add_adjacent_intervals hl hr, he]
  change _ < (∫ x in (0 : ℝ)..1, g x) + _
  have h : 0.9396471 < ∫ x in (0 : ℝ)..1, g x := smooth_substitution.symm ▸ smooth_integral_lower
  linarith

/-- Test the full interval and two opposite tilts in the unrestricted optimization. -/
theorem gamma_upper : gamma < 0.503874 := by
  let E := Set.Ioo (-1 : ℝ) 1
  have hv : overlap (fun x => ∏ i, (1 + pair i * x)) E ∈ allValues Set.univ :=
    ⟨2, pair, E, trivial, pair_admissible, measurableSet_Ioo.nullMeasurableSet,
      Set.Subset.rfl, by norm_num [E], rfl⟩
  have hw := le_csSup (s := allValues Set.univ)
    ⟨1, fun _ h => allValues_le_one h⟩ hv
  rw [overlap_weight pair_admissible, show volume.real E = 2 by norm_num [E], pair_total] at hw
  have hl := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2 * 0.9396471) pair_root_lower.le 2
  have hp : 0 < π * (1 - 0.8671 / 2) := mul_pos Real.pi_pos (by norm_num)
  have htest : 1 < 2 * ((∫ x in E, Real.sqrt (weight pair x)) ^ 2 / 2 /
      (π * (1 - 0.8671 / 2))) * 0.503874 := by
    dsimp [E]
    field_simp
    linarith only [hl, Real.pi_lt_d20]
  rw [gamma, ← density_reduction, inv_lt_iff_one_lt_mul₀ (mul_pos (by norm_num)
    unrestricted_bounds.1)]
  linarith only [htest, hw]

/-- Numerical separation of the two variational constants, independent of convergence. -/
theorem ratio_lower : 1.1148 < tau / gamma := by
  have hp : 0 < gamma := by linarith [half_le_gamma]
  rw [lt_div_iff₀ hp]
  linarith [gamma_upper, tau_bounds.1]

end SharpImpulseThresholdRealTwoTapConvolution
