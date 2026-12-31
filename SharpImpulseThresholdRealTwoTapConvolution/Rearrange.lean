/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.Tau
public import SharpImpulseThresholdRealTwoTapConvolution.Symmetric
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# The centered Gaussian comparison over the Lebesgue completion
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset

open scoped Real

local notation "G" x:arg => Real.exp (-(x ^ 2))
local notation "D" => Real.sqrt (2 / π)
local notation "rootG" x:arg => Real.sqrt (D * Real.exp (-2 * x ^ 2))

theorem gaussian_normalized : (∫ x : ℝ, D * Real.exp (-2 * x ^ 2)) = 1 := by
  rw [integral_const_mul, integral_gaussian, ← Real.sqrt_mul (by positivity)]
  have := Real.pi_pos
  rw [show 2 / π * (π / 2) = 1 by field_simp, Real.sqrt_one]

theorem gaussian_root (x : ℝ) : rootG x = Real.sqrt D * G x := by
  rw [Real.sqrt_mul (by positivity), show -2 * x ^ 2 = -(x^2) + -(x^2) by ring,
    Real.exp_add, ← sq, Real.sqrt_sq (Real.exp_pos _).le]

theorem symmetric_gaussian {u : ℝ} (hu : 0 < u) :
    (∫ x in Set.Ioo (-u) u, G x) = 2 * gaussianU u := by
  let f := fun x : ℝ => G x
  have hi : Integrable f := by simpa [f] using integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1)
  have hi' (a b : ℝ) : IntervalIntegrable f volume a b := hi.intervalIntegrable
  have hneg := intervalIntegral.integral_comp_neg (a := (0:ℝ)) (b := u) f
  have heven (x : ℝ) : f (-x) = f x := by simp [f]
  simp_rw [heven,neg_zero] at hneg
  change (∫ x in Set.Ioo (-u) u, f x) = _
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith : -u ≤ u),
    ← intervalIntegral.integral_add_adjacent_intervals (hi' _ 0) (hi' 0 _), ← hneg]
  change gaussianU u + gaussianU u = _
  linarith

/-- Subtract the common cutoff level before comparing indicators. -/
theorem center_gaussian {E : Set ℝ} (he : NullMeasurableSet E volume) (hf : volume E ≠ ⊤)
    {u : ℝ} (hu : 0 < u) (hl : volume.real E = 2*u) :
    (∫ x in E, G x) ≤ 2 * gaussianU u := by
  let J := Set.Ioo (-u) u
  let f := fun x : ℝ => G x
  let g := fun x => f x - f u
  have hi : Integrable f := by simpa [f] using integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1)
  have hj : MeasurableSet J := measurableSet_Ioo
  have hfin : volume J ≠ ⊤ := by simp [J]
  have hjl : volume.real J = 2*u := by
    rw [Real.volume_real_Ioo, max_eq_left (by linarith)]
    ring
  have h₁ : IntegrableOn g E := hi.integrableOn.sub (integrableOn_const hf)
  have h₂ : IntegrableOn g J := hi.integrableOn.sub (integrableOn_const hfin)
  have hm : (∫ x in E, g x) ≤ ∫ x in J, g x := by
    rw [← integral_indicator₀ he, ← integral_indicator hj]
    apply integral_mono (h₁.integrable_indicator₀ he) (h₂.integrable_indicator hj)
    intro x
    by_cases hx : x ∈ J
    · have hp : 0 ≤ g x := sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith [hx.1,hx.2]))
      rw [Set.indicator_of_mem hx]
      by_cases h : x ∈ E <;> simp [h,hp]
    · have hn : g x ≤ 0 := by
        apply sub_nonpos.mpr
        apply Real.exp_le_exp.mpr
        have h : u ≤ |x| := le_of_not_gt fun h => hx (abs_lt.mp h)
        have h' := pow_le_pow_left₀ hu.le h 2
        rw [sq_abs] at h'
        simpa only [neg_le_neg_iff] using h'
      rw [Set.indicator_of_notMem hx]
      by_cases h : x ∈ E <;> simp [h,hn]
  unfold g at hm
  rw [integral_sub hi.integrableOn (integrableOn_const hf),
    integral_sub hi.integrableOn (integrableOn_const hfin),
    setIntegral_const,setIntegral_const,hl,hjl,sub_le_sub_iff_right] at hm
  exact hm.trans_eq (symmetric_gaussian hu)

theorem gaussian_center_width {u : ℝ} (hu : 0 < u) :
    (Real.sqrt D * (2 * gaussianU u)) ^ 2 / (2 * u) =
      (Real.sqrt (2 * π) * erf u ^ 2 / u) / 2 := by
  have hπ := Real.pi_pos
  have hd : D = Real.sqrt (2*π) / π := by
    calc
      _ = Real.sqrt (2 * π / π ^ 2) := by congr 1; field_simp
      _ = _ := by rw [Real.sqrt_div' _ (sq_nonneg _),Real.sqrt_sq hπ.le]
  change _ = (Real.sqrt (2 * π) * (2 / Real.sqrt π * gaussianU u) ^ 2 / u) / 2
  rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _), hd,
    mul_pow (2 / Real.sqrt π), div_pow, Real.sq_sqrt hπ.le]
  field_simp

theorem gaussian_width_bound {u : ℝ} (hu : 0 < u) :
    Real.sqrt (2 * π) * erf u ^ 2 / u ≤ tau⁻¹ := by
  obtain ⟨b,_,_,_,hm⟩ := gaussian_maximizer
  rw [tau, inv_inv]
  refine le_csSup ?_ ⟨u,hu,rfl⟩
  refine ⟨Real.sqrt (2 * π) * erf b ^ 2 / b, ?_⟩
  rintro v ⟨x,hx,rfl⟩
  have he (z : ℝ) : Real.sqrt (2 * π) * erf z ^ 2 / z =
      (Real.sqrt (2 * π) * (2 / Real.sqrt π) ^ 2) * (gaussianU z ^ 2 / z) := by
    change Real.sqrt (2 * π) * (2 / Real.sqrt π * gaussianU z) ^ 2 / z = _
    ring
  rw [he,he]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases eq_or_ne x b with rfl | h
  · exact le_rfl
  · exact (hm x hx h).le

/-- Formula (4), with a maximizing set and arbitrary positive finite Lebesgue lengths. -/
theorem gaussian_overlap :
    IsGreatest {v : ℝ | ∃ E : Set ℝ, NullMeasurableSet E volume ∧ volume E ≠ ⊤ ∧
      0 < volume.real E ∧ v = (∫ x in E, rootG x)^2 / volume.real E} ((2 * tau)⁻¹) := by
  constructor
  · obtain ⟨b,hb,_,he⟩ := tau_at_max
    have hb' : 0 < b := by linarith
    have hl : volume.real (Set.Ioo (-b) b) = 2*b := by
      rw [Real.volume_real_Ioo, max_eq_left (by linarith)]
      ring
    refine ⟨Set.Ioo (-b) b,measurableSet_Ioo.nullMeasurableSet,by simp,by rw [hl]; positivity,?_⟩
    simp_rw [gaussian_root,integral_const_mul,symmetric_gaussian hb',hl,
      gaussian_center_width hb',he,mul_inv,inv_inv]
    ring
  · rintro v ⟨E,he,hf,hl,rfl⟩
    let u := volume.real E / 2
    have hu : 0 < u := by unfold u; positivity
    have hL : volume.real E = 2*u := by unfold u; ring
    have hc := center_gaussian he hf hu hL
    simp_rw [gaussian_root,integral_const_mul]
    calc
      _ ≤ (Real.sqrt D * (2*gaussianU u))^2 / (2*u) := by
        rw [hL]
        apply div_le_div_of_nonneg_right _ (by positivity)
        apply pow_le_pow_left₀ (mul_nonneg (by positivity)
          (integral_nonneg fun _ => (Real.exp_pos _).le))
        exact mul_le_mul_of_nonneg_left hc (by positivity)
      _ ≤ _ := by
        rw [gaussian_center_width hu,mul_inv]
        linarith [gaussian_width_bound hu]

/-- Compare the Gaussian maximum to the product supremum by the two numerical certificates. -/
theorem gaussian_comparison :
    1 < 2 * (2 * tau)⁻¹ ∧ (2 * tau)⁻¹ < sSup (allValues Set.univ) := by
  have ht : 0 < tau := by linarith [tau_bounds.1]
  constructor
  · rw [← div_eq_mul_inv, one_lt_div (by positivity)]
    linarith [tau_bounds.2]
  · have hg := gamma_upper
    rw [gamma, ← density_reduction] at hg
    have h := unrestricted_bounds.1
    have hl : (2 * sSup (allValues Set.univ))⁻¹ < tau := by linarith [tau_bounds.1]
    rw [inv_lt_iff_one_lt_mul₀ (by positivity)] at hl
    rw [inv_lt_iff_one_lt_mul₀ (by positivity)]
    linarith

end SharpImpulseThresholdRealTwoTapConvolution
