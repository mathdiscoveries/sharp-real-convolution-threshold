/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.Definitions
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Affine invariance of the square-root overlap
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset

variable {r : ℝ} {E : Set ℝ}

theorem affine_measurable (a : ℝ) (hr : r ≠ 0) (he : NullMeasurableSet E volume) :
    NullMeasurableSet ((fun x => a + r*x) ⁻¹' E) volume :=
  he.preimage ((measurePreserving_add_left volume a).quasiMeasurePreserving.comp
    (Measure.quasiMeasurePreserving_smul volume hr))

theorem affine_integral (a : ℝ) (hr : r ≠ 0) (he : NullMeasurableSet E volume)
    (f : ℝ → ℝ) :
    (∫ x in (fun x => a + r*x) ⁻¹' E, f (a + r*x)) = |r|⁻¹ * ∫ z in E, f z := by
  rw [← integral_indicator₀ (affine_measurable a hr he), ← integral_indicator₀ he]
  have he' : ((fun x => a + r*x) ⁻¹' E).indicator (fun x => f (a+r*x)) =
      fun x => E.indicator f (a+r*x) := by
    ext x
    by_cases h : a + r*x ∈ E
    · exact (Set.indicator_of_mem (show x ∈ (fun x => a+r*x) ⁻¹' E from h) _).trans
        (Set.indicator_of_mem h _).symm
    · exact (Set.indicator_of_notMem (show x ∉ (fun x => a+r*x) ⁻¹' E from h) _).trans
        (Set.indicator_of_notMem h _).symm
  rw [he', Measure.integral_comp_mul_left (fun x => E.indicator f (a + x)) r,
    integral_add_left_eq_self, smul_eq_mul, abs_inv]

/-- The same substitution gives the length and the transformed objective for either
orientation. The density scaling is the absolute Jacobian. -/
theorem affine_overlap (a : ℝ) (hr : r ≠ 0) (he : NullMeasurableSet E volume)
    (p : ℝ → ℝ) :
    let D := (fun x => a + r*x) ⁻¹' E
    volume.real D = |r|⁻¹ * volume.real E ∧
    (∫ x in D, Real.sqrt (|r| * p (a + r*x))) ^ 2 / volume.real D =
      (∫ z in E, Real.sqrt (p z)) ^ 2 / volume.real E := by
  intro D
  have h := affine_integral a hr he (fun _ => 1)
  simp only [setIntegral_const,smul_eq_mul,mul_one] at h
  refine ⟨h,?_⟩
  simp_rw [Real.sqrt_mul (abs_nonneg r), integral_const_mul]
  rw [affine_integral a hr he (fun x => Real.sqrt (p x)),h,mul_pow,Real.sq_sqrt (abs_nonneg _)]
  have ha := abs_pos.mpr hr
  rw [mul_pow,inv_pow,← mul_assoc,show |r| * (|r| ^ 2)⁻¹ = |r|⁻¹ by field_simp]
  exact mul_div_mul_left _ _ (inv_ne_zero ha.ne')

theorem affine_values (p : ℝ → ℝ) (a : ℝ) (hr : r ≠ 0) :
    {v : ℝ | ∃ E : Set ℝ, NullMeasurableSet E volume ∧ 0 < volume.real E ∧
      v = (∫ x in E, Real.sqrt (|r| * p (a + r*x))) ^ 2 / volume.real E} =
    {v : ℝ | ∃ E : Set ℝ, NullMeasurableSet E volume ∧ 0 < volume.real E ∧
      v = (∫ z in E, Real.sqrt (p z)) ^ 2 / volume.real E} := by
  ext v
  constructor
  · rintro ⟨D,hd,hp,rfl⟩
    have ht := inv_ne_zero hr
    let b := -(r⁻¹ * a)
    have hi := affine_overlap b ht hd (fun x => |r| * p (a + r*x))
    refine ⟨_,affine_measurable b ht hd,hi.1.symm ▸ mul_pos (by positivity) hp,?_⟩
    have h (x : ℝ) : |r⁻¹| * (|r| * p (a + r*(b + r⁻¹*x))) = p x := by
      rw [abs_inv,inv_mul_cancel_left₀ (abs_pos.mpr hr).ne',
        show a + r*(b + r⁻¹*x) = x by unfold b; field_simp; ring]
    have he := hi.2.symm
    simp_rw [h] at he
    exact he
  · rintro ⟨E,he,hp,rfl⟩
    have hi := affine_overlap a hr he p
    exact ⟨_,affine_measurable a hr he,hi.1.symm ▸ mul_pos (by positivity) hp,hi.2.symm⟩

end SharpImpulseThresholdRealTwoTapConvolution
