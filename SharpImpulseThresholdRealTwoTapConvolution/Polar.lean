/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.PhaseSlope
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Radial and angular parts of the logarithmic derivative on the open half-circle
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset
open scoped Real


open Complex (I)
open scoped ComplexConjugate

variable {F : ℝ → ℂ} {x : ℝ}

theorem radial_derivative (h : DifferentiableAt ℝ F x) (hn : F x ≠ 0) :
    HasDerivAt (fun t => ‖F t‖) ((logDeriv F x).re * ‖F x‖) x := by
  have hd := (h.norm ℂ hn).hasDerivAt
  have hh := (hd.pow 2).unique h.hasDerivAt.norm_sq
  have hp : 0 < ‖F x‖ := norm_pos_iff.mpr hn
  have he : (logDeriv F x).re * ‖F x‖^2 = (deriv F x).re * (F x).re + (deriv F x).im * (F x).im := by
    rw [logDeriv_apply,Complex.div_re,Complex.normSq_eq_norm_sq,← add_div,div_mul_cancel₀ _ (by positivity)]
  convert hd using 1
  norm_num at hh
  apply mul_left_cancel₀ hp.ne'
  linarith only [he,hh]

theorem unit_derivative (h : DifferentiableAt ℝ F x) (hn : F x ≠ 0) :
    HasDerivAt (fun t => F t / (‖F t‖:ℂ))
      (F x / (‖F x‖:ℂ) * ((logDeriv F x).im * I)) x := by
  have hp : 0 < ‖F x‖ := norm_pos_iff.mpr hn
  have hq : (‖F x‖:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  convert h.hasDerivAt.div (radial_derivative h hn).ofReal_comp hq using 1
  push_cast
  have he : deriv F x = (((logDeriv F x).re:ℂ) + (logDeriv F x).im*I) * F x := by
    rw [Complex.re_add_im, logDeriv_apply,div_mul_cancel₀ _ hn]
  conv_rhs => rw [he]
  field_simp
  ring

theorem response_regular {n : ℕ} {a b : Fin n → ℝ} (ha : ∀ i, a i^2 + b i^2 ≠ 0)
    (hx : x ∈ Set.Ioo 0 π) :
    DifferentiableAt ℝ (circleValue (response a b)) x ∧ circleValue (response a b) x ≠ 0 := by
  let f := fun i : Fin n => fun u : ℝ =>
    (a i : ℂ) + b i * Complex.exp (u * I)
  have he : circleValue (response a b) = ∏ i, f i := by
    funext u
    simp only [circleValue,response,map_prod,map_add,map_mul,aeval_C,aeval_X,prod_apply]
    rfl
  rw [he,prod_apply]
  exact ⟨DifferentiableAt.finsetProd (fun i _ => (factor_deriv _ _ _).differentiableAt),
    prod_ne_zero_iff.mpr fun i _ => factor_nonzero (ha i) hx⟩

/-- Removing a linear phase leaves a fixed unit factor when the velocity is constant. -/
theorem constant_velocity {g : ℝ}
    (hr : ∀ t ∈ Set.Ioo 0 π, DifferentiableAt ℝ F t ∧ F t ≠ 0)
    (hg : ∀ t ∈ Set.Ioo 0 π, (logDeriv F t).im = g) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ t ∈ Set.Ioo 0 π,
      F t = z * (‖F t‖:ℂ) * Complex.exp (((g*t:ℝ):ℂ)*I) := by
  let G := fun t => (F t / (‖F t‖:ℂ)) * Complex.exp (-(((g*t:ℝ):ℂ)*I))
  have hd (t : ℝ) (ht : t ∈ Set.Ioo 0 π) : HasDerivAt G 0 t := by
    have h := unit_derivative (hr t ht).1 (hr t ht).2
    rw [hg t ht] at h
    convert h.mul ((((hasDerivAt_id' t).const_mul g).ofReal_comp.mul_const I).neg.cexp) using 1
    push_cast
    ring
  have h₀ : π/2 ∈ Set.Ioo 0 π := ⟨by positivity,by linarith [Real.pi_pos]⟩
  refine ⟨G (π/2),?_,fun t ht => ?_⟩
  · have hp := norm_ne_zero_iff.mpr (hr _ h₀).2
    unfold G
    rw [norm_mul,norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
      div_self hp,Complex.norm_exp]
    simp
  · have he := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hd x hx).deriv) h₀ ht
    rw [he]
    have hn := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hr t ht).2)
    unfold G
    rw [Complex.exp_neg]
    field_simp

end SharpImpulseThresholdRealTwoTapConvolution
