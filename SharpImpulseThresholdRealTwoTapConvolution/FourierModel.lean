/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.ProfileDCT

/-!
# Uniform control of Fourier amplitudes by a normalized Gaussian
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset
open scoped Real


open Complex (I)
local notation "J" => Set.Ioo (0:ℝ) π
local notation "P" p:arg y:arg h:arg => (fun x : ℝ => Real.sqrt h * Set.indicator J
  (fun θ => ‖circleValue p θ‖) (y+h*x))
local notation "E" x:arg => Complex.exp (((x:ℝ):ℂ)*I)
local notation "T" f:arg u:arg => (∫ x : ℝ, E (-u*x) * (f x:ℂ))

local notation "G" m:arg b:arg => (fun x : ℝ => m * Real.exp (-b * x^2))
local notation "D" => Real.sqrt (2 / π)
local notation "R" x:arg => Real.sqrt (D * Real.exp (-2 * x ^ 2))

theorem profile_error {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) (u : ℝ) :
    ‖T f u‖ ≤ ‖T g u‖ + ∫ x, |f x - g x| := by
  have hi {F : ℝ → ℝ} (h : Integrable F) :
      Integrable (fun x : ℝ => E (-u*x) * (F x:ℂ)) := by
    exact h.ofReal.bdd_mul (by fun_prop) (c := 1)
      (Eventually.of_forall fun x => (Complex.norm_exp_ofReal_mul_I _).le)
  have hh := norm_sub_norm_le (T f u) (T g u)
  rw [← sub_le_iff_le_add']
  apply hh.trans
  rw [← integral_sub (hi hf) (hi hg)]
  apply (norm_integral_le_integral_norm _).trans
  apply le_of_eq
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  dsimp only
  rw [← mul_sub,← Complex.ofReal_sub,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,
    Complex.norm_real,Real.norm_eq_abs]

theorem profile_gaussian {m b : ℝ} (he : (∫ x, ((G m b) x)^2) = π) :
    ∃ r : ℝ, 0 < r ∧ ∀ u : ℝ, ‖T (G m b) u‖ / π = Real.sqrt (2*r) * R (r*u) := by
  have he' : m^2 * (∫ x : ℝ, Real.exp (-(2*b)*x^2)) = π := by
    rw [← integral_const_mul,← he]
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    dsimp only
    rw [mul_pow,sq (Real.exp _),← Real.exp_add]
    ring_nf
  let Z := ∫ x : ℝ, Real.exp (-(2*b)*x^2)
  have hz : 0 < Z := pos_of_mul_pos_right (he'.symm ▸ Real.pi_pos : 0 < m^2 * Z) (sq_nonneg _)
  have hb : 0 < b := by
    have hi : Integrable (fun x : ℝ => Real.exp (-(2*b)*x^2)) := by
      by_contra h
      exact hz.ne' (integral_undef h)
    linarith [integrable_exp_neg_mul_sq_iff.mp hi]
  have hb' : 0 < (b:ℂ).re := hb
  let r := Real.sqrt b / (2 * ‖(b:ℂ)‖)
  have hr : 0 < r := (gaussian_scale hb').1
  refine ⟨r,hr,fun u => ?_⟩
  let W := ∫ x : ℝ, Complex.exp (I * (-(u:ℂ)) * x) * Complex.exp (-(b:ℂ) * x^2)
  have ht : T (G m b) u = (m:ℂ) * W := by
    unfold W
    rw [← integral_const_mul]
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    dsimp only
    rw [Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_exp]
    push_cast
    ring_nf
  have h : ‖W‖ ^ 2 / (2 * π * Z) = r * (D * Real.exp (-2*(r*u)^2)) :=
    gaussian_transform hb' u
  rw [ht,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  apply le_antisymm <;> apply le_of_sq_le_sq _ (by positivity) <;>
    rw [div_pow,mul_pow |m|,sq_abs,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  all_goals
    have he'' : m^2 = π / Z := (eq_div_iff hz.ne').mpr he'
    rw [he'',mul_assoc 2 r,← h]
    exact le_of_eq (by have := Real.pi_pos; field_simp)


end SharpImpulseThresholdRealTwoTapConvolution
