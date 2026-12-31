/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.InteriorScale
public import Mathlib.Analysis.Complex.RealDeriv

/-!
# Rescaled phase at a stationary point of the sine modulation
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset
open scoped Real


open Complex (I)
local notation "E" x:arg => Complex.exp (((x:ℝ):ℂ)*I)
local notation "Q" x:arg => (-(x:ℝ)^2/2)
local notation "P" N:arg y:arg x:arg => (N*Real.sin x - (N*Real.cos y)*x)
local notation "J" => Set.Icc (0:ℝ) π

theorem sine_cubic (y z : ℝ) :
    |Real.sin (y+z)-Real.sin y-Real.cos y*z+Real.sin y*z^2/2| ≤ |z|^3 := by
  let f := fun x : ℝ => Real.sin (y+x) - Real.cos y*x + Real.sin y*x^2/2
  have hd (r : ℝ) : HasDerivAt (fun r => f (r*z))
      ((Real.cos (y+r*z) - Real.cos y + (r*z)*Real.sin y)*z) r := by
    have h := (hasDerivAt_id' r).mul_const z
    convert (((h.const_add y).sin.sub (h.const_mul (Real.cos y))).add
      (((h.pow 2).const_mul (Real.sin y)).div_const 2)) using 1
    norm_num
    ring
  obtain ⟨c,hc,h⟩ := exists_hasDerivAt_eq_slope _ _ (by norm_num : (0:ℝ) < 1)
    (show ContinuousOn (fun r => f (r*z)) _ by unfold f; fun_prop) (fun r _ => hd r)
  simp only [one_mul,zero_mul,sub_zero,div_one,f,mul_zero,zero_pow (by decide : 2 ≠ 0),
    zero_div,add_zero] at h
  rw [show Real.sin (y+z)-Real.sin y-Real.cos y*z+Real.sin y*z^2/2 =
    (Real.cos (y+c*z) - Real.cos y + (c*z)*Real.sin y)*z by linarith,
    abs_mul,pow_succ |z| 2,sq_abs]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  apply (cos_error _ _).trans
  rw [mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [hc.1,hc.2])

theorem phase_zoom {y N s : ℝ} (hn : 0 < N) (hs : 0 < s)
    (he : s^2 = N*Real.sin y) (v : ℝ) :
    |P N y (y+v/s) - P N y y - Q v| ≤ (N/s^3) * |v|^3 := by
  rw [show P N y (y+v/s) - P N y y - Q v =
    N*(Real.sin (y+v/s)-Real.sin y-Real.cos y*(v/s)+Real.sin y*(v/s)^2/2) by
      field_simp
      linear_combination v^2 * he,
    abs_mul,abs_of_pos hn]
  apply (mul_le_mul_of_nonneg_left (sine_cubic _ _) hn.le).trans
  rw [abs_div,abs_of_pos hs,div_pow]
  exact le_of_eq (by ring)

theorem phase_zoom_limit {N y s : ℕ → ℝ} (hn : ∀ i, 0 < N i)
    (hs : ∀ i, 0 < s i) (he : ∀ i, s i^2 = N i * Real.sin (y i))
    (hl : Tendsto (fun i => N i/s i^3) atTop (𝓝 0)) (v : ℝ) :
    Tendsto (fun i => E (P (N i) (y i) (y i+v/s i) - P (N i) (y i) (y i)))
      atTop (𝓝 (E (Q v))) := by
  apply (show Continuous (fun x : ℝ => E x) by fun_prop).continuousAt.tendsto.comp
  apply tendsto_iff_dist_tendsto_zero.mpr
  have h := hl.mul_const (|v|^3)
  rw [zero_mul] at h
  apply squeeze_zero (fun _ => dist_nonneg) _ h
  intro i
  rw [Real.dist_eq]
  exact phase_zoom (hn i) (hs i) (he i) v


end SharpImpulseThresholdRealTwoTapConvolution
