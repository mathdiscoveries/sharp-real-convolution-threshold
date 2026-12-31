/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.ScaledProfile
public import SharpImpulseThresholdRealTwoTapConvolution.InteriorLimit
public import SharpImpulseThresholdRealTwoTapConvolution.ProfileDCT

/-!
# Pointwise Gaussian convergence and an integrable bound for the rescaled amplitudes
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

local notation "F" t:arg x:arg => (∏ i, (1 + t i * x))

theorem profile_bound {p : ℝ[X]} {h y M : ℝ} (hh : 0 < h)
    (hu : Real.sqrt h * ‖circleValue p y‖ ≤ M)
    (hf : ∀ x ∈ Set.Icc 0 π, ‖circleValue p x‖^2 ≤
        Real.exp (1 - |x-y| / (16*h)) * ‖circleValue p y‖^2) (v : ℝ) :
    |(P p y h) v| ≤ M * Real.exp (1 - |v|/32) := by
  have hM : 0 ≤ M := le_trans (by positivity) hu
  by_cases hx : y+h*v ∈ J
  · simp only [Set.indicator_of_mem hx,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_nonneg (norm_nonneg _)]
    have hr := root_tail (norm_nonneg _) (hf _ (Set.Ioo_subset_Icc_self hx))
    rw [add_sub_cancel_left,abs_mul,abs_of_pos hh,
      show h*|v| / (16*(2*h)) = |v|/32 by field_simp; ring] at hr
    linarith only [mul_le_mul_of_nonneg_left hr (Real.sqrt_nonneg h),
      mul_le_mul_of_nonneg_right hu (Real.exp_pos (1-|v|/32)).le]
  · simp only [Set.indicator_of_notMem hx,mul_zero,abs_zero]
    positivity

theorem profile_point {n : ℕ → ℕ} {t : ∀ i, Fin (n i) → ℝ}
    {p : ℕ → ℝ[X]} {y h B : ℕ → ℝ} {b m v : ℝ}
    (hh : ∀ i, 0 < h i)
    (hi : Tendsto (fun i => Real.sin (y i)/h i) atTop atTop)
    (hy : ∀ i, y i ∈ Set.Icc 0 π)
    (hf : ∀ i x, ‖circleValue (p i) x‖^2 = B i * F (t i) (Real.cos x))
    (hp : ∀ i, 0 < ‖circleValue (p i) (y i)‖)
    (hm : Tendsto (fun i => Real.sqrt (h i) * ‖circleValue (p i) (y i)‖) atTop (𝓝 m))
    (hl : Tendsto (fun i => F (t i) (Real.cos (y i+h i*v))/F (t i) (Real.cos (y i)))
      atTop (𝓝 (Real.exp (-b*v^2/2)))) :
    Tendsto (fun i => (P (p i) (y i) (h i)) v) atTop (𝓝 (m * Real.exp (-(b/4)*v^2))) := by
  have h := hm.mul hl.sqrt
  rw [show -b*v^2/2 = -(b/4)*v^2 + -(b/4)*v^2 by ring,Real.exp_add,← sq,
    Real.sqrt_sq (Real.exp_pos _).le] at h
  apply h.congr'
  filter_upwards [hi.eventually (eventually_gt_atTop |v|)] with i h'
  have hx := (interior_window (hy i) (hh i) h').2
  have hb : B i ≠ 0 := left_ne_zero_of_mul (by
    rw [← hf]; exact (sq_pos_of_pos (hp i)).ne')
  rw [Set.indicator_of_mem hx,← mul_div_mul_left _ _ hb,← hf,← hf,← div_pow,
    Real.sqrt_sq (by positivity),mul_assoc,mul_div_cancel₀ _ (hp i).ne']


end SharpImpulseThresholdRealTwoTapConvolution
