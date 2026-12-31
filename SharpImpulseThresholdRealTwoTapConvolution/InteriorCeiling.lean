/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.SampleLimit
public import SharpImpulseThresholdRealTwoTapConvolution.ProfileLimit

/-!
# Upper bound along a convergent subsequence of linear-phase profiles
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

theorem interior_ceiling {k d n : ℕ → ℕ} {ρ B u m b : ℝ} {y h g : ℕ → ℝ}
    {z : ℕ → ℂ} {p : ℕ → ℝ[X]} {S : ℕ → Finset ℕ}
    (hr : 0 < ρ) (hd : Tendsto d atTop atTop)
    (hk : Tendsto (fun i => (k i:ℝ)/d i) atTop (𝓝 ρ))
    (hh : ∀ i, 0 < h i) (hw : ∀ i, (k i:ℝ)*d i*h i ≤ B)
    (hs : ∀ i, sites (n i) (d i) (k i) (S i))
    (hp : ∀ i, (p i).natDegree ≤ n i)
    (he : ∀ i, (∑ j ∈ range (n i+1), (p i).coeff j ^ 2) = 1)
    (hz : ∀ i, ‖z i‖ = 1)
    (hl : ∀ i x, x ∈ J → circleValue (p i) x =
      z i * (‖circleValue (p i) x‖:ℂ) * E (g i*x))
    (ha : ∀ i, h i * ‖circleValue (p i) (y i)‖^2 ≤ 2 * Real.exp 1 * π)
    (hf : ∀ i x, x ∈ Set.Icc 0 π → ‖circleValue (p i) x‖^2 ≤
      Real.exp (1 - |x-y i| / (16*h i)) * ‖circleValue (p i) (y i)‖^2)
    (ht : ∀ v, Tendsto (fun i => (P (p i) (y i) (h i)) v) atTop (𝓝 ((G m b) v)))
    (hu : ρ/tau < u) :
    ∀ᶠ i in atTop, (∑ j ∈ S i, |(p i).coeff j|)^2 < u := by
  let f := fun i => P (p i) (y i) (h i)
  have haem (i : ℕ) : Real.sqrt (h i) * ‖circleValue (p i) (y i)‖ ≤
      Real.sqrt (2 * Real.exp 1 * π) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (hh i).le,Real.sq_sqrt (by positivity)]
    exact ha i
  obtain ⟨hE,hF,hG,hL⟩ := profile_dct (f := f) (g := G m b)
    (Real.sqrt_nonneg (2 * Real.exp 1 * π))
    (fun _ => profile_measurable _ _ _) (by fun_prop)
    (fun i => profile_bound (hh i) (haem i) (hf i)) ht
    (fun i => profile_energy (hp i) (he i) _ (hh i))
  obtain ⟨r,hr',hmodel⟩ := profile_gaussian hE
  have hdh := endpoint_scale_limit hr hd hk (B := B) (h := h)
    (Eventually.of_forall fun i => ⟨(hh i).le,hw i⟩)
  have hlim := (hL.div_const π).add
    (hdh.const_mul (Real.sqrt (2*r) * (2*Real.sqrt D) * r))
  rw [zero_div,mul_zero,add_zero] at hlim
  filter_upwards [sample_limit hr hd hk hh hw hlim hu,hd.eventually (eventually_gt_atTop 0)]
    with i hi hd'
  exact lt_of_le_of_lt (pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _)
    (model_samples (hs i) hd' (hp i) (hz i) (hl i) (hh i) hr' (hF i) hG hmodel) 2) hi


end SharpImpulseThresholdRealTwoTapConvolution
