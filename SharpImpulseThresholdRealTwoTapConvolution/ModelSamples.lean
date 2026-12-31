/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.FourierModel
public import SharpImpulseThresholdRealTwoTapConvolution.ScaledProfile

/-!
# Summing the uniform Gaussian approximation over separated sites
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

theorem model_samples {n d k : ℕ} {S : Finset ℕ} (hs : sites n d k S) (hd : 0 < d)
    {p : ℝ[X]} (hp : p.natDegree ≤ n)
    {g : ℝ} {z : ℂ} (hz : ‖z‖ = 1) (he : ∀ t ∈ J, circleValue p t =
      z * (‖circleValue p t‖:ℂ) * E (g*t))
    {y h r : ℝ} (hh : 0 < h) (hr : 0 < r)
    (hf : Integrable (P p y h)) {F : ℝ → ℝ} (hi : Integrable F)
    (hm : ∀ u : ℝ, ‖T F u‖/π = Real.sqrt (2*r) * R (r*u)) :
    (∑ j ∈ S, |p.coeff j|) ≤ Real.sqrt ((k/(d:ℝ))/tau) +
      (k * Real.sqrt h) * ((∫ x, |(P p y h) x - F x|)/π +
        Real.sqrt (2*r) * (2*Real.sqrt D) * r * (d*h)) := by
  let ε := Real.sqrt h * ((∫ x, |(P p y h) x - F x|)/π)
  have h₁ : Real.sqrt (2*(r*h)) = Real.sqrt h * Real.sqrt (2*r) := by
    rw [← Real.sqrt_mul hh.le]
    ring_nf
  have hb (j : ℕ) (hj : j ∈ S) :
      |p.coeff j| ≤ Real.sqrt (2*(r*h)) * R ((r*h)*(j-g)) + ε := by
    apply (profile_inversion hp (mem_range_succ_iff.mp (hs.1 hj)) hz he y hh).trans
    apply (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (profile_error hf hi _) Real.pi_pos.le) (Real.sqrt_nonneg _)).trans
    rw [add_div,hm,h₁,mul_add,← mul_assoc,← mul_assoc r]
  have H := normal_samples hd hs.2.2 (mul_pos hr hh) g ε p.coeff hb
  rw [hs.2.1,h₁] at H
  exact H.trans_eq (by unfold ε; ring)


end SharpImpulseThresholdRealTwoTapConvolution
