/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.Endpoint
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Passage to the endpoint ceiling along subsequences with growing gaps
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset

open scoped Real

/-- In the bounded endpoint regime, the step is bounded above by a constant over
the product of count and gap. Multiplying by the gap still gives a vanishing error. -/
theorem endpoint_scale_limit {K d : ℕ → ℕ} {h : ℕ → ℝ} {B ρ : ℝ}
    (hr : 0 < ρ) (hd : Tendsto d atTop atTop)
    (hk : Tendsto (fun i => (K i : ℝ) / d i) atTop (𝓝 ρ))
    (hu : ∀ᶠ i in atTop, 0 ≤ h i ∧ (K i : ℝ) * d i * h i ≤ B) :
    Tendsto (fun i => (d i : ℝ) * h i) atTop (𝓝 0) := by
  have ht := (tendsto_const_div_atTop_nhds_zero_nat (2*B/ρ)).comp hd
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact hu.mono fun i hi => mul_nonneg (Nat.cast_nonneg _) hi.1
  · filter_upwards [hu,hk.eventually_const_lt (show ρ/2 < ρ by linarith),
      hd.eventually (eventually_gt_atTop 0)] with i hi hk' hd'
    have hp : 0 < (d i:ℝ) := by positivity
    change (d i:ℝ) * h i ≤ 2*B/ρ / d i
    rw [le_div_iff₀ hp,le_div_iff₀ hr]
    linarith only [hi.2,mul_le_mul_of_nonneg_right ((lt_div_iff₀ hp).mp hk').le
      (mul_nonneg hp.le hi.1)]

/-- Finish the endpoint alternative in (16) from the explicit bound in
`endpoint_samples`. The gap sequence may be a subsequence of the natural numbers. -/
theorem endpoint_ceiling {K d : ℕ → ℕ} {y h v : ℕ → ℝ} {B C ρ : ℝ}
    (hr : 0 < ρ) (hd : Tendsto d atTop atTop)
    (hk : Tendsto (fun i => (K i : ℝ) / d i) atTop (𝓝 ρ))
    (hu : ∀ᶠ i in atTop, 0 ≤ h i ∧ (K i : ℝ) * d i * h i ≤ B)
    (hy : ∀ᶠ i in atTop, y i ∈ Set.Icc 0 π ∧ Real.sin (y i) ≤ C * h i)
    (hv : ∀ᶠ i in atTop, 0 ≤ v i ∧ v i ≤ Real.sqrt (K i / (d i:ℝ)) +
      Real.sqrt (K i * (d i:ℝ) * (2 * (min (y i) (π-y i))^2 +
        1048576 * Real.exp 1 ^ 2 * (h i)^2))) :
    ∀ u : ℝ, ρ < u → ∀ᶠ i in atTop, v i ^ 2 < u := by
  have hh := endpoint_scale_limit hr hd hk hu
  have hy' : Tendsto (fun i => (d i : ℝ) * min (y i) (π-y i)) atTop (𝓝 0) := by
    have hc := hh.const_mul (2*C)
    rw [mul_zero] at hc
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc
    · exact hy.mono fun i hi => mul_nonneg (Nat.cast_nonneg _)
        (le_min hi.1.1 (sub_nonneg.mpr hi.1.2))
    · filter_upwards [hy] with i hi
      have hle : min (y i) (π-y i) ≤ 2*C*h i := by linarith [endpoint_sine hi.1,hi.2]
      linarith only [mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (d i) (α := ℝ))]
  have hc := hk.mul (((hy'.pow 2).const_mul 2).add
    ((hh.pow 2).const_mul (1048576 * Real.exp 1 ^ 2)))
  norm_num only [zero_pow, OfNat.ofNat_ne_zero, not_false_eq_true, mul_zero, add_zero] at hc
  have hlim := (hk.sqrt.add hc.sqrt).pow 2
  rw [Real.sqrt_zero,add_zero,Real.sq_sqrt hr.le] at hlim
  intro u hu'
  filter_upwards [hlim.eventually_lt_const hu',hv, hd.eventually (eventually_gt_atTop 0)]
    with i hi hv' hdi
  apply lt_of_le_of_lt _ hi
  apply pow_le_pow_left₀ hv'.1
  apply hv'.2.trans
  apply le_of_eq
  have hp : 0 < (d i:ℝ) := by positivity
  congr 2
  field_simp

end SharpImpulseThresholdRealTwoTapConvolution
