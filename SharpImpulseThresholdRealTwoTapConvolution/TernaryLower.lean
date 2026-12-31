/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.GridLimit
public import SharpImpulseThresholdRealTwoTapConvolution.GridLower

/-!
# Sharp lower bound for the ternary gain at every positive limiting ratio
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset
open scoped Real


/-- Pass to the limit in the explicit bounds before choosing a finite witness. -/
theorem ternary_lower {K : ℕ → ℕ} {ρ : ℝ} (hr : 0 < ρ)
    (hk : Tendsto (fun d => (K d : ℝ) / d) atTop (𝓝 ρ))
    {r : ℝ} (hr' : r < ρ / tau) :
    ∀ᶠ d in atTop, r < gain ternary d (K d) := by
  obtain ⟨u,hu,hu',he⟩ := optimal_grid
  obtain ⟨ht,hq⟩ := grid_limits hr hk
  have h₁ := (tendsto_const_div_atTop_nhds_zero_nat u).comp ht
  have h₂ := (tendsto_const_div_atTop_nhds_zero_nat (3:ℝ)).comp ht
  have hl := ((hq.const_mul (4 * Real.sqrt (2/π))).mul
    ((h₁.const_sub (gaussianU u)).pow 2)).div
      ((h₂.const_add 1).const_mul u) (by positivity)
  have he' : 4 * Real.sqrt (2/π) * ρ * (gaussianU u - 0)^2 / (u*(1+0)) = ρ / tau := by
    rw [div_eq_mul_inv ρ,he]
    ring
  rw [he'] at hl
  filter_upwards [eventually_gt_atTop 0,ht.eventually (eventually_gt_atTop 0),
    h₁.eventually_lt_const (gaussianU_pos hu), hl.eventually_const_lt hr'] with d hd hL hU h
  apply h.trans_le
  exact grid_gain hL (by omega : 0 < d/2+1) hd (by omega) (by omega) hu hu' hU.le

/-- The lower construction supplies supercritical tests for the threshold squeeze. -/
theorem ternary_threshold_upper {r : ℝ} (hr : tau < r) :
    ∀ᶠ d in atTop, (threshold ternary d : ℝ) / d < r := by
  obtain ⟨s,hs,hs'⟩ := exists_between hr
  have ht : 0 < tau := by linarith [tau_bounds.1]
  have hk := test_count_limit (ht.trans hs)
  have hw := ternary_lower (ht.trans hs) hk ((one_lt_div ht).mpr hs)
  filter_upwards [hw,hk.eventually_lt_const hs'] with d hd hd'
  have hle : threshold ternary d ≤ 2 + ⌊s * d⌋₊ :=
    Nat.sInf_le (s := {k : ℕ | 2 ≤ k ∧ 1 < gain ternary d k}) ⟨Nat.le_add_right _ _, hd⟩
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right (Nat.cast_le.mpr hle)
    (Nat.cast_nonneg _)) hd'

end SharpImpulseThresholdRealTwoTapConvolution
