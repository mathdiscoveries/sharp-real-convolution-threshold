/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.Finite
public import SharpImpulseThresholdRealTwoTapConvolution.Padding
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# From subcritical equality and supercritical gains to threshold convergence
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset

/-- Adding two to the floor keeps the tests admissible even at the first gaps. -/
theorem test_count_limit {r : ℝ} (hr : 0 < r) :
    Tendsto (fun d : ℕ => ((2 + ⌊r * d⌋₊ : ℕ) : ℝ) / d) atTop (𝓝 r) := by
  have h := (tendsto_nat_floor_mul_div_atTop hr.le).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa only [Function.comp_def, Nat.cast_add, Nat.cast_ofNat, add_div, zero_add] using
    (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).add h

/-- Section 9 uses only the gain limits and eventual equalities on floor tests. -/
theorem threshold_squeeze {A : Set ℝ} (h0 : 0 ∈ A) (h1 : 1 ∈ A)
    {c : ℝ} (hc : 0 < c)
    (hl : ∀ r : ℝ, 0 < r → r < c →
      ∀ᶠ d : ℕ in atTop, gain A d (2 + ⌊r * d⌋₊) = 1)
    (hu : ∀ r : ℝ, c < r →
      ∀ᶠ d : ℕ in atTop, 1 < gain A d (2 + ⌊r * d⌋₊)) :
    Tendsto (fun d : ℕ => (threshold A d : ℝ) / d) atTop (𝓝 c) := by
  apply tendsto_order.mpr
  constructor
  · intro x hx
    obtain ⟨r, hr, hrc⟩ := exists_between (max_lt hx hc)
    obtain ⟨hxr, hr0⟩ := max_lt_iff.mp hr
    filter_upwards [hl r hr0 hrc, (test_count_limit hr0).eventually_const_lt hxr,
      eventually_ge_atTop 4] with d hd hx' hd4
    obtain ⟨S, _, hs, hw⟩ := binomial_win d hd4
    have hwin : 1 < gain A d (threshold A d) :=
      (Nat.sInf_mem (s := {k : ℕ | 2 ≤ k ∧ 1 < gain A d k}) ⟨_, hs, hw A h1⟩).2
    have hlt : 2 + ⌊r * d⌋₊ < threshold A d := by
      by_contra! hn
      exact hwin.not_ge ((gain_mono h0 h1 (by omega : 0 < d) hn).trans hd.le)
    exact hx'.trans_le (div_le_div_of_nonneg_right (Nat.cast_le.mpr hlt.le) (Nat.cast_nonneg _))
  · intro x hx
    obtain ⟨r, hr, hrx⟩ := exists_between hx
    filter_upwards [hu r hr, (test_count_limit (hc.trans hr)).eventually_lt_const hrx]
      with d hd hx'
    have hle : threshold A d ≤ 2 + ⌊r * d⌋₊ :=
      Nat.sInf_le (s := {k : ℕ | 2 ≤ k ∧ 1 < gain A d k}) ⟨Nat.le_add_right _ _, hd⟩
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right (Nat.cast_le.mpr hle)
      (Nat.cast_nonneg _)) hx'

/-- Apply the squeeze to an individual alphabet. -/
theorem threshold_of_gain_curve {A : Set ℝ} (h0 : 0 ∈ A) (h1 : 1 ∈ A)
    {c : ℝ} (hc : 0 < c)
    (hg : ∀ (r : ℝ) (K : ℕ → ℕ), 0 < r → (∀ d, 4 ≤ d → 2 ≤ K d) →
      Tendsto (fun d : ℕ => (K d : ℝ) / d) atTop (𝓝 r) →
      Tendsto (fun d => gain A d (K d)) atTop (𝓝 (max 1 (r / c))) ∧
      (r < c → ∀ᶠ d in atTop, gain A d (K d) = 1)) :
    Tendsto (fun d : ℕ => (threshold A d : ℝ) / d) atTop (𝓝 c) := by
  have test (r : ℝ) (hr : 0 < r) :=
    hg r _ hr (fun _ _ => Nat.le_add_right _ _) (test_count_limit hr)
  apply threshold_squeeze h0 h1 hc
  · exact fun r hr => (test r hr).2
  · intro r hr
    exact (test r (hc.trans hr)).1.eventually_const_lt
      (lt_max_of_lt_right ((one_lt_div hc).mpr hr))

/-- Cancel the common gap in the quotient of normalized thresholds. -/
theorem ratio_of_limits {a b : ℝ} (ha : 1 / 2 < a) (ha' : a < 0.503874)
    (hb : 0.5617340 < b)
    (hr : Tendsto (fun d : ℕ => (threshold Set.univ d : ℝ) / d) atTop (𝓝 a))
    (ht : Tendsto (fun d : ℕ => (threshold ternary d : ℝ) / d) atTop (𝓝 b)) :
    Tendsto (fun d : ℕ => (threshold ternary d : ℝ) / threshold Set.univ d)
      atTop (𝓝 (b / a)) ∧ 1.1148 < b / a := by
  have ha0 : 0 < a := by linarith
  constructor
  · refine (ht.div hr ha0.ne').congr' ?_
    filter_upwards [eventually_gt_atTop 0] with d hd
    exact div_div_div_cancel_right₀ (by exact_mod_cast hd.ne' : (d : ℝ) ≠ 0) _ _
  · rw [lt_div_iff₀ ha0]
    linarith

end SharpImpulseThresholdRealTwoTapConvolution
