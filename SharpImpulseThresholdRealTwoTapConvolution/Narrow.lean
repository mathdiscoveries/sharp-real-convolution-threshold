/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.RayBounds
public import SharpImpulseThresholdRealTwoTapConvolution.DelayExclusion

/-!
# Exclusion of strict wins from a reciprocal envelope of subquadratic width
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset
open scoped Real


/-- The closest site receives the strict energy deficit. The reciprocal
envelope is needed only away from that site. -/
theorem narrow_exclusion {n d k : ℕ} {a b : Fin n → ℝ} {S : Finset ℕ}
    (hd : 12 ≤ d) (hs : sites n d k S) {W A : ℝ} (hw : 0 < W) (ha : 0 ≤ A)
    (g : ℝ)
    (ht : 16*A*Real.sqrt (Real.sqrt ((k/(d/2:ℝ))*(W/(d/2:ℝ)^2))) ≤ 1/10^34)
    (hb : ∀ i ∈ S, (d:ℝ)/2 ≤ |(i:ℝ)-g| →
      |(response a b).coeff i| * (W+|(i:ℝ)-g|) ≤
        (Real.sqrt (∑ j ∈ range (n+1), (response a b).coeff j ^ 2) * A) * Real.sqrt W) :
    (∑ i ∈ S, |(response a b).coeff i|)^2 ≤
      ∑ i ∈ range (n+1), (response a b).coeff i ^ 2 := by
  by_contra! hw'
  let E := ∑ i ∈ range (n+1), (response a b).coeff i ^ 2
  let H := Real.sqrt E
  have hn : 0 ≤ E := sum_nonneg (fun _ _ => sq_nonneg _)
  have hH : 0 ≤ H := Real.sqrt_nonneg _
  have he : H^2 = E := Real.sq_sqrt hn
  have hD : 0 < (d:ℝ)/2 := by
    have : 0 < d := by omega
    positivity
  have hm (i : ℕ) (hi : i ∈ S) (_ : |(i:ℝ)-g| < d/2) :
      |(response a b).coeff i| ≤ H * (1-1/10^34) := by
    have hc := mem_range_succ_iff.mp (hs.1 hi)
    have h := delay_exclusion hc hd hs hw'
    apply le_of_sq_le_sq _ (mul_nonneg hH (by norm_num))
    rw [sq_abs,mul_pow,he]
    change (response a b).coeff i ^ 2 * (1+1/10^32) < E at h
    linarith only [h,hn]
  have hu := separated_samples hs hD (by linarith) hw g (mul_nonneg hH ha)
    (mul_nonneg hH (by norm_num : (0:ℝ) ≤ 1-1/10^34)) _ hm hb
  have hh := mul_le_mul_of_nonneg_left (weighted_log_bounds (k := k) hD hw).2
    (show 0 ≤ 4*(H*A) by positivity)
  have hl : (∑ i ∈ S, |(response a b).coeff i|) ≤ H := by
    linarith only [hu,hh,mul_le_mul_of_nonneg_left ht hH]
  exact hw'.not_ge ((pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) hl 2).trans_eq he)

/-- The fourth root converts subquadratic width into a vanishing error,
uniformly for a bounded count-to-gap ratio along any convergent sequence. -/
theorem narrow_limit {d k : ℕ → ℕ} {W : ℕ → ℝ} {ρ : ℝ}
    (hk : Tendsto (fun n => (k n:ℝ)/d n) atTop (𝓝 ρ))
    (hw : Tendsto (fun n => W n/(d n:ℝ)^2) atTop (𝓝 0)) (A : ℝ) :
    ∀ᶠ n in atTop, 16*A*Real.sqrt (Real.sqrt
      ((k n/(d n/2:ℝ))*(W n/(d n/2:ℝ)^2))) ≤ 1/10^34 := by
  have hh := (((hk.mul_const 2).mul (hw.mul_const 4)).sqrt.sqrt).const_mul (16*A)
  simp only [zero_mul,mul_zero,Real.sqrt_zero] at hh
  filter_upwards [hh.eventually_lt_const (by norm_num : (0:ℝ) < 1/10^34)] with n hn
  convert hn.le using 4
  ring

end SharpImpulseThresholdRealTwoTapConvolution
