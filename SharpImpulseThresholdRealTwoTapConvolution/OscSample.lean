/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.OscInterval
public import SharpImpulseThresholdRealTwoTapConvolution.RayBounds

/-!
# Sampling a common amplitude against a phase at separated frequencies
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset
open scoped Real


open Set (Icc)
open Complex (I)

local notation "E" u:arg => Complex.exp ((u:ℂ)*I)

variable {a b C P r U σ : ℝ} {p v : ℝ → ℝ} {f f' : ℝ → ℂ}

theorem interval_envelope (hp : ∀ x, HasDerivAt p (v x) x) (hv : Continuous v)
    (hab : a ≤ b) (hr : 0 < r) (hr' : b-a ≤ r) (hc : 0 ≤ C) (hP : 0 ≤ P)
    (hs : |σ| = 1)
    (hl : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y →
      P*(y-x) ≤ σ*v y - σ*v x ∧ σ*v y - σ*v x ≤ C*P*(y-x))
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x) (hi : IntervalIntegrable f' volume a b)
    (hu : ‖f b‖ + (∫ x in a..b, ‖f' x‖) ≤ U) (hu' : 0 ≤ U) :
    let W := 1/r + P*r
    let z := ‖∫ x in a..b, f x * E (p x)‖
    z ≤ 12 * U * Real.sqrt r / Real.sqrt W ∧
    z * (W+|v a|) ≤ (2+2*C)*(12 * U * Real.sqrt r)*Real.sqrt W := by
  intro W z
  have hw : 0 < W := by unfold W; positivity
  have hwr : P*r ≤ W := le_add_of_nonneg_left (by positivity)
  have hpc : Continuous p := continuous_iff_continuousAt.mpr fun x => (hp x).continuousAt
  have hg : Continuous (fun x => E (p x)) := by fun_prop
  have hmain : z ≤ 12 * U * Real.sqrt r / Real.sqrt W := by
    apply le_trans (b := U * (12 * Real.sqrt r / Real.sqrt W)) _ (by exact le_of_eq (by ring))
    refine amplitude_bound hab hg hf hi hu (fun y hy => ?_)
    have hsub : Icc a y ⊆ Icc a b := Set.Icc_subset_Icc le_rfl hy.2
    exact primitive_local hp hv hy.1 hr (by linarith [hy.2]) hw rfl hs
      (fun x hx y hy hxy => (hl x (hsub hx) y (hsub hy) hxy).1)
  refine ⟨hmain,reciprocal_bound hw (abs_nonneg _) (by positivity) (by positivity) hmain ?_⟩
  intro hfar
  have h₁ : z ≤ U * (4 / |v a|) := by
    refine amplitude_bound hab hg hf hi hu (fun y hy => ?_)
    have hsub : Icc a y ⊆ Icc a b := Set.Icc_subset_Icc le_rfl hy.2
    exact primitive_far hp hv hy.1 (by linarith [hy.2]) hc hP hw hwr hs
      (fun x hx y hy hxy => hl x (hsub hx) y (hsub hy) hxy) hfar
  have hpos : 0 < |v a| := lt_of_le_of_lt (by positivity) hfar
  rw [← mul_div_assoc,le_div_iff₀ hpos] at h₁
  have hw' : 1 ≤ Real.sqrt r * Real.sqrt W := by
    rw [← Real.sqrt_mul hr.le,Real.one_le_sqrt]
    exact (div_le_iff₀' hr).mp (le_add_of_nonneg_right (by positivity : 0 ≤ P*r))
  linarith [mul_le_mul_of_nonneg_left hw' hu']

/-- A summable length factor for use in the endpoint and tail partitions. -/
theorem interval_samples (hp : ∀ x, HasDerivAt p (v x) x) (hv : Continuous v)
    (hab : a ≤ b) (hr : 0 < r) (hr' : b-a ≤ r) (hc : 0 ≤ C) (hP : 0 ≤ P)
    (hs : |σ| = 1)
    (hl : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y →
      P*(y-x) ≤ σ*v y - σ*v x ∧ σ*v y - σ*v x ≤ C*P*(y-x))
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x) (hi : IntervalIntegrable f' volume a b)
    (hu : ‖f b‖ + (∫ x in a..b, ‖f' x‖) ≤ U) (hu' : 0 ≤ U)
    {d k L : ℕ} {S : Finset ℕ} (hd : 0 < d) (hS : sites L d k S) :
    (∑ j ∈ S, ‖∫ x in a..b, f x * E (p x - j*x : ℝ)‖) ≤
      12 * U * Real.sqrt r * (Real.sqrt r + 8*(2+2*C)*Real.sqrt (k/(d/2:ℝ))) := by
  let W := 1/r + P*r
  let B := 12 * U * Real.sqrt r
  let A := (2+2*C)*B
  let F := fun j : ℕ => ‖∫ x in a..b, f x * E (p x - j*x : ℝ)‖
  have hw : 0 < W := by unfold W; positivity
  have ha : 0 ≤ A := by unfold A B; positivity
  have hb : 0 ≤ B := by unfold B; positivity
  have hD : 0 < (d:ℝ)/2 := by positivity
  have hb' : 1 ≤ Real.sqrt r * Real.sqrt W := by
    rw [← Real.sqrt_mul hr.le,Real.one_le_sqrt]
    exact (div_le_iff₀' hr).mp (le_add_of_nonneg_right (by positivity : 0 ≤ P*r))
  have h (j : ℕ) : F j ≤ B * Real.sqrt r ∧ F j * (W+|(j:ℝ)-v a|) ≤ A * Real.sqrt W := by
    have hp' (x : ℝ) : HasDerivAt (fun t => p t - j*t) (v x - j) x := by
      simpa using (hp x).fun_sub ((hasDerivAt_id' x).const_mul (j:ℝ))
    have hh := interval_envelope (v := fun x => v x - j) hp' (hv.sub continuous_const)
      hab hr hr' hc hP hs (fun x hx y hy hxy => by
        rw [mul_sub σ,mul_sub σ,sub_sub_sub_cancel_right]
        exact hl x hx y hy hxy) hf hi hu hu'
    rw [abs_sub_comm]
    refine ⟨hh.1.trans ?_,hh.2⟩
    change B / Real.sqrt W ≤ B * Real.sqrt r
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hb' hb]
  have hn (j : ℕ) : |F j| = F j := abs_of_nonneg (norm_nonneg _)
  have ht := separated_samples hS hD (by linarith) hw (v a) ha
    (mul_nonneg hb (Real.sqrt_nonneg r)) F
    (fun i _ _ => by rw [hn]; exact (h i).1) (fun i _ _ => by rw [hn]; exact (h i).2)
  simp_rw [hn] at ht
  have hlog := (weighted_log_bounds (k := k) hD hw).1
  apply ht.trans
  change _ ≤ B * _
  have hw'' := mul_le_mul_of_nonneg_left hlog ha
  unfold A at *
  linarith only [hw'']

end SharpImpulseThresholdRealTwoTapConvolution
