/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.FirstDerivative

/-!
# Second derivative estimate by excision of the stationary interval
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset
open scoped Real


open Complex (I)
open Set (Icc)

local notation "E" u:arg => Complex.exp ((u:ℂ)*I)
variable {a b σ R : ℝ} {p v : ℝ → ℝ}

/-- The clamped critical point may be a boundary even if the derivative
does not vanish there. -/
theorem clamped_zero (hab : a ≤ b) (hv : Continuous v) :
    ∃ c ∈ Icc a b, (c = a ∨ v c ≤ 0) ∧ (c = b ∨ 0 ≤ v c) := by
  rcases le_total 0 (v a) with h | h
  · exact ⟨a,⟨le_rfl,hab⟩,Or.inl rfl,Or.inr h⟩
  rcases le_total (v b) 0 with h' | h'
  · exact ⟨b,⟨hab,le_rfl⟩,Or.inr h',Or.inl rfl⟩
  obtain ⟨c,hc,hv⟩ := intermediate_value_Icc hab hv.continuousOn
    (show (0:ℝ) ∈ Icc (v a) (v b) from ⟨h,h'⟩)
  exact ⟨c,hc,Or.inr hv.le,Or.inr hv.ge⟩

/-- The signed slope inequality allows either sign of curvature. -/
theorem phase_second (hp : ∀ x, HasDerivAt p (v x) x)
    (hv : Continuous v) (hab : a ≤ b) (hR : 0 < R) (hs : |σ| = 1)
    (hl : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y →
      R^2 * (y-x) ≤ σ*v y - σ*v x) :
    ‖∫ x in a..b, E (p x)‖ ≤ 6/R := by
  have hc : Continuous p := continuous_iff_continuousAt.mpr fun t => (hp t).continuousAt
  let F := fun x => E (p x)
  have hi (x y : ℝ) : IntervalIntegrable F volume x y :=
    (show Continuous F by unfold F; fun_prop).intervalIntegrable _ _
  obtain ⟨c,hc',ha,hb⟩ := clamped_zero hab
    (show Continuous (fun x => σ*v x) by fun_prop)
  let l := max a (c-1/R)
  let r := min b (c+1/R)
  have ht : 0 < 1/R := by positivity
  have hal : a ≤ l := le_max_left _ _
  have hlc : l ≤ c := max_le hc'.1 (by linarith)
  have hcr : c ≤ r := le_min hc'.2 (by linarith)
  have hrb : r ≤ b := min_le_left _ _
  have hm : MonotoneOn (fun x => σ*v x) (Icc a b) := by
    intro x hx y hy hxy
    exact sub_nonneg.mp ((mul_nonneg (sq_nonneg R) (sub_nonneg.mpr hxy)).trans (hl x hx y hy hxy))
  have he : R^2 * (1/R) = R := by field_simp
  have h₁ : ‖∫ x in a..l, F x‖ ≤ 2/R := by
    rcases hal.eq_or_lt with h | h
    · rw [h,intervalIntegral.integral_same,norm_zero]; positivity
    have hs' : |-σ| = 1 := (abs_neg σ).trans hs
    have hc₁ := ha.resolve_left (h.trans_le hlc).ne'
    have hle : l ≤ c-1/R := le_of_eq (max_eq_right (le_of_not_gt fun H => by
      rw [show l = a from max_eq_left H.le] at h; exact (lt_irrefl _ h)))
    have hsub : Icc a l ⊆ Icc a b := Set.Icc_subset_Icc le_rfl (hlc.trans hc'.2)
    apply phase_first hp hv hal hR hs'
    · intro x hx
      have hxl := hx.2.trans hle
      rw [neg_mul]
      linarith only [hc₁,he,hl x (hsub hx) c hc' (hx.2.trans hlc),
        mul_le_mul_of_nonneg_left hxl (sq_nonneg R)]
    · right
      intro x hx y hy hxy
      simp only [neg_mul,neg_le_neg_iff]
      exact hm (hsub hx) (hsub hy) hxy
  have h₂ : ‖∫ x in r..b, F x‖ ≤ 2/R := by
    rcases hrb.eq_or_lt with h | h
    · rw [h,intervalIntegral.integral_same,norm_zero]; positivity
    have hc₂ := hb.resolve_left (hcr.trans_lt h).ne
    have hre : c+1/R ≤ r := le_of_eq (min_eq_right (le_of_not_gt fun H => by
      rw [show r = b from min_eq_left H.le] at h; exact (lt_irrefl _ h))).symm
    have hsub : Icc r b ⊆ Icc a b := Set.Icc_subset_Icc (hc'.1.trans hcr) le_rfl
    apply phase_first hp hv hrb hR hs
    · intro x hx
      have hrx := hre.trans hx.1
      linarith only [hc₂,he,hl c hc' x (hsub hx) (hcr.trans hx.1),
        mul_le_mul_of_nonneg_left hrx (sq_nonneg R)]
    · exact Or.inl (hm.mono hsub)
  have h₃ : ‖∫ x in l..r, F x‖ ≤ 2/R := by
    apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1)
      (fun x _ => (Complex.norm_exp_ofReal_mul_I (p x)).le)).trans
    rw [abs_of_nonneg (sub_nonneg.mpr (hlc.trans hcr))]
    rw [show (2:ℝ)/R=2*(1/R) by ring]
    linarith [show c-1/R ≤ l from le_max_right _ _,show r ≤ c+1/R from min_le_right _ _]
  change ‖∫ x in a..b, F x‖ ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi a l) (hi l b),
    ← intervalIntegral.integral_add_adjacent_intervals (hi l r) (hi r b)]
  apply (norm_add_le _ _).trans
  rw [show (6:ℝ)/R=3*(2/R) by ring]
  linarith only [h₁,h₂,h₃,norm_add_le (∫ x in l..r, F x) (∫ x in r..b, F x)]

end SharpImpulseThresholdRealTwoTapConvolution
