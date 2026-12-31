/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.SecondDerivative
public import SharpImpulseThresholdRealTwoTapConvolution.OscAmplitude
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Uniform and off-center primitive estimates on an interval of comparable curvature
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset
open scoped Real


open Set (Icc)
open Complex (I)

local notation "E" u:arg => Complex.exp ((u:ℂ)*I)
variable {a b σ r P W C : ℝ} {p v : ℝ → ℝ}

/-- Convert a local bound on the second derivative to signed slope bounds. -/
theorem curvature_slope {v' : ℝ → ℝ} (hv : ∀ x, HasDerivAt v (v' x) x)
    (hc : ∀ x ∈ Icc a b, P ≤ σ*v' x ∧ σ*v' x ≤ C*P)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x ≤ y) :
    P*(y-x) ≤ σ*v y - σ*v x ∧ σ*v y - σ*v x ≤ C*P*(y-x) := by
  rcases hxy.eq_or_lt with he | he
  · simp [he]
  obtain ⟨z,hz,hh⟩ := exists_hasDerivAt_eq_slope v v' he
    (fun x _ => (hv x).continuousAt.continuousWithinAt) (fun x _ => hv x)
  have hu := hc z ⟨hx.1.trans hz.1.le,hz.2.le.trans hy.2⟩
  rw [hh,← mul_div_assoc,mul_sub,le_div_iff₀ (sub_pos.mpr he),div_le_iff₀ (sub_pos.mpr he)] at hu
  exact hu

theorem primitive_local (hp : ∀ x, HasDerivAt p (v x) x) (hv : Continuous v)
    (hab : a ≤ b) (hr : 0 < r) (hr' : b-a ≤ r) (hw : 0 < W)
    (he : W = 1/r + P*r) (hs : |σ| = 1)
    (hl : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → P*(y-x) ≤ σ*v y - σ*v x) :
    ‖∫ x in a..b, E (p x)‖ ≤ 12 * Real.sqrt r / Real.sqrt W := by
  rcases le_or_gt (P*r) (1/r) with h | h
  · apply (phase_trivial hab).trans (hr'.trans _)
    rw [le_div_iff₀ (by positivity)]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,Real.sq_sqrt hw.le,Real.sq_sqrt hr.le]
    have hu : W*r ≤ 2 := by rw [he,add_mul,one_div,inv_mul_cancel₀ hr.ne']; nlinarith [(le_div_iff₀ hr).mp h]
    nlinarith
  have hP : 0 < P := pos_of_mul_pos_left (lt_trans (by positivity) h) hr.le
  apply (phase_second hp hv hab (Real.sqrt_pos.mpr hP) hs
    (by rw [Real.sq_sqrt hP.le]; exact hl)).trans
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt hw.le,Real.sq_sqrt hr.le,Real.sq_sqrt hP.le]
  nlinarith

/-- A reciprocal estimate far from the tangent frequency at the left endpoint. -/
theorem primitive_far (hp : ∀ x, HasDerivAt p (v x) x) (hv : Continuous v)
    (hab : a ≤ b) (hr' : b-a ≤ r) (hc : 0 ≤ C) (hP : 0 ≤ P)
    (hw : 0 < W) (hw' : P*r ≤ W) (hs : |σ| = 1)
    (hl : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y →
      P*(y-x) ≤ σ*v y - σ*v x ∧ σ*v y - σ*v x ≤ C*P*(y-x))
    (hfar : 2*C*W < |v a|) :
    ‖∫ x in a..b, E (p x)‖ ≤ 4 / |v a| := by
  have ha : 0 < |v a|/2 := by nlinarith [mul_nonneg hc hw.le]
  have hm : MonotoneOn (fun x => σ*v x) (Icc a b) := by
    intro x hx y hy hxy
    exact sub_nonneg.mp ((mul_nonneg hP (sub_nonneg.mpr hxy)).trans (hl x hx y hy hxy).1)
  rw [show (4:ℝ)/|v a| = 2/(|v a|/2) by ring]
  have he : |v a| = |σ*v a| := by rw [abs_mul,hs,one_mul]
  rcases le_total 0 (σ*v a) with h | h
  · apply phase_first hp hv hab ha hs _ (Or.inl hm)
    intro x hx
    rw [he,abs_of_nonneg h]
    linarith [show σ*v a ≤ σ*v x from hm ⟨le_rfl,hab⟩ hx hx.1]
  · apply phase_first hp hv hab ha (s := -σ) (by rw [abs_neg,hs])
    · intro x hx
      have hi := (hl a ⟨le_rfl,hab⟩ x hx hx.1).2
      have h₁ := mul_le_mul_of_nonneg_left (by linarith [hx.2] : x-a ≤ r)
        (mul_nonneg hc hP)
      have h₂ := mul_le_mul_of_nonneg_left hw' hc
      rw [neg_mul]
      rw [abs_of_nonpos h] at he
      linarith
    · right
      intro x hx y hy hxy
      simp only [neg_mul,neg_le_neg_iff]
      exact hm hx hy hxy

end SharpImpulseThresholdRealTwoTapConvolution
