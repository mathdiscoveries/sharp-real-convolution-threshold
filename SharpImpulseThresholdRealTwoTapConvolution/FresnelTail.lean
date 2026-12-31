/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.FirstDerivative
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Damped quadratic oscillations with uniform tail control
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset
open scoped Real


open Complex (I)
local notation "E" x:arg => Complex.exp (((x:ℝ):ℂ)*I)
local notation "Q" x:arg => (-(x:ℝ)^2/2)
local notation "B" t:arg => ((t:ℂ)+I/2)
local notation "G" t:arg x:arg => Complex.exp (-(B t) * (x:ℂ)^2)

theorem damping_decomposition (t x : ℝ) :
    G t x = Real.exp (-t*x^2) • E (Q x) := by
  rw [Complex.real_smul,Complex.ofReal_exp,← Complex.exp_add]
  push_cast
  ring_nf

theorem quadratic_primitive {s R a b : ℝ} (hs : |s| = 1)
    (hr : 0 < R) (hab : a ≤ b) (h : ∀ x ∈ Set.Icc a b, R ≤ s*x) :
    ‖∫ x in a..b, E (Q x)‖ ≤ 2/R := by
  have hd (x : ℝ) : HasDerivAt (fun x => Q x) (-x) x := by
    convert (((hasDerivAt_id' x).pow 2).neg.div_const 2) using 1
    norm_num
    ring
  apply phase_first (v := fun x => -x) hd (by fun_prop) hab hr (s := -s)
    (by rwa [abs_neg]) (fun x hx => by rw [neg_mul_neg]; exact h _ hx)
  rcases le_total 0 s with h'|h'
  · exact Or.inl fun x _ y _ he => by simpa using mul_le_mul_of_nonneg_left he h'
  · exact Or.inr fun x _ y _ he => by simpa using mul_le_mul_of_nonpos_left he h'

theorem damped_tail {R t a b : ℝ} (ht : 0 ≤ t) (hr : 0 < R) (hab : a ≤ b)
    (h : b ≤ -R ∨ R ≤ a) :
    ‖∫ x in a..b, G t x‖ ≤ 2/R := by
  simp_rw [damping_decomposition]
  rw [← one_mul (2/R)]
  apply monotone_amplitude hab (by fun_prop)
  · intro x _
    exact ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (sq_nonneg _))⟩
  · rcases h with h|h
    · left
      intro x hx y hy hxy
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (by nlinarith [hy.2])
        (neg_nonpos.mpr ht))
    · right
      intro x hx y hy hxy
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (by nlinarith [hx.1])
        (neg_nonpos.mpr ht))
  · intro x hx y hy hxy
    rcases h with h|h
    · apply quadratic_primitive (s := -1) (by norm_num) hr hxy
      intro z hz
      linarith [hy.2,hz.2]
    · apply quadratic_primitive (s := 1) abs_one hr hxy
      intro z hz
      linarith [hx.1,hz.1]

theorem damped_remainder {R t : ℝ} (hr : 0 < R) (ht : 0 < t) :
    ‖(∫ x : ℝ, G t x) - ∫ x in -R..R, G t x‖ ≤ 4/R := by
  have hb : 0 < (B t).re := by simp [Complex.div_ofNat_re,ht]
  have hl := intervalIntegral_tendsto_integral (integrable_cexp_neg_mul_sq hb)
    tendsto_neg_atTop_atBot (tendsto_id (α := ℝ))
  apply le_of_tendsto (hl.sub_const _).norm
  filter_upwards [eventually_ge_atTop R] with r h
  have hi (x y : ℝ) : IntervalIntegrable (fun u : ℝ => G t u) volume x y :=
    (show Continuous (fun u : ℝ => G t u) by fun_prop).intervalIntegrable _ _
  change ‖(∫ x in -r..r, G t x) - ∫ x in -R..R, G t x‖ ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-r) R) (hi R r),
    ← intervalIntegral.integral_add_adjacent_intervals (hi (-r) (-R)) (hi (-R) R),
    add_right_comm,add_sub_cancel_right]
  exact (norm_add_le _ _).trans ((add_le_add
    (damped_tail ht.le hr (neg_le_neg h) (Or.inl le_rfl))
    (damped_tail ht.le hr h (Or.inr le_rfl))).trans_eq (by ring))


end SharpImpulseThresholdRealTwoTapConvolution
