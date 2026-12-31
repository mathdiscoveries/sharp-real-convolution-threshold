/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.Angular

/-!
# Exponential majorant and integral upper bound for an angular peak
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset

open scoped Real

local notation "J" => Set.Icc (0:ℝ) π
local notation "F" t:arg x:arg => (∏ i, (1 + t i * x))

variable {n : ℕ} {t : Fin n → ℝ} {a y δ h s : ℝ}

/-- Estimate the angular profile without changing the measure in the half-circle integral. -/
theorem angular_decay (ht : ∀ i, |t i| ≤ 1) (hy : y ∈ J)
    (ha : Real.cos y = a) (hp : 0 < F t a)
    (hm : ∀ z ∈ Set.Icc (-1:ℝ) 1, F t z ≤ F t a)
    (hr : ∀ z ∈ Set.Icc (-1:ℝ) 1, Real.exp (-1) * F t a ≤ F t z → |z-a| ≤ δ)
    (hs : 0 < s) (hh : 0 < h) (he : δ = h*s)
    (h₁ : h ≤ s) (h₂ : Real.sin y ≤ s) (h₃ : s ≤ Real.sin y + h)
    {x : ℝ} (hx : x ∈ J) :
    F t (Real.cos x) ≤ Real.exp (1 - |x-y| / (16*h)) * F t a := by
  have hxa : Real.cos x ∈ Set.Icc (-1:ℝ) 1 := ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩
  have hya : a ∈ Set.Icc (-1:ℝ) 1 := ha ▸ ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩
  have hd : 0 < δ := he.symm ▸ mul_pos hh hs
  by_cases hv : |x-y| / h ≤ 16
  · apply (hm _ hxa).trans
    apply le_mul_of_one_le_left hp.le
    rw [Real.one_le_exp_iff,sub_nonneg,div_le_iff₀ (by positivity)]
    linarith [(div_le_iff₀ hh).mp hv]
  · have hlow := (scaled_distance hx hy hs hh he h₁ h₂ h₃).2 (by linarith)
    rw [ha] at hlow
    have hl : δ < |Real.cos x - a| := (one_lt_div hd).mp (by linarith)
    apply (peak_tail ht hya hp hd hr hxa hl).trans
    apply mul_le_mul_of_nonneg_right _ hp.le
    rw [Real.exp_le_exp,show |x-y| / (16*h) = |x-y| / h / 16 by ring]
    linarith

theorem exponential_area (hy : y ∈ J) (hh : 0 < h) :
    (∫ x in (0:ℝ)..π, Real.exp (1 - |x-y| / (16*h))) ≤ 32 * Real.exp 1 * h := by
  let f := fun x => Real.exp (1 - |x-y| / (16*h))
  have hi (a b : ℝ) : IntervalIntegrable f volume a b :=
    (show Continuous f by unfold f; fun_prop).intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 y) (hi y π)]
  have ha : (∫ x in (0:ℝ)..y, f x) ≤ 16 * Real.exp 1 * h := by
    have he : (∫ x in (0:ℝ)..y, f x) =
        ∫ x in (0:ℝ)..y, Real.exp (x / (16*h) + (1-y/(16*h))) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le hy.1] at hx
      unfold f
      rw [abs_of_nonpos (sub_nonpos.mpr hx.2)]
      congr 1
      ring
    rw [he,intervalIntegral.integral_comp_div_add Real.exp (by positivity),integral_exp,
      smul_eq_mul,show y / (16*h) + (1-y/(16*h)) = 1 by ring,zero_div,zero_add]
    nlinarith [mul_pos hh (Real.exp_pos (1-y/(16*h)))]
  have hb : (∫ x in y..π, f x) ≤ 16 * Real.exp 1 * h := by
    have he : (∫ x in y..π, f x) =
        ∫ x in y..π, Real.exp (x / (-(16*h)) + (1+y/(16*h))) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le hy.2] at hx
      unfold f
      rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]
      congr 1
      ring
    rw [he,intervalIntegral.integral_comp_div_add Real.exp (neg_ne_zero.mpr (by positivity)),integral_exp,
      smul_eq_mul,show y / (-(16*h)) + (1+y/(16*h)) = 1 by ring]
    nlinarith [mul_pos hh (Real.exp_pos (π / (-(16*h)) + (1+y/(16*h))))]
  linarith

theorem angular_upper (hy : y ∈ J) (hh : 0 < h) (hp : 0 < F t a)
    (he : ∀ x ∈ J, F t (Real.cos x) ≤ Real.exp (1 - |x-y| / (16*h)) * F t a) :
    (∫ x in (0:ℝ)..π, F t (Real.cos x)) ≤ (32 * Real.exp 1 * h) * F t a := by
  have hi (f : ℝ → ℝ) (hf : Continuous f) := hf.intervalIntegrable (μ := volume) 0 π
  refine le_trans (intervalIntegral.integral_mono_on Real.pi_pos.le
    (hi _ (by fun_prop)) (hi _ (by fun_prop)) he) ?_
  rw [intervalIntegral.integral_mul_const]
  exact mul_le_mul_of_nonneg_right (exponential_area hy hh) hp.le

end SharpImpulseThresholdRealTwoTapConvolution
