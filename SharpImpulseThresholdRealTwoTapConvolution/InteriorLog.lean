/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.Peak
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Uniform quadratic expansion at an interior maximum
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset
open scoped Real


local notation "F" t:arg x:arg => (∏ i, (1 + t i * x))

variable {n : ℕ} {t : Fin n → ℝ} {a x : ℝ}

theorem interior_sum (ht : ∀ i, |t i| ≤ 1) (ha : a ∈ Set.Ioo (-1:ℝ) 1)
    (hm : ∀ z ∈ Set.Icc (-1:ℝ) 1, F t z ≤ F t a) (δ : ℝ) :
    ∑ i, t i * δ / (1 + t i * a) = 0 := by
  have h (b : ℝ) (hb : b ∈ Set.Ioo (-1:ℝ) 1) :
      (∑ i, t i / (1 + t i * a)) * (b-a) ≤ 0 := by
    have hs := @segment_log n a b t (fun i => tilt_pos (ht i) ha)
      (fun i => tilt_pos (ht i) hb)
    rw [sum_mul]
    simp_rw [div_mul_eq_mul_div]
    apply directional_sum
    intro r hr
    have h := Real.log_le_log (hs hr).1 (hm _ (convex_Icc _ _
      (Set.Ioo_subset_Icc_self ha) (Set.Ioo_subset_Icc_self hb)
      (sub_nonneg.mpr hr.2) hr.1 (by ring)))
    rw [(hs hr).2] at h
    linarith
  obtain ⟨b,hb,hb'⟩ := exists_between ha.1
  obtain ⟨c,hc,hc'⟩ := exists_between ha.2
  have h₁ := h b ⟨hb,hb'.trans ha.2⟩
  have h₂ := h c ⟨ha.1.trans hc,hc'⟩
  simp_rw [← div_mul_eq_mul_div,← sum_mul]
  rw [show ∑ i, t i / (1 + t i * a) = 0 from le_antisymm
    (nonpos_of_mul_nonpos_left h₂ (sub_pos.mpr hc))
    (not_lt.mp (fun hh => (mul_pos_of_neg_of_neg hh (sub_neg.mpr hb')).not_ge h₁)),zero_mul]

theorem log_cubic (hx : |x| ≤ 1/2) :
    |Real.log (1+x) - x + x^2/2| ≤ 2 * |x|^3 := by
  have hh := Real.abs_log_sub_add_sum_range_le
    (show |-x| < 1 by rw [abs_neg]; linarith) 2
  norm_num [sum_range_succ] at hh
  rw [show Real.log (1+x) - x + x^2/2 = -x + x^2/2 + Real.log (1+x) by ring]
  apply hh.trans
  rw [div_le_iff₀ (by linarith)]
  linarith only [mul_le_mul_of_nonneg_left hx (pow_nonneg (abs_nonneg x) 3)]

theorem log_expansion {u : Fin n → ℝ} {r v : ℝ} (hu : ∑ i, u i = 0)
    (hm : ∀ i, |u i| ≤ r) (hr : r*|v| ≤ 1/2) :
    |(∑ i, Real.log (1 + u i*v)) + (∑ i, u i^2)*v^2/2| ≤
      2*r*|v|^3*(∑ i, u i^2) := by
  have hh : ∑ i, u i*v = 0 := by rw [← sum_mul,hu,zero_mul]
  nth_rw 1 [← sub_zero (∑ i, Real.log (1+u i*v)),← hh]
  rw [sum_mul,Finset.sum_div,← sum_sub_distrib,← sum_add_distrib,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  rw [← mul_pow]
  have h : |u i*v| ≤ r*|v| := by rw [abs_mul]; gcongr; exact hm i
  apply (log_cubic (h.trans hr)).trans
  rw [abs_mul,mul_pow,pow_succ |u i| 2,sq_abs]
  linarith only [mul_le_mul_of_nonneg_right (hm i)
    (show 0 ≤ (u i)^2 * |v|^3 by positivity)]


end SharpImpulseThresholdRealTwoTapConvolution
