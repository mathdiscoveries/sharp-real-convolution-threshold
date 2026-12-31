/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.Constants

/-!
# Reflected products and the defect of linear extrapolation
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset

local notation "I" => Set.Ioo (-1 : ℝ) 1

/-- Compare reflected products at two scales by bounding the loss at each new factor. -/
theorem extrapolate {n : ℕ} {u : Fin n → ℝ} {r : ℝ} (hr : 1 ≤ r)
    (hu : ∀ i, 0 ≤ u i) (hl : ∀ i, r * u i ≤ 1) (s : Finset (Fin n)) :
    1 - r * (1 - ∏ i ∈ s, (1 - u i)) ≤ ∏ i ∈ s, (1 - r * u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    have h : (∏ i ∈ s, (1 - u i)) ≤ 1 := by
      apply Finset.prod_le_one₀
      · intro i _
        nlinarith [hl i, hu i]
      · intro i _
        linarith [hu i]
    have hh := mul_nonneg (sub_nonneg.mpr hr)
      (mul_nonneg (hu a) (sub_nonneg.mpr h))
    linarith only [mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (hl a)),
      mul_nonneg (show 0 ≤ r by linarith) hh]

variable {n : ℕ} {t : Fin n → ℝ} {x h : ℝ}

theorem reflected_factor {a : ℝ} (ha : |a| ≤ 1) (hx : x ∈ I) (y : ℝ) :
    (1 + a * (x + y)) * (1 + a * (x - y)) =
      (1 + a * x) ^ 2 * (1 - (a * y / (1 + a * x)) ^ 2) := by
  have := tilt_pos ha hx
  field_simp
  ring

theorem reflected_factor_pos {a : ℝ} (ha : |a| ≤ 1) (hx : x ∈ I)
    (hp : x + h ∈ I) (hm : x - h ∈ I) :
    (a * h / (1 + a * x)) ^ 2 < 1 := by
  have hpos := mul_pos (tilt_pos ha hp) (tilt_pos ha hm)
  rw [reflected_factor ha hx] at hpos
  exact sub_pos.mp (pos_of_mul_pos_right hpos (sq_nonneg _))

theorem reflected_radii (hx : x ∈ I) (hp : x + h ∈ I) (hm : x - h ∈ I) :
    (h / (1 + x)) ^ 2 < 1 ∧ (h / (1 - x)) ^ 2 < 1 := by
  constructor
  · simpa using reflected_factor_pos (a := 1) (by norm_num) hx hp hm
  · simpa [sub_eq_add_neg, neg_div] using reflected_factor_pos (a := -1) (by norm_num) hx hp hm

/-- Clear the two arcsine denominators symmetrically. -/
theorem reflected_weight (ht : ∀ i, |t i| ≤ 1) (hx : x ∈ I)
    (hp : x + h ∈ I) (hm : x - h ∈ I) :
    weight t (x + h) * weight t (x - h) *
      Real.sqrt ((1 - (h / (1 + x)) ^ 2) * (1 - (h / (1 - x)) ^ 2)) =
      weight t x ^ 2 * ∏ i, (1 - (t i * h / (1 + t i * x)) ^ 2) := by
  have he : (1 - (x + h) ^ 2) * (1 - (x - h) ^ 2) =
      (1 - x ^ 2) ^ 2 * ((1 - (h / (1 + x)) ^ 2) * (1 - (h / (1 - x)) ^ 2)) := by
    have h1 : 0 < 1 + x := by linarith [hx.1]
    have h2 : 0 < 1 - x := by linarith [hx.2]
    field_simp
    ring
  obtain ⟨ha, hb⟩ := reflected_radii hx hp hm
  have hq := Real.sqrt_pos.mpr (mul_pos (sub_pos.mpr ha) (sub_pos.mpr hb))
  have hx' : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hp' : 0 < 1 - (x + h) ^ 2 := by nlinarith [hp.1, hp.2]
  rw [weight, weight, weight, div_mul_div_comm, ← prod_mul_distrib,
    ← Real.sqrt_mul hp'.le, he, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hx'.le,
    div_pow (∏ i, (1 + t i * x)), Real.sq_sqrt hx'.le]
  simp_rw [fun i => reflected_factor (ht i) hx h]
  rw [prod_mul_distrib, prod_pow]
  rw [← div_div, div_mul_cancel₀ _ hq.ne', div_mul_eq_mul_div]

/-- The pointwise product inequality at a radius which is a multiple of the first. -/
theorem reflected_extrapolate (ht : ∀ i, |t i| ≤ 1) (hx : x ∈ I) {k : ℝ}
    (hk : 1 ≤ k) (hp : x + k * h ∈ I) (hm : x - k * h ∈ I) :
    1 - k ^ 2 * (1 - ∏ i, (1 - (t i * h / (1 + t i * x)) ^ 2)) ≤
      ∏ i, (1 - (t i * (k * h) / (1 + t i * x)) ^ 2) := by
  have he (i : Fin n) : (t i * (k * h) / (1 + t i * x)) ^ 2 =
      k ^ 2 * (t i * h / (1 + t i * x)) ^ 2 := by ring
  simp_rw [he]
  refine extrapolate (by nlinarith) (fun _ => sq_nonneg _) (fun i => ?_) _
  rw [← he]
  exact (reflected_factor_pos (ht i) hx hp hm).le

end SharpImpulseThresholdRealTwoTapConvolution
