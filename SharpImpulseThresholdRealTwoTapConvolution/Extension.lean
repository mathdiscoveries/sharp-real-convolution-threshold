/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.Flatness

/-!
# Extending the mass estimate beyond an interval of approximate constancy
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset

local notation "I" => Set.Ioo (-1 : ℝ) 1
local notation "ε" => (1 / 10 ^ 32 : ℝ)
local notation "δ" => (1 / 10 ^ 30 : ℝ)
local notation "D" => (1 / 10 ^ 13 : ℝ)
local notation "B" => (1 / 10 ^ 8 : ℝ)
local notation "band" c:arg => Set.Ioo ((1 - ε) * c) ((1 + ε) * c)

variable {n : ℕ} {t : Fin n → ℝ} {x h c : ℝ}

/-- Use two reflection radii to put the center far from either endpoint in units of the step. -/
theorem flat_center (ht : ∀ i, |t i| ≤ 1) (hc : 0 < c) (hh : 0 < h) (hs : h ≤ |x|)
    (hi : ∀ z ∈ Set.Icc (x - 2*h) (x + 2*h), z ∈ I ∧ weight t z ∈ band c) :
    -1 < x - 1000*h ∧ x + 1000*h < 1 ∧
      0.9999999 ≤ ∏ i, (1 - (t i * h / (1 + t i * x)) ^ 2) := by
  obtain ⟨hx, hz⟩ := hi x ⟨by linarith, by linarith⟩
  obtain ⟨hp, ha⟩ := hi (x+h) ⟨by linarith, by linarith⟩
  obtain ⟨hm, hb⟩ := hi (x-h) ⟨by linarith, by linarith⟩
  obtain ⟨hp', ha'⟩ := hi (x+2*h) ⟨by linarith, by linarith⟩
  obtain ⟨hm', hb'⟩ := hi (x-2*h) ⟨by linarith, by linarith⟩
  have h1 := (reflected_approx ht hc hx hp hm hz ha hb).1
  have h2 := (reflected_approx ht hc hx hp' hm' hz ha' hb').2
  have h3 := reflected_extrapolate ht hx (by norm_num : (1:ℝ) ≤ 2) hp' hm'
  obtain ⟨hl, hr⟩ := reflected_radii hx hp' hm'
  have hd (z : ℝ) : (2 * h / z) ^ 2 = 4 * (h / z) ^ 2 := by ring
  rw [hd] at hl hr
  rw [hd, hd] at h2
  have he := radius_difference (sq_nonneg _) (sq_nonneg _) hl hr (by linarith only [h1,h2,h3])
  have hu : 0 < 1 + x := by linarith [hx.1]
  have hv : 0 < 1 - x := by linarith [hx.2]
  have hadd : (h / (1+x)) ^ 2 < B ∧ (h / (1-x)) ^ 2 < B := by
    rcases le_abs.mp hs with hpos | hneg
    · exact (small_radius_side hv hu hh (by linarith) (by linarith [(abs_lt.mp he).1])).symm
    · exact small_radius_side hu hv hh (by linarith) (abs_lt.mp he).2
  obtain ⟨hu', hv'⟩ := hadd
  have hsmall {z : ℝ} (hq : 0 < z) (hsq : (h / z) ^ 2 < B) : 1000*h < z := by
    have : h / z < 1 / 1000 := by nlinarith
    linarith [(div_lt_iff₀ hq).mp this]
  refine ⟨by linarith [hsmall hu hu'], by linarith [hsmall hv hv'], ?_⟩
  refine le_trans ?_ h1
  rw [le_sub_iff_add_le, Real.le_sqrt (by norm_num) (mul_nonneg (by linarith) (by linarith))]
  nlinarith [mul_nonneg (sq_nonneg (h / (1+x))) (sq_nonneg (h / (1-x)))]

theorem extended_sum (ht : ∀ i, |t i| ≤ 1) (hc : 0 < c) (hh : 0 < h) (hx : x ∈ I)
    (hz : weight t x ∈ band c)
    (hl : 0.9999999 ≤ ∏ i, (1 - (t i * h / (1 + t i * x)) ^ 2))
    {y : ℝ} (hy : h ≤ y) (hy' : y ≤ 1000*h) (hp : x + y ∈ I) (hm : x - y ∈ I) :
    c ≤ weight t (x + y) + weight t (x - y) := by
  have hk : 1 ≤ y / h := (one_le_div hh).mpr hy
  have hk' : y / h ≤ 1000 := (div_le_iff₀ hh).mpr hy'
  have he := reflected_extrapolate (h := h) ht hx hk (by rwa [div_mul_cancel₀ _ hh.ne'])
    (by rwa [div_mul_cancel₀ _ hh.ne'])
  rw [div_mul_cancel₀ _ hh.ne'] at he
  have hg : 0.9 ≤ ∏ i, (1 - (t i * y / (1 + t i * x)) ^ 2) := by
    apply le_trans _ he
    linarith only [pow_le_pow_left₀ (by linarith) hk' 2,
      mul_le_mul_of_nonneg_left hl (sq_nonneg (y/h))]
  obtain ⟨hu, hv⟩ := reflected_radii hx hp hm
  have hu' : Real.sqrt ((1 - (y / (1+x)) ^ 2) * (1 - (y / (1-x)) ^ 2)) ≤ 1 := by
    rw [Real.sqrt_le_iff]
    exact ⟨zero_le_one, (mul_le_mul (sub_le_self _ (sq_nonneg _))
      (sub_le_self _ (sq_nonneg _)) (sub_pos.mpr hv).le zero_le_one).trans (by norm_num)⟩
  have hprod := mul_le_mul_of_nonneg_left hu' (mul_pos (weight_pos ht hp) (weight_pos ht hm)).le
  rw [reflected_weight ht hx hp hm, mul_one] at hprod
  have h0 : 0.9 * c ≤ weight t x := by linarith [hz.1]
  have h4 := mul_le_mul (pow_le_pow_left₀ (by positivity) h0 2) hg (by norm_num) (sq_nonneg _)
  have h5 := h4.trans hprod
  nlinarith [sq_nonneg (weight t (x+y) - weight t (x-y)), weight_pos ht hp, weight_pos ht hm]

end SharpImpulseThresholdRealTwoTapConvolution
