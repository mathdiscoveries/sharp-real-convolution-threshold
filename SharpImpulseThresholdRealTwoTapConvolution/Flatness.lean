/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.Reflected

/-!
# Five-point estimates for a nearly constant weight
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

theorem band_comparison {c a b z p q : ℝ} (hc : 0 < c) (ha : a ∈ band c)
    (hb : b ∈ band c) (hz : z ∈ band c) (hq : 0 ≤ q) (hu : q ≤ 1)
    (he : a * b * q = z ^ 2 * p) : q - δ ≤ p ∧ p ≤ q + δ := by
  have hl : 0 < (1 - ε) * c := mul_pos (by norm_num) hc
  have h1 := mul_le_mul ha.1.le hb.1.le hl.le (hl.trans ha.1).le
  have h2 := mul_le_mul ha.2.le hb.2.le (hl.trans hb.1).le (hl.trans hz.1 |>.trans hz.2).le
  have h3 := mul_self_le_mul_self hl.le hz.1.le
  have h4 := mul_self_le_mul_self (hl.trans hz.1).le hz.2.le
  have h5 := mul_nonneg (sq_nonneg c) (sub_nonneg.mpr hu)
  have hp := sq_pos_of_pos (hl.trans hz.1)
  constructor
  · apply le_of_mul_le_mul_left _ hp
    linarith only [he, h3, h5, sq_nonneg c, mul_le_mul_of_nonneg_right h1 hq,
      mul_le_mul_of_nonneg_right h4 hq]
  · apply le_of_mul_le_mul_left _ hp
    linarith only [he, h3, h5, sq_nonneg c, mul_le_mul_of_nonneg_right h2 hq,
      mul_le_mul_of_nonneg_right h3 hq]

theorem reflected_approx {n : ℕ} {t : Fin n → ℝ} (ht : ∀ i, |t i| ≤ 1)
    {x h c : ℝ} (hc : 0 < c) (hx : x ∈ I) (hp : x + h ∈ I) (hm : x - h ∈ I)
    (hz : weight t x ∈ band c) (ha : weight t (x + h) ∈ band c)
    (hb : weight t (x - h) ∈ band c) :
    let q := Real.sqrt ((1 - (h / (1 + x)) ^ 2) * (1 - (h / (1 - x)) ^ 2))
    let p := ∏ i, (1 - (t i * h / (1 + t i * x)) ^ 2)
    q - δ ≤ p ∧ p ≤ q + δ := by
  apply band_comparison hc ha hb hz (Real.sqrt_nonneg _) _ (reflected_weight ht hx hp hm)
  obtain ⟨hu, hv⟩ := reflected_radii hx hp hm
  rw [Real.sqrt_le_iff]
  exact ⟨zero_le_one, (mul_le_mul (sub_le_self _ (sq_nonneg _))
    (sub_le_self _ (sq_nonneg _)) (sub_pos.mpr hv).le zero_le_one).trans (by norm_num)⟩

/-- Squaring the extrapolation inequality bounds the arithmetic-geometric mean defect. -/
theorem radius_difference {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha' : 4 * a < 1) (hb' : 4 * b < 1)
    (h : 4 * Real.sqrt ((1 - a) * (1 - b)) - 3 ≤
      Real.sqrt ((1 - 4 * a) * (1 - 4 * b)) + 5 * δ) : |a - b| < D := by
  set p := Real.sqrt ((1 - a) * (1 - b))
  set q := Real.sqrt ((1 - 4 * a) * (1 - 4 * b))
  have hp : p ^ 2 = (1 - a) * (1 - b) := Real.sq_sqrt
    (mul_nonneg (by linarith) (by linarith))
  have hq : q ^ 2 = (1 - 4 * a) * (1 - 4 * b) := Real.sq_sqrt
    (mul_nonneg (by linarith) (by linarith))
  have hpu : p ≤ 1 := by nlinarith [mul_nonneg ha (show 0 ≤ 1 - b by linarith)]
  have hqu : q ≤ 1 := by nlinarith [mul_nonneg ha (show 0 ≤ 1 - 4 * b by linarith)]
  have hpl : 3 / 4 ≤ p := by
    have hl : 0 ≤ p := Real.sqrt_nonneg _
    nlinarith [mul_pos (sub_pos.mpr ha') (sub_pos.mpr hb')]
  have hs := pow_le_pow_left₀ (show 0 ≤ 4 * p - 3 by linarith) h 2
  have he : 2 - a - b ≤ 2 * p + 10 * δ := by linarith
  have he' := pow_le_pow_left₀ (show 0 ≤ 2 - a - b by linarith) he 2
  have ht : (a - b) ^ 2 < D ^ 2 := by linarith
  exact lt_of_not_ge fun hn => ht.not_ge (by
    simpa only [sq_abs] using pow_le_pow_left₀ (by norm_num : 0 ≤ D) hn 2)

/-- A center at least one step from zero separates the two endpoint distances. -/
theorem small_radius_side {u v h : ℝ} (hu : 0 < u) (hv : 0 < v) (hh : 0 < h)
    (hs : u + 2 * h ≤ v) (hd : (h / u) ^ 2 - (h / v) ^ 2 < D) :
    (h / u) ^ 2 < B ∧ (h / v) ^ 2 < B := by
  have ha : 0 < h / u := by positivity
  have hb : 0 < h / v := by positivity
  have hl : h / v ≤ h / u := div_le_div_of_nonneg_left hh.le hu (by linarith)
  suffices h' : (h / u) ^ 2 < B from ⟨h', (pow_le_pow_left₀ hb.le hl 2).trans_lt h'⟩
  by_contra! hn
  have hf : 1 / 10000 ≤ h / u := by nlinarith
  have hg : 1.0002 * (h / v) ≤ h / u := by
    rw [← mul_div_assoc, div_le_div_iff₀ hv hu]
    nlinarith [(le_div_iff₀ hu).mp hf, mul_le_mul_of_nonneg_left hs hh.le]
  nlinarith [pow_le_pow_left₀ (by positivity) hg 2]

end SharpImpulseThresholdRealTwoTapConvolution
