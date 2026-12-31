/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.Variation
public import SharpImpulseThresholdRealTwoTapConvolution.Intervals

/-!
# Zero moments and the two possible levels at which the residual changes sign
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset
open scoped Real

local notation "I" => Set.Ioo (-1 : ℝ) 1

variable {n : ℕ} {t : Fin n → ℝ} {c B : ℝ}

theorem weight_update (ht : ∀ i, |t i| ≤ 1) (j : Fin n) (e : ℝ) {x : ℝ} (hx : x ∈ I) :
    weight t x * (1 + e * direction (t j) x) =
      weight (Function.update t j (t j + e)) x := by
  unfold weight
  rw [← mul_prod_erase _ _ (mem_univ j), ← mul_prod_erase _ (fun i =>
    1 + Function.update t j (t j + e) i * x) (mem_univ j), Function.update_self]
  have he : (∏ i ∈ univ.erase j, (1 + Function.update t j (t j + e) i * x)) =
      ∏ i ∈ univ.erase j, (1 + t i * x) := by
    apply prod_congr rfl
    intro i hi
    rw [Function.update_of_ne (mem_erase.mp hi).1]
  rw [he, div_mul_eq_mul_div, mul_right_comm]
  congr 2
  have hp := tilt_pos (ht j) hx
  unfold direction
  field_simp
  ring

/-- Testing scalar multiples amounts to changing the free scalar in the cutoff problem. -/
theorem residual_zero (ht : ∀ i, |t i| ≤ 1) (hc : 0 < c)
    (hm : ∀ (u : Fin n → ℝ) (b : ℝ), (∀ i, |u i| ≤ 1) → 0 ≤ b → score u b ≤ score t c) :
    ∫ x in I, residual c (score t c) (weight t x) = 0 := by
  have h := variation_zero ht hc rfl (fun _ => 1) (M := 1) (fun _ _ => by simp)
    (by simpa using residual_integrable ht c (score t c)) (by
      filter_upwards [lt_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with e he
      have ha : 0 < 1 + e := by linarith
      exact ⟨t, 1 + e, ht, ha, hm t _ ht (by positivity), fun _ _ => by ring⟩)
  simpa using h

theorem residual_moment (ht : ∀ i, |t i| ≤ 1) (hc : 0 < c)
    (hm : ∀ (u : Fin n → ℝ) (b : ℝ), (∀ i, |u i| ≤ 1) → 0 ≤ b → score u b ≤ score t c)
    (j : Fin n) (hj : |t j| < 1) :
    ∫ x in I, residual c (score t c) (weight t x) * direction (t j) x = 0 := by
  refine variation_zero ht hc rfl _ (fun _ hx => direction_bound hj hx)
    (direction_integrable (residual_integrable ht _ _) hj) ?_
  have hev : ∀ᶠ e in 𝓝 (0 : ℝ), |t j + e| < 1 :=
    (show Continuous (fun e => |t j + e|) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa))
  filter_upwards [hev] with e he
  let u := Function.update t j (t j + e)
  have hu (i : Fin n) : |u i| ≤ 1 := by
    by_cases hi : i = j
    · simpa [hi, u] using he.le
    · simpa [u, hi] using ht i
  exact ⟨u, 1, hu, zero_lt_one, hm u _ hu (by positivity), fun _ hx => by
    rw [one_mul, weight_update ht j e hx]⟩

/-- A point away from the two levels has positive residual exactly in the active
part of the cutoff below the second level. -/
theorem residual_sign (hc : 0 < c) (hb : 0 < B) {w : ℝ} (hw : 0 < w)
    (h : w ≠ (c / B) ^ 2) :
    (0 < residual c B w ↔ (c / 2) ^ 2 < w ∧ ¬ (c / B) ^ 2 < w) ∧
      residual c B w ≠ 0 := by
  have hq := Real.sqrt_pos.mpr hw
  have he : (c / B) ^ 2 < w ↔ c < B * Real.sqrt w := by
    rw [← Real.lt_sqrt (by positivity), div_lt_iff₀ hb, mul_comm]
  have hne : c ≠ B * Real.sqrt w := by
    intro heq
    apply h
    rw [heq, mul_div_cancel_left₀ _ hb.ne', Real.sq_sqrt hw.le]
  rw [he, ← Real.lt_sqrt (by positivity : 0 ≤ c / 2)]
  unfold residual
  split
  · next h' =>
    rw [show c * Real.sqrt w - B * w = (c - B * Real.sqrt w) * Real.sqrt w by
      nlinarith [congrArg (fun z => B * z) (Real.sq_sqrt hw.le)]]
    simp [h', mul_pos_iff_of_pos_right hq, sub_pos, hq.ne', sub_ne_zero.mpr hne]
    exact lt_iff_le_and_ne.trans (by simp [Ne.symm hne])
  · next h' =>
    have := mul_pos hb hw
    simp [h', this.ne', this.le]

end SharpImpulseThresholdRealTwoTapConvolution
