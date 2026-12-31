/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.RayTail

/-!
# Separated summation with a vanishing error when the spread is small
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset
open scoped Real


theorem weighted_log_bounds {k : ℕ} {W D : ℝ} (hd : 0 < D) (hw : 0 < W) :
    let z := Real.sqrt W / D * Real.log (1+k*D/W)
    z ≤ 2*Real.sqrt (k/D) ∧ z ≤ 4*Real.sqrt (Real.sqrt ((k/D)*(W/D^2))) := by
  intro z
  have hp : 0 ≤ k*D/W := by positivity
  have hs : 0 ≤ Real.sqrt W / D := by positivity
  constructor
  · have h : Real.sqrt W / D * Real.sqrt (k*D/W) = Real.sqrt (k/D) := by
      rw [div_mul_eq_mul_div,← Real.sqrt_mul hw.le,
        show W * (k*D/W) = (k/D)*D^2 by field_simp,
        Real.sqrt_mul (by positivity),Real.sqrt_sq hd.le,mul_div_cancel_right₀ _ hd.ne']
    unfold z
    linarith only [mul_le_mul_of_nonneg_left (log_sqrt hp) hs,h]
  · have h : Real.sqrt W / D * Real.sqrt (Real.sqrt (k*D/W)) =
        Real.sqrt (Real.sqrt ((k/D)*(W/D^2))) := by
      apply le_antisymm
      all_goals
        apply le_of_sq_le_sq _ (by positivity)
        simp only [mul_pow,div_pow,Real.sq_sqrt (by positivity : 0 ≤ W),
          Real.sq_sqrt (Real.sqrt_nonneg _)]
        apply le_of_sq_le_sq _ (by positivity)
        rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
        field_simp
        exact le_rfl
    unfold z
    linarith only [mul_le_mul_of_nonneg_left (log_fourth hp) hs,h]

/-- A near-site bound and a reciprocal far-site bound combine into the
single envelope used for the summation. -/
theorem reciprocal_bound {B C W x y : ℝ} (hw : 0 < W) (hx : 0 ≤ x)
    (hb : 0 ≤ B) (hc : 0 ≤ C)
    (hy : y ≤ B / Real.sqrt W) (hy' : C*W < x → y*x ≤ B*Real.sqrt W) :
    y * (W+x) ≤ (2+C)*B*Real.sqrt W := by
  have ha : y*W ≤ B*Real.sqrt W := by
    apply (mul_le_mul_of_nonneg_right hy hw.le).trans
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_assoc,← sq,Real.sq_sqrt hw.le]
  rcases le_or_gt x (C*W) with h | h
  · have hl := mul_le_mul hy h hx (by positivity)
    rw [mul_left_comm,div_mul_eq_mul_div] at hl
    have h' : B*W/Real.sqrt W = B*Real.sqrt W := by
      rw [div_eq_iff (by positivity),mul_assoc,← sq,Real.sq_sqrt hw.le]
    rw [h'] at hl
    linarith [mul_nonneg hb (Real.sqrt_nonneg W)]
  · linarith [hy' h,mul_nonneg (mul_nonneg hc hb) (Real.sqrt_nonneg W)]

theorem separated_samples {L d k : ℕ} {S : Finset ℕ} (hs : sites L d k S)
    {D W A B : ℝ} (hd : 0 < D) (hd' : 2*D ≤ d) (hw : 0 < W) (g : ℝ)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (b : ℕ → ℝ)
    (h₁ : ∀ i ∈ S, |(i:ℝ)-g| < D → |b i| ≤ B)
    (h₂ : ∀ i ∈ S, D ≤ |(i:ℝ)-g| → |b i| * (W+|(i:ℝ)-g|) ≤ A * Real.sqrt W) :
    (∑ i ∈ S, |b i|) ≤ B + 4*A*(Real.sqrt W/D*Real.log (1+k*D/W)) := by
  let P := fun i : ℕ => |(i:ℝ)-g| < D
  have hn : (S.filter P).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨hi,hx⟩ := mem_filter.mp hi
    obtain ⟨hj,hy⟩ := mem_filter.mp hj
    by_contra h
    have ht := hd'.trans (sites_real hs hi hj h)
    have he := abs_sub_le (i:ℝ) g j
    rw [abs_sub_comm g] at he
    unfold P at hx hy
    linarith
  have hu : (∑ i ∈ S with P i, |b i|) ≤ B := by
    apply (sum_le_card_nsmul _ _ B (fun i hi => h₁ i (mem_filter.mp hi).1 (mem_filter.mp hi).2)).trans
    rw [nsmul_eq_mul]
    exact mul_le_of_le_one_left hb (by exact_mod_cast hn)
  have ht := sample_tail hd hw g ((card_filter_le S (fun i => ¬ P i)).trans hs.2.1.le)
    (fun i hi => le_of_not_gt (mem_filter.mp hi).2)
    (fun i hi j hj hij => le_trans (by linarith : D ≤ d)
      (sites_real hs (mem_filter.mp hi).1 (mem_filter.mp hj).1 hij)) ha b
    (fun i hi => h₂ i (mem_filter.mp hi).1 (le_of_not_gt (mem_filter.mp hi).2))
  rw [← sum_filter_add_sum_filter_not (s := S) (p := P), ← mul_assoc (4*A)]
  exact add_le_add hu ht

end SharpImpulseThresholdRealTwoTapConvolution
