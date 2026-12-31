/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.WeightedRow

/-!
# Separated sampling of exponentially localized coefficient rows
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset
open scoped Real


theorem tail_radius {e : ℝ} (he : 0 < e) (he' : e ≤ 1/10^16) :
    ∃ R : ℝ, 1 ≤ R ∧ e * R^2 ≤ 1/10000 ∧ 8 ≤ e^2 * R^6 := by
  let R := Real.sqrt (1/10000/e)
  have hR : R^2 = 1/10000/e := Real.sq_sqrt (by positivity)
  refine ⟨R,Real.one_le_sqrt.mpr ((le_div_iff₀ he).mpr (by linarith)),?_,?_⟩
  · rw [hR,mul_div_cancel₀ _ he.ne']
  · rw [show R^6 = (R^2)^3 by ring,hR]
    field_simp
    linarith

variable {T : Finset ℤ} {R e H : ℝ} {f : ℤ → ℝ} {L d k c : ℕ} {S : Finset ℕ}

/-- A block of eleven consecutive integers can supply at most one site. -/
theorem short_block (hd : 12 ≤ d) (hs : sites L d k S) (c : ℕ)
    (hp : 0 < H) (hf : ∀ x, |f x| ≤ H) :
    (∑ i ∈ S with (((i:ℕ):ℤ)-c).natAbs < 6, |f (((i:ℕ):ℤ)-c)|) ≤ H := by
  let U := S.filter (fun i => (((i:ℕ):ℤ)-c).natAbs < 6)
  have hu : U.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨hi,h₁⟩ := mem_filter.mp hi
    obtain ⟨hj,h₂⟩ := mem_filter.mp hj
    by_contra hn
    have h := hs.2.2 i hi j hj hn
    unfold Nat.dist at h
    omega
  exact (sum_le_card_nsmul _ _ H (fun i _ => hf _)).trans (by
    rw [nsmul_eq_mul]
    exact mul_le_of_le_one_left hp.le (by change (U.card:ℝ) ≤ 1; exact_mod_cast hu))

theorem far_block (S : Finset ℕ) (c : ℕ) (hR : 1 ≤ R) (hf : ∀ x ∉ T, f x = 0) :
    R^6 * (∑ i ∈ S with ¬ (((i:ℕ):ℤ)-c).natAbs < 6, |f (((i:ℕ):ℤ)-c)|) ≤ rowMass T R f := by
  let U := S.filter (fun i => ¬ (((i:ℕ):ℤ)-c).natAbs < 6)
  let g := fun i : ℕ => ((i:ℕ):ℤ)-c
  have h : 0 < R := by linarith
  have hi : Set.InjOn g U := by intro i _ j _ he; unfold g at he; omega
  have ht : rowMass (U.image g) R f ≤ rowMass T R f := by
    unfold rowMass
    apply le_trans (b := ∑ x ∈ U.image g ∪ T, R ^ x.natAbs * |f x|)
    · exact sum_le_sum_of_subset_of_nonneg subset_union_left fun _ _ _ => by positivity
    · exact (sum_subset subset_union_right (fun x _ hx => by simp [hf x hx])).symm.le
  apply le_trans _ ht
  unfold rowMass
  rw [sum_image hi,mul_sum]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hR (le_of_not_gt (mem_filter.mp hi).2)) (abs_nonneg _)

theorem localized_samples (hd : 12 ≤ d) (hs : sites L d k S) (c : ℕ)
    (hp : 0 < H) (he : 0 < e) (he' : e ≤ 1/10^16)
    (hh : ∀ x, |f x| ≤ H) (hf : ∀ x ∉ T, f x = 0)
    (hR : 1 ≤ R) (hr : 8 ≤ e^2 * R^6) (hb : rowMass T R f ≤ 2*H) :
    (∑ i ∈ S, |f (((i:ℕ):ℤ)-c)|)^2 ≤ H^2 * (1+e^2) := by
  have h : 0 < R := by linarith
  have h₁ := short_block hd hs c hp hh
  have h₂ := (far_block S c hR hf).trans hb
  have hl : (∑ i ∈ S, |f (((i:ℕ):ℤ)-c)|) ≤ H * (1 + e^2/4) := by
    rw [← sum_filter_add_sum_filter_not (s := S) (p := fun i => (((i:ℕ):ℤ)-c).natAbs < 6)]
    apply le_of_mul_le_mul_left _ (show 0 < R^6 by positivity)
    linarith only [h₂,mul_le_mul_of_nonneg_left h₁ (show 0 ≤ R^6 by positivity),
      mul_le_mul_of_nonneg_left hr hp.le]
  apply (pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) hl _).trans
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have hx : e^2 ≤ 1 := by nlinarith
  nlinarith [sq_nonneg e]

end SharpImpulseThresholdRealTwoTapConvolution
