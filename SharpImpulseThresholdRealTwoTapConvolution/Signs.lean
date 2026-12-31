/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.Moments

/-!
# A bound on the number of vanishing rational moments from finitely many sign changes
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset

local notation "I" => Set.Ioo (-1 : ℝ) 1

/-- Two points lie in the same piece of the line cut at the members of `s`. -/
def samePiece (s : Finset ℝ) (x y : ℝ) := ∀ z ∈ s, x < z ↔ y < z

theorem samePiece.trans {s : Finset ℝ} {x y z : ℝ} (h : samePiece s x y)
    (h' : samePiece s y z) : samePiece s x z :=
  fun w hw => (h w hw).trans (h' w hw)

theorem samePiece.symm {s : Finset ℝ} {x y : ℝ} (h : samePiece s x y) :
    samePiece s y x := fun w hw => (h w hw).symm

/-- Removing the leftmost cut joins only two adjacent pieces. -/
theorem merge_cut {s : Finset ℝ} {G : Set ℝ} {f : ℝ → ℝ} {r : ℝ}
    (hr : ∀ z ∈ s, r ≤ z)
    (havoid : ∀ x ∈ G, x ≠ r)
    (hs : ∀ x ∈ G, ∀ y ∈ G, samePiece s x y → 0 < f x * f y)
    (hn : ¬ ∀ x ∈ G, ∀ y ∈ G, samePiece (s.erase r) x y → 0 < f x * f y) :
    ∀ x ∈ G, ∀ y ∈ G, samePiece (s.erase r) x y →
      0 < f x * (x - r) * (f y * (y - r)) := by
  classical
  have same {x y : ℝ} (hx : x ∈ G) (hy : y ∈ G) (h : samePiece (s.erase r) x y)
      (h' : x < r ↔ y < r) : 0 < f x * f y := by
    apply hs x hx y hy
    intro z hz
    by_cases he : z = r
    · rwa [he]
    exact h z (mem_erase.mpr ⟨he, hz⟩)
  have left {x y : ℝ} (hx : x < r) (hy : y < r) : samePiece s x y :=
    fun z hz => iff_of_true (hx.trans_le (hr z hz)) (hy.trans_le (hr z hz))
  push Not at hn
  obtain ⟨u, hu, v, hv, huv, hneg⟩ := hn
  have hcross : ∃ a ∈ G, ∃ b ∈ G, samePiece (s.erase r) a b ∧
      a < r ∧ ¬ b < r ∧ f a * f b ≤ 0 := by
    by_cases h : u < r
    · exact ⟨u, hu, v, hv, huv, h, fun h' => hneg.not_gt
        (same hu hv huv (iff_of_true h h')), hneg⟩
    · have hv' : v < r := by
        by_contra hh
        exact hneg.not_gt (same hu hv huv (iff_of_false h hh))
      exact ⟨v, hv, u, hu, huv.symm, hv', h, by rwa [mul_comm]⟩
  obtain ⟨a, ha, b, hb, hab, har, hbr, hle⟩ := hcross
  have diff {x y : ℝ} (hx : x ∈ G) (hy : y ∈ G) (h : samePiece (s.erase r) x y)
      (hxr : x < r) (hyr : ¬ y < r) : f x * f y < 0 := by
    have hxa := left hxr har
    have hxy := hs x hx a ha hxa
    have hxa' : samePiece (s.erase r) x a := fun z hz => hxa z (mem_erase.mp hz).2
    have hyb := same hy hb (h.symm.trans (hxa'.trans hab)) (iff_of_false hyr hbr)
    have hne := mul_ne_zero (right_ne_zero_of_mul hxy.ne') (right_ne_zero_of_mul hyb.ne')
    have hneg' := hle.lt_of_ne hne
    rw [mul_neg_iff] at hneg' ⊢
    rw [mul_pos_iff] at hxy hyb
    grind
  intro x hx y hy h
  have hxne := havoid x hx
  have hyne := havoid y hy
  have he : 0 < f x * f y ∨ f x * f y < 0 := by
    by_cases hxr : x < r <;> by_cases hyr : y < r
    · exact Or.inl (same hx hy h (iff_of_true hxr hyr))
    · exact Or.inr (diff hx hy h hxr hyr)
    · rw [mul_comm]
      exact Or.inr (diff hy hx h.symm hyr hxr)
    · exact Or.inl (same hx hy h (iff_of_false hxr hyr))
  rw [mul_mul_mul_comm]
  rcases he with hpos | hneg'
  · have heq : x < r ↔ y < r :=
      ⟨fun hx' => Classical.byContradiction fun hy' => (diff hx hy h hx' hy').not_gt hpos,
        fun hy' => Classical.byContradiction fun hx' => (diff hy hx h.symm hy' hx').not_gt (by rwa [mul_comm])⟩
    apply mul_pos hpos
    rw [mul_pos_iff]
    grind
  · apply mul_pos_of_neg_of_neg hneg'
    have heq : ¬ (x < r ↔ y < r) := fun h' => hneg'.not_gt (same hx hy h h')
    rw [mul_neg_iff]
    grind

end SharpImpulseThresholdRealTwoTapConvolution
