/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.Stationary

/-!
# At most seven distinct interior tilts and at most two endpoints at any positive score maximum
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset

local notation "I" => Set.Ioo (-1 : ℝ) 1

variable {n : ℕ} {t : Fin n → ℝ} {c : ℝ}

theorem level_same_side {b : ℝ} {s : Finset ℝ}
    (hs : ∀ x ∈ I, weight t x = b → x ∈ s)
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) (hy' : y ∉ s) (hp : samePiece s x y)
    (h : b < weight t x) : b < weight t y := by
  by_contra! hn
  have hl := hn.lt_of_ne fun he => hy' (hs y hy he)
  rcases le_total x y with hxy | hyx
  · obtain ⟨z, hz, he⟩ := intermediate_value_Ioo' hxy
      ((weight_continuousOn t).mono (Set.ordConnected_Ioo.out hx hy))
      (show b ∈ Set.Ioo (weight t y) (weight t x) from ⟨hl, h⟩)
    have hz' := hs z (Set.ordConnected_Ioo.out hx hy (Set.Ioo_subset_Icc_self hz)) he
    exact hz.2.asymm ((hp z hz').mp hz.1)
  · obtain ⟨z, hz, he⟩ := intermediate_value_Ioo hyx
      ((weight_continuousOn t).mono (Set.ordConnected_Ioo.out hy hx))
      (show b ∈ Set.Ioo (weight t y) (weight t x) from ⟨hl, h⟩)
    have hz' := hs z (Set.ordConnected_Ioo.out hy hx (Set.Ioo_subset_Icc_self hz)) he
    exact hz.2.asymm ((hp z hz').mpr hz.1)

/-- Each of the two distinguished levels contributes at most four cuts. -/
theorem residual_cuts (ht : ∀ i, |t i| ≤ 1) (hc : 0 < c) {B : ℝ} (hb : 0 < B) :
    ∃ s : Finset ℝ, s.card ≤ 8 ∧
      ∀ x ∈ I, x ∉ s → ∀ y ∈ I, y ∉ s → samePiece s x y →
        0 < residual c B (weight t x) * residual c B (weight t y) := by
  obtain ⟨u, hu, hu'⟩ := level_cover ht ((c / 2) ^ 2)
  obtain ⟨v, hv, hv'⟩ := level_cover ht ((c / B) ^ 2)
  refine ⟨u ∪ v, (card_union_le _ _).trans (by omega), ?_⟩
  intro x hx hx' y hy hy' hp
  have aux (b : ℝ) (h : ∀ z ∈ I, weight t z = b → z ∈ u ∪ v) :
      b < weight t x ↔ b < weight t y :=
    ⟨level_same_side h hx hy hy' hp, level_same_side h hy hx hx' hp.symm⟩
  have h1 := aux _ (fun z hz he => mem_union_left _ (hu' z hz he))
  have h2 := aux _ (fun z hz he => mem_union_right _ (hv' z hz he))
  obtain ⟨hxpos, hxne⟩ := residual_sign hc hb (weight_pos ht hx)
    (fun he => hx' (mem_union_right _ (hv' x hx he)))
  obtain ⟨hypos, hyne⟩ := residual_sign hc hb (weight_pos ht hy)
    (fun he => hy' (mem_union_right _ (hv' y hy he)))
  rw [h1, h2, ← hypos] at hxpos
  rcases hxne.lt_or_gt with h | h
  · exact mul_pos_of_neg_of_neg h (lt_of_le_of_ne (le_of_not_gt (mt hxpos.mpr h.not_gt)) hyne)
  · exact mul_pos h (hxpos.mp h)

/-- Count distinct interior parameters by their separate one-coordinate variations. -/
theorem interior_count (ht : ∀ i, |t i| ≤ 1) (hc : 0 < score t c)
    (hm : ∀ (u : Fin n → ℝ) (b : ℝ), (∀ i, |u i| ≤ 1) → 0 ≤ b → score u b ≤ score t c) :
    ((univ.image t).filter (fun a => |a| < 1)).card ≤ 7 := by
  have hc' := score_pos_scalar ht hc
  obtain ⟨s, hs, hs'⟩ := residual_cuts ht hc' hc
  let G := I \ (s : Set ℝ)
  have hae : ∀ᵐ x ∂volume.restrict I, x ∈ G := by
    have ha : ∀ᵐ x : ℝ, x ∉ s := by
      rw [ae_iff]
      simpa using s.finite_toSet.measure_zero volume
    exact (ae_restrict_mem measurableSet_Ioo).and (ae_restrict_of_ae ha)
  have hlt := moment_count s ((univ.image t).filter (fun a => |a| < 1))
    (G := G) Set.sdiff_subset hae (fun _ hx => hx.2) _
    (fun x hx y hy => hs' x hx.1 hx.2 y hy.1 hy.2)
    (residual_integrable ht c _) (residual_zero ht hc' hm) (by
      intro a ha
      obtain ⟨ha, ha'⟩ := mem_filter.mp ha
      obtain ⟨j, _, rfl⟩ := mem_image.mp ha
      exact ⟨ha', residual_moment ht hc' hm j ha'⟩)
  omega

theorem nine_tilts (ht : ∀ i, |t i| ≤ 1) (hc : 0 < score t c)
    (hm : ∀ (u : Fin n → ℝ) (b : ℝ), (∀ i, |u i| ≤ 1) → 0 ≤ b → score u b ≤ score t c) :
    (univ.image t).card ≤ 9 := by
  let A := (univ.image t).filter (fun a => |a| < 1)
  have hsub : univ.image t ⊆ insert (-1) (insert 1 A) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
    rcases (ht i).lt_or_eq with h | h
    · exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨mem_image_of_mem _ hi, h⟩))
    · rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp h with h | h <;> simp [h]
  have hA : A.card ≤ 7 := interior_count ht hc hm
  have h1 := card_insert_le (1 : ℝ) A
  have h2 := card_insert_le (-1 : ℝ) (insert 1 A)
  have := card_le_card hsub
  omega

end SharpImpulseThresholdRealTwoTapConvolution
