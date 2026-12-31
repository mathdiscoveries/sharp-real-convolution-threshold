/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.Signs

/-!
# Induction on sign cuts for a family of zero integrals
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset

local notation "I" => Set.Ioo (-1 : ℝ) 1

theorem moment_count (s A : Finset ℝ) {G : Set ℝ}
    (hG : G ⊆ I) (hae : ∀ᵐ x ∂volume.restrict I, x ∈ G)
    (havoid : ∀ x ∈ G, x ∉ s) (f : ℝ → ℝ)
    (hs : ∀ x ∈ G, ∀ y ∈ G, samePiece s x y → 0 < f x * f y)
    (hi : IntegrableOn f I) (hz : ∫ x in I, f x = 0)
    (hA : ∀ a ∈ A, |a| < 1 ∧ (∫ x in I, f x * direction a x) = 0) :
    A.card < s.card := by
  classical
  induction s using Finset.strongInductionOn generalizing A f with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · have : (ae (volume.restrict I)).NeBot :=
        ae_neBot.mpr (by rw [Ne, Measure.restrict_eq_zero]; norm_num [Real.volume_Ioo])
      obtain ⟨u, hu⟩ := hae.exists
      have hp : ∀ᵐ x ∂volume.restrict I, 0 < f u * f x :=
        hae.mono fun x hx => hs u hu x hx (by simp [samePiece])
      have he := (integral_eq_zero_iff_of_nonneg_ae (hp.mono (fun x hx => hx.le))
        (Integrable.const_mul hi (f u))).mp (by rw [integral_const_mul, hz, mul_zero])
      obtain ⟨x, hx, he'⟩ := (hp.and he).exists
      exact (hx.ne' he').elim
    let r := s.min' hne
    have hr : r ∈ s := min'_mem s hne
    have hsub := erase_ssubset hr
    have havoid' (x : ℝ) (hx : x ∈ G) : x ∉ s.erase r :=
      fun he => havoid x hx (mem_erase.mp he).2
    have hc := card_erase_of_mem hr
    by_cases h : ∀ x ∈ G, ∀ y ∈ G, samePiece (s.erase r) x y → 0 < f x * f y
    · exact (ih _ hsub A havoid' f h hi hz hA).trans_le (card_le_card (erase_subset _ _))
    rcases A.eq_empty_or_nonempty with rfl | hA'
    · simpa using card_pos.mpr hne
    obtain ⟨a, ha⟩ := hA'
    obtain ⟨ha', ha0⟩ := hA a ha
    obtain ⟨hig, hzg, hrest⟩ := consume_direction hi hz ha' ha0 r
    have hg : ∀ x ∈ G, ∀ y ∈ G, samePiece (s.erase r) x y →
        0 < f x * ((x - r) / (1 + a * x)) * (f y * ((y - r) / (1 + a * y))) := by
      intro x hx y hy hxy
      rw [← mul_div_assoc, ← mul_div_assoc, div_mul_div_comm]
      apply div_pos
      · exact merge_cut (fun _ hz' => min'_le s _ hz')
          (fun x hx e => havoid x hx (e.symm ▸ hr)) hs h x hx y hy hxy
      · exact mul_pos (direction_den ha' (Set.Ioo_subset_Icc_self (hG hx))).2
          (direction_den ha' (Set.Ioo_subset_Icc_self (hG hy))).2
    have hlt := ih _ hsub (A.erase a) havoid' _ hg hig hzg (fun b hb => by
      obtain ⟨hb', hb''⟩ := mem_erase.mp hb
      exact ⟨(hA b hb'').1, hrest b (hA b hb'').1 hb' (hA b hb'').2⟩)
    rw [card_erase_of_mem ha, hc] at hlt
    omega

end SharpImpulseThresholdRealTwoTapConvolution
