/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.DelayGain

/-!
# Rounding fractional window weights to separated integer modes
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset
open scoped Real


/-- A threshold separating the selected entries from the discarded ones
also controls ties and unused slots. -/
theorem top_entries {α : Type} [DecidableEq α] (f : α → ℝ) (hf : ∀ i, 0 ≤ f i)
    (k : ℕ) (s : Finset α) :
    ∃ t ⊆ s, t.card ≤ k ∧ ∃ a : ℝ, 0 ≤ a ∧
      (t.card = k ∨ a = 0) ∧ (∀ i ∈ t, a ≤ f i) ∧ ∀ i ∈ s \ t, f i ≤ a := by
  induction k generalizing s with
  | zero =>
    rcases s.eq_empty_or_nonempty with rfl|h
    · exact ⟨∅,by simp,by simp,0,le_rfl,by simp⟩
    obtain ⟨i,_,hi⟩ := exists_max_image s f h
    exact ⟨∅,by simp,by simp,f i,hf i,by simpa using hi⟩
  | succ k ih =>
    rcases s.eq_empty_or_nonempty with rfl|h
    · exact ⟨∅,by simp,by simp,0,le_rfl,by simp⟩
    obtain ⟨i,hi,hm⟩ := exists_max_image s f h
    obtain ⟨t,ht,hk,a,ha,he,h₁,h₂⟩ := ih (s.erase i)
    have hn : i ∉ t := fun h => (notMem_erase i s) (ht h)
    have hs := ht.trans (erase_subset i s)
    refine ⟨insert i t,insert_subset hi hs,by rw [card_insert_of_notMem hn]; omega,
      min a (f i),le_min ha (hf i),?_,?_,?_⟩
    · rcases he with h'|rfl
      · exact Or.inl (by rw [card_insert_of_notMem hn,h'])
      · exact Or.inr (min_eq_left (hf i))
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (h₁ _ hj)
    · intro j hj
      obtain ⟨hj,hj'⟩ := mem_sdiff.mp hj
      simp only [mem_insert,not_or] at hj'
      exact le_min (h₂ j (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hj'.1,hj⟩,hj'.2⟩)) (hm j hj)

theorem weighted_choice {α : Type} [DecidableEq α] (f : α → ℝ) (hf : ∀ i, 0 ≤ f i)
    {k : ℕ} {s : Finset α} {w : α → ℝ}
    (hw : ∀ i ∈ s, w i ∈ Set.Icc (0:ℝ) 1) (hk : ∑ i ∈ s, w i ≤ k) :
    ∃ t ⊆ s, t.card ≤ k ∧ (∑ i ∈ s, w i*f i) ≤ ∑ i ∈ t, f i := by
  obtain ⟨t,ht,hc,a,ha,he,h₁,h₂⟩ := top_entries f hf k s
  have h (i : α) (hi : i ∈ s) :
      w i*f i ≤ w i*a + if i ∈ t then f i - a else 0 := by
    by_cases hit : i ∈ t
    · rw [ite_eq_left hit]
      nlinarith [(hw i hi).2,h₁ i hit]
    · rw [ite_eq_right hit,add_zero]
      exact mul_le_mul_of_nonneg_left (h₂ i (mem_sdiff.mpr ⟨hi,hit⟩)) (hw i hi).1
  refine ⟨t,ht,hc,(sum_le_sum h).trans ?_⟩
  rw [sum_add_distrib,← sum_mul,← sum_filter,show s.filter (· ∈ t) = t by
    ext i; simp only [mem_filter]; exact and_iff_right_of_imp (fun h => ht h),
    sum_sub_distrib,sum_const,nsmul_eq_mul]
  rcases he with he|rfl
  · rw [he]
    linarith only [mul_le_mul_of_nonneg_right hk ha]
  · simp


end SharpImpulseThresholdRealTwoTapConvolution
