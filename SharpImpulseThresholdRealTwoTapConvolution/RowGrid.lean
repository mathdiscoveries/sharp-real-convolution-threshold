/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.EvenResponse

/-!
# Separated grids reflected through the row center
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset
open scoped Real


/-- Use both signs of each nonzero offset, leaving the central site unused. -/
theorem row_grid {m D l : ℕ} (hD : 0 < D) (hl : l*D ≤ m) :
    ∃ S : Finset ℕ, sites (2*m) D S.card S ∧ S.card ≤ 2*l ∧
      (∑ j ∈ S, ((2*m).choose j : ℝ)) =
        2 * ∑ i ∈ range l, ((2*m).choose (m + (i+1)*D) : ℝ) := by
  let A := fun i : ℕ => m + (i+1)*D
  let B := fun i : ℕ => m - (i+1)*D
  let T := (range l).image A
  let U := (range l).image B
  have hv (i : ℕ) (hi : i ∈ range l) : (i+1)*D ≤ m :=
    (Nat.mul_le_mul_right D (mem_range.mp hi)).trans hl
  have hstep (i j : ℕ) (h : i < j) : (i+1)*D+D ≤ (j+1)*D := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right D (by omega)
  have ha : Set.InjOn A (range l) := by
    intro i _ j _ he
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_right hD (Nat.add_left_cancel he))
  have hb : Set.InjOn B (range l) := by
    intro i hi j hj he
    have h₁ := hv i hi
    have h₂ := hv j hj
    unfold B at he
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_right hD (show (i+1)*D = (j+1)*D by omega))
  have htu : Disjoint T U := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,he⟩ := mem_image.mp hy
    unfold A B at he
    rw [Nat.succ_mul i] at he
    omega
  have hor (x : ℕ) (hx : x ∈ T ∪ U) :
      ∃ i ∈ range l, x = m + (i+1)*D ∨ x = m - (i+1)*D := by
    rcases mem_union.mp hx with h | h
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact ⟨i,hi,Or.inl rfl⟩
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact ⟨i,hi,Or.inr rfl⟩
  refine ⟨T ∪ U, ⟨?_,rfl,?_⟩,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,he⟩ := hor x hx
    have := hv i hi
    exact mem_range.mpr (by omega)
  · intro x hx y hy hne
    obtain ⟨i,hi,hei⟩ := hor x hx
    obtain ⟨j,hj,hej⟩ := hor y hy
    have h₁ := hv i hi
    have h₂ := hv j hj
    have h₃ : D ≤ (i+1)*D := by rw [Nat.succ_mul]; omega
    have h₄ : D ≤ (j+1)*D := by rw [Nat.succ_mul]; omega
    have h₅ : i = j ∨ (i+1)*D+D ≤ (j+1)*D ∨ (j+1)*D+D ≤ (i+1)*D := by
      rcases lt_trichotomy i j with h | h | h
      · exact Or.inr (Or.inl (hstep _ _ h))
      · exact Or.inl h
      · exact Or.inr (Or.inr (hstep _ _ h))
    unfold Nat.dist
    rcases h₅ with h | h | h
    · subst j; omega
    · omega
    · omega
  · simp only [card_union_of_disjoint htu,T,U,card_image_of_injOn ha,card_image_of_injOn hb,
      card_range,two_mul,le_refl]
  · rw [sum_union htu,sum_image ha,sum_image hb,two_mul (∑ i ∈ range l, ((2*m).choose (m + (i+1)*D) : ℝ))]
    apply congrArg (fun z : ℝ => (∑ i ∈ range l, ((2*m).choose (A i) : ℝ)) + z)
    apply sum_congr rfl
    intro i hi
    have := hv i hi
    exact congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_symm_of_eq_add (by unfold B; omega))

end SharpImpulseThresholdRealTwoTapConvolution
