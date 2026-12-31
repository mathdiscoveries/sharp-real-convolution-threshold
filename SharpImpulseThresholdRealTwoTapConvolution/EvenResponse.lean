/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.Squeeze
public import Mathlib.Algebra.Polynomial.Expand

/-!
# The even binomial response and its separated samples
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset
open scoped Real


local notation "P" n:arg => ((X^2 - 1)^n : ℝ[X])

theorem even_taps (n : ℕ) :
    ∃ a b : Fin (n+n) → ℝ, (∀ i, a i ∈ ternary ∧ b i ∈ ternary) ∧
      response a b = P n := by
  refine ⟨Fin.addCases (motive := fun _ => ℝ) (fun _ => 1) (fun _ => -1), fun _ => 1, ?_, ?_⟩
  · intro i
    induction i using Fin.addCases <;> simp only [Fin.addCases_left, Fin.addCases_right] <;> simp [ternary]
  · unfold response
    rw [Fin.prod_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right]
    simp
    rw [← mul_pow]
    congr 1
    ring

theorem even_coeff (n j : ℕ) :
    |(P n).coeff (2*j)| = (n.choose j : ℝ) := by
  have he : P n = expand ℝ 2 ((X+C (-1))^n) := by simp [sub_eq_add_neg]
  rw [he, coeff_expand_mul' (by decide : 0 < 2), coeff_X_add_C_pow]
  simp [abs_mul,abs_pow]

theorem even_energy (n : ℕ) :
    (∑ j ∈ range (n+n+1), (P n).coeff j ^ 2) = (n.centralBinom : ℝ) := by
  have he : P n = expand ℝ 2 ((X+C (-1))^n) := by simp [sub_eq_add_neg]
  let S := (range (n+1)).image (fun j => 2*j)
  have hs : S ⊆ range (n+n+1) := by
    simp only [S,subset_iff,mem_image,mem_range]
    rintro i ⟨j,hj,rfl⟩
    omega
  rw [← sum_subset hs (f := fun j => (P n).coeff j ^ 2) ?_]
  · unfold S
    rw [sum_image (by intro i _ j _ h; dsimp at h; omega)]
    simp_rw [← sq_abs ((P n).coeff _),even_coeff]
    rw [Nat.centralBinom_eq_two_mul_choose,← Nat.sum_range_choose_sq]
    push_cast
    rfl
  · intro i hi hn
    have h : ¬ 2 ∣ i := by
      rintro ⟨j,rfl⟩
      exact hn (mem_image.mpr ⟨j,mem_range.mpr (by have := mem_range.mp hi; omega),rfl⟩)
    rw [he,coeff_expand (by decide : 0 < 2),ite_eq_right h]
    norm_num

/-- Doubling row indices converts a grid in the binomial row into impulse sites. -/
theorem even_selection {n d D k : ℕ} (hn : 0 < n) (hd : 0 < d) (hd' : d ≤ 2*D)
    {S : Finset ℕ} (hs : sites n D S.card S) (hk : S.card ≤ k) :
    (∑ j ∈ S, (n.choose j : ℝ)) ^ 2 / n.centralBinom ≤ gain ternary d k := by
  obtain ⟨a,b,hab,he⟩ := even_taps n
  have hin : Set.InjOn (fun i : ℕ => 2*i) S := by intro i _ j _ h; dsimp at h; omega
  have ht : sites (n+n) d S.card (S.image (fun j => 2*j)) := by
    refine ⟨?_,card_image_of_injOn hin,?_⟩
    · intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      exact mem_range.mpr (by have := mem_range.mp (hs.1 hj); omega)
    · intro i hi j hj hij
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
      have := hs.2.2 x hx y hy (by omega)
      unfold Nat.dist at *
      omega
  have hb := projection_le_gain (by omega : 1 ≤ n+n) hab ht
  rw [he,even_energy,sum_image hin] at hb
  simp_rw [even_coeff] at hb
  exact hb.trans (gain_mono (by simp [ternary]) (by simp [ternary]) hd hk)

end SharpImpulseThresholdRealTwoTapConvolution
