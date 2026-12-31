/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.GridChoice

/-!
# Separated maximizing offsets in an integer grid
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset
open scoped Real


theorem window_separation {j : ℤ → ℤ} {d w : ℕ}
    (hj : ∀ i, j i ∈ Set.Icc (i*(d+w:ℤ)) (i*(d+w:ℤ)+w))
    {x y : ℤ} (h : x ≠ y) : (d:ℤ) ≤ |j x-j y| := by
  have aux (a b : ℤ) (hab : a < b) : (d:ℤ) ≤ j b-j a := by
    have he := mul_le_mul_of_nonneg_right (show a+1 ≤ b by omega)
      (by positivity : (0:ℤ) ≤ d+w)
    linarith only [(hj a).2,(hj b).1,he]
  rcases lt_or_gt_of_ne h with hh|hh
  · rw [abs_sub_comm]
    exact (aux x y hh).trans (le_abs_self _)
  exact (aux y x hh).trans (le_abs_self _)

theorem window_max (f : ℤ → ℝ) (d w : ℕ) :
    ∃ j : ℤ → ℤ, (∀ i, j i ∈ Set.Icc (i*(d+w:ℤ)) (i*(d+w:ℤ)+w)) ∧
      ∀ i : ℤ, ∀ l : ℕ, l ≤ w → f (i*(d+w:ℤ)+l) ≤ f (j i) := by
  have h (i : ℤ) := exists_max_image (Finset.Icc (i*(d+w:ℤ)) (i*(d+w:ℤ)+w)) f
    (Finset.nonempty_Icc.mpr (by omega))
  choose j hj hh using h
  exact ⟨j,fun i => mem_Icc.mp (hj i),fun i l hl =>
    hh i _ (mem_Icc.mpr ⟨by omega,by omega⟩)⟩

theorem window_gain {E : Set ℝ} (hm : MeasurableSet E) (he : E ⊆ Set.Ioo (-1:ℝ) 1)
    {n k d w : ℕ} (hd : 0 < d) {Δ : ℝ} (hΔ : 0 < Δ) (hk : volume.real E ≤ k * Δ)
    (a b : Fin n → ℝ) {N : ℝ} (hN : 0 < N) {j : ℤ → ℤ}
    (hj : ∀ i, j i ∈ Set.Icc (i*(d+w:ℤ)) (i*(d+w:ℤ)+w)) :
    (∫ x in E, Real.sqrt N * |phaseCoefficient (response a b) N (j ⌊x/Δ⌋)|)^2 /
        ((Δ^2 * N) * (∑ i ∈ range (n+1), (response a b).coeff i ^ 2)) ≤
      gain Set.univ d k := by
  obtain ⟨t,ht,hval⟩ := grid_choice hm he hΔ hk
    (fun i => Real.sqrt N * |phaseCoefficient (response a b) N (j i)|)
    (fun i => by positivity)
  have hin : Set.InjOn j (t : Set ℤ) := by
    intro x _ y _ h
    by_contra h'
    have hh := window_separation hj h'
    rw [h,sub_self,abs_zero] at hh
    omega
  have hs (x : ℤ) (hx : x ∈ t.image j) (y : ℤ) (hy : y ∈ t.image j)
      (h : x ≠ y) : (d:ℤ) ≤ |x-y| := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨l,_,rfl⟩ := mem_image.mp hy
    exact window_separation hj (fun he => h (congrArg j he))
  apply le_trans _ (modulation_gain hd a b N (card_image_le.trans ht) hs)
  rw [sum_image hin]
  apply le_trans (div_le_div_of_nonneg_right (pow_le_pow_left₀
    (integral_nonneg fun x => by positivity) hval 2) (by positivity))
  rw [← mul_sum,mul_pow,mul_pow,Real.sq_sqrt hN.le,← mul_assoc,
    mul_div_mul_left _ _ (by positivity)]


end SharpImpulseThresholdRealTwoTapConvolution
