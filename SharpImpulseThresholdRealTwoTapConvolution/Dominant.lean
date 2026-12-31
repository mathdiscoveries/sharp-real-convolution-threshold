/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.Gain
public import Mathlib.Data.Int.Interval

/-!
# Testing the signed recurrence at the dominant site and its neighbors
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset
open scoped Real


variable {n : ℕ} {T : Finset ℤ} {q : Fin n → ℝ} {s : Fin n → ℤ}
  {r : Fin n → ℤ → ℝ} {h : ℤ → ℝ} {A U V H e : ℝ}

theorem removed_bound {g : ℤ → ℝ} {b : ℝ} {z : ℤ}
    (hg : ∀ x ∉ T, g x = 0) (hp : 0 < H) (hb : |b| ≤ 1/2)
    (he : ∀ x, h x = g x + b*g (x-z)) (hh : ∀ x, |h x| ≤ H) (x : ℤ) :
    |g x| ≤ 2*H := by
  by_cases hx : x ∈ T
  · obtain ⟨y,hy,hm⟩ := exists_max_image T (fun y => |g y|) ⟨x,hx⟩
    have hu : |g (y-z)| ≤ |g y| := by
      by_cases h' : y-z ∈ T
      · exact hm _ h'
      rw [hg _ h',abs_zero]
      exact abs_nonneg _
    have ht := abs_sub (h y) (b*g (y-z))
    rw [show h y - b*g (y-z) = g y by rw [he,add_sub_cancel_right],abs_mul] at ht
    apply (hm _ hx).trans
    linarith [hh y,mul_le_mul hb hu (abs_nonneg _) (by norm_num)]
  · rw [hg _ hx,abs_zero]
    positivity

/-- A three-by-three diagonally dominant system bounds the signed sums despite
arbitrary cancellation between the individual taps. -/
theorem three_sites (hp : 0 < H) (he : 0 < e) (he' : e ≤ 1/100)
    (h₀ : |h 0| = H) (hh : ∀ x, x ≠ 0 → |h x| ≤ H*e)
    (hw : ∀ x : ℤ, |A*h x + U*h (x-1) + V*h (x+1) - x*h x| ≤ 800*e*H) :
    |A| + |U| + |V| ≤ 3000*e := by
  have aux (z w u v : ℝ) (hz : |z+w+u-v| ≤ 800*e*H) :
      |z| ≤ 800*e*H + |w| + |u| + |v| := by
    rw [abs_le] at hz ⊢
    constructor <;> linarith [le_abs_self w,le_abs_self u,le_abs_self v,
      neg_le_abs w,neg_le_abs u,neg_le_abs v]
  have h₁ := aux _ _ _ _ (hw 0)
  have h₂ := aux (U*h (1-1)) (A*h 1) (V*h (1+1)) (1*h 1) (by
    simpa [add_comm (A*h 1)] using hw 1)
  have h₃ := aux (V*h (-1+1)) (A*h (-1)) (U*h (-1-1)) (-1*h (-1)) (by
    simpa [add_comm,add_left_comm,add_assoc] using hw (-1))
  norm_num [abs_mul,h₀] at h₁ h₂ h₃
  have hb (B : ℝ) (x : ℤ) (hx : x ≠ 0) : |B| * |h x| ≤ |B| * (H/100) :=
    mul_le_mul_of_nonneg_left ((hh x hx).trans (by nlinarith)) (abs_nonneg _)
  apply le_of_mul_le_mul_right _ hp
  linarith only [h₁,h₂,h₃,hb U (-1) (by decide),hb V 1 (by decide),
    hb A 1 (by decide),hb A (-1) (by decide),hb V 2 (by decide),hb U (-2) (by decide),
    hh 1 (by decide),hh (-1) (by decide),mul_pos hp he]

theorem signed_bound (hp : 0 < H) (he : 0 < e) (he' : e ≤ 1/10000)
    (h₀ : |h 0| = H) (hh : ∀ x, x ≠ 0 → |h x| ≤ H*e)
    (hq : (∑ i, q i^2) ≤ 400*e)
    (hs : ∀ i, s i=1 ∨ s i= -1) (hr : ∀ i x, x ∉ T → r i x = 0)
    (hf : ∀ i x, h x = r i x + q i*r i (x-s i))
    (hd : ∀ x : ℤ, (x:ℝ)*h x = A*h x + U*h (x-1) + V*h (x+1) -
        ∑ i, (s i:ℝ)*q i^2*r i (x-s i-s i)) :
    |A| + |U| + |V| ≤ 3000*e := by
  have hu (x : ℤ) : |h x| ≤ H := by
    by_cases hx : x = 0
    · rw [hx,h₀]
    exact (hh x hx).trans (by nlinarith)
  apply three_sites hp he (by linarith) h₀ hh
  intro x
  rw [hd,sub_sub_cancel]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, q i ^ 2 * (2*H) := by
      apply sum_le_sum
      intro i hi
      have hsq := (single_le_sum (f := fun i => q i ^ 2)
        (fun _ _ => sq_nonneg _) hi).trans hq
      have hb : |q i| ≤ 1/2 := by rw [abs_le]; constructor <;> nlinarith
      have hsi : |(s i:ℝ)| = 1 := by rcases hs i with h | h <;> norm_num [h]
      rw [abs_mul,abs_mul,hsi,one_mul,abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_left (removed_bound (hr i) hp hb (hf i) hu _) (sq_nonneg _)
    _ ≤ _ := by rw [← sum_mul]; nlinarith

end SharpImpulseThresholdRealTwoTapConvolution
