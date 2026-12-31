/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.Definitions
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Discrete block averages in the endpoint regime
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset

variable {S : Finset ℕ} {L d k : ℕ}

/-- Each sample owns a disjoint forward block of length equal to the spacing. -/
theorem block_sum (hs : sites L d k S) (f : ℕ → ℝ) {E : ℝ}
    (hE : (∑ i ∈ range (L+d), f i ^ 2) ≤ E) :
    (∑ j ∈ S, ∑ i ∈ range d, |f (j+i)|) ≤ Real.sqrt (k * (d : ℝ) * E) := by
  let T := S ×ˢ range d
  let g := fun z : ℕ × ℕ => z.1 + z.2
  have hin : Set.InjOn g T := by
    rintro ⟨j,i⟩ hj ⟨l,r⟩ hl he
    obtain ⟨hj,hi⟩ := mem_product.mp hj
    obtain ⟨hl,hr⟩ := mem_product.mp hl
    have hi' := mem_range.mp hi
    have hr' := mem_range.mp hr
    change j+i = l+r at he
    have hjl : j = l := by
      by_contra hn
      have h := hs.2.2 j hj l hl hn
      unfold Nat.dist at h
      omega
    exact Prod.ext hjl (show i = r by omega)
  have hsub : T.image g ⊆ range (L+d) := by
    intro i hi
    obtain ⟨⟨j,r⟩,hj,rfl⟩ := mem_image.mp hi
    obtain ⟨hj,hr⟩ := mem_product.mp hj
    have hj' := mem_range.mp (hs.1 hj)
    have hr' := mem_range.mp hr
    change j+r ∈ range (L+d)
    exact mem_range.mpr (by omega)
  have hu := (sum_le_sum_of_subset_of_nonneg hsub
    (fun i _ _ => sq_nonneg (f i))).trans hE
  rw [sum_image hin] at hu
  have he := sq_sum_le_card_mul_sum_sq (s := T) (f := fun z => |f (g z)|)
  simp only [sq_abs] at he
  have h := he.trans (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _))
  rw [show T.card = k*d by simp [T,hs.2.1], Nat.cast_mul, sum_product] at h
  exact Real.le_sqrt_of_sq_le h

/-- Telescoping inside a single block controls the cost of replacing its first entry. -/
theorem block_variation (b : ℕ → ℝ) (j d : ℕ) :
    d * |b j| ≤ (∑ i ∈ range d, |b (j+i)|) +
      d * ∑ i ∈ range d, |b (j+i+1) - b (j+i)| := by
  have h (r : ℕ) : |b j| ≤ |b (j+r)| + ∑ i ∈ range r, |b (j+i+1) - b (j+i)| := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [sum_range_succ, ← Nat.add_assoc]
      have ht := abs_add_le (b (j+r+1)) (b (j+r) - b (j+r+1))
      rw [add_sub_cancel, abs_sub_comm] at ht
      linarith
  have he (r : ℕ) (hr : r ∈ range d) : |b j| ≤ |b (j+r)| +
      ∑ i ∈ range d, |b (j+i+1) - b (j+i)| :=
    (h r).trans (add_le_add_right (sum_le_sum_of_subset_of_nonneg
      (range_mono (mem_range.mp hr).le) (fun _ _ _ => abs_nonneg _)) _)
  simpa only [sum_const, card_range, nsmul_eq_mul, sum_add_distrib] using sum_le_sum he

/-- The finite estimate in (16) with the squared first-difference energy explicit. -/
theorem endpoint_bound (hs : sites L d k S) (hd : 0 < d) (b : ℕ → ℝ) {E : ℝ}
    (hb : (∑ i ∈ range (L+d), b i ^ 2) ≤ 1)
    (he : (∑ i ∈ range (L+d), (b (i+1) - b i) ^ 2) ≤ E) :
    (∑ j ∈ S, |b j|) ≤ Real.sqrt (k / (d : ℝ)) + Real.sqrt (k * (d : ℝ) * E) := by
  have hd' : 0 < (d : ℝ) := by positivity
  have h₁ := block_sum hs b hb
  have h₂ := block_sum hs (fun i => b (i+1) - b i) he
  have h := sum_le_sum (s := S) (fun j _ => block_variation b j d)
  rw [← mul_sum, sum_add_distrib, ← mul_sum] at h
  have eq : Real.sqrt (k * (d : ℝ) * 1) = d * Real.sqrt (k / (d : ℝ)) := by
    calc
      _ = Real.sqrt ((d:ℝ)^2 * (k / (d:ℝ))) := by congr 1; field_simp
      _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hd'.le]
  rw [eq] at h₁
  apply le_of_mul_le_mul_left _ hd'
  linarith only [h, h₁, mul_le_mul_of_nonneg_left h₂ hd'.le]

end SharpImpulseThresholdRealTwoTapConvolution
