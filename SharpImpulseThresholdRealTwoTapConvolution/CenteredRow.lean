/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.Padding
public import Mathlib.Algebra.Polynomial.Derivative

/-!
# Zero-extended coefficient rows and the Euler derivative
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset
open scoped Real


/-- View a polynomial as a row on the integers with the origin at site c. -/
def row (c : ℕ) (p : ℝ[X]) (x : ℤ) : ℝ :=
  if 0 ≤ x + (c:ℤ) then p.coeff (x+c).toNat else 0

variable {c : ℕ} {p : ℝ[X]} {x : ℤ}

theorem row_at (p : ℝ[X]) (c i : ℕ) : row c p ((i:ℤ)-c) = p.coeff i := by
  simp [row]

theorem row_zero (p : ℝ[X]) (c : ℕ) : row c p 0 = p.coeff c := by simp [row]

theorem row_support {N : ℕ} (hc' : c ≤ N)
    (hp : p.natDegree ≤ N) (h : x ∉ Set.Icc (-(N:ℤ)) N) : row c p x = 0 := by
  simp only [Set.mem_Icc] at h
  unfold row
  split
  · exact coeff_eq_zero_of_natDegree_lt (by omega)
  · rfl

theorem row_X (p : ℝ[X]) (c : ℕ) (x : ℤ) : row c (p*X) x = row c p (x-1) := by
  unfold row
  split_ifs with h h'
  · rw [show (x+c).toNat = (x-1+c).toNat + 1 by omega,coeff_mul_X]
  · rw [show (x+c).toNat = 0 by omega,coeff_mul_X_zero]
  · omega
  · rfl

theorem row_factor (a b : ℝ) (p : ℝ[X]) (c : ℕ) (x : ℤ) :
    row c (p*(C a + C b * X)) x = a * row c p x + b * row c p (x-1) := by
  rw [mul_add,← mul_assoc,← row_X]
  unfold row
  simp only [coeff_add, coeff_mul_C, mul_right_comm _ (C b) X]
  split <;> simp [mul_comm]

theorem row_derivative (p : ℝ[X]) (c : ℕ) (x : ℤ) :
    row c (derivative p * X) x = ((x:ℝ)+c) * row c p x := by
  unfold row
  split
  · next h =>
    by_cases hz : x+(c:ℤ) = 0
    · rw [hz,Int.toNat_zero,coeff_mul_X_zero,show (x:ℝ)+c = 0 by exact_mod_cast hz,zero_mul]
    · have he : (x+(c:ℤ)).toNat = (x-1+c).toNat + 1 := by omega
      have hc : ((x-1+c).toNat:ℝ)+1 = (x:ℝ)+c := by
        exact_mod_cast (show ((x-1+c).toNat:ℤ)+1 = x+c by omega)
      rw [he,coeff_mul_X,coeff_derivative,hc,mul_comm]
  · simp

/-- Erasing one factor at a time gives the coefficient identity before the
dominant tap in each pair is chosen. -/
theorem row_euler {n : ℕ} (a b : Fin n → ℝ) (c : ℕ) :
    ∃ P : Fin n → ℝ[X],
      (∀ i, (P i).natDegree ≤ n) ∧
      (∀ i x, row c (response a b) x =
        a i * row c (P i) x + b i * row c (P i) (x-1)) ∧
      ∀ x : ℤ, ((x:ℝ)+c) * row c (response a b) x =
        ∑ i, b i * row c (P i) (x-1) := by
  let F := fun i => C (a i) + C (b i)*X
  let P := fun i => ∏ j ∈ univ.erase i, F j
  have h (i : Fin n) : response a b = P i * F i :=
    (prod_erase_mul _ F (mem_univ i)).symm
  refine ⟨P,?_,fun i x => ?_,fun x => ?_⟩
  · intro i
    apply (natDegree_prod_le _ _).trans
    calc
      _ ≤ ∑ _j ∈ (univ : Finset (Fin n)).erase i, (1:ℕ) := by
        apply sum_le_sum
        intro j _
        exact natDegree_add_le _ _ |>.trans
          (max_le (by simp) (natDegree_mul_le.trans (by simp)))
      _ ≤ n := by simp
  · rw [h]
    exact row_factor _ _ _ _ _
  · have he : derivative (response a b) * X = ∑ i, (P i*X)*C (b i) := by
      unfold response
      rw [derivative_prod_finset,sum_mul]
      apply sum_congr rfl
      intro i _
      simp [P,F,mul_right_comm]
    rw [← row_derivative,he]
    simp_rw [← row_X]
    unfold row
    split <;> simp [finsetSum_coeff,mul_comm]

end SharpImpulseThresholdRealTwoTapConvolution
