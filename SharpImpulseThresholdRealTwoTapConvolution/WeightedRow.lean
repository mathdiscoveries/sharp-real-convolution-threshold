/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.Gain
public import Mathlib.Data.Int.Interval

/-!
# Weighted absolute sums of finitely supported rows
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset
open scoped Real


/-- Exponential weight centered on the distinguished coefficient. The finite
set of summation is chosen to contain the support of the row. -/
def rowMass (T : Finset ℤ) (R : ℝ) (h : ℤ → ℝ) :=
  ∑ x ∈ T, R ^ x.natAbs * |h x|

variable {T : Finset ℤ} {R : ℝ} {f g : ℤ → ℝ}

theorem mass_nn (hR : 1 ≤ R) (T : Finset ℤ) (f : ℤ → ℝ) : 0 ≤ rowMass T R f := by
  have h : 0 < R := by linarith
  exact sum_nonneg fun _ _ => by positivity

theorem mass_shift (hR : 1 ≤ R) (hf : ∀ x ∉ T, f x = 0) (s : ℤ) :
    (∑ x ∈ T, R ^ x.natAbs * |f (x-s)|) ≤ R ^ s.natAbs * rowMass T R f := by
  have h : 0 < R := by linarith
  let U := T.image (fun x => x-s)
  have hi : Set.InjOn (fun x => x-s) T := by intro i _ j _ he; dsimp at he; omega
  have he : rowMass U R f ≤ rowMass T R f := by
    unfold rowMass
    apply le_trans (b := ∑ x ∈ U ∪ T, R ^ x.natAbs * |f x|)
    · exact sum_le_sum_of_subset_of_nonneg subset_union_left fun _ _ _ => by positivity
    · exact (sum_subset subset_union_right (fun x _ hx => by simp [hf x hx])).symm.le
  apply le_trans _ (mul_le_mul_of_nonneg_left he (by positivity))
  unfold rowMass U
  rw [sum_image hi,mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_assoc,← pow_add]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hR (by omega)) (abs_nonneg _)

theorem mass_remove {s : ℤ} {q : ℝ} (hR : 1 ≤ R) (hs : s.natAbs = 1)
    (hg : ∀ x ∉ T, g x = 0) (hq : |q| * R ≤ 1/2)
    (he : ∀ x, f x = g x + q*g (x-s)) :
    rowMass T R g ≤ 2 * rowMass T R f := by
  have h : 0 < R := by linarith
  have hu (x : ℤ) (_ : x ∈ T) :
      R ^ x.natAbs * |g x| ≤ R ^ x.natAbs * |f x| +
        |q| * (R ^ x.natAbs * |g (x-s)|) := by
    have hw := abs_sub (f x) (q*g (x-s))
    rw [show f x - q*g (x-s) = g x by rw [he,add_sub_cancel_right],abs_mul] at hw
    linarith only [mul_le_mul_of_nonneg_left hw (show 0 ≤ R ^ x.natAbs by positivity)]
  have hb := sum_le_sum hu
  rw [sum_add_distrib,← mul_sum] at hb
  have hw := mass_shift hR hg s
  rw [hs,pow_one] at hw
  have hx := mul_le_mul_of_nonneg_left hw (abs_nonneg q)
  have hy := mul_le_mul_of_nonneg_right hq (mass_nn hR T g)
  unfold rowMass at *
  linarith only [hb,hx,hy]

/-- Away from the central index, the Euler derivative dominates the row. -/
theorem mass_derivative (hR : 1 ≤ R) (hf : ∀ x ∉ T, f x = 0) :
    rowMass T R f ≤ |f 0| + ∑ x ∈ T, R ^ x.natAbs * |(x:ℝ)*f x| := by
  have h : 0 < R := by linarith
  have ha (x : ℤ) (_ : x ∈ T) : R ^ x.natAbs * |f x| ≤
      (if x=0 then |f 0| else 0) + R ^ x.natAbs * |(x:ℝ)*f x| := by
    by_cases hx : x = 0
    · simp [hx]
    rw [ite_eq_right hx,zero_add,abs_mul]
    have hx' : 1 ≤ |(x:ℝ)| := by
      exact_mod_cast (show (1:ℤ) ≤ |x| from Int.add_one_le_iff.mpr (abs_pos.mpr hx))
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (abs_nonneg _) hx') (by positivity)
  have hu := sum_le_sum ha
  rw [sum_add_distrib,sum_ite_eq'] at hu
  split at hu
  · exact hu
  · next hn => simpa [rowMass,hf _ hn] using hu

end SharpImpulseThresholdRealTwoTapConvolution
