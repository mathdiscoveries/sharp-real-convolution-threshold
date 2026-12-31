/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.WeightedRow
public import SharpImpulseThresholdRealTwoTapConvolution.Dominant

/-!
# Exponential localization around any sufficiently dominant coefficient
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset
open scoped Real


variable {n : ℕ} {T : Finset ℤ} {q : Fin n → ℝ} {s : Fin n → ℤ}
  {r : Fin n → ℤ → ℝ} {h : ℤ → ℝ} {A U V R e : ℝ}

theorem mass_residual (hR : 1 ≤ R) (_he : 0 < e) (he' : e * R^2 ≤ 1/10000)
    (hq : (∑ i, q i^2) ≤ 400*e)
    (hs : ∀ i, s i=1 ∨ s i= -1) (hr : ∀ i x, x ∉ T → r i x = 0)
    (hf : ∀ i x, h x = r i x + q i*r i (x-s i)) :
    (∑ x ∈ T, R ^ x.natAbs * |∑ i, (s i:ℝ)*q i^2*r i (x-s i-s i)|) ≤
      800*e*R^2*rowMass T R h := by
  have hp : 0 < R := by linarith
  have hm := mass_nn hR T h
  have hb (i : Fin n) : |q i| * R ≤ 1/2 := by
    have h₁ := (single_le_sum (s := univ) (f := fun i => q i ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ i)).trans hq
    have h₂ := mul_le_mul_of_nonneg_right h₁ (sq_nonneg R)
    apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow,sq_abs]
    linarith
  calc
    _ ≤ ∑ x ∈ T, ∑ i, q i^2 * (R ^ x.natAbs * |r i (x-s i-s i)|) := by
      refine sum_le_sum fun x _ => ?_
      apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)).trans
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      have hsi : |(s i:ℝ)| = 1 := by rcases hs i with h | h <;> norm_num [h]
      rw [abs_mul,abs_mul,hsi,one_mul,abs_of_nonneg (sq_nonneg _),mul_left_comm]
    _ ≤ ∑ i, q i^2 * (R^2 * (2 * rowMass T R h)) := by
      rw [sum_comm]
      refine sum_le_sum fun i _ => ?_
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      have hsi : (s i).natAbs = 1 := by rcases hs i with z | z <;> simp [z]
      have hs' : (s i + s i).natAbs = 2 := by rcases hs i with z | z <;> rw [z] <;> decide
      have hu := mass_shift hR (hr i) (s i + s i)
      simp_rw [hs',← sub_sub] at hu
      exact hu.trans (mul_le_mul_of_nonneg_left (mass_remove hR hsi (hr i) (hb i) (hf i))
        (sq_nonneg _))
    _ ≤ _ := by
      rw [← sum_mul]
      linarith only [mul_le_mul_of_nonneg_right hq (mul_nonneg (sq_nonneg R) hm)]

theorem mass_bound (hR : 1 ≤ R) (he : 0 < e) (he' : e * R^2 ≤ 1/10000)
    (hT : ∀ x ∉ T, h x = 0)
    (hq : (∑ i, q i^2) ≤ 400*e)
    (hs : ∀ i, s i=1 ∨ s i= -1) (hr : ∀ i x, x ∉ T → r i x = 0)
    (hf : ∀ i x, h x = r i x + q i*r i (x-s i))
    (hd : ∀ x : ℤ, (x:ℝ)*h x = A*h x + U*h (x-1) + V*h (x+1) -
        ∑ i, (s i:ℝ)*q i^2*r i (x-s i-s i))
    (ha : |A| + |U| + |V| ≤ 3000*e) :
    rowMass T R h ≤ 2*|h 0| := by
  have hp : 0 < R := by linarith
  let m := rowMass T R h
  let g := fun x : ℤ => ∑ i, (s i:ℝ)*q i^2*r i (x-s i-s i)
  have hg := mass_residual hR he he' hq hs hr hf
  have hu (x : ℤ) (_ : x ∈ T) : R ^ x.natAbs * |(x:ℝ)*h x| ≤
      |A| * (R ^ x.natAbs * |h x|) + |U| * (R ^ x.natAbs * |h (x-1)|) +
      |V| * (R ^ x.natAbs * |h (x+1)|) + R ^ x.natAbs * |g x| := by
    have hw : |(x:ℝ)*h x| ≤ |A| * |h x| + |U| * |h (x-1)| + |V| * |h (x+1)| + |g x| := by
      rw [hd,← abs_mul,← abs_mul,← abs_mul]
      exact (abs_sub _ _).trans (add_le_add_left ((abs_add_le _ _).trans
        (add_le_add_left (abs_add_le _ _) _)) _)
    linarith only [mul_le_mul_of_nonneg_left hw (show 0 ≤ R ^ x.natAbs by positivity)]
  have hb := sum_le_sum hu
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at hb
  have h₁ := mass_shift hR hT 1
  have h₂ := mass_shift hR hT (-1)
  simp only [Int.natAbs_one,pow_one] at h₁
  simp only [Int.natAbs_neg,Int.natAbs_one,pow_one,sub_neg_eq_add] at h₂
  have hm : 0 ≤ m := mass_nn hR T h
  have hw : |A| + |U| * R + |V| * R + 800*e*R^2 ≤ 1/2 := by
    have hrr : R ≤ R^2 := by nlinarith
    linarith only [he', mul_le_mul_of_nonneg_right ha (sq_nonneg R),
      mul_le_mul_of_nonneg_left hrr (abs_nonneg U),mul_le_mul_of_nonneg_left hrr (abs_nonneg V),
      mul_le_mul_of_nonneg_left (hR.trans hrr) (abs_nonneg A)]
  have hw' := mul_le_mul_of_nonneg_right hw hm
  have hn := mass_derivative hR hT
  have hu' := mul_le_mul_of_nonneg_left h₁ (abs_nonneg U)
  have hv' := mul_le_mul_of_nonneg_left h₂ (abs_nonneg V)
  unfold m at hw'
  unfold g at hb
  unfold rowMass at *
  linarith only [hb,hg,hn,hu',hv',hw']

end SharpImpulseThresholdRealTwoTapConvolution
