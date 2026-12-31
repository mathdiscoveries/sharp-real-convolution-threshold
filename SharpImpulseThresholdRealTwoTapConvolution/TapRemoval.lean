/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.CenteredRow
public import Mathlib.Data.Int.Interval

/-!
# The two dominant-tap choices and their signed coefficient recurrence
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset
open scoped Real


theorem ratio_tilt {a b : ℝ} (h : |b| ≤ |a|) (ha : a^2+b^2 ≠ 0) :
    a ≠ 0 ∧ (b/a)^2 ≤ (2*a*b/(a^2+b^2))^2 := by
  have hn : a ≠ 0 := by
    intro he
    rw [he,abs_zero] at h
    simp [he,abs_nonpos_iff.mp h] at ha
  refine ⟨hn,?_⟩
  have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs,sq_abs] at hh
  rw [div_pow,div_pow,div_le_div_iff₀ (by positivity) (by positivity)]
  have hx := pow_le_pow_left₀ (show 0 ≤ a^2+b^2 by positivity)
    (show a^2+b^2 ≤ 2*a^2 by linarith) 2
  linarith only [mul_le_mul_of_nonneg_left hx (sq_nonneg b)]

/-- Remove a single tap, incorporating its delay in the row of the remaining factors. -/
theorem remove_one {a b : ℝ} {h g : ℤ → ℝ} {T : Finset ℤ}
    (hab : a^2+b^2 ≠ 0) (he : ∀ x, h x = a*g x+b*g (x-1))
    (hs : ∀ x ∉ T, g x = 0 ∧ g (x-1) = 0) :
    ∃ (q : ℝ) (s : ℤ) (r : ℤ → ℝ) (A U V : ℝ),
      q^2 ≤ (2*a*b/(a^2+b^2))^2 ∧ (s=1 ∨ s= -1) ∧
      (∀ x ∉ T, r x = 0) ∧ (∀ x, h x = r x + q*r (x-s)) ∧
      ∀ x, b*g (x-1) = A*h x + U*h (x-1) + V*h (x+1) -
        (s:ℝ) * q^2 * r (x-s-s) := by
  rcases le_total |b| |a| with h' | h'
  · obtain ⟨ha,hq⟩ := ratio_tilt h' hab
    refine ⟨b/a,1,fun x => a*g x,0,b/a,0,hq,Or.inl rfl,fun x hx => ?_,
      fun x => ?_,fun x => ?_⟩
    · simp only [(hs x hx).1,mul_zero]
    · rw [he]
      field_simp
    · simp only [Int.cast_one, zero_mul, zero_add, add_zero, one_mul,he]
      field_simp
      ring
  · obtain ⟨hb,hq⟩ := ratio_tilt h' (by rwa [add_comm])
    rw [add_comm (b^2),mul_right_comm 2 b a] at hq
    refine ⟨a/b,-1,fun x => b*g (x-1),1,0,-(a/b),hq,Or.inr rfl,fun x hx => ?_,
      fun x => ?_,fun x => ?_⟩
    · simp only [(hs x hx).2,mul_zero]
    · simp only [he,show x- -1-1 = x by omega]
      field_simp
      ring
    · simp only [Int.cast_neg,Int.cast_one,he,sub_neg_eq_add,add_sub_cancel_right]
      field_simp
      ring

/-- The signed delay and the first-order terms are grouped before the residual
is bounded in absolute value. -/
theorem centered_recurrence {n c : ℕ} {a b : Fin n → ℝ} (hc : c ≤ n)
    (hab : ∀ i, a i^2 + b i^2 ≠ 0) :
    let h := row c (response a b)
    ∃ (T : Finset ℤ) (q : Fin n → ℝ) (s : Fin n → ℤ)
        (r : Fin n → ℤ → ℝ) (A U V : ℝ),
      (∀ x ∉ T, h x = 0) ∧
      (∑ i, q i^2) ≤ ∑ i, (2*a i*b i/(a i^2+b i^2))^2 ∧
      (∀ i, s i=1 ∨ s i= -1) ∧ (∀ i x, x ∉ T → r i x = 0) ∧
      (∀ i x, h x = r i x + q i*r i (x-s i)) ∧
      ∀ x : ℤ, (x:ℝ)*h x = A*h x + U*h (x-1) + V*h (x+1) -
        ∑ i, (s i:ℝ)*q i^2*r i (x-s i-s i) := by
  intro h
  let T := Finset.Icc (-(n:ℤ)) ((n:ℤ)+1)
  obtain ⟨P,hP,he,hd⟩ := row_euler a b c
  have hT (x : ℤ) (hx : x ∉ T) :
      x ∉ Set.Icc (-(n:ℤ)) n ∧ x-1 ∉ Set.Icc (-(n:ℤ)) n := by
    simp only [T,Finset.mem_Icc] at hx
    simp only [Set.mem_Icc]
    omega
  choose q s r A U V hq hs hr hf hg using fun i =>
    remove_one (T := T) (hab i) (he i) fun x hx =>
      ⟨row_support hc (hP i) (hT x hx).1,row_support hc (hP i) (hT x hx).2⟩
  refine ⟨T,q,s,r,(∑ i, A i)-c,∑ i, U i,∑ i, V i,
    fun x hx => row_support hc (response_degree a b) (hT x hx).1,
    sum_le_sum (fun i _ => hq i),hs,hr,hf,fun x => ?_⟩
  have hh := hd x
  simp_rw [hg,sum_sub_distrib,sum_add_distrib,← sum_mul] at hh
  unfold h
  linarith only [hh]

end SharpImpulseThresholdRealTwoTapConvolution
