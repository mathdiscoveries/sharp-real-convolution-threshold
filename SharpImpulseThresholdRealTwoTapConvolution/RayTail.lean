/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.RaySum

/-!
# Two-sided summation outside a single central site
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset
open scoped Real


variable {S : Finset ℕ} {d k L : ℕ} {D W : ℝ}

theorem sites_real (hs : sites L d k S) {i j : ℕ} (hi : i ∈ S) (hj : j ∈ S) (hn : i ≠ j) :
    (d:ℝ) ≤ |(i:ℝ)-j| := by
  have h := hs.2.2 i hi j hj hn
  unfold Nat.dist at h
  rcases le_total i j with h' | h'
  · rw [abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr h')),neg_sub,← Nat.cast_sub h']
    exact Nat.cast_le.mpr (by omega)
  · rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h')),← Nat.cast_sub h']
    exact Nat.cast_le.mpr (by omega)

/-- The closest site may lie arbitrarily near the phase center. Remove the
open interval of radius half a gap before applying the one-sided bound. -/
theorem ray_tail (hd : 0 < D) (hw : 0 < W) (g : ℝ)
    (hk : S.card ≤ k) (hf : ∀ i ∈ S, D ≤ |(i:ℝ)-g|)
    (hs : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → D ≤ |(i:ℝ)-j|) :
    (∑ i ∈ S, D / (W+|(i:ℝ)-g|)) ≤ 4 * Real.log (1 + k*D/W) := by
  let f := fun i : ℕ => |(i:ℝ)-g|
  let P := fun i : ℕ => g ≤ (i:ℝ)
  have hp (i : ℕ) (hi : i ∈ S.filter P) : f i = i-g :=
    abs_of_nonneg (sub_nonneg.mpr (mem_filter.mp hi).2)
  have hn (i : ℕ) (hi : i ∈ S.filter (fun i => ¬ P i)) : f i = g-i := by
    have hl : (i:ℝ) ≤ g := (lt_of_not_ge (mem_filter.mp hi).2).le
    exact (abs_of_nonpos (sub_nonpos.mpr hl)).trans (neg_sub _ _)
  have ha := ray_sum_le hd hw ((card_filter_le S P).trans hk) f
    (fun i hi => hf i (mem_filter.mp hi).1) (by
      intro i hi j hj hij
      rw [hp i hi,hp j hj,sub_sub_sub_cancel_right]
      exact hs i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 hij)
  have hb := ray_sum_le hd hw ((card_filter_le S (fun i => ¬ P i)).trans hk) f
    (fun i hi => hf i (mem_filter.mp hi).1) (by
      intro i hi j hj hij
      rw [hn i hi,hn j hj,sub_sub_sub_cancel_left,abs_sub_comm]
      exact hs i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 hij)
  rw [← sum_filter_add_sum_filter_not (s := S) (p := P)]
  unfold f at ha hb
  linarith only [ha,hb]

theorem log_sqrt {x : ℝ} (hx : 0 ≤ x) : Real.log (1+x) ≤ 2 * Real.sqrt x := by
  have h : 1+x ≤ (1+Real.sqrt x)^2 := by
    nlinarith [Real.sq_sqrt hx,Real.sqrt_nonneg x]
  have he := Real.log_le_log (by positivity) h
  rw [Real.log_pow,Nat.cast_ofNat] at he
  linarith [Real.log_le_sub_one_of_pos (show 0 < 1+Real.sqrt x by positivity)]

theorem log_fourth {x : ℝ} (hx : 0 ≤ x) :
    Real.log (1+x) ≤ 4 * Real.sqrt (Real.sqrt x) := by
  have h : 1+x ≤ (1+Real.sqrt x)^2 := by
    nlinarith [Real.sq_sqrt hx,Real.sqrt_nonneg x]
  have he := Real.log_le_log (by positivity) h
  rw [Real.log_pow,Nat.cast_ofNat] at he
  linarith [log_sqrt (Real.sqrt_nonneg x)]

theorem sample_tail (hd : 0 < D) (hw : 0 < W) (g : ℝ)
    (hk : S.card ≤ k) (hf : ∀ i ∈ S, D ≤ |(i:ℝ)-g|)
    (hs : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → D ≤ |(i:ℝ)-j|)
    {A : ℝ} (ha : 0 ≤ A) (b : ℕ → ℝ)
    (hb : ∀ i ∈ S, |b i| * (W+|(i:ℝ)-g|) ≤ A * Real.sqrt W) :
    (∑ i ∈ S, |b i|) ≤ 4*A * (Real.sqrt W / D) * Real.log (1+k*D/W) := by
  have hu (i : ℕ) (hi : i ∈ S) : |b i| ≤
      (A * Real.sqrt W / D) * (D / (W+|(i:ℝ)-g|)) := by
    rw [div_mul_div_cancel₀ hd.ne']
    exact (le_div_iff₀ (by positivity)).mpr (hb i hi)
  have hh := sum_le_sum hu
  rw [← mul_sum] at hh
  exact hh.trans ((mul_le_mul_of_nonneg_left (ray_tail hd hw g hk hf hs)
    (show 0 ≤ A * Real.sqrt W / D by positivity)).trans_eq (by ring))

end SharpImpulseThresholdRealTwoTapConvolution
