/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.Gain
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Logarithmic bound for separated samples on one side of a frequency center
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset
open scoped Real


theorem log_step {u D : ℝ} (hd : 0 < D) (hu : D ≤ u) :
    D/u ≤ 2 * (Real.log (u+D) - Real.log u) := by
  have hp := hd.trans_le hu
  have ht := Real.log_le_sub_one_of_pos (show 0 < u/(u+D) by positivity)
  rw [Real.log_div hp.ne' (by positivity)] at ht
  have hw : D/u ≤ 2*(1-u/(u+D)) := by
    field_simp
    nlinarith
  linarith

/-- Remove the least point and move the lower endpoint by one spacing. -/
theorem ray_sum {D u : ℝ} (hd : 0 < D) (hu : D ≤ u)
    (S : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ i ∈ S, u ≤ f i)
    (hs : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → D ≤ |f i - f j|) :
    (∑ i ∈ S, D / f i) ≤ 2 * (Real.log (u + S.card*D) - Real.log u) := by
  induction S using Finset.strongInductionOn generalizing u with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h | h
    · simp [h]
    obtain ⟨i,hi,hmin⟩ := exists_min_image S f h
    have hf' (j : ℕ) (hj : j ∈ S.erase i) : u+D ≤ f j := by
      obtain ⟨hne,hj⟩ := mem_erase.mp hj
      have h₁ := hs j hj i hi hne
      rw [abs_of_nonneg (sub_nonneg.mpr (hmin j hj))] at h₁
      linarith [hf i hi]
    have hh := ih (S.erase i) (erase_ssubset hi) (by linarith : D ≤ u+D)
      hf' (fun j hj k hk => hs j (mem_of_mem_erase hj) k (mem_of_mem_erase hk))
    rw [← sum_erase_add _ _ hi,← card_erase_add_one hi,Nat.cast_add,Nat.cast_one,
      show u + (((S.erase i).card:ℝ) + 1)*D = (u+D) + (S.erase i).card*D by ring]
    linarith only [hh, (div_le_div_of_nonneg_left hd.le (hd.trans_le hu) (hf i hi)).trans
      (log_step hd hu)]

/-- This form allows a common count bound on the two sides. -/
theorem ray_sum_le {D W : ℝ} (hd : 0 < D) (hw : 0 < W)
    {S : Finset ℕ} {k : ℕ} (hk : S.card ≤ k)
    (f : ℕ → ℝ) (hf : ∀ i ∈ S, D ≤ f i)
    (hs : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → D ≤ |f i - f j|) :
    (∑ i ∈ S, D / (W+f i)) ≤ 2 * Real.log (1 + k*D/W) := by
  have hp : 0 < W+D := by positivity
  apply le_trans (ray_sum hd (by linarith : D ≤ W+D) S (fun i => W+f i)
    (fun i hi => by linarith [hf i hi])
    (fun i hi j hj hn => by rw [add_sub_add_left_eq_sub]; exact hs i hi j hj hn))
  rw [← Real.log_div (by positivity) hp.ne',add_div,div_self hp.ne']
  apply mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) _) (by norm_num)
  have h : (S.card:ℝ) ≤ k := by exact_mod_cast hk
  gcongr
  linarith

end SharpImpulseThresholdRealTwoTapConvolution
