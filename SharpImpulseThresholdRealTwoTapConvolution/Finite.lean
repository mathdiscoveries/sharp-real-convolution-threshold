/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.Gain
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Data.Nat.ModEq

/-!
# An explicit all-gap witness from a residue class of a binomial row
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset

/-- The central binomial recurrence supplies the decay needed for the residue-class test. -/
theorem central_decay (n : ℕ) : (n + 1) * n.centralBinom ^ 2 ≤ 16 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (n + 1) ^ 2 by positivity)
    calc
      _ = (n + 2) * ((n + 1) * (n + 1).centralBinom) ^ 2 := by ring
      _ = ((n + 2) * (2 * (2 * n + 1)) ^ 2) * n.centralBinom ^ 2 := by
        rw [Nat.succ_mul_centralBinom_succ]
        ring
      _ ≤ (16 * (n + 1) ^ 3) * n.centralBinom ^ 2 := by
        apply Nat.mul_le_mul_right
        nlinarith
      _ = (n + 1) ^ 2 * ((n + 1) * n.centralBinom ^ 2 * 16) := by ring
      _ ≤ _ := by rw [pow_succ (16 : ℕ)]; gcongr

/-- Squared coefficient energy is too small for all residue classes to lose simultaneously. -/
theorem binomial_energy (d n : ℕ) (hn : d ^ 4 ≤ n) :
    d ^ 2 * (∑ i ∈ range (n + 1), n.choose i ^ 2) < (2 ^ n) ^ 2 := by
  rw [Nat.sum_range_choose_sq, ← Nat.centralBinom_eq_two_mul_choose]
  have h : (d ^ 2 * n.centralBinom) ^ 2 < ((2 ^ n) ^ 2) ^ 2 := by
    calc
      _ = d ^ 4 * n.centralBinom ^ 2 := by ring
      _ < (n + 1) * n.centralBinom ^ 2 := by
        exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_of_le hn)
          (pow_pos (Nat.centralBinom_pos n) _)
      _ ≤ 16 ^ n := central_decay n
      _ = _ := by rw [pow_right_comm (2 : ℕ) n 2, pow_right_comm (2 ^ 2 : ℕ) n 2]; rfl
  exact lt_of_not_ge fun he => h.not_ge (Nat.pow_le_pow_left he 2)

/-- Pigeonhole the coefficient mass. Each fiber automatically has the desired separation. -/
theorem residue_support (d n : ℕ) (hd : 0 < d) :
    ∃ S : Finset ℕ, sites n d S.card S ∧ 2 ^ n ≤ d * ∑ i ∈ S, n.choose i := by
  have hs := sum_fiberwise_of_maps_to (s := range (n + 1)) (t := range d)
    (g := fun i => i % d) (fun i _ => mem_range.mpr (Nat.mod_lt i hd)) (n.choose)
  rw [Nat.sum_range_choose] at hs
  have hle : (∑ _j ∈ range d, 2 ^ n) ≤
      ∑ j ∈ range d, d * ∑ i ∈ range (n + 1) with i % d = j, n.choose i := by
    rw [← mul_sum, hs, sum_const, card_range, smul_eq_mul]
  obtain ⟨j, _, hj⟩ := exists_le_of_sum_le (nonempty_range_iff.mpr hd.ne') hle
  refine ⟨_, ⟨filter_subset _ _, rfl, ?_⟩, hj⟩
  intro i hi k hk hne
  have he : i ≡ k [MOD d] := (mem_filter.mp hi).2.trans (mem_filter.mp hk).2.symm
  rcases hne.lt_or_gt with h | h
  · rw [Nat.dist_eq_sub_of_le h.le]
    exact Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' h.le).mp he)
  · rw [Nat.dist_eq_sub_of_le_right h.le]
    exact Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' h.le).mp he.symm)

/-- No empty or singleton support can give a strict coefficient win. -/
theorem win_card {I S : Finset ℕ} (hs : S ⊆ I) (f : ℕ → ℕ)
    (hw : (∑ i ∈ I, f i ^ 2) < (∑ i ∈ S, f i) ^ 2) : 2 ≤ S.card := by
  by_contra h
  have he : S.card = 0 ∨ S.card = 1 := by omega
  rcases he with h0 | h1
  · simp [card_eq_zero.mp h0] at hw
  · obtain ⟨i, rfl⟩ := card_eq_one.mp h1
    rw [sum_singleton] at hw
    exact hw.not_ge (single_le_sum (f := fun i => f i ^ 2) (fun _ _ => Nat.zero_le _)
      (hs (mem_singleton_self i)))

/-- Use only taps equal to one. The depth can be taken to be the fourth power of the gap. -/
theorem binomial_win (d : ℕ) (hd : 4 ≤ d) :
    ∃ S : Finset ℕ, sites (d ^ 4) d S.card S ∧ 2 ≤ S.card ∧
      ∀ A : Set ℝ, 1 ∈ A → 1 < gain A d S.card := by
  let n := d ^ 4
  have hd' : 0 < d := by omega
  obtain ⟨S, hs, hsum⟩ := residue_support d n hd'
  have he := (binomial_energy d n le_rfl).trans_le (Nat.pow_le_pow_left hsum 2)
  rw [mul_pow d] at he
  have hw := lt_of_mul_lt_mul_left' he
  have hc := win_card hs.1 n.choose hw
  refine ⟨S, hs, hc, fun A hA => (strict_win_iff A d _ hd hc).mpr ?_⟩
  refine ⟨n, fun _ => 1, fun _ => 1, S, pow_pos hd' 4, fun _ => ⟨hA, hA⟩, hs, ?_⟩
  simp [response, coeff_one_add_X_pow]
  exact_mod_cast hw

/-- At every gap from four onwards, each alphabet has a least winning count. -/
theorem thresholds_finite (d : ℕ) (hd : 4 ≤ d) :
    IsLeast {k : ℕ | 2 ≤ k ∧ 1 < gain Set.univ d k} (threshold Set.univ d) ∧
    IsLeast {k : ℕ | 2 ≤ k ∧ 1 < gain ternary d k} (threshold ternary d) := by
  obtain ⟨S, _, hc, hw⟩ := binomial_win d hd
  have aux (A : Set ℝ) (hA : 1 ∈ A) :
      IsLeast {k : ℕ | 2 ≤ k ∧ 1 < gain A d k} (threshold A d) :=
    ⟨Nat.sInf_mem ⟨S.card, hc, hw A hA⟩, fun _ hk => Nat.sInf_le hk⟩
  exact ⟨aux Set.univ trivial, aux ternary (by simp [ternary])⟩

end SharpImpulseThresholdRealTwoTapConvolution
