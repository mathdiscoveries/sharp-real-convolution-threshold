/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.Definitions
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Optimal scale and signs for a fixed response and support
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset

/-- Separate the constant cost of the target before optimizing the quadratic in the scale. -/
theorem expand_gain {L d k : ℕ} {S : Finset ℕ} (hs : sites L d k S)
    (h σ : ℕ → ℝ) (c : ℝ) (hσ : ∀ j ∈ S, σ j = -1 ∨ σ j = 1) :
    (k : ℝ) - ∑ j ∈ range (L + 1), (c * h j - if j ∈ S then σ j else 0) ^ 2 =
      2 * c * (∑ j ∈ S, h j * σ j) - c ^ 2 * ∑ j ∈ range (L + 1), h j ^ 2 := by
  have he (j : ℕ) :
      (c * h j - if j ∈ S then σ j else 0) ^ 2 =
      c ^ 2 * h j ^ 2 - 2 * c * (if j ∈ S then h j * σ j else 0) +
        (if j ∈ S then (1 : ℝ) else 0) := by
    by_cases hj : j ∈ S
    · rcases hσ j hj with h' | h' <;> simp only [ite_eq_left hj, h'] <;> ring
    · simp [hj, mul_pow]
  simp_rw [he]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, sum_ite_mem,
    sum_ite_mem, inter_eq_right.mpr hs.1, sum_const, hs.2.1, nsmul_eq_mul]
  ring

/-- A vanishing energy forces every selected coefficient to vanish. -/
theorem sum_abs_zero {I S : Finset ℕ} (hS : S ⊆ I) (h : ℕ → ℝ)
    (hz : ∑ j ∈ I, h j ^ 2 = 0) : ∑ j ∈ S, |h j| = 0 := by
  apply sum_eq_zero
  intro j hj
  have hj' := single_le_sum (f := fun i => h i ^ 2) (fun i _ => sq_nonneg _) (hS hj)
  rw [hz] at hj'
  exact abs_eq_zero.mpr (by nlinarith)

/-- Completion of the square gives an upper bound uniform in the chosen signs. -/
theorem scale_upper {I S : Finset ℕ} (hS : S ⊆ I) (h σ : ℕ → ℝ) (c : ℝ)
    (hσ : ∀ j ∈ S, σ j = -1 ∨ σ j = 1) :
    2 * c * (∑ j ∈ S, h j * σ j) - c ^ 2 * (∑ j ∈ I, h j ^ 2) ≤
      (∑ j ∈ S, |h j|) ^ 2 / (∑ j ∈ I, h j ^ 2) := by
  have hdot : |∑ j ∈ S, h j * σ j| ≤ ∑ j ∈ S, |h j| := by
    refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl ?_))
    intro i hi
    rcases hσ i hi with e | e <;> simp [e]
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hdot 2
  rw [sq_abs] at hsq
  rcases (sum_nonneg (s := I) fun i _ => sq_nonneg (h i)).eq_or_lt with he | he
  · rw [sum_abs_zero hS h he.symm] at hdot
    rw [abs_nonpos_iff.mp hdot, ← he]
    simp
  · apply (le_div_iff₀ he).mpr
    nlinarith only [hsq, sq_nonneg ((∑ j ∈ S, h j * σ j) - c * ∑ j ∈ I, h j ^ 2)]

/-- Evaluate the actual loss with matching signs at the optimal scale, also for zero energy. -/
theorem optimal_scale {L d k : ℕ} {S : Finset ℕ} (hs : sites L d k S) (h : ℕ → ℝ) :
    ∃ (c : ℝ) (σ : ℕ → ℝ), (∀ j ∈ S, σ j = -1 ∨ σ j = 1) ∧
      (k : ℝ) - ∑ j ∈ range (L + 1), (c * h j - if j ∈ S then σ j else 0) ^ 2 =
        (∑ j ∈ S, |h j|) ^ 2 / (∑ j ∈ range (L + 1), h j ^ 2) := by
  let σ : ℕ → ℝ := fun j => if h j < 0 then -1 else 1
  have hσ : ∀ j ∈ S, σ j = -1 ∨ σ j = 1 := by
    intro j _
    unfold σ
    split <;> simp
  have hdot (j : ℕ) : h j * σ j = |h j| := by
    unfold σ
    split
    · next hj => simp [abs_of_neg hj]
    · next hj => simp [abs_of_nonneg (le_of_not_gt hj)]
  refine ⟨(∑ j ∈ S, |h j|) / (∑ j ∈ range (L + 1), h j ^ 2), σ, hσ, ?_⟩
  rw [expand_gain hs _ _ _ hσ]
  simp_rw [hdot]
  by_cases hz : (∑ j ∈ range (L + 1), h j ^ 2) = 0
  · simp [hz]
  field_simp
  ring

/-- The coefficient formula supplies lower bounds on the original supremum. -/
theorem projection_le_gain {A : Set ℝ} {L d k : ℕ} {a b : Fin L → ℝ} {S : Finset ℕ}
    (hL : 1 ≤ L) (hab : ∀ i, a i ∈ A ∧ b i ∈ A) (hs : sites L d k S) :
    (∑ j ∈ S, |(response a b).coeff j|) ^ 2 /
      (∑ j ∈ range (L + 1), (response a b).coeff j ^ 2) ≤ gain A d k := by
  obtain ⟨c, σ, hσ, he⟩ := optimal_scale hs (response a b).coeff
  apply le_csSup
  · refine ⟨k, ?_⟩
    rintro v ⟨L', a', b', c', S', σ', _, _, _, _, rfl⟩
    exact sub_le_self _ (sum_nonneg fun _ _ => sq_nonneg _)
  · exact ⟨L, a, b, c, S, σ, hL, hab, hs, hσ, he.symm⟩

/-- Extract a finite witness to a strict lower bound on the gain. -/
theorem lt_gain_iff (A : Set ℝ) (d k : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    r < gain A d k ↔
      ∃ (L : ℕ) (a b : Fin L → ℝ) (S : Finset ℕ),
        1 ≤ L ∧ (∀ i, a i ∈ A ∧ b i ∈ A) ∧ sites L d k S ∧
        r * (∑ j ∈ range (L + 1), (response a b).coeff j ^ 2) <
          (∑ j ∈ S, |(response a b).coeff j|) ^ 2 := by
  constructor
  · intro h
    unfold gain at h
    generalize hx : {v : ℝ | _} = V at h
    have hn : V.Nonempty := by
      by_contra hn
      rw [Set.not_nonempty_iff_eq_empty.mp hn, Real.sSup_empty] at h
      exact hr.not_gt h
    obtain ⟨v, hv, hv'⟩ := exists_lt_of_lt_csSup hn h
    rw [← hx] at hv
    obtain ⟨L, a, b, c, S, σ, hL, hab, hs, hσ, rfl⟩ := hv
    rw [expand_gain hs _ _ _ hσ] at hv'
    have hi := hv'.trans_le (scale_upper hs.1 _ _ _ hσ)
    refine ⟨L, a, b, S, hL, hab, hs, (lt_div_iff₀ ?_).mp hi⟩
    exact lt_of_le_of_ne (sum_nonneg fun _ _ => sq_nonneg _) fun hz => by
      rw [← hz, div_zero] at hi
      exact hr.not_gt hi
  · rintro ⟨L, a, b, S, hL, hab, hs, hw⟩
    refine lt_of_lt_of_le ((lt_div_iff₀ ?_).mpr hw) (projection_le_gain hL hab hs)
    exact lt_of_le_of_ne (sum_nonneg fun _ _ => sq_nonneg _) fun hz => by
      rw [sum_abs_zero hs.1 _ hz.symm, ← hz] at hw
      simp at hw

/-- Optimizing the signs and real scale gives the coefficient criterion for beating a
single delay, for any tap alphabet at gaps at least four and counts at least two. -/
theorem strict_win_iff (A : Set ℝ) (d k : ℕ) (_hd : 4 ≤ d) (_hk : 2 ≤ k) :
    1 < gain A d k ↔
      ∃ (L : ℕ) (a b : Fin L → ℝ) (S : Finset ℕ),
        1 ≤ L ∧ (∀ i, a i ∈ A ∧ b i ∈ A) ∧ sites L d k S ∧
        (∑ j ∈ Finset.range (L + 1), ((response a b).coeff j) ^ 2) <
          (∑ j ∈ S, |(response a b).coeff j|) ^ 2 := by
  simpa only [one_mul] using lt_gain_iff A d k zero_le_one

end SharpImpulseThresholdRealTwoTapConvolution
