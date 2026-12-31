/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.Gain
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Tactic.NormNum

/-!
# Padding by constant factors and by additional target sites
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset

/-- Control the energy sum when the target range is enlarged. -/
theorem response_degree {L : ℕ} (a b : Fin L → ℝ) : (response a b).natDegree ≤ L := by
  refine (natDegree_prod_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin L, (1 : ℕ) := by
      refine sum_le_sum fun i _ => natDegree_add_le _ _ |>.trans (max_le ?_ ?_)
      · simp
      · exact (natDegree_mul_le.trans (by simp))
    _ = L := by simp

theorem energy_pad {L : ℕ} (a b : Fin L → ℝ) (d : ℕ) :
    (∑ j ∈ range (L + d + 1), (response a b).coeff j ^ 2) =
    ∑ j ∈ range (L + 1), (response a b).coeff j ^ 2 := by
  symm
  refine sum_subset (range_mono (by omega)) ?_
  intro i _ hi
  rw [coeff_eq_zero_of_natDegree_lt ((response_degree a b).trans_lt ?_)]
  · simp
  · simp only [mem_range] at hi
    omega

/-- Insert the next site after the old output range, keeping the filter polynomial. -/
theorem pad_sites {L d k : ℕ} {S : Finset ℕ} (hd : 0 < d) (hs : sites L d k S) :
    sites (L + d) d (k + 1) (insert (L + d) S) := by
  have hle (i : ℕ) (hi : i ∈ S) : i ≤ L := mem_range_succ_iff.mp (hs.1 hi)
  have hn : L + d ∉ S := fun h => (Nat.lt_add_of_pos_right hd).not_ge (hle _ h)
  refine ⟨insert_subset (mem_range_succ_iff.mpr le_rfl) (hs.1.trans (range_mono (by omega))),
    by rw [card_insert_of_notMem hn, hs.2.1], ?_⟩
  intro i hi j hj hne
  rcases mem_insert.mp hi with rfl | hi <;> rcases mem_insert.mp hj with rfl | hj
  · contradiction
  · have := hle j hj
    unfold Nat.dist
    omega
  · have := hle i hi
    unfold Nat.dist
    omega
  · exact hs.2.2 i hi j hj hne

theorem pad_response {A : Set ℝ} (h0 : 0 ∈ A) (h1 : 1 ∈ A) {L : ℕ}
    {a b : Fin L → ℝ} (hab : ∀ i, a i ∈ A ∧ b i ∈ A) (d : ℕ) :
    ∃ a' b' : Fin (L + d) → ℝ, (∀ i, a' i ∈ A ∧ b' i ∈ A) ∧
      response a' b' = response a b := by
  refine ⟨Fin.addCases (motive := fun _ => ℝ) a (fun _ => 1),
    Fin.addCases (motive := fun _ => ℝ) b (fun _ => 0), ?_, ?_⟩
  · intro i
    induction i using Fin.addCases with
    | left j => simpa using hab j
    | right j => simpa using And.intro h1 h0
  · unfold response
    rw [Fin.prod_univ_add]
    simp

/-- Extend a witness before passing to the supremum. -/
theorem pad_gain {A : Set ℝ} (h0 : 0 ∈ A) (h1 : 1 ∈ A) {d : ℕ} (hd : 0 < d)
    (k : ℕ) {r : ℝ} (hr : 0 ≤ r) (hw : r < gain A d k) : r < gain A d (k + 1) := by
  obtain ⟨L, a, b, S, hL, hab, hs, he⟩ := (lt_gain_iff A d k hr).mp hw
  obtain ⟨a', b', hab', hp⟩ := pad_response h0 h1 hab d
  apply (lt_gain_iff A d (k + 1) hr).mpr
  refine ⟨L + d, a', b', _, by omega, hab', pad_sites hd hs, ?_⟩
  rw [hp, energy_pad]
  exact he.trans_le (pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _)
    (sum_le_sum_of_subset_of_nonneg (subset_insert _ _) (fun _ _ _ => abs_nonneg _)) _)

theorem gain_nonneg (A : Set ℝ) (d k : ℕ) : 0 ≤ gain A d k := by
  unfold gain
  generalize hx : {v : ℝ | _} = V
  by_cases h : V.Nonempty ∧ BddAbove V
  · apply le_csSup h.2
    obtain ⟨v, hv⟩ := h.1
    rw [← hx] at hv ⊢
    obtain ⟨L, a, b, c, S, σ, hL, hab, hs, hσ, _⟩ := hv
    exact ⟨L, a, b, 0, S, σ, hL, hab, hs, hσ, by rw [expand_gain hs _ _ _ hσ]; ring⟩
  · simp [Real.sSup_def, h]

theorem gain_mono {A : Set ℝ} (h0 : 0 ∈ A) (h1 : 1 ∈ A) {d : ℕ} (hd : 0 < d) :
    Monotone (gain A d) := by
  apply monotone_nat_of_le_succ
  intro k
  exact le_of_not_gt fun h => (lt_irrefl _ (pad_gain h0 h1 hd k (gain_nonneg _ _ _) h))

/-- One delay gives the baseline at all positive site counts. -/
theorem delay_gain {A : Set ℝ} (h0 : 0 ∈ A) (h1 : 1 ∈ A) {d k : ℕ}
    (hd : 0 < d) (hk : 1 ≤ k) : 1 ≤ gain A d k := by
  refine le_trans ?_ (gain_mono h0 h1 hd hk)
  have hs : sites 1 d 1 {0} := by simp [sites]
  have h := projection_le_gain (a := fun _ : Fin 1 => 1) (b := fun _ => 0)
    le_rfl (fun _ => And.intro h1 h0) hs
  simpa [response, sum_range_succ, coeff_one] using h

/-- Delaying the impulse response is allowed at any additional integer depth. -/
theorem delay_response {A : Set ℝ} (h0 : 0 ∈ A) (h1 : 1 ∈ A) {L : ℕ}
    {a b : Fin L → ℝ} (hab : ∀ i, a i ∈ A ∧ b i ∈ A) (d : ℕ) :
    ∃ a' b' : Fin (L + d) → ℝ, (∀ i, a' i ∈ A ∧ b' i ∈ A) ∧
      response a' b' = response a b * X ^ d := by
  refine ⟨Fin.addCases (motive := fun _ => ℝ) a (fun _ => 0),
    Fin.addCases (motive := fun _ => ℝ) b (fun _ => 1), ?_, ?_⟩
  · intro i
    induction i using Fin.addCases with
    | left j => simpa using hab j
    | right j => simpa using And.intro h0 h1
  · unfold response
    rw [Fin.prod_univ_add]
    simp

end SharpImpulseThresholdRealTwoTapConvolution
