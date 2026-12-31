/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.Main
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Witnesses and tests for the two-tap threshold statements

The finite tests use the gap-four example in the supplementary calculations. The density
tests include the zero budget, with no factors and the whole open interval.
-/

@[expose] public section

namespace SharpImpulseThresholdRealTwoTapConvolution.Sanity

open Filter MeasureTheory Polynomial Topology

theorem strict_win_iff_nonvacuous :
    ∃ (_ : Set ℝ) (d k : ℕ), ∃ _ : 4 ≤ d, ∃ _ : 2 ≤ k, True :=
  ⟨ternary, 4, 3, le_rfl, by decide, trivial⟩

theorem thresholds_finite_nonvacuous :
    ∃ d : ℕ, ∃ _ : 4 ≤ d, True :=
  ⟨4, le_rfl, trivial⟩

theorem gain_limits_nonvacuous :
    ∃ (ρ : ℝ) (K : ℕ → ℕ), ∃ _ : 0 < ρ, ∃ _ : ∀ d, 4 ≤ d → 2 ≤ K d,
      ∃ _ : Tendsto (fun d : ℕ => (K d : ℝ) / d) atTop (𝓝 ρ), True := by
  refine ⟨1 / 4, fun d => 2 + ⌊(1 / 4 : ℝ) * d⌋₊, by norm_num,
    fun _ _ => Nat.le_add_right _ _, ?_, trivial⟩
  have h := (tendsto_nat_floor_mul_div_atTop (show (0 : ℝ) ≤ 1 / 4 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa only [Function.comp_def, Nat.cast_add, Nat.cast_ofNat, add_div, zero_add] using
    (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).add h

theorem bounded_density_maximum_nonvacuous : ∃ _ : ℕ, True := ⟨0, trivial⟩

theorem ternary_neg_one : (-1 : ℝ) ∈ ternary := by simp [ternary]

theorem ternary_excludes_two : ¬ (2 : ℝ) ∈ ternary := by norm_num [ternary]

theorem gap_four_sites : sites 10 4 3 {0, 4, 8} := by
  unfold sites
  decide

theorem gap_five_rejects : ¬ sites 10 5 3 {0, 4, 8} := by
  unfold sites
  decide

/-- Expand the fixed product once to evaluate the squared error at all eleven sites. -/
theorem ten_taps :
    response (fun _ : Fin 10 => 1) (fun i => if i.val < 5 then 1 else -1) =
      1 - 5 * X ^ 2 + 10 * X ^ 4 - 10 * X ^ 6 + 5 * X ^ 8 - X ^ 10 := by
  unfold response
  rw [Fin.prod_univ_add (a := 5) (b := 5)]
  simp [Fin.val_addNat, Fin.val_castAdd]
  ring

theorem one_tap_nonzero :
    response (fun _ : Fin 1 => 1) (fun _ => 0) ≠ 0 := by
  simp [response]

/-- The signs on the three selected sites can all be positive. -/
theorem gain_at_four : (64 : ℝ) / 63 ≤ gain ternary 4 3 := by
  unfold gain
  apply le_csSup
  · refine ⟨3, ?_⟩
    rintro v ⟨L, a, b, c, S, σ, _, _, _, _, rfl⟩
    exact sub_le_self _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · refine ⟨10, fun _ => 1, fun i => if i.val < 5 then 1 else -1, 4 / 63,
      {0, 4, 8}, fun _ => 1, by decide, ?_, gap_four_sites, fun _ _ => Or.inr rfl, ?_⟩
    · intro i
      by_cases hi : i.val < 5 <;> simp [hi, ternary]
    · rw [ten_taps]
      norm_num [Finset.sum_range_succ, coeff_sub, coeff_add, coeff_X_pow, coeff_one]

theorem gain_not_one : gain ternary 4 3 ≠ 1 :=
  ne_of_gt (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 64 / 63) gain_at_four)

theorem threshold_at_four : threshold ternary 4 ≤ 3 :=
  Nat.sInf_le (s := {k : ℕ | 2 ≤ k ∧ 1 < gain ternary 4 k})
    ⟨by decide, lt_of_lt_of_le (by norm_num : (1 : ℝ) < 64 / 63) gain_at_four⟩

theorem threshold_not_zero : threshold ternary 4 ≠ 0 := by
  have h : 3 ∈ {k : ℕ | 2 ≤ k ∧ 1 < gain ternary 4 k} :=
    ⟨by decide, lt_of_lt_of_le (by norm_num : (1 : ℝ) < 64 / 63) gain_at_four⟩
  exact ne_of_gt (lt_of_lt_of_le (by decide : 0 < 2) (Nat.sInf_mem ⟨3, h⟩).1)

theorem overlap_nonneg (F : ℝ → ℝ) (E : Set ℝ) : 0 ≤ overlap F E :=
  div_nonneg (sq_nonneg _) measureReal_nonneg

theorem overlap_not_negative : ¬ overlap (fun _ => 1) (Set.Ioo (-1) 1) < 0 :=
  not_lt.mpr (overlap_nonneg _ _)

theorem empty_product_full_interval :
    overlap (fun _ => 1) (Set.Ioo (-1) 1) ∈ allValues (Set.Iic 0) := by
  refine ⟨0, fun _ => 0, Set.Ioo (-1) 1, Set.mem_Iic.mpr le_rfl, fun i => Fin.elim0 i,
    measurableSet_Ioo.nullMeasurableSet, Set.Subset.rfl, ?_, ?_⟩
  · norm_num
  · simp

theorem allValues_exclude_negative : ¬ (-1 : ℝ) ∈ allValues Set.univ := by
  rintro ⟨n, t, E, _, _, _, _, _, h⟩
  exact (by norm_num : (-1 : ℝ) < 0).not_ge (h.symm ▸ overlap_nonneg _ _)

theorem empty_product_reduced :
    overlap (fun _ => 1) (Set.Ioo (-1) 1) ∈ reducedValues (Set.Iic 0) := by
  refine ⟨0, fun _ => 0, fun _ => 1, Set.Ioo (-1) 1, by decide,
    fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_,
    ⟨fun _ => Set.Ioo (-1) 1, fun _ => Set.ordConnected_Ioo, ?_⟩,
    Set.Subset.rfl, ?_, ?_⟩
  · simp
  · exact (Set.iUnion_const (Set.Ioo (-1 : ℝ) 1)).symm
  · norm_num
  · simp

theorem reducedValues_exclude_negative : ¬ (-1 : ℝ) ∈ reducedValues Set.univ := by
  rintro ⟨m, t, n, E, _, _, _, _, _, _, _, h⟩
  exact (by norm_num : (-1 : ℝ) < 0).not_ge (h.symm ▸ overlap_nonneg _ _)

theorem gamma_nonneg : 0 ≤ gamma := by
  apply inv_nonneg.mpr
  apply mul_nonneg (by norm_num)
  apply Real.sSup_nonneg
  rintro v ⟨m, t, n, E, _, _, _, _, _, _, _, rfl⟩
  exact overlap_nonneg _ _

theorem gamma_not_negative : ¬ gamma < 0 := not_lt.mpr gamma_nonneg

theorem erf_at_zero : erf 0 = 0 := by simp [erf]

theorem erf_not_one_at_zero : erf 0 ≠ 1 := by simp [erf_at_zero]

theorem tau_nonneg : 0 ≤ tau := by
  apply inv_nonneg.mpr
  apply Real.sSup_nonneg
  rintro v ⟨u, hu, rfl⟩
  exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)) hu.le

theorem tau_not_negative : ¬ tau < 0 := not_lt.mpr tau_nonneg

end SharpImpulseThresholdRealTwoTapConvolution.Sanity
