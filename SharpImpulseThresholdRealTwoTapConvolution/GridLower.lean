/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.RowGrid
public import SharpImpulseThresholdRealTwoTapConvolution.RowEstimate
public import SharpImpulseThresholdRealTwoTapConvolution.CentralRatio

/-!
# Finite Gaussian lower bound from the reflected binomial grid
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset
open scoped Real


local notation "B" m:arg => (Nat.centralBinom m : ℝ)
local notation "G" x:arg => Real.exp (-(x ^ 2))

theorem grid_mass {l D m : ℕ} {u : ℝ} (hl : 0 < l) (hD : 0 < D)
    (hu : 0 < u) (hm : (l:ℝ)*D + (l*D/u)^2 ≤ m) :
    B m * ((l:ℝ)/u * (gaussianU u - u/l)) ≤
      ∑ i ∈ range l, ((2*m).choose (m + (i+1)*D) : ℝ) := by
  have hs : 0 < u/l := by positivity
  have ht : 0 < (l:ℝ)*D/u := by positivity
  have hsum := gaussian_grid l hs
  rw [mul_div_cancel₀ _ (by positivity : (l:ℝ) ≠ 0)] at hsum
  have ha : l/u * (gaussianU u - u/l) ≤
      ∑ i ∈ range l, G (((i:ℝ)+1)*(u/l)) := by
    apply le_of_mul_le_mul_left _ hs
    rw [← mul_assoc,div_mul_div_cancel₀ (by positivity : (l:ℝ) ≠ 0),div_self hu.ne',one_mul]
    linarith
  refine (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg m.centralBinom)).trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  have h : ((i+1)*D:ℕ) ≤ l*D := Nat.mul_le_mul_right _ (mem_range.mp hi)
  have he : ((i:ℝ)+1)*(u/l) = ((↑((i+1)*D) : ℝ)/((l:ℝ)*D/u)) := by
    push_cast
    field_simp
  rw [he]
  exact row_lower ht (by
    have h' : (↑((i+1)*D) : ℝ) ≤ (l:ℝ)*D := by exact_mod_cast h
    linarith)

theorem grid_depth {l D : ℕ} {u : ℝ} (hl : 0 < l) (hD : 0 < D)
    (hu : 0 < u) (hu' : u ≤ 1) :
    ∃ m : ℕ, 0 < m ∧ (l:ℝ)*D + (l*D/u)^2 ≤ m ∧
      Real.sqrt m + 1 ≤ (l*D/u)*(1+3/(l:ℝ)) := by
  let t := (l:ℝ)*D/u
  let m := ⌈(l:ℝ)*D + t^2⌉₊
  have hp : 0 < (l:ℝ)*D := by positivity
  have ht : (l:ℝ)*D ≤ t := le_div_self hp.le hu hu'
  have hm : (l:ℝ)*D + t^2 ≤ m := Nat.le_ceil _
  refine ⟨m, by exact_mod_cast (show (0:ℝ) < m by linarith [sq_nonneg t]),hm,?_⟩
  have h : Real.sqrt m ≤ t+1 := by
    apply Real.sqrt_le_iff.mpr
    have hz : (m:ℝ) < (l:ℝ)*D+t^2+1 := Nat.ceil_lt_add_one (by positivity)
    exact ⟨by linarith, by nlinarith⟩
  have hh : (l:ℝ) ≤ t :=
    (le_mul_of_one_le_right (by positivity) (by exact_mod_cast hD : (1:ℝ) ≤ D)).trans ht
  change _ ≤ t * _
  rw [mul_add,mul_one]
  have h' : 3 ≤ t * (3/(l:ℝ)) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith
  linarith

/-- The finite correction depends only on the number of sites on each side. -/
theorem grid_gain {l d D k : ℕ} {u : ℝ} (hl : 0 < l) (hD : 0 < D)
    (hd : 0 < d) (hd' : d ≤ 2*D) (hk : 2*l ≤ k) (hu : 0 < u) (hu' : u ≤ 1)
    (hs : u / l ≤ gaussianU u) :
    4 * Real.sqrt (2/π) * (l/(D:ℝ)) * (gaussianU u - u/l)^2 /
      (u*(1+3/(l:ℝ))) ≤ gain ternary d k := by
  obtain ⟨m,hm,hb,hc⟩ := grid_depth hl hD hu hu'
  have hm' : l*D ≤ m := by
    exact_mod_cast (show (l:ℝ)*D ≤ m by linarith [sq_nonneg (l*D/u)])
  obtain ⟨S,hS,hk',he⟩ := row_grid hD hm'
  have h := even_selection (by positivity : 0 < 2*m) hd hd' hS (hk'.trans hk)
  rw [he] at h
  have h₁ := grid_mass hl hD hu hb
  have h₂ := (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) hc).trans
    (central_ratio hm)
  calc
    _ = Real.sqrt (2/π) / ((l*D/u)*(1+3/(l:ℝ))) *
        (2 * (l/u * (gaussianU u - u/l)))^2 := by field_simp; ring
    _ ≤ B m ^ 2 / B (2*m) * (2 * (l/u * (gaussianU u - u/l)))^2 :=
      mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)
    _ = (2 * (B m * (l/u * (gaussianU u - u/l))))^2 / B (2*m) := by ring
    _ ≤ _ := by
      refine le_trans ?_ h
      have := sub_nonneg.mpr hs
      gcongr

end SharpImpulseThresholdRealTwoTapConvolution
