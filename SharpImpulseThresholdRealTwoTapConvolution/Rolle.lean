/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.Weights
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# A finite version of Rolle’s theorem and derivatives of the weighted logarithmic slope
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset

local notation "I" => Set.Ioo (-1 : ℝ) 1

/-- Count crossings by interleaving each finite selection with derivative zeros. -/
theorem rolle_cover {f g : ℝ → ℝ} {k : ℕ} (hd : ∀ x ∈ I, HasDerivAt f (g x) x)
    (hc : ∃ s : Finset ℝ, s.card ≤ k ∧ ∀ x ∈ I, g x = 0 → x ∈ s) (b : ℝ) :
    ∃ s : Finset ℝ, s.card ≤ k + 1 ∧ ∀ x ∈ I, f x = b → x ∈ s := by
  classical
  obtain ⟨s, hs, hg⟩ := hc
  let E := {x ∈ I | f x = b}
  have bound (t : Finset ℝ) (ht : (t : Set ℝ) ⊆ E) : t.card ≤ k + 1 := by
    refine le_trans (card_le_of_interleaved (t := s) ?_) (Nat.add_le_add_right hs 1)
    intro x hx y hy hxy _
    have hi := Set.ordConnected_Ioo.out (ht hx).1 (ht hy).1
    obtain ⟨z, hz, hgz⟩ := exists_hasDerivAt_eq_zero (f' := g) hxy
      (fun u hu => (hd u (hi hu)).continuousAt.continuousWithinAt)
      ((ht hx).2.trans (ht hy).2.symm) (fun u hu => hd u (hi (Set.Ioo_subset_Icc_self hu)))
    exact ⟨z, hg z (hi (Set.Ioo_subset_Icc_self hz)) hgz, hz⟩
  have hfin : E.Finite := by
    by_contra hinf
    obtain ⟨t, ht, hc⟩ := Set.Infinite.exists_subset_card_eq hinf (k + 2)
    have := bound t ht
    omega
  exact ⟨hfin.toFinset, bound _ (by rw [hfin.coe_toFinset]),
    fun x hx h => hfin.mem_toFinset.mpr ⟨hx, h⟩⟩

theorem tilt_pos {a x : ℝ} (ha : |a| ≤ 1) (hx : x ∈ I) : 0 < 1 + a * x := by
  have h : |a * x| < 1 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right ha (abs_nonneg x)).trans_lt
      (by rw [one_mul]; exact abs_lt.mpr hx)
  linarith [(abs_lt.mp h).1]

/-- Multiply the log derivative by the endpoint factor to remove both endpoint poles. -/
def slope {n : ℕ} (t : Fin n → ℝ) (x : ℝ) :=
  x + ∑ i, (1 - x ^ 2) * t i / (1 + t i * x)

/-- Derivative of the weighted slope, written to expose the convex part. -/
def curvature {n : ℕ} (t : Fin n → ℝ) (x : ℝ) :=
  1 + ∑ i, ((1 - t i ^ 2) / (1 + t i * x) ^ 2 - 1)

variable {n : ℕ} {t : Fin n → ℝ} {x : ℝ}

theorem tilt_deriv (a x : ℝ) : HasDerivAt (fun y => 1 + a * y) a x := by
  simpa using ((hasDerivAt_id' x).const_mul a).const_add 1

theorem slope_deriv (ht : ∀ i, |t i| ≤ 1) (hx : x ∈ I) :
    HasDerivAt (slope t) (curvature t x) x := by
  have h (i : Fin n) : HasDerivAt (fun y => (1 - y ^ 2) * t i / (1 + t i * y))
      ((1 - t i ^ 2) / (1 + t i * x) ^ 2 - 1) x := by
    have hp := (tilt_pos (ht i) hx).ne'
    convert (((((hasDerivAt_id' x).pow 2).const_sub 1).mul_const (t i)).div
      (tilt_deriv (t i) x) hp) using 1
    simp only [Pi.pow_apply]
    field_simp
    ring
  exact (hasDerivAt_id' x).add (HasDerivAt.fun_sum (fun i _ => h i))

theorem curvature_deriv (ht : ∀ i, |t i| ≤ 1) (hx : x ∈ I) :
    HasDerivAt (curvature t)
      (∑ i, -2 * t i * (1 - t i ^ 2) / (1 + t i * x) ^ 3) x := by
  have h (i : Fin n) : HasDerivAt (fun y => (1 - t i ^ 2) / (1 + t i * y) ^ 2 - 1)
      (-2 * t i * (1 - t i ^ 2) / (1 + t i * x) ^ 3) x := by
    have hp := (tilt_pos (ht i) hx).ne'
    convert (((hasDerivAt_const x (1 - t i ^ 2)).div
      ((tilt_deriv (t i) x).pow 2) (pow_ne_zero 2 hp)).sub_const 1) using 1
    simp only [Pi.pow_apply]
    field_simp
    ring
  exact (HasDerivAt.fun_sum (fun i _ => h i)).const_add 1

theorem curvature_second (ht : ∀ i, |t i| ≤ 1) (hx : x ∈ I) :
    HasDerivAt (fun y => ∑ i, -2 * t i * (1 - t i ^ 2) / (1 + t i * y) ^ 3)
      (∑ i, 6 * t i ^ 2 * (1 - t i ^ 2) / (1 + t i * x) ^ 4) x := by
  apply HasDerivAt.fun_sum
  intro i _
  have hp := (tilt_pos (ht i) hx).ne'
  convert (hasDerivAt_const x (-2 * t i * (1 - t i ^ 2))).div
    ((tilt_deriv (t i) x).pow 3) (pow_ne_zero 3 hp) using 1
  simp only [Pi.pow_apply]
  field_simp
  ring

end SharpImpulseThresholdRealTwoTapConvolution
