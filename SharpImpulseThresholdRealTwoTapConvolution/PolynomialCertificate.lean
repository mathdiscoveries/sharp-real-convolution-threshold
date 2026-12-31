/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.Definitions
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Integer polynomial arithmetic for the symmetric two-tilt integral certificate
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset

namespace Certificate

/-- Horner evaluation of integer coefficients in increasing order of degree. -/
def value (p : List ℤ) (x : ℝ) := p.foldr (fun a b => a + x * b) 0

/-- Aligned coefficientwise sum with implicit trailing zeros. -/
def plus : List ℤ → List ℤ → List ℤ
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: plus p q

/-- Convolve the coefficient lists. Extra high-degree zeros are harmless. -/
def times : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: p, q => plus (q.map (a * ·)) (0 :: times p q)

/-- Coefficientwise subtraction, using the same padding as addition. -/
def minus (p q : List ℤ) := plus p (q.map (-1 * ·))

/-- Lower bound on the polynomial throughout the closed unit ball. -/
def floorP : List ℤ → ℤ
  | [] => 0
  | a :: p => a - (p.map Int.natAbs).sum

/-- Numerator after clearing the positive scale and the fourth-power denominator
in the pointwise comparison at coordinate `v = (c + y) / 24`. -/
def difference (c : ℤ) (p : List ℤ) :=
  let s := times [c, 1] [c, 1]
  let r := times s s
  let u := minus [24 ^ 4] r
  let f := minus [10000 * 24 ^ 8] ((times u u).map (8671 * ·))
  let q := times p p
  minus ((times f f).map ((10 ^ 48 : ℤ) * ·))
    ((times (times q q) (minus [2 * 24 ^ 4] r)).map ((10000 ^ 2 * 24 ^ 12 : ℤ) * ·))

theorem value_cons (a : ℤ) (p : List ℤ) (x : ℝ) :
    value (a :: p) x = a + x * value p x := rfl

theorem value_plus (p q : List ℤ) (x : ℝ) :
    value (plus p q) x = value p x + value q x := by
  induction p generalizing q with
  | nil => simp [plus, value]
  | cons a p ih =>
    cases q with
    | nil => simp [plus, value]
    | cons b q =>
      rw [plus, value_cons, ih, value_cons, value_cons, Int.cast_add]
      ring

theorem value_map (a : ℤ) (p : List ℤ) (x : ℝ) :
    value (p.map (a * ·)) x = a * value p x := by
  induction p with
  | nil => simp [value]
  | cons b p ih =>
    rw [List.map_cons, value_cons, ih, value_cons, Int.cast_mul]
    ring

theorem value_times (p q : List ℤ) (x : ℝ) :
    value (times p q) x = value p x * value q x := by
  induction p with
  | nil => simp [times, value]
  | cons a p ih =>
    rw [times, value_plus, value_map, value_cons, ih, value_cons, Int.cast_zero]
    ring

theorem value_minus (p q : List ℤ) (x : ℝ) :
    value (minus p q) x = value p x - value q x := by
  rw [minus, value_plus, value_map]
  simp [sub_eq_add_neg]

theorem value_bound (p : List ℤ) {x : ℝ} (hx : |x| ≤ 1) :
    |value p x| ≤ ((p.map Int.natAbs).sum : ℝ) := by
  induction p with
  | nil => simp [value]
  | cons a p ih =>
    rw [value_cons, List.map_cons, List.sum_cons, Nat.cast_add, ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact add_le_add le_rfl ((mul_le_mul_of_nonneg_right hx (abs_nonneg _)).trans (by rw [one_mul]; exact ih))

theorem value_nonneg (p : List ℤ) (h : 0 ≤ floorP p) {x : ℝ} (hx : |x| ≤ 1) :
    0 ≤ value p x := by
  cases p with
  | nil => simp [value]
  | cons a p =>
    rw [floorP, sub_nonneg] at h
    have ha : ((p.map Int.natAbs).sum : ℝ) ≤ a := by
      generalize (p.map Int.natAbs).sum = m at h ⊢
      exact_mod_cast h
    have he : |x * value p x| ≤ (a : ℝ) := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right hx (abs_nonneg _)).trans
        (by rw [one_mul]; exact (value_bound p hx).trans ha)
    rw [value_cons]
    linarith [(abs_le.mp he).1]

end Certificate

end SharpImpulseThresholdRealTwoTapConvolution
