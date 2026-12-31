/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Dist
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Order.Lattice.Nat

/-!
# Two-tap filters and separated impulses

The finite problem optimizes the improvement in squared error over a zero prediction.
The two limiting constants use a normalized product density and a Gaussian integral.
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology

/-- The tap alphabet for the discrete problem. The same three values occur in the targets
of both problems. -/
def ternary : Set ℝ := {-1, 0, 1}

/-- Coefficient polynomial of a chain of real two-tap filters at depth `L`. -/
def response {L : ℕ} (a b : Fin L → ℝ) : ℝ[X] :=
  ∏ i, (C (a i) + C (b i) * X)

/-- Exactly `k` sites in the full output range, with all pairwise distances at least `d`. -/
def sites (L d k : ℕ) (S : Finset ℕ) : Prop :=
  S ⊆ Finset.range (L + 1) ∧ S.card = k ∧
    ∀ i ∈ S, ∀ j ∈ S, i ≠ j → d ≤ Nat.dist i j

/-- Supremum of the improvement over all positive finite depths, taps in `A`, scales, sites
and signs. Values of `σ` outside the chosen support have no effect. -/
def gain (A : Set ℝ) (d k : ℕ) : ℝ :=
  sSup {v : ℝ | ∃ (L : ℕ) (a b : Fin L → ℝ) (c : ℝ) (S : Finset ℕ) (σ : ℕ → ℝ),
    1 ≤ L ∧ (∀ i, a i ∈ A ∧ b i ∈ A) ∧ sites L d k S ∧
    (∀ j ∈ S, σ j = -1 ∨ σ j = 1) ∧
    v = (k : ℝ) - ∑ j ∈ Finset.range (L + 1),
      (c * (response a b).coeff j - (if j ∈ S then σ j else 0)) ^ 2}

/-- Least winning count from two onwards when a win exists. The natural infimum defaults
to zero on an empty set. Finiteness is stated separately as membership and minimality. -/
def threshold (A : Set ℝ) (d : ℕ) : ℕ :=
  sInf {k : ℕ | 2 ≤ k ∧ 1 < gain A d k}

/-- Squared integral of the square root of the normalized density, divided by set length.
The input `F` is the product before multiplication by the arcsine weight. -/
def overlap (F : ℝ → ℝ) (E : Set ℝ) : ℝ :=
  let w := fun x : ℝ => F x / Real.sqrt (1 - x ^ 2)
  (∫ x in E, Real.sqrt (w x / (∫ y in Set.Ioo (-1 : ℝ) 1, w y))) ^ 2 / volume.real E

/-- Overlap values for arbitrary finite products of lengths in `sizes`. Repetitions and
zero tilts are allowed. Null measurability includes the Lebesgue completion. -/
def allValues (sizes : Set ℕ) : Set ℝ :=
  {v | ∃ (n : ℕ) (t : Fin n → ℝ) (E : Set ℝ),
    n ∈ sizes ∧ (∀ i, |t i| ≤ 1) ∧ NullMeasurableSet E volume ∧
    E ⊆ Set.Ioo (-1 : ℝ) 1 ∧ 0 < volume.real E ∧
    v = overlap (fun x => ∏ i, (1 + t i * x)) E}

/-- Overlap values with at most nine distinct nonzero tilts, total multiplicity in `sizes`,
and a union of at most three intervals. Order-connected sets allow any endpoint convention,
including empty intervals for padding. -/
def reducedValues (sizes : Set ℕ) : Set ℝ :=
  {v | ∃ (m : ℕ) (t : Fin m → ℝ) (n : Fin m → ℕ) (E : Set ℝ),
    m ≤ 9 ∧ Function.Injective t ∧ (∀ i, t i ≠ 0 ∧ |t i| ≤ 1 ∧ 0 < n i) ∧
    (∑ i, n i) ∈ sizes ∧ (∃ J : Fin 3 → Set ℝ, (∀ i, Set.OrdConnected (J i)) ∧ E = ⋃ i, J i) ∧
    E ⊆ Set.Ioo (-1 : ℝ) 1 ∧ 0 < volume.real E ∧
    v = overlap (fun x => ∏ i, (1 + t i * x) ^ n i) E}

/-- Real critical ratio from the reduced optimization with unbounded multiplicities. -/
def gamma : ℝ := (2 * sSup (reducedValues Set.univ))⁻¹

/-- Real error function defined by the oriented Gaussian integral. -/
def erf (u : ℝ) : ℝ :=
  2 / Real.sqrt Real.pi * ∫ v in (0 : ℝ)..u, Real.exp (-(v ^ 2))

/-- Ternary critical ratio from the supremum over all positive Gaussian widths. -/
def tau : ℝ :=
  (sSup {v : ℝ | ∃ u : ℝ, 0 < u ∧ v = Real.sqrt (2 * Real.pi) * erf u ^ 2 / u})⁻¹

end SharpImpulseThresholdRealTwoTapConvolution
