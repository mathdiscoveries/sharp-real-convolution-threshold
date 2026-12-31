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
# The sharp impulse threshold at unlimited depth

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

/-- Real filters at arbitrary positive finite depth. A win compares the squared sum of
absolute coefficients on exactly `k` separated sites with the full squared coefficient norm.
The limiting ratio uses all finite products and all measurable sets of positive length
in the open interval. -/
theorem real_impulse_limit :
    let K (d : ℕ) := sInf {k : ℕ | 2 ≤ k ∧
      ∃ (L : ℕ) (a b : Fin L → ℝ) (S : Finset ℕ),
        1 ≤ L ∧ S ⊆ Finset.range (L + 1) ∧ S.card = k ∧
        (∀ i ∈ S, ∀ j ∈ S, i ≠ j → d ≤ Nat.dist i j) ∧
        (let P : ℝ[X] := ∏ i, (C (a i) + C (b i) * X)
         (∑ j ∈ Finset.range (L + 1), (P.coeff j) ^ 2) < (∑ j ∈ S, |P.coeff j|) ^ 2)}
    let I := Set.Ioo (-1 : ℝ) 1
    let w (n : ℕ) (t : Fin n → ℝ) (x : ℝ) :=
      (∏ i, (1 + t i * x)) / Real.sqrt (1 - x ^ 2)
    let R := sSup {v : ℝ | ∃ (n : ℕ) (t : Fin n → ℝ) (E : Set ℝ),
      (∀ i, |t i| ≤ 1) ∧ MeasurableSet E ∧ E ⊆ I ∧ 0 < volume.real E ∧
      v = (∫ x in E, Real.sqrt (w n t x / (∫ y in I, w n t y))) ^ 2 / volume.real E}
    let γ := (2 * R)⁻¹
    (∀ d : ℕ, 4 ≤ d → 2 ≤ K d) ∧ 1 / 2 < γ ∧ γ < 0.503874 ∧
      Tendsto (fun d : ℕ => (K d : ℝ) / d) atTop (𝓝 γ) := by
  sorry

/-- Optimizing the signs and real scale gives the coefficient criterion for beating a
single delay, for any tap alphabet at gaps at least four and counts at least two. -/
theorem strict_win_iff (A : Set ℝ) (d k : ℕ) (hd : 4 ≤ d) (hk : 2 ≤ k) :
    1 < gain A d k ↔
      ∃ (L : ℕ) (a b : Fin L → ℝ) (S : Finset ℕ),
        1 ≤ L ∧ (∀ i, a i ∈ A ∧ b i ∈ A) ∧ sites L d k S ∧
        (∑ j ∈ Finset.range (L + 1), ((response a b).coeff j) ^ 2) <
          (∑ j ∈ S, |(response a b).coeff j|) ^ 2 := by
  sorry

/-- At every gap from four onwards, each alphabet has a least winning count. -/
theorem thresholds_finite (d : ℕ) (hd : 4 ≤ d) :
    IsLeast {k : ℕ | 2 ≤ k ∧ 1 < gain Set.univ d k} (threshold Set.univ d) ∧
    IsLeast {k : ℕ | 2 ≤ k ∧ 1 < gain ternary d k} (threshold ternary d) := by
  sorry

/-- The real and ternary thresholds divided by the gap converge to the reduced density
constant and the Gaussian constant, respectively, with strict numerical separation. -/
theorem sharp_thresholds :
    Tendsto (fun d : ℕ => (threshold Set.univ d : ℝ) / d) atTop (𝓝 gamma) ∧
    Tendsto (fun d : ℕ => (threshold ternary d : ℝ) / d) atTop (𝓝 tau) ∧
    1 / 2 < gamma ∧ gamma < 0.503874 ∧ (0.503874 : ℝ) < 0.51 ∧
    0.51 < tau ∧ 0.5617340 < tau ∧ tau < 0.5617341 := by
  sorry

/-- As the gap grows, the ratio of the ternary threshold to the real threshold has
limit strictly greater than 1.1148. -/
theorem threshold_ratio :
    Tendsto (fun d : ℕ => (threshold ternary d : ℝ) / threshold Set.univ d)
      atTop (𝓝 (tau / gamma)) ∧ 1.1148 < tau / gamma := by
  sorry

/-- Both gain curves for a positive finite limiting count per gap and counts at least two
for every gap from four onwards. Below each critical ratio the corresponding gain eventually
equals one. -/
theorem gain_limits (ρ : ℝ) (K : ℕ → ℕ) (hρ : 0 < ρ) (hK : ∀ d, 4 ≤ d → 2 ≤ K d)
    (hlim : Tendsto (fun d : ℕ => (K d : ℝ) / d) atTop (𝓝 ρ)) :
    Tendsto (fun d => gain Set.univ d (K d)) atTop (𝓝 (max 1 (ρ / gamma))) ∧
    Tendsto (fun d => gain ternary d (K d)) atTop (𝓝 (max 1 (ρ / tau))) ∧
    (ρ < gamma → ∀ᶠ d in atTop, gain Set.univ d (K d) = 1) ∧
    (ρ < tau → ∀ᶠ d in atTop, gain ternary d (K d) = 1) := by
  sorry

/-- The supremum over all finite products and positive-length Lebesgue measurable
subsets is unchanged by restricting to nine distinct nonzero tilts and three intervals. -/
theorem density_reduction :
    sSup (allValues Set.univ) = sSup (reducedValues Set.univ) := by
  sorry

/-- Under any bound on total multiplicity, including zero, the two optimization
problems attain the same greatest value. -/
theorem bounded_density_maximum (N : ℕ) :
    ∃ v : ℝ, IsGreatest (allValues (Set.Iic N)) v ∧
      IsGreatest (reducedValues (Set.Iic N)) v := by
  sorry

end SharpImpulseThresholdRealTwoTapConvolution
