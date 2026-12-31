/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.Constants
public import SharpImpulseThresholdRealTwoTapConvolution.Affine
public import SharpImpulseThresholdRealTwoTapConvolution.Gap
public import SharpImpulseThresholdRealTwoTapConvolution.GainLimits
public import SharpImpulseThresholdRealTwoTapConvolution.Phase
public import SharpImpulseThresholdRealTwoTapConvolution.PhaseSlope
public import SharpImpulseThresholdRealTwoTapConvolution.Sampling
public import SharpImpulseThresholdRealTwoTapConvolution.Differences
public import SharpImpulseThresholdRealTwoTapConvolution.Endpoint
public import SharpImpulseThresholdRealTwoTapConvolution.EndpointLimit
public import SharpImpulseThresholdRealTwoTapConvolution.Fixed
public import SharpImpulseThresholdRealTwoTapConvolution.PeakTail
public import SharpImpulseThresholdRealTwoTapConvolution.DelayGain
public import SharpImpulseThresholdRealTwoTapConvolution.Rearrange
public import SharpImpulseThresholdRealTwoTapConvolution.GaussianTransform
public import SharpImpulseThresholdRealTwoTapConvolution.Symmetric
public import SharpImpulseThresholdRealTwoTapConvolution.Tau
public import SharpImpulseThresholdRealTwoTapConvolution.TernaryLower
public import SharpImpulseThresholdRealTwoTapConvolution.TernaryUpper
public import SharpImpulseThresholdRealTwoTapConvolution.OscSample
public import SharpImpulseThresholdRealTwoTapConvolution.RaySum
public import SharpImpulseThresholdRealTwoTapConvolution.RayBounds
public import SharpImpulseThresholdRealTwoTapConvolution.Narrow
public import SharpImpulseThresholdRealTwoTapConvolution.SecondDerivative
public import SharpImpulseThresholdRealTwoTapConvolution.DelayExclusion
public import SharpImpulseThresholdRealTwoTapConvolution.RealLower
public import SharpImpulseThresholdRealTwoTapConvolution.RealUpper

/-!
# The sharp impulse thresholds of real and ternary two-tap chains

The gain curve of real chains follows from attainment at every ratio and the limiting ceiling
on strict wins. The curves of both alphabets give the limits of the two thresholds divided by
the gap, their ratio, and the statement in coefficients.
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology

/-- The gain curve of real chains when the count per gap tends to a positive finite limit and
the count is at least two at every gap from four onwards, with exact equality to one
eventually below the critical ratio. -/
theorem real_gain_limit (ρ : ℝ) (K : ℕ → ℕ) (hr : 0 < ρ)
    (hK : ∀ d, 4 ≤ d → 2 ≤ K d)
    (hk : Tendsto (fun d => (K d:ℝ)/d) atTop (𝓝 ρ)) :
    Tendsto (fun d => gain Set.univ d (K d)) atTop (𝓝 (max 1 (ρ/gamma))) ∧
      (ρ < gamma → ∀ᶠ d in atTop, gain Set.univ d (K d) = 1) := by
  have hh := gain_curve_of_samples (A := Set.univ) trivial trivial
    K hK (ρ/gamma) (real_upper hr hk) (fun u hu hu' =>
      (real_lower hr hk hu').mono fun d h =>
        (lt_gain_iff _ _ _ (zero_le_one.trans hu)).mp h)
  exact ⟨hh.1,fun h => hh.2 ((div_lt_one (hr.trans h)).mpr h)⟩

/-- Critical count per gap for all real two-tap chains of arbitrary finite depth. -/
theorem real_threshold_limit :
    Tendsto (fun d : ℕ => (threshold Set.univ d : ℝ)/d) atTop (𝓝 gamma) :=
  threshold_of_gain_curve (A := Set.univ) trivial trivial (by linarith [gamma_lower]) real_gain_limit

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
  intro K I w R γ
  have hK (d : ℕ) : K d = threshold Set.univ d := coefficient_threshold d
  have hγ : γ = gamma := gamma_borel.symm
  rw [hγ]
  simp_rw [hK]
  exact ⟨fun d hd => (thresholds_finite d hd).1.1.1,gamma_lower,gamma_upper,
    real_threshold_limit⟩

/-- The real and ternary thresholds divided by the gap converge to the reduced density
constant and the Gaussian constant, respectively, with strict numerical separation. -/
theorem sharp_thresholds :
    Tendsto (fun d : ℕ => (threshold Set.univ d : ℝ) / d) atTop (𝓝 gamma) ∧
    Tendsto (fun d : ℕ => (threshold ternary d : ℝ) / d) atTop (𝓝 tau) ∧
    1 / 2 < gamma ∧ gamma < 0.503874 ∧ (0.503874 : ℝ) < 0.51 ∧
    0.51 < tau ∧ 0.5617340 < tau ∧ tau < 0.5617341 := by
  exact ⟨real_threshold_limit,ternary_threshold_limit,gamma_lower,gamma_upper,by norm_num,
    by linarith [tau_bounds.1],tau_bounds.1,tau_bounds.2⟩

/-- As the gap grows, the ratio of the ternary threshold to the real threshold has
limit strictly greater than 1.1148. -/
theorem threshold_ratio :
    Tendsto (fun d : ℕ => (threshold ternary d : ℝ) / threshold Set.univ d)
      atTop (𝓝 (tau / gamma)) ∧ 1.1148 < tau / gamma := by
  exact ratio_of_limits gamma_lower gamma_upper tau_bounds.1 real_threshold_limit
    ternary_threshold_limit

/-- Both gain curves for a positive finite limiting count per gap and counts at least two
for every gap from four onwards. Below each critical ratio the corresponding gain eventually
equals one. -/
theorem gain_limits (ρ : ℝ) (K : ℕ → ℕ) (hρ : 0 < ρ) (hK : ∀ d, 4 ≤ d → 2 ≤ K d)
    (hlim : Tendsto (fun d : ℕ => (K d : ℝ) / d) atTop (𝓝 ρ)) :
    Tendsto (fun d => gain Set.univ d (K d)) atTop (𝓝 (max 1 (ρ / gamma))) ∧
    Tendsto (fun d => gain ternary d (K d)) atTop (𝓝 (max 1 (ρ / tau))) ∧
    (ρ < gamma → ∀ᶠ d in atTop, gain Set.univ d (K d) = 1) ∧
    (ρ < tau → ∀ᶠ d in atTop, gain ternary d (K d) = 1) := by
  obtain ⟨h₁,h₂⟩ := real_gain_limit ρ K hρ hK hlim
  obtain ⟨h₃,h₄⟩ := ternary_gain_limit ρ K hρ hK hlim
  exact ⟨h₁,h₃,h₂,h₄⟩

end SharpImpulseThresholdRealTwoTapConvolution
