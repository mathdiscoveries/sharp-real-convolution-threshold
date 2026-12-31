/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.Cutoff
public import SharpImpulseThresholdRealTwoTapConvolution.Orthogonality
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# First variation of the optimized cutoff integral by a quadratic lower estimate
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset

local notation "I" => Set.Ioo (-1 : ℝ) 1

/-- Contribution of a single weight to the first variation under a relative perturbation.
The cutoff point itself is treated as excluded. -/
def residual (c B w : ℝ) :=
  (if c / 2 < Real.sqrt w then c * Real.sqrt w else 0) - B * w

/-- Rationalization gives a uniform quadratic error even when the new weight vanishes. -/
theorem root_tangent {y : ℝ} (hy : 0 ≤ 1 + y) :
    2 + y - y ^ 2 ≤ 2 * Real.sqrt (1 + y) := by
  let z := Real.sqrt (1 + y)
  have hz : 0 ≤ z := Real.sqrt_nonneg _
  have h : y = z ^ 2 - 1 := by rw [show z ^ 2 = 1 + y from Real.sq_sqrt hy]; ring
  change 2 + y - y ^ 2 ≤ 2 * z
  rw [h]
  nlinarith only [show 0 ≤ z * (z + 2) * (z - 1) ^ 2 by positivity]

theorem variation_bound {w c M v e B : ℝ} (hw : 0 < w) (hc : 0 < c) (hv : |v| ≤ M)
    (he : 0 ≤ 1 + e * v) :
    (benefit c w - B * w) + e * (residual c B w * v) -
        e ^ 2 * (M ^ 2 * c * Real.sqrt w) ≤
      benefit c (w * (1 + e * v)) - B * (w * (1 + e * v)) := by
  have hq := Real.sqrt_nonneg w
  have hsq := pow_le_pow_left₀ (abs_nonneg v) hv 2
  rw [sq_abs] at hsq
  unfold residual benefit
  split
  · next h =>
    rw [max_eq_right (by nlinarith : 0 ≤ 2 * c * Real.sqrt w - c ^ 2), Real.sqrt_mul hw.le]
    refine le_trans ?_ (sub_le_sub (le_max_right _ _) le_rfl)
    have ht := mul_le_mul_of_nonneg_left (root_tangent he) (mul_nonneg hc.le hq)
    have hM := mul_le_mul_of_nonneg_left hsq (show 0 ≤ e ^ 2 * c * Real.sqrt w by positivity)
    linarith only [ht, hM]
  · next h =>
    rw [max_eq_left (by nlinarith : 2 * c * Real.sqrt w - c ^ 2 ≤ 0)]
    have hn : 0 ≤ e ^ 2 * (M ^ 2 * c * Real.sqrt w) := by positivity
    linarith only [hn, le_max_left (0 : ℝ) (2 * c * Real.sqrt (w * (1 + e * v)) - c ^ 2)]

variable {n : ℕ} {t : Fin n → ℝ} {c B : ℝ}

theorem residual_integrable (ht : ∀ i, |t i| ≤ 1) (c B : ℝ) :
    IntegrableOn (fun x => residual c B (weight t x)) I := by
  have hm : MeasurableSet {x | c / 2 < Real.sqrt (weight t x)} :=
    measurableSet_lt measurable_const (weight_measurable _).sqrt
  exact Integrable.sub' ((Integrable.const_mul (root_integrable ht) c).indicator hm)
    (Integrable.const_mul (weight_integrable ht) B)

/-- The coefficient of the linear term in a local quadratic minorant must vanish. -/
theorem quadratic_test (d C : ℝ)
    (h : ∀ᶠ e in 𝓝 (0 : ℝ), e * d - e ^ 2 * C ≤ 0) : d = 0 := by
  have hm : IsLocalMax (fun e : ℝ => e * d - e ^ 2 * C) 0 := by
    filter_upwards [h] with e he
    simpa using he
  simpa using hm.hasDerivAt_eq_zero (((hasDerivAt_id' (0 : ℝ)).mul_const d).sub
    (((hasDerivAt_id' (0 : ℝ)).pow 2).mul_const C))

/-- Integrate the minorant. The perturbations may be represented by different tilt lists
and an overall positive factor. -/
theorem variation_zero (ht : ∀ i, |t i| ≤ 1) (hc : 0 < c) (hb : score t c = B)
    (v : ℝ → ℝ) {M : ℝ} (hv : ∀ x ∈ I, |v x| ≤ M)
    (hi : IntegrableOn (fun x => residual c B (weight t x) * v x) I)
    (hvar : ∀ᶠ e in 𝓝 (0 : ℝ), ∃ (u : Fin n → ℝ) (a : ℝ), (∀ i, |u i| ≤ 1) ∧
      0 < a ∧ score u (c / Real.sqrt a) ≤ B ∧
      ∀ x ∈ I, weight t x * (1 + e * v x) = a * weight u x) :
    ∫ x in I, residual c B (weight t x) * v x = 0 := by
  have hz : ∫ x in I, benefit c (weight t x) - B * weight t x = 0 := by
    rw [integral_sub (benefit_integrable ht c) (Integrable.const_mul (weight_integrable ht) _),
      integral_const_mul, sub_eq_zero]
    exact (div_eq_iff (weight_total_pos ht).ne').mp hb
  apply quadratic_test _ (∫ x in I, M ^ 2 * c * Real.sqrt (weight t x))
  filter_upwards [hvar] with e he
  obtain ⟨u, a, hu, ha, hb', hw⟩ := he
  let b := c / Real.sqrt a
  have h1 := Integrable.sub' (benefit_integrable ht c) (Integrable.const_mul (weight_integrable ht) B)
  have h2 := Integrable.const_mul hi e
  have h3 := Integrable.const_mul (Integrable.const_mul (root_integrable ht) (M ^ 2 * c)) (e ^ 2)
  have h4 := Integrable.sub' (benefit_integrable hu b) (Integrable.const_mul (weight_integrable hu) B)
  have hle := integral_mono_ae ((h1.fun_add h2).sub' h3) (h4.const_mul a) (by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have he' : 0 ≤ 1 + e * v x :=
      nonneg_of_mul_nonneg_right (by rw [hw x hx]; exact (mul_pos ha (weight_pos hu hx)).le)
        (weight_pos ht hx)
    refine (variation_bound (B := B) (weight_pos ht hx) hc (hv x hx) he').trans_eq ?_
    rw [hw x hx]
    dsimp [benefit, b]
    rw [Real.sqrt_mul ha.le, mul_sub, mul_max_of_nonneg _ _ ha.le, mul_zero, mul_left_comm B a]
    congr 2
    have hs := Real.sqrt_pos.mpr ha
    rw [div_pow, Real.sq_sqrt ha.le]
    field_simp
    nlinarith [congrArg (fun z => 2 * c * Real.sqrt (weight u x) * z) (Real.sq_sqrt ha.le)])
  rw [integral_sub (h1.fun_add h2) h3, integral_add h1 h2, hz, zero_add,
    integral_const_mul, integral_const_mul, integral_const_mul a,
    integral_sub (benefit_integrable hu b) (Integrable.const_mul (weight_integrable hu) _),
    integral_const_mul B] at hle
  exact hle.trans (mul_nonpos_of_nonneg_of_nonpos ha.le
    (sub_nonpos.mpr ((div_le_iff₀ (weight_total_pos hu)).mp hb')))

end SharpImpulseThresholdRealTwoTapConvolution
