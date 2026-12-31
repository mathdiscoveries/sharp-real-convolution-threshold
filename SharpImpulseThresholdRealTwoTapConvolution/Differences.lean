/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.Blocks
public import SharpImpulseThresholdRealTwoTapConvolution.Fourier

/-!
# The first difference identity for the zero extension of a polynomial
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset

open scoped Real

/-- Evaluate Parseval after adjoining the difference factor. The constant term gives the
left boundary contribution and the last difference includes the jump to zero. -/
theorem difference_energy {p : ℝ[X]} {N : ℕ} (hp : p.natDegree ≤ N) :
    (∫ θ in (0 : ℝ)..π, (2 - 2 * Real.cos θ) * Complex.normSq (circleValue p θ)) =
      π * (p.coeff 0 ^ 2 + ∑ i ∈ range (N+1), (p.coeff (i+1) - p.coeff i) ^ 2) := by
  have hdeg : ((X - 1) * p).natDegree ≤ N + 1 := by
    have hx : (X - 1 : ℝ[X]).natDegree ≤ 1 := by simpa using natDegree_X_sub_C_le (1 : ℝ)
    exact natDegree_mul_le.trans (by omega)
  have hcircle (θ : ℝ) : Complex.normSq (circleValue ((X - 1) * p) θ) =
      (2 - 2 * Real.cos θ) * Complex.normSq (circleValue p θ) := by
    simp only [circleValue, map_mul, map_sub, aeval_X, map_one]
    congr 1
    simp [Complex.normSq_apply]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have h := half_energy hdeg
  simp_rw [hcircle] at h
  rw [h, sum_range_succ', add_comm, sub_mul, one_mul]
  simp only [coeff_sub, coeff_X_mul, coeff_X_mul_zero, zero_sub, neg_sq]
  simp_rw [show ∀ i, (p.coeff i - p.coeff (i+1)) ^ 2 = (p.coeff (i+1) - p.coeff i) ^ 2 by intro i; ring]

/-- Feed the frequency-side bound directly to the separated-block estimate. -/
theorem endpoint_integral_bound {p : ℝ[X]} {L d k : ℕ} {S : Finset ℕ}
    (hs : sites L d k S) (hd : 0 < d) (hp : p.natDegree ≤ L)
    (hb : (∑ i ∈ range (L+d), p.coeff i ^ 2) ≤ 1) {E : ℝ}
    (he : (∫ θ in (0 : ℝ)..π, (2 - 2 * Real.cos θ) * Complex.normSq (circleValue p θ))
      ≤ π * E) :
    (∑ j ∈ S, |p.coeff j|) ≤ Real.sqrt (k / (d : ℝ)) + Real.sqrt (k * (d : ℝ) * E) := by
  apply endpoint_bound hs hd p.coeff hb
  have h := difference_energy (p := p) (N := L+d-1) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at h
  rw [h] at he
  linarith [sq_nonneg (p.coeff 0), le_of_mul_le_mul_left he Real.pi_pos]

end SharpImpulseThresholdRealTwoTapConvolution
