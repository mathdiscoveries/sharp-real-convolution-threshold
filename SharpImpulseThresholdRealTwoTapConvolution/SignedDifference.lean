/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.Differences

/-!
# A first-difference bound at either endpoint of the half-circle
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset

open scoped Real

theorem signed_energy {p : ℝ[X]} {N : ℕ} (hp : p.natDegree ≤ N)
    {σ : ℝ} (hσ : |σ| = 1) :
    (∫ θ in (0 : ℝ)..π, (2 - 2 * σ * Real.cos θ) * Complex.normSq (circleValue p θ)) =
      π * (p.coeff 0 ^ 2 + ∑ i ∈ range (N+1), (p.coeff i - σ * p.coeff (i+1)) ^ 2) := by
  have hσ' : σ ^ 2 = 1 := by rw [← sq_abs, hσ, one_pow]
  have hdeg : ((X - C σ) * p).natDegree ≤ N + 1 := by
    apply natDegree_mul_le.trans
    have := natDegree_X_sub_C_le σ
    omega
  have hcircle (θ : ℝ) : Complex.normSq (circleValue ((X - C σ) * p) θ) =
      (2 - 2 * σ * Real.cos θ) * Complex.normSq (circleValue p θ) := by
    simp only [circleValue, map_mul, map_sub, aeval_X, aeval_C]
    congr 1
    change Complex.normSq (Complex.exp (θ * Complex.I) - (σ:ℂ)) = _
    simp [Complex.normSq_apply]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have h := half_energy hdeg
  simp_rw [hcircle] at h
  rw [h, sum_range_succ', add_comm, sub_mul]
  simp only [coeff_sub, coeff_X_mul, coeff_X_mul_zero, coeff_C_mul, zero_sub, neg_sq,
    mul_pow, hσ',one_mul]

/-- Taking first differences of absolute values avoids transforming the polynomial
when the peak lies near the right endpoint. -/
theorem signed_integral_bound {p : ℝ[X]} {L d k : ℕ} {S : Finset ℕ}
    (hs : sites L d k S) (hd : 0 < d) (hp : p.natDegree ≤ L)
    (hb : (∑ i ∈ range (L+d), p.coeff i ^ 2) ≤ 1) {E σ : ℝ} (hσ : |σ| = 1)
    (he : (∫ θ in (0 : ℝ)..π, (2 - 2 * σ * Real.cos θ) * Complex.normSq (circleValue p θ))
      ≤ π * E) :
    (∑ j ∈ S, |p.coeff j|) ≤ Real.sqrt (k / (d : ℝ)) + Real.sqrt (k * (d : ℝ) * E) := by
  have h := signed_energy (p := p) (N := L+d-1) (by omega) hσ
  rw [Nat.sub_add_cancel (by omega)] at h
  rw [h] at he
  have hu := (le_add_of_nonneg_left (sq_nonneg _)).trans (le_of_mul_le_mul_left he Real.pi_pos)
  have hv (j : ℕ) :
      (|p.coeff (j+1)| - |p.coeff j|)^2 ≤ (p.coeff j - σ * p.coeff (j+1))^2 := by
    have ha := abs_abs_sub_abs_le_abs_sub (p.coeff j) (σ * p.coeff (j+1))
    rw [abs_mul,hσ,one_mul,abs_sub_comm] at ha
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ha 2
  have hw := endpoint_bound hs hd (fun j => |p.coeff j|) (by simpa only [sq_abs] using hb)
    ((sum_le_sum (fun j _ => hv j)).trans hu)
  simpa only [abs_abs] using hw

end SharpImpulseThresholdRealTwoTapConvolution
