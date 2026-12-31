/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.Rolle
public import SharpImpulseThresholdRealTwoTapConvolution.Phase
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Control of the scaled tilts from a superlevel point
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset

/-- The square-root tangent to the logarithm gives an explicit quadratic constant. -/
theorem log_cost {w : ℝ} (hw : 0 < 1 + w) (hl : w - Real.log (1+w) ≤ 1) :
    w ^ 2 ≤ 9 * (w - Real.log (1+w)) := by
  have hh := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hw)
  rw [Real.log_sqrt hw.le] at hh
  set z := Real.sqrt (1+w)
  have hz : z ^ 2 = 1+w := Real.sq_sqrt hw.le
  have ha : (z-1)^2 ≤ w - Real.log (1+w) := by nlinarith
  have hb : (z+1)^2 ≤ 9 := by nlinarith
  calc
    _ = (z-1)^2 * (z+1)^2 := by rw [← mul_pow, show (z-1)*(z+1) = w by nlinarith]
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hb (sq_nonneg (z-1))]

variable {n : ℕ}

/-- Differentiate toward the superlevel point, allowing an endpoint maximum. -/
theorem directional_sum (w : Fin n → ℝ)
    (hm : ∀ r ∈ Set.Icc (0 : ℝ) 1, ∑ i, Real.log (1 + w i * r) ≤ 0) :
    ∑ i, w i ≤ 0 := by
  have hd : HasDerivAt (fun r => ∑ i, Real.log (1 + w i * r)) (∑ i, w i) 0 := by
    simpa using HasDerivAt.fun_sum (u := univ) (fun i _ =>
      (tilt_deriv (w i) 0).log (by simp))
  apply le_of_tendsto hd.tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with r hr hr'
  have h : 0 < r := hr
  simpa [smul_eq_mul] using mul_nonpos_of_nonneg_of_nonpos
    (inv_nonneg.mpr h.le) (hm r ⟨h.le, le_of_lt hr'⟩)

/-- Estimate the signed first moment and quadratic mass in (5). -/
theorem scaled_tilt_bounds (u : Fin n → ℝ) {y : ℝ} (hy : 1/2 ≤ |y|)
    (hp : ∀ i, 0 < 1 + u i * y)
    (hm : ∀ r ∈ Set.Icc (0 : ℝ) 1, ∑ i, Real.log (1 + u i * y * r) ≤ 0)
    (hl : -1 ≤ ∑ i, Real.log (1 + u i * y)) :
    |∑ i, u i| ≤ 2 ∧ ∑ i, u i ^ 2 ≤ 36 := by
  have hu := directional_sum (fun i => u i * y) hm
  let f := fun i => u i * y - Real.log (1 + u i * y)
  have hn (i : Fin n) (_ : i ∈ univ) : 0 ≤ f i := by
    unfold f
    linarith [Real.log_le_sub_one_of_pos (hp i)]
  have hf : ∑ i, f i ≤ 1 := by
    unfold f
    rw [sum_sub_distrib]
    linarith
  constructor
  · have hlow := sum_nonneg hn
    unfold f at hlow
    rw [sum_sub_distrib] at hlow
    have he : |∑ i, u i * y| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
    rw [← sum_mul, abs_mul] at he
    nlinarith [abs_nonneg (∑ i, u i)]
  · have he := sum_le_sum (s := univ) (fun i hi =>
      log_cost (hp i) ((single_le_sum hn hi).trans hf))
    have he' : (∑ i, u i ^ 2) * y ^ 2 ≤ 9 * ∑ i, f i := by
      rw [sum_mul, mul_sum]
      simpa only [mul_pow] using he
    have hy' := pow_le_pow_left₀ (by norm_num) hy 2
    rw [sq_abs] at hy'
    nlinarith [mul_le_mul_of_nonneg_left hy' (sum_nonneg (s := univ) (f := fun i => u i ^ 2)
      (fun _ _ => sq_nonneg _))]

/-- Sum the exact rational remainders, retaining the endpoint factor on the left of (8). -/
theorem phase_error (t e u : Fin n → ℝ) (ht : ∀ i, t i ^ 2 + e i ^ 2 = 1)
    {x x₀ δ y : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) (hd : x - x₀ = δ * y)
    (hp : ∀ i, 1 + t i * x₀ ≠ 0) (hu : ∀ i, u i = t i * δ / (1 + t i * x₀))
    (hs : ∑ i, u i ^ 2 ≤ 36) :
    |(∑ i, (1 + e i / (1 + t i * x)) / 2) -
      (∑ i, (1 + e i / (1 + t i * x₀)) / 2) -
      (∑ i, -e i * t i / (2 * (1 + t i * x₀) ^ 2)) * (x - x₀)| *
      Real.sqrt (1 - x ^ 2) ≤ 18 * y ^ 2 := by
  rw [sum_mul, ← sum_sub_distrib, ← sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (Real.sqrt_nonneg _)).trans ?_
  rw [sum_mul]
  refine le_trans (b := ∑ i, u i ^ 2 * (y ^ 2 / 2)) (sum_le_sum ?_) ?_
  · intro i _
    have h1 : |t i| ≤ 1 := by
      rw [abs_le]; constructor <;> nlinarith [ht i, sq_nonneg (e i)]
    have h := tilt_pos h1 hx
    rw [phase_remainder _ h.ne' (hp i), hd, show t i * (δ * y) / (1 + t i * x₀) =
      u i * y by rw [hu]; ring, abs_div, abs_mul, abs_of_nonneg (sq_nonneg (u i * y)),
      abs_of_pos (by positivity : 0 < 2 * (1 + t i * x)), div_mul_eq_mul_div,
      div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right (phase_bound (ht i) hx) (sq_nonneg (u i * y))]
  · rw [← sum_mul]
    linarith [mul_le_mul_of_nonneg_right hs (sq_nonneg y)]

end SharpImpulseThresholdRealTwoTapConvolution
