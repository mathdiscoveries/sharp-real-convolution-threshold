/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.AngularMass
public import SharpImpulseThresholdRealTwoTapConvolution.Spectrum

/-!
# Monotonicity on either side of a spectral peak
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset
open scoped Real


local notation "J" => Set.Icc (0:ℝ) π
local notation "D" => Set.Icc (-1:ℝ) 1
local notation "F" t:arg x:arg => (∏ i, (1 + t i * x))

variable {n : ℕ} {t a b : Fin n → ℝ}

theorem tilt_nonneg {x : ℝ} (ht : ∀ i, |t i| ≤ 1) (hx : x ∈ D) :
    0 ≤ F t x := by
  refine prod_nonneg fun i _ => ?_
  have hh : |t i * x| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul (ht i) (abs_le.mpr hx) (abs_nonneg x) zero_le_one).trans_eq (one_mul _)
  linarith [(abs_le.mp hh).1]

theorem between_peak (ht : ∀ i, |t i| ≤ 1) {x y z : ℝ} (hx : x ∈ D)
    (hy : y ∈ D) (hz : z ∈ Set.uIcc y x) (hp : F t x ≤ F t y) :
    F t x ≤ F t z := by
  have hnn := tilt_nonneg ht hx
  rcases hnn.eq_or_lt with h | h
  · rw [← h]
    exact tilt_nonneg ht (Set.ordConnected_Icc.uIcc_subset hy hx hz)
  rw [← segment_eq_uIcc, segment_eq_image] at hz
  obtain ⟨r,hr,rfl⟩ := hz
  simp only [smul_eq_mul]
  have hx' := peak_positive ht hx h
  have hy' := peak_positive ht hy (h.trans_le hp)
  rw [← Real.log_le_log_iff h (segment_log t hy' hx' hr).1]
  apply le_trans _ (segment_concavity t hy' hx' hr)
  linarith [mul_le_mul_of_nonneg_left (Real.log_le_log h hp) (sub_nonneg.mpr hr.2)]

theorem spectral_unimodal (hab : ∀ i, a i^2 + b i^2 ≠ 0)
    (he : ∀ i, t i = 2*a i*b i/(a i^2+b i^2)) (ht : ∀ i, |t i| ≤ 1)
    {y : ℝ} (hy : y ∈ J) (hm : ∀ z ∈ D, F t z ≤ F t (Real.cos y)) :
    MonotoneOn (fun x => ‖circleValue (response a b) x‖) (Set.Icc 0 y) ∧
    AntitoneOn (fun x => ‖circleValue (response a b) x‖) (Set.Icc y π) := by
  have hf (x z : ℝ) (hz : Real.cos z ∈ Set.uIcc (Real.cos y) (Real.cos x)) :
      ‖circleValue (response a b) x‖ ≤ ‖circleValue (response a b) z‖ := by
    have hc (u : ℝ) : Real.cos u ∈ D := ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq,
      response_energy hab he,response_energy hab he]
    exact mul_le_mul_of_nonneg_left (between_peak ht (hc x) (hc y) hz (hm _ (hc x)))
      (prod_nonneg fun i _ => by positivity)
  constructor
  · intro x hx z hz h
    apply hf
    exact Set.mem_uIcc_of_le
      (Real.cos_le_cos_of_nonneg_of_le_pi hz.1 hy.2 hz.2)
      (Real.cos_le_cos_of_nonneg_of_le_pi hx.1 (hz.2.trans hy.2) h)
  · intro z hz x hx h
    apply hf
    exact Set.mem_uIcc_of_ge
      (Real.cos_le_cos_of_nonneg_of_le_pi (hy.1.trans hz.1) hx.2 h)
      (Real.cos_le_cos_of_nonneg_of_le_pi hy.1 hz.2 hz.1)

end SharpImpulseThresholdRealTwoTapConvolution
