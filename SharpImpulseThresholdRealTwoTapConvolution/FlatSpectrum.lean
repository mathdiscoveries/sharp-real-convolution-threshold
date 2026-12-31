/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.Spectrum
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Spectral tests for responses close in energy to a delay
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset
open scoped Real


open scoped ComplexConjugate

/-- Test the modulus against one Fourier mode, keeping its unnormalized amplitude. -/
theorem delay_defect {L j : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ L) (hj : j ≤ L) :
    (∫ x in (0:ℝ)..π, (‖circleValue p x‖ - |p.coeff j|)^2) ≤
      π * ((∑ i ∈ range (L+1), p.coeff i^2) - p.coeff j^2) := by
  let z := fun x : ℝ => Complex.exp ((j:ℂ) * (x * Complex.I))
  let f := fun x => (circleValue p x * conj (z x)).re
  have hc := circle_continuous p
  have hf : Continuous f := by unfold f z; fun_prop
  have hz (x : ℝ) : ‖z x‖ = 1 := by
    unfold z
    rw [Complex.norm_exp]
    simp
  have h₁ := (Complex.continuous_normSq.comp hc).intervalIntegrable (μ := volume) 0 π
  have h₂ : IntervalIntegrable (fun x => 2*p.coeff j*f x) volume 0 π := ((continuous_const (y := 2*p.coeff j)).mul hf).intervalIntegrable (μ := volume) 0 π
  have h₃ : IntervalIntegrable (fun _ : ℝ => p.coeff j^2) volume 0 π := intervalIntegrable_const
  refine le_trans (intervalIntegral.integral_mono_on Real.pi_pos.le
    ((show Continuous (fun x => (‖circleValue p x‖ - |p.coeff j|)^2) by fun_prop).intervalIntegrable _ _)
    ((h₁.sub h₂).add h₃) ?_) ?_
  · intro x _
    have h : |f x| ≤ ‖circleValue p x‖ := by
      unfold f
      apply (Complex.abs_re_le_norm _).trans
      rw [norm_mul,RCLike.norm_conj,hz,mul_one]
    have ha : p.coeff j * f x ≤ |p.coeff j| * ‖circleValue p x‖ := (le_abs_self (p.coeff j * f x)).trans (by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left h (abs_nonneg _))
    dsimp only [Function.comp_apply]
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [sq_abs (p.coeff j)]
  · rw [intervalIntegral.integral_add (h₁.sub h₂) h₃, intervalIntegral.integral_sub h₁ h₂,
      intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul]
    change (∫ x in (0:ℝ)..π, Complex.normSq (circleValue p x)) -
      2*p.coeff j * (∫ x in (0:ℝ)..π, f x) + _ ≤ _
    rw [half_energy hp, show (∫ x in (0:ℝ)..π, f x) = π*p.coeff j from half_inversion hp hj]
    linarith

/-- In each test interval find a point at which both reflected errors are small. -/
theorem reflected_test {f : ℝ → ℝ} (hf : Continuous f) {e : ℝ} (he : 0 < e)
    (hi : (∫ x in (0:ℝ)..π, f x ^ 2) ≤ π * e^2) {a : ℝ}
    (ha : 0 ≤ a) (hb : a+1/4 ≤ π) :
    ∃ x ∈ Set.Icc a (a+1/4), |f x| ≤ 8*e ∧ |f (π-x)| ≤ 8*e := by
  let g := fun x => f x ^ 2
  let h := fun x => g (π-x)
  have hg : Continuous g := hf.pow 2
  have hh : Continuous h := hg.comp (continuous_const.sub continuous_id')
  have hl : a ≤ a+1/4 := by linarith
  have hg' := hg.intervalIntegrable (μ := volume) a (a+1/4)
  have hh' := hh.intervalIntegrable (μ := volume) a (a+1/4)
  have hn : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 π)] (fun x => g x + h x) :=
    Eventually.of_forall (fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
  have h₁ := hg.intervalIntegrable (μ := volume) 0 π
  have h₂ := hh.intervalIntegrable (μ := volume) 0 π
  have hu := intervalIntegral.integral_mono_interval ha hl hb hn (h₁.add h₂)
  rw [intervalIntegral.integral_add h₁ h₂,show (∫ x in (0:ℝ)..π, h x) =
      ∫ x in (0:ℝ)..π, g x by
        unfold h
        rw [intervalIntegral.integral_comp_sub_left,sub_self,sub_zero]] at hu
  by_contra! hn'
  have hw (x : ℝ) (hx : x ∈ Set.Icc a (a+1/4)) : (8*e)^2 ≤ g x + h x := by
    unfold h g
    by_cases h' : |f x| ≤ 8*e
    · have hsq := pow_le_pow_left₀ (by positivity) (hn' x hx h').le 2
      rw [sq_abs] at hsq
      linarith [sq_nonneg (f x)]
    · have hsq := pow_le_pow_left₀ (by positivity) (le_of_not_ge h') 2
      rw [sq_abs] at hsq
      linarith [sq_nonneg (f (π-x))]
  have hw' := (intervalIntegral.integral_mono_on hl
    (intervalIntegrable_const (c := (8*e)^2)) (hg'.add hh') hw).trans hu
  rw [intervalIntegral.integral_const,smul_eq_mul] at hw'
  change (∫ x in (0:ℝ)..π, g x) ≤ π * e^2 at hi
  nlinarith [mul_le_mul_of_nonneg_right Real.pi_le_four (sq_nonneg e)]

end SharpImpulseThresholdRealTwoTapConvolution
