/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.AngularMass
public import SharpImpulseThresholdRealTwoTapConvolution.SignedDifference
public import SharpImpulseThresholdRealTwoTapConvolution.Spectrum

/-!
# Endpoint control of separated coefficients from a moving exponential peak
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset

open scoped Real
local notation "J" => Set.Icc (0:ℝ) π

/-- Absorb the second moment by doubling the decay length. -/
theorem exponential_moment {x y h : ℝ} (hh : 0 < h) :
    (x-y)^2 * Real.exp (1 - |x-y| / (16*h)) ≤
      (64*h)^2 * Real.exp (1 - |x-y| / (16*(2*h))) := by
  let r := |x-y| / (64*h)
  have hr : 0 ≤ r := by unfold r; positivity
  have hsq := pow_le_pow_left₀ hr (show r ≤ Real.exp r by linarith [Real.add_one_le_exp r]) 2
  have he : (x-y)^2 = (64*h)^2 * r^2 := by
    rw [← mul_pow, show 64*h*r = |x-y| from mul_div_cancel₀ _ (by positivity),sq_abs]
  rw [he,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply (mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le).trans
  rw [sq, ← Real.exp_add, ← Real.exp_add]
  exact le_of_eq (congrArg Real.exp (by unfold r; ring))

theorem endpoint_sign (y : ℝ) :
    ∃ σ : ℝ, |σ| = 1 ∧ ∀ x : ℝ, 2 - 2*σ*Real.cos x ≤
      2 * (min y (π-y))^2 + 2 * (x-y)^2 := by
  rcases le_total y (π-y) with h | h
  · refine ⟨1,abs_one,fun x => ?_⟩
    rw [min_eq_left h]
    nlinarith [Real.one_sub_sq_div_two_le_cos (x := x),sq_nonneg (x-2*y)]
  · refine ⟨-1,by norm_num,fun x => ?_⟩
    have hl := Real.one_sub_sq_div_two_le_cos (x := π-x)
    rw [Real.cos_pi_sub] at hl
    rw [min_eq_right h]
    nlinarith [sq_nonneg (π+x-2*y)]

theorem endpoint_moment {y h A : ℝ} (hy : y ∈ J) (hh : 0 < h)
    (ha : 0 ≤ A) (ha' : h*A ≤ 2 * Real.exp 1 * π)
    (f : ℝ → ℝ) (hf : Continuous f) (hn : ∀ x, 0 ≤ f x)
    (hi : (∫ x in (0:ℝ)..π, f x) ≤ π)
    (hb : ∀ x ∈ J, f x ≤ Real.exp (1 - |x-y| / (16*h)) * A) :
    ∃ σ : ℝ, |σ| = 1 ∧ (∫ x in (0:ℝ)..π, (2 - 2*σ*Real.cos x) * f x) ≤
      π * (2 * (min y (π-y))^2 + 1048576 * Real.exp 1 ^ 2 * h^2) := by
  obtain ⟨σ,hσ,hsg⟩ := endpoint_sign y
  let g := fun x => Real.exp (1 - |x-y| / (16*(2*h)))
  let B := 2 * (min y (π-y))^2
  let C := 2 * (64*h)^2 * A
  have he (x : ℝ) (hx : x ∈ J) :
      (2 - 2*σ*Real.cos x) * f x ≤ B * f x + C * g x := by
    apply (mul_le_mul_of_nonneg_right (hsg x) (hn x)).trans
    unfold B C g
    linarith only [mul_le_mul_of_nonneg_right (exponential_moment (x := x) (y := y) hh) ha,
      mul_le_mul_of_nonneg_left (hb x hx) (sq_nonneg (x-y))]
  have hf' : IntervalIntegrable (fun x => B * f x) volume 0 π := (continuous_const (y := B) |>.mul hf).intervalIntegrable (μ := volume) 0 π
  have hg : Continuous g := by unfold g; fun_prop
  have hg' : IntervalIntegrable (fun x => C * g x) volume 0 π := (continuous_const (y := C) |>.mul hg).intervalIntegrable (μ := volume) 0 π
  refine ⟨σ,hσ,le_trans (intervalIntegral.integral_mono_on Real.pi_pos.le
    ((show Continuous (fun x => (2 - 2*σ*Real.cos x) * f x) by fun_prop).intervalIntegrable _ _)
    (hf'.add hg') he) ?_⟩
  rw [intervalIntegral.integral_add hf' hg', intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  have hB : 0 ≤ B := by unfold B; positivity
  have hC : 0 ≤ C := by unfold C; positivity
  have h₁ := mul_le_mul_of_nonneg_left hi hB
  have h₂ := mul_le_mul_of_nonneg_left (exponential_area hy (show 0 < 2*h by positivity)) hC
  unfold B at h₁
  unfold C at h₂
  unfold B C g
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left ha'
    (show 0 ≤ h^2 * Real.exp 1 by positivity)]

/-- A finite form of (16). The same center and scale work for every spacing and
selection. The error uses the nearer angular endpoint. -/
theorem endpoint_samples {L : ℕ} {a b : Fin L → ℝ} (hab : ∀ i, a i ^ 2 + b i ^ 2 ≠ 0)
    (hu : (∑ i ∈ range (L+1), (response a b).coeff i ^ 2) ≤ 1) :
    ∃ y ∈ J, ∃ δ : ℝ, 0 < δ ∧ δ ≤ 2 ∧
      let h := δ / Real.sqrt (1 - Real.cos y ^ 2 + δ)
      let t := fun i => 2 * a i * b i / (a i^2 + b i^2)
      let u := fun i => t i * δ / (1 + t i * Real.cos y)
      |∑ i, u i| ≤ 2 ∧ (∑ i, u i ^ 2) ≤ 36 ∧
      ∀ {S : Finset ℕ} {k d : ℕ}, sites L d k S → 0 < d →
        (∑ j ∈ S, |(response a b).coeff j|) ≤ Real.sqrt (k / (d : ℝ)) +
          Real.sqrt (k * (d : ℝ) * (2 * (min y (π-y))^2 + 1048576 * Real.exp 1 ^ 2 * h^2)) := by
  let t := fun i => 2 * a i * b i / (a i^2 + b i^2)
  have ht (i : Fin L) : |t i| ≤ 1 := by
    unfold t
    rw [abs_le]
    constructor <;> nlinarith [tap_circle (hab i),
      sq_nonneg ((b i^2 - a i^2) / (a i^2 + b i^2))]
  obtain ⟨y,hy,δ,hd,hd',hp,_,_,h₁,h₂,hl,_,hr⟩ := angular_peak ht
  let h := δ / Real.sqrt (1 - Real.cos y ^ 2 + δ)
  let G := fun x => ∏ i, (1 + t i * Real.cos x)
  let B := ∏ i, (a i^2 + b i^2)
  let f := fun x => Complex.normSq (circleValue (response a b) x)
  have hb : 0 ≤ B := prod_nonneg (fun i _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hf : Continuous f := Complex.continuous_normSq.comp (circle_continuous _)
  have he (x : ℝ) : f x = B * G x := response_energy hab (fun _ => rfl) x
  have hi : (∫ x in (0:ℝ)..π, f x) ≤ π := by
    unfold f
    rw [half_energy (response_degree a b)]
    exact mul_le_of_le_one_right Real.pi_pos.le hu
  have ha : h * (B * G y) ≤ 2 * Real.exp 1 * π := by
    have hi' := hi
    simp_rw [he,intervalIntegral.integral_const_mul] at hi'
    change h / 2 * (Real.exp (-1) * G y) ≤ ∫ x in (0:ℝ)..π, G x at hl
    have hle := (mul_le_mul_of_nonneg_left hl hb).trans hi'
    rw [Real.exp_neg] at hle
    have ee := mul_le_mul_of_nonneg_left hle (Real.exp_pos 1).le
    have hp' := Real.exp_pos 1
    field_simp at ee
    linarith
  have hbound (x : ℝ) (hx : x ∈ J) : f x ≤ Real.exp (1 - |x-y| / (16*h)) * (B * G y) := by
    rw [he,mul_left_comm (Real.exp _)]
    exact mul_le_mul_of_nonneg_left (hr x hx) hb
  obtain ⟨σ,hσ,hm⟩ := endpoint_moment hy (angular_size hy hd).2.1
    (mul_nonneg hb (zero_le_one.trans hp)) ha f hf (fun _ => Complex.normSq_nonneg _) hi hbound
  refine ⟨y,hy,δ,hd,hd',h₁,h₂,?_⟩
  intro S k d hs hd''
  apply signed_integral_bound hs hd'' (response_degree a b) _ hσ hm
  rw [show L+d = L+(d-1)+1 by omega,energy_pad]
  exact hu

end SharpImpulseThresholdRealTwoTapConvolution
