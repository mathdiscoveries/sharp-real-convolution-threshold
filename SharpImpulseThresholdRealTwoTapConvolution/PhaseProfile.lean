/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.ScaledProfile
public import SharpImpulseThresholdRealTwoTapConvolution.FourierModel
public import SharpImpulseThresholdRealTwoTapConvolution.GaussianSamples

/-!
# Scaled amplitudes with their phase and the complex Gaussian model
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset
open scoped Real

open Complex (I)
local notation "J" => Set.Ioo (0:ℝ) π
local notation "P" p:arg y:arg h:arg => (fun x : ℝ => Real.sqrt h * Set.indicator J
  (fun θ => ‖circleValue p θ‖) (y+h*x))
local notation "E" x:arg => Complex.exp (((x:ℝ):ℂ)*I)
local notation "D" => Real.sqrt (2 / π)
local notation "R" x:arg => Real.sqrt (D * Real.exp (-2 * x ^ 2))

/-- The circle function of `p` on the open half-circle near the angle `y`, in the variable
scaled by `h` and multiplied by `√h`, with the linear phase of slope `g` removed. It is zero
where the angle leaves `(0, π)`. -/
def phaseProfile (p : ℝ[X]) (y h g x : ℝ) : ℂ :=
  (Real.sqrt h : ℂ) * Set.indicator J (fun θ => circleValue p θ * E (-(g*θ))) (y+h*x)

theorem phase_profile_norm (p : ℝ[X]) (y h g x : ℝ) :
    ‖phaseProfile p y h g x‖ = (P p y h) x := by
  unfold phaseProfile
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    norm_indicator_eq_indicator_norm]
  simp only [norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one]

theorem phase_profile_measurable (p : ℝ[X]) (y h g : ℝ) :
    Measurable (phaseProfile p y h g) :=
  measurable_const.mul ((((circle_continuous p).mul (by fun_prop :
    Continuous fun θ : ℝ => E (-(g*θ)))).measurable.indicator
    measurableSet_Ioo).comp (by fun_prop : Measurable (fun x : ℝ => y+h*x)))

theorem phase_profile_inversion {n j : ℕ} {p : ℝ[X]} {h : ℝ}
    (hp : p.natDegree ≤ n) (hj : j ≤ n) (y g : ℝ) (hh : 0 < h) :
    |p.coeff j| ≤ Real.sqrt h *
      (‖∫ x : ℝ, E (-(h*(j-g))*x) * phaseProfile p y h g x‖/π) := by
  let f := Set.indicator J (fun x => circleValue p x * E (-(j*x)))
  have hf (x : ℝ) : E (-(h*(j-g))*x) * phaseProfile p y h g x =
      ((Real.sqrt h:ℂ)*E ((j-g)*y)) * f (y+h*x) := by
    unfold phaseProfile
    by_cases hx : y+h*x ∈ J
    · simp only [f,Set.indicator_of_mem hx]
      have he : E (-(h*(j-g))*x) * E (-(g*(y+h*x))) = E ((j-g)*y) * E (-(j*(y+h*x))) := by
        rw [← Complex.exp_add,← Complex.exp_add,← add_mul,← add_mul,← Complex.ofReal_add,
          ← Complex.ofReal_add]
        ring_nf
      linear_combination ((Real.sqrt h:ℂ) * circleValue p (y+h*x)) * he
    · simp [f,Set.indicator_of_notMem hx]
  simp_rw [hf]
  rw [integral_const_mul,Measure.integral_comp_mul_left (fun x => f (y+x)) h,
    integral_add_left_eq_self,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),Complex.norm_exp_ofReal_mul_I,mul_one,norm_smul,
    Real.norm_eq_abs,abs_abs,abs_of_pos (inv_pos.mpr hh),← mul_div_assoc,← mul_assoc,
    ← sq,Real.sq_sqrt hh.le,mul_inv_cancel_left₀ hh.ne',le_div_iff₀' Real.pi_pos]
  unfold f
  rw [integral_indicator measurableSet_Ioo,← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le Real.pi_pos.le]
  apply (inversion_norm hp hj).trans_eq
  congr 1
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  rw [← Complex.exp_conj]
  congr 2
  simp only [map_mul,Complex.conj_ofReal,Complex.conj_I,map_natCast]
  push_cast
  ring

/-- The complex Gaussian model has a Gaussian transform modulus, with a quadratic phase
allowed. -/
theorem chirp_gaussian {m : ℝ} {b ζ : ℂ} (hζ : ‖ζ‖ = 1)
    (he : (∫ x : ℝ, (m * Real.exp (-b.re * x^2))^2) = π) :
    ∃ r : ℝ, 0 < r ∧ ∀ u : ℝ,
      ‖∫ x : ℝ, E (-u*x) * (ζ * (m * Complex.exp (-b * x^2)))‖ / π =
        Real.sqrt (2*r) * R (r*u) := by
  have he' : m^2 * (∫ x : ℝ, Real.exp (-(2*b.re)*x^2)) = π := by
    rw [← integral_const_mul,← he]
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    dsimp only
    rw [mul_pow,sq (Real.exp _),← Real.exp_add]
    ring_nf
  let Z := ∫ x : ℝ, Real.exp (-(2*b.re)*x^2)
  have hz : 0 < Z := pos_of_mul_pos_right (he'.symm ▸ Real.pi_pos : 0 < m^2 * Z) (sq_nonneg _)
  have hb : 0 < b.re := by
    have hi : Integrable (fun x : ℝ => Real.exp (-(2*b.re)*x^2)) := by
      by_contra h
      exact hz.ne' (integral_undef h)
    linarith [integrable_exp_neg_mul_sq_iff.mp hi]
  let r := Real.sqrt b.re / (2 * ‖b‖)
  have hr : 0 < r := (gaussian_scale hb).1
  refine ⟨r,hr,fun u => ?_⟩
  let W := ∫ x : ℝ, Complex.exp (I * (-(u:ℂ)) * x) * Complex.exp (-b * x^2)
  have ht : (∫ x : ℝ, E (-u*x) * (ζ * (m * Complex.exp (-b * x^2)))) = (ζ * m) * W := by
    unfold W
    rw [← integral_const_mul]
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    dsimp only
    rw [show ((-u*x:ℝ):ℂ)*I = I*(-(u:ℂ))*x by push_cast; ring]
    ring
  have h : ‖W‖ ^ 2 / (2 * π * Z) = r * (D * Real.exp (-2*(r*u)^2)) :=
    gaussian_transform hb u
  rw [ht,norm_mul,norm_mul,hζ,one_mul,Complex.norm_real,Real.norm_eq_abs]
  apply le_antisymm <;> apply le_of_sq_le_sq _ (by positivity) <;>
    rw [div_pow,mul_pow |m|,sq_abs,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  all_goals
    have he'' : m^2 = π / Z := (eq_div_iff hz.ne').mpr he'
    rw [he'',mul_assoc 2 r,← h]
    exact le_of_eq (by have := Real.pi_pos; field_simp)

theorem transform_error {F G : ℝ → ℂ} (hf : Integrable F) (hg : Integrable G) (u : ℝ) :
    ‖∫ x : ℝ, E (-u*x) * F x‖ ≤ ‖∫ x : ℝ, E (-u*x) * G x‖ + ∫ x, ‖F x - G x‖ := by
  have hi {F : ℝ → ℂ} (h : Integrable F) :
      Integrable (fun x : ℝ => E (-u*x) * F x) := by
    exact h.bdd_mul (by fun_prop) (c := 1)
      (Eventually.of_forall fun x => (Complex.norm_exp_ofReal_mul_I _).le)
  have hh := norm_sub_norm_le (∫ x : ℝ, E (-u*x) * F x) (∫ x : ℝ, E (-u*x) * G x)
  rw [← sub_le_iff_le_add']
  apply hh.trans
  rw [← integral_sub (hi hf) (hi hg)]
  apply (norm_integral_le_integral_norm _).trans
  apply le_of_eq
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  dsimp only
  rw [← mul_sub,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]

/-- The disjoint interval argument at the end of Section 7 for one scaled response. -/
theorem chirp_samples {n d k : ℕ} {S : Finset ℕ} (hs : sites n d k S) (hd : 0 < d)
    {p : ℝ[X]} (hp : p.natDegree ≤ n) {y h g r : ℝ} (hh : 0 < h) (hr : 0 < r)
    (hf : Integrable (phaseProfile p y h g)) {F : ℝ → ℂ} (hi : Integrable F)
    (hm : ∀ u : ℝ, ‖∫ x : ℝ, E (-u*x) * F x‖/π = Real.sqrt (2*r) * R (r*u)) :
    (∑ j ∈ S, |p.coeff j|) ≤ Real.sqrt ((k/(d:ℝ))/tau) +
      (k * Real.sqrt h) * ((∫ x, ‖phaseProfile p y h g x - F x‖)/π +
        Real.sqrt (2*r) * (2*Real.sqrt D) * r * (d*h)) := by
  let ε := Real.sqrt h * ((∫ x, ‖phaseProfile p y h g x - F x‖)/π)
  have h₁ : Real.sqrt (2*(r*h)) = Real.sqrt h * Real.sqrt (2*r) := by
    rw [← Real.sqrt_mul hh.le]
    ring_nf
  have hb (j : ℕ) (hj : j ∈ S) :
      |p.coeff j| ≤ Real.sqrt (2*(r*h)) * R ((r*h)*(j-g)) + ε := by
    apply (phase_profile_inversion hp (mem_range_succ_iff.mp (hs.1 hj)) y g hh).trans
    apply (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (transform_error hf hi _) Real.pi_pos.le) (Real.sqrt_nonneg _)).trans
    rw [add_div,hm,h₁,mul_add,← mul_assoc,← mul_assoc r]
  have H := normal_samples hd hs.2.2 (mul_pos hr hh) g ε p.coeff hb
  rw [hs.2.1,h₁] at H
  exact H.trans_eq (by unfold ε; ring)

theorem complex_dct {F : ℕ → ℝ → ℂ} {G : ℝ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ i, Measurable (F i)) (hg : Measurable G)
    (hb : ∀ i x, ‖F i x‖ ≤ M * Real.exp (1 - |x| / 32))
    (hl : ∀ x, Tendsto (fun i => F i x) atTop (𝓝 (G x)))
    (he : ∀ i, (∫ x, ‖F i x‖^2) = π) :
    (∫ x, ‖G x‖^2) = π ∧ (∀ i, Integrable (F i)) ∧ Integrable G ∧
    Tendsto (fun i => ∫ x, ‖F i x - G x‖) atTop (𝓝 0) := by
  have hi := profile_integrable.const_mul M
  have hg' (x : ℝ) : ‖G x‖ ≤ M * Real.exp (1 - |x| / 32) :=
    le_of_tendsto (hl x).norm (Eventually.of_forall fun i => hb i x)
  refine ⟨(profile_dct (f := fun i x => ‖F i x‖) (g := fun x => ‖G x‖) hM
    (fun i => (hf i).norm) hg.norm (fun i x => by rw [abs_norm]; exact hb i x)
    (fun x => (hl x).norm) he).1,fun i => hi.mono' (hf i).aestronglyMeasurable
    (Eventually.of_forall (hb i)),hi.mono' hg.aestronglyMeasurable
    (Eventually.of_forall hg'),?_⟩
  rw [← integral_zero ℝ ℝ (μ := volume)]
  apply tendsto_integral_of_dominated_convergence
    (fun x => M * Real.exp (1 - |x| / 32) + M * Real.exp (1 - |x| / 32))
  · exact fun i => ((hf i).sub hg).norm.aestronglyMeasurable
  · exact hi.add hi
  · intro i
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs,abs_norm]
    exact (norm_sub_le _ _).trans (add_le_add (hb i x) (hg' x))
  · exact Eventually.of_forall fun x => by simpa using ((hl x).sub_const (G x)).norm

end SharpImpulseThresholdRealTwoTapConvolution
