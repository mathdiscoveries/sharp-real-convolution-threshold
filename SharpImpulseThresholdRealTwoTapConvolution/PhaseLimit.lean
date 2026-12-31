/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.PhaseProfile
public import SharpImpulseThresholdRealTwoTapConvolution.WaveAmplitude
public import SharpImpulseThresholdRealTwoTapConvolution.InteriorScale
public import SharpImpulseThresholdRealTwoTapConvolution.SineExpansion
public import SharpImpulseThresholdRealTwoTapConvolution.Polar

/-!
# Pointwise limit of scaled amplitudes with bounded phase variation
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset
open scoped Real

open Complex (I)
local notation "J" => Set.Ioo (0:ℝ) π
local notation "E" x:arg => Complex.exp (((x:ℝ):ℂ)*I)

variable {n : ℕ} {p : ℝ[X]} {t : Fin n → ℝ} {y δ h A M B : ℝ}

/-- The argument factor of the amplitude varies little near an interior peak, from (8). -/
theorem Wave.unit_change (w : Wave p t y δ h A M B) {v : ℝ} (hv : |v| < Real.sin y/h/2) :
    ‖amplitude p A M (y+h*v)/(‖amplitude p A M (y+h*v)‖:ℂ) -
      amplitude p A M y/(‖amplitude p A M y‖:ℂ)‖ ≤
      36*(|v|+|v|^2/2)^2*|v| * (Real.sin y/h)⁻¹ := by
  obtain ⟨_,hh,_⟩ := w.scales
  have hsin : 0 < Real.sin y := by
    have h₁ := (abs_nonneg v).trans_lt hv
    have h₂ : Real.sin y = Real.sin y/h/2*(2*h) := by field_simp
    rw [h₂]
    positivity
  have hr : h*|v| < Real.sin y/2 := by
    rw [div_right_comm,lt_div_iff₀ hh] at hv
    linarith
  let S := Metric.closedBall y (h*|v|)
  have hS (x : ℝ) (hx : x ∈ S) : x ∈ J ∧ |x-y| ≤ h*|v| ∧ Real.sin y/2 ≤ Real.sin x := by
    have hx' : |x-y| ≤ h*|v| := by simpa [S,Real.dist_eq] using hx
    refine ⟨?_,hx',?_⟩
    · have := (interior_window (h := h) (v := (x-y)/h) w.angle hh (by
        rw [abs_div,abs_of_pos hh,div_lt_div_iff_of_pos_right hh]
        linarith)).2
      rwa [mul_div_cancel₀ _ hh.ne',add_sub_cancel] at this
    · have h₁ := Real.abs_sin_sub_sin_le x y
      have := (abs_le.mp h₁).1
      linarith
  have hd (x : ℝ) (hx : x ∈ S) :
      HasDerivWithinAt (fun x => amplitude p A M x/(‖amplitude p A M x‖:ℂ))
        (amplitude p A M x/(‖amplitude p A M x‖:ℂ) *
          ((logDeriv (amplitude p A M) x).im * I)) S x := by
    have hx₁ := (hS x hx).1
    apply (unit_derivative ((amplitude_smooth p A M).differentiable (by norm_num) x) ?_).hasDerivWithinAt
    rw [← norm_ne_zero_iff,amplitude_norm]
    exact norm_ne_zero_iff.mpr (w.regular x hx₁)
  have hb (x : ℝ) (hx : x ∈ S) : ‖amplitude p A M x/(‖amplitude p A M x‖:ℂ) *
      ((logDeriv (amplitude p A M) x).im * I)‖ ≤ 36*(|v|+|v|^2/2)^2/Real.sin y := by
    obtain ⟨hx₁,hx₂,hx₃⟩ := hS x hx
    have hn : amplitude p A M x ≠ 0 := by
      rw [← norm_ne_zero_iff,amplitude_norm]
      exact norm_ne_zero_iff.mpr (w.regular x hx₁)
    rw [norm_mul,norm_div,Complex.norm_real,norm_norm,div_self (norm_ne_zero_iff.mpr hn),
      one_mul,norm_mul,Complex.norm_real,Complex.norm_I,mul_one,Real.norm_eq_abs,
      le_div_iff₀ hsin]
    have h₁ := w.phase_velocity hx₁
    have h₂ := w.distance (Set.Ioo_subset_Icc_self hx₁)
    have h₃ : |x-y|/h ≤ |v| := by rwa [div_le_iff₀ hh,mul_comm]
    have h₄ : |Real.cos x-Real.cos y|/δ ≤ |v|+|v|^2/2 := by
      apply h₂.trans
      have : 0 ≤ |x-y|/h := by positivity
      gcongr
    have h₅ : (|Real.cos x-Real.cos y|/δ)^2 ≤ (|v|+|v|^2/2)^2 := by
      have := w.width_pos
      gcongr
    have h₆ := mul_le_mul_of_nonneg_left hx₃ (abs_nonneg (logDeriv (amplitude p A M) x).im)
    linarith
  have hy₀ : y ∈ S := Metric.mem_closedBall_self (by positivity)
  have hy₁ : y+h*v ∈ S := by simp [S,abs_of_pos hh]
  have h₁ := (convex_closedBall y (h*|v|)).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb hy₀ hy₁
  apply h₁.trans_eq
  rw [add_sub_cancel_left,Real.norm_eq_abs,abs_mul,abs_of_pos hh,inv_div]
  ring

/-- Quadratic form of the tangent phase around an interior peak. -/
theorem Wave.phase_change (w : Wave p t y δ h A M B) (hy : 0 < Real.sin y) (v : ℝ) :
    |M*(Real.sin (y+h*v) - Real.sin y - Real.cos y*(h*v)) - (-(M*δ*h)*v^2/2)| ≤
      |M*δ*h| * (|v|^3+v^2/2)*(Real.sin y/h)⁻¹ := by
  obtain ⟨hs,hh,_,hle,hle',hδ,_⟩ := w.scales
  set s := Real.sqrt (1 - Real.cos y ^ 2 + δ)
  have h₁ := sine_cubic y (h*v)
  have h₂ : M*(Real.sin (y+h*v) - Real.sin y - Real.cos y*(h*v)) - (-(M*δ*h)*v^2/2) =
      M*((Real.sin (y+h*v) - Real.sin y - Real.cos y*(h*v) + Real.sin y*(h*v)^2/2) +
        h^2*v^2/2*(s-Real.sin y)) := by
    rw [hδ]
    ring
  rw [h₂,abs_mul,abs_mul,abs_mul,abs_of_pos hh,abs_of_pos w.width_pos]
  rw [abs_mul,abs_of_pos hh] at h₁
  have h₃ : |h^2*v^2/2*(s-Real.sin y)| ≤ h^2*v^2/2*h := by
    rw [abs_of_nonneg (mul_nonneg (by positivity) (by linarith))]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith
  calc _ ≤ |M| * ((h*|v|)^3+h^2*v^2/2*h) :=
        mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add h₁ h₃)) (abs_nonneg M)
    _ = |M| * h^2*(|v|^3+v^2/2)*h*1 := by ring
    _ ≤ |M| * h^2*(|v|^3+v^2/2)*h*(s*(Real.sin y)⁻¹) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rwa [← div_eq_mul_inv,le_div_iff₀ hy,one_mul]
    _ = _ := by
        rw [inv_div,show |M| * δ*h = |M| * (h*s)*h by rw [← hδ]]
        ring

/-- The scaled response split into its modulus, the argument at the peak, and the change of
argument away from it. -/
theorem phase_profile_split (p : ℝ[X]) (y h A M v : ℝ) (hx : y+h*v ∈ J)
    (hp : circleValue p (y+h*v) ≠ 0) :
    phaseProfile p y h (A+M*Real.cos y) v = (‖phaseProfile p y h (A+M*Real.cos y) v‖:ℂ) *
      (amplitude p A M (y+h*v)/(‖amplitude p A M (y+h*v)‖:ℂ)) *
      (E (M*(Real.sin y-Real.cos y*y)) *
        E (M*(Real.sin (y+h*v) - Real.sin y - Real.cos y*(h*v)))) := by
  have hn : (‖circleValue p (y+h*v)‖:ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hp)
  rw [phase_profile_norm]
  dsimp only
  rw [amplitude_norm]
  unfold phaseProfile
  rw [Set.indicator_of_mem hx,Set.indicator_of_mem hx]
  unfold amplitude
  have he : E (-((A+M*Real.cos y)*(y+h*v))) = E (-(A*(y+h*v)+M*Real.sin (y+h*v))) *
      (E (M*(Real.sin y-Real.cos y*y)) *
        E (M*(Real.sin (y+h*v) - Real.sin y - Real.cos y*(h*v)))) := by
    rw [← Complex.exp_add,← Complex.exp_add,← add_mul,← add_mul,← Complex.ofReal_add,
      ← Complex.ofReal_add]
    ring_nf
  rw [he]
  push_cast
  field_simp

/-- The pointwise limit before (17). The constant unit factor is a limit of the arguments at
the peak. -/
theorem chirp_point {n : ℕ → ℕ} {t : ∀ i, Fin (n i) → ℝ} {p : ℕ → ℝ[X]}
    {y δ h A M B : ℕ → ℝ} {m b μ v : ℝ} {ζ : ℂ}
    (w : ∀ i, Wave (p i) (t i) (y i) (δ i) (h i) (A i) (M i) (B i))
    (hi : Tendsto (fun i => Real.sin (y i)/h i) atTop atTop)
    (hμ : Tendsto (fun i => M i*δ i*h i) atTop (𝓝 μ))
    (hζ : Tendsto (fun i => amplitude (p i) (A i) (M i) (y i)/
      (‖amplitude (p i) (A i) (M i) (y i)‖:ℂ) *
        E (M i*(Real.sin (y i)-Real.cos (y i)*y i))) atTop (𝓝 ζ))
    (hm : Tendsto (fun i => ‖phaseProfile (p i) (y i) (h i) (A i+M i*Real.cos (y i)) v‖)
      atTop (𝓝 (m * Real.exp (-b*v^2)))) :
    Tendsto (fun i => phaseProfile (p i) (y i) (h i) (A i+M i*Real.cos (y i)) v) atTop
      (𝓝 (ζ * (m * Complex.exp (-((b:ℂ)+((μ/2:ℝ):ℂ)*I) * v^2)))) := by
  have hinv : Tendsto (fun i => (Real.sin (y i)/h i)⁻¹) atTop (𝓝 0) := hi.inv_tendsto_atTop
  have hev : ∀ᶠ i in atTop, |v| < Real.sin (y i)/h i/2 :=
    (hi.atTop_div_const (by norm_num)).eventually (eventually_gt_atTop |v|)
  have h₁ : Tendsto (fun i => amplitude (p i) (A i) (M i) (y i+h i*v)/
      (‖amplitude (p i) (A i) (M i) (y i+h i*v)‖:ℂ) - amplitude (p i) (A i) (M i) (y i)/
      (‖amplitude (p i) (A i) (M i) (y i)‖:ℂ)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (hev.mono fun i h => (w i).unit_change h)
    have h₀ := hinv.const_mul (36*(|v|+|v|^2/2)^2*|v|)
    rwa [mul_zero] at h₀
  have h₂ : Tendsto (fun i => M i*(Real.sin (y i+h i*v) - Real.sin (y i) -
      Real.cos (y i)*(h i*v))) atTop (𝓝 (-μ*v^2/2)) := by
    have h₃ : Tendsto (fun i => M i*(Real.sin (y i+h i*v) - Real.sin (y i) -
        Real.cos (y i)*(h i*v)) - (-(M i*δ i*h i)*v^2/2)) atTop (𝓝 0) := by
      apply squeeze_zero_norm' (a := fun i => |M i*δ i*h i| * (|v|^3+v^2/2)*
        (Real.sin (y i)/h i)⁻¹)
      · filter_upwards [hi.eventually (eventually_gt_atTop 0)] with i hi'
        obtain ⟨_,hh,_⟩ := (w i).scales
        exact (w i).phase_change ((div_pos_iff_of_pos_right hh).mp hi') v
      · simpa using (hμ.abs.mul_const (|v|^3+v^2/2)).mul hinv
    have h₄ := h₃.add ((hμ.neg.mul_const (v^2)).div_const 2)
    simpa using h₄
  have h₅ : Tendsto (fun i => E (M i*(Real.sin (y i+h i*v) - Real.sin (y i) -
      Real.cos (y i)*(h i*v)))) atTop (𝓝 (E (-μ*v^2/2))) :=
    (show Continuous (fun x : ℝ => E x) by fun_prop).continuousAt.tendsto.comp h₂
  have h₆ : Tendsto (fun i => E (M i*(Real.sin (y i)-Real.cos (y i)*y i)) *
      (amplitude (p i) (A i) (M i) (y i+h i*v)/
      (‖amplitude (p i) (A i) (M i) (y i+h i*v)‖:ℂ) - amplitude (p i) (A i) (M i) (y i)/
      (‖amplitude (p i) (A i) (M i) (y i)‖:ℂ))) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,norm_zero] using h₁.norm
  have h₇ := ((Complex.continuous_ofReal.continuousAt.tendsto.comp hm).mul
    (hζ.add h₆)).mul h₅
  have he : ((m * Real.exp (-b*v^2):ℝ):ℂ) * (ζ+0) * E (-μ*v^2/2) =
      ζ * (m * Complex.exp (-((b:ℂ)+((μ/2:ℝ):ℂ)*I) * v^2)) := by
    rw [show -((b:ℂ)+((μ/2:ℝ):ℂ)*I) * v^2 = ((-b*v^2:ℝ):ℂ) + ((-μ*v^2/2:ℝ):ℂ)*I by
      push_cast; ring,Complex.exp_add]
    push_cast
    ring
  rw [he] at h₇
  apply h₇.congr'
  filter_upwards [hev] with i hv
  obtain ⟨_,hh,_⟩ := (w i).scales
  have hv' : |v| < Real.sin (y i)/h i := by linarith [abs_nonneg v]
  have hx := (interior_window (w i).angle hh hv').2
  refine Eq.trans ?_ (phase_profile_split _ _ _ _ _ _ hx ((w i).regular _ hx)).symm
  simp only [Function.comp_apply]
  ring

end SharpImpulseThresholdRealTwoTapConvolution
