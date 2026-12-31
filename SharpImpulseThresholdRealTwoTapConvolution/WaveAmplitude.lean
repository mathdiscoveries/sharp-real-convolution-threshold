/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.Wave
public import SharpImpulseThresholdRealTwoTapConvolution.FixedAmplitude

/-!
# Amplitudes after removing the tangent phase
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset
open scoped Real

open Complex (I)
local notation "E" x:arg => Complex.exp (((x:ℝ):ℂ)*I)
local notation "J" => Set.Icc (0:ℝ) π
local notation "F" t:arg x:arg => (∏ i, (1 + t i * x))

/-- The values on the circle after division by the phase factor with velocity
`A + M * cos`. -/
def amplitude (p : ℝ[X]) (A M x : ℝ) : ℂ := circleValue p x * E (-(A*x + M*Real.sin x))

theorem amplitude_smooth (p : ℝ[X]) (A M : ℝ) : ContDiff ℝ 1 (amplitude p A M) := by
  have h₁ : ContDiff ℝ 1 (circleValue p) := by
    have h := (fixed_amplitude p 0).1
    simpa using h
  have ho : ContDiff ℝ 1 (fun x : ℝ => (x:ℂ)) := Complex.ofRealCLM.contDiff
  have h₂ : ContDiff ℝ 1 (fun x : ℝ => -(A*x + M*Real.sin x)) := by fun_prop
  exact h₁.mul (((ho.comp h₂).mul contDiff_const).cexp)

theorem amplitude_norm (p : ℝ[X]) (A M x : ℝ) : ‖amplitude p A M x‖ = ‖circleValue p x‖ := by
  rw [amplitude,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one]

theorem amplitude_mul (p : ℝ[X]) (A M x : ℝ) :
    amplitude p A M x * E (A*x + M*Real.sin x) = circleValue p x := by
  rw [amplitude,mul_assoc,← Complex.exp_add,← add_mul,← Complex.ofReal_add,neg_add_cancel]
  simp

theorem amplitude_velocity {p : ℝ[X]} {A M x : ℝ} (h : circleValue p x ≠ 0) :
    logDeriv (amplitude p A M) x = logDeriv (circleValue p) x - ((A + M*Real.cos x:ℝ):ℂ)*I := by
  have h₁ : ContDiff ℝ 1 (circleValue p) := by
    have h := (fixed_amplitude p 0).1
    simpa using h
  have hd : HasDerivAt (fun x : ℝ => -(A*x + M*Real.sin x)) (-(A*1 + M*Real.cos x)) x :=
    (((hasDerivAt_id x).const_mul A).add ((Real.hasDerivAt_sin x).const_mul M)).neg
  have he := (hd.ofReal_comp.mul_const I).cexp
  change logDeriv (circleValue p * fun x => E (-(A*x + M*Real.sin x))) x = _
  rw [logDeriv_mul x h (Complex.exp_ne_zero _) (h₁.differentiable (by norm_num) x)
    he.differentiableAt,logDeriv_apply (fun x : ℝ => E (-(A*x + M*Real.sin x))),he.deriv,
    mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
  push_cast
  ring

theorem product_deriv {n : ℕ} {t : Fin n → ℝ} {x : ℝ} (h : ∀ i, 1 + t i * x ≠ 0) :
    HasDerivAt (fun x => F t x) (F t x * ∑ i, t i / (1 + t i * x)) x := by
  have hd := HasDerivAt.fun_finsetProd (u := univ) (fun i _ => (tilt_deriv (t i) x))
  convert hd using 1
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← mul_prod_erase _ _ (mem_univ i),smul_eq_mul]
  field_simp [h i]

variable {n : ℕ} {p : ℝ[X]} {t : Fin n → ℝ} {y δ h A M B T : ℝ}

theorem Wave.scales (w : Wave p t y δ h A M B) :
    let s := Real.sqrt (1 - Real.cos y ^ 2 + δ)
    0 < s ∧ 0 < h ∧ h ≤ s ∧ Real.sin y ≤ s ∧ s ≤ Real.sin y + h ∧ δ = h*s ∧ h ≤ 3/2 ∧
      s ≤ 2 := by
  intro s
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := angular_size w.angle w.width_pos
  rw [← w.scale] at h₂ h₃ h₅
  have hd : δ = h*s := by rw [w.scale]; exact (div_mul_cancel₀ _ h₁.ne').symm
  refine ⟨h₁,h₂,h₃,h₄,h₅,hd,?_,?_⟩
  · have hh : h*h ≤ h*s := mul_le_mul_of_nonneg_left h₃ h₂.le
    have := w.width_le
    nlinarith
  · apply Real.sqrt_le_iff.mpr
    constructor
    · norm_num
    · nlinarith [w.width_le,sq_nonneg (Real.cos y)]

theorem Wave.distance (w : Wave p t y δ h A M B) {x : ℝ} (hx : x ∈ J) :
    |Real.cos x - Real.cos y|/δ ≤ |x-y|/h + (|x-y|/h)^2/2 := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,hd,_⟩ := w.scales
  exact (scaled_distance hx w.angle h₁ h₂ hd h₃ h₄ h₅).1

/-- The square root of the envelope constant in (7). -/
theorem Wave.height (w : Wave p t y δ h A M B) :
    (Real.exp 1 * ‖circleValue p y‖) * Real.sqrt h ≤
      Real.exp 1 * Real.sqrt (2 * Real.exp 1 * π) := by
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow,Real.sq_sqrt w.scales.2.1.le,mul_comm]
  exact w.top_le

theorem Wave.decay (w : Wave p t y δ h A M B) {x : ℝ} (hx : x ∈ J) :
    ‖amplitude p A M x‖ ≤ (Real.exp 1 * ‖circleValue p y‖) * Real.exp (-(|x-y|/h)/32) := by
  have hh := w.scales.2.1
  rw [amplitude_norm]
  apply (root_tail (norm_nonneg _) (w.tail x hx)).trans_eq
  rw [show 1 - |x-y| / (16*(2*h)) = 1 + -(|x-y|/h)/32 by field_simp; ring,Real.exp_add]
  ring

theorem Wave.phase_velocity (w : Wave p t y δ h A M B) {x : ℝ} (hx : x ∈ Set.Ioo 0 π) :
    |(logDeriv (amplitude p A M) x).im| * Real.sin x ≤
      18 * (|Real.cos x - Real.cos y|/δ)^2 := by
  have := w.velocity x hx
  rw [← sq_abs,abs_div,abs_of_pos w.width_pos] at this
  rwa [amplitude_velocity (w.regular x hx),Complex.sub_im,Complex.im_ofReal_mul,Complex.I_im,
    mul_one]

theorem Wave.controlled (w : Wave p t y δ h A M B) :
    controlled (amplitude p A M) (deriv (amplitude p A M)) y h
      (2*((3+36*16384^2) * (Real.exp 1 * ‖circleValue p y‖))) := by
  apply amplitude_controlled (amplitude_smooth p A M) ?_ w.scales.2.1 (by positivity)
    ?_ ?_ (fun x hx => w.decay hx) ?_
  · intro x hx h
    apply w.regular x hx
    rw [← norm_eq_zero,← amplitude_norm p A M,h,norm_zero]
  · simp_rw [amplitude_norm]
    exact w.increasing
  · simp_rw [amplitude_norm]
    exact w.decreasing
  · intro x hx
    apply (w.phase_velocity hx).trans
    have := w.distance (Set.Ioo_subset_Icc_self hx)
    have := w.width_pos
    gcongr

/-- The first comparison in (12), with explicit powers of the window size. -/
theorem Wave.sine_bounds (w : Wave p t y δ h A M B) (hT : 1 ≤ T) {x : ℝ}
    (h₁ : h/(2*T) ≤ x) (h₂ : h/(2*T) ≤ π-x) (h₃ : |x-y| ≤ 2*T*h) :
    let s := Real.sqrt (1 - Real.cos y ^ 2 + δ)
    x ∈ Set.Ioo 0 π ∧ s ≤ 14*T^2*Real.sin x ∧ Real.sin x ≤ 3*T*s ∧
      |Real.cos x-Real.cos y|/δ ≤ 4*T^2 := by
  intro s
  obtain ⟨hs,hh,hhs,hys,hsy,hd,_,_⟩ := w.scales
  have hT0 : 0 < T := by linarith
  have hw : 0 < h/(2*T) := by positivity
  have hx : x ∈ Set.Ioo 0 π := ⟨by linarith,by linarith⟩
  have hxJ := Set.Ioo_subset_Icc_self hx
  have hT2 : T ≤ T^2 := by nlinarith
  have hT1 : 1 ≤ T^2 := by nlinarith
  obtain ⟨h₄,h₅⟩ := abs_le.mp h₃
  have hhx : h ≤ 2*T*x := by rwa [div_le_iff₀ (by positivity),mul_comm] at h₁
  have hhx' : h ≤ 2*T*(π-x) := by rwa [div_le_iff₀ (by positivity),mul_comm] at h₂
  have hTh : 2*T*h ≤ 4*T^2*x := by nlinarith
  have hTh' : 2*T*h ≤ 4*T^2*(π-x) := by nlinarith
  refine ⟨hx,?_,?_,?_⟩
  · have hm : min x (π-x) ≤ 2*Real.sin x := endpoint_sine hxJ
    have hsm : s ≤ 7*T^2*min x (π-x) := by
      have hsy₁ : Real.sin y ≤ y := Real.sin_le w.angle.1
      have hsy₂ : Real.sin y ≤ π-y := by
        rw [← Real.sin_pi_sub]
        exact Real.sin_le (by linarith [w.angle.2])
      have hx0 : 0 ≤ π-x := by linarith [hx.2]
      have q₁ := mul_le_mul_of_nonneg_right hT2 hx.1.le
      have q₂ := mul_le_mul_of_nonneg_right hT1 hx.1.le
      have q₃ := mul_le_mul_of_nonneg_right hT2 hx0
      have q₄ := mul_le_mul_of_nonneg_right hT1 hx0
      rcases min_choice x (π-x) with hc|hc <;> rw [hc] <;> linarith
    linarith [mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 7*T^2)]
  · have := (le_abs_self _).trans ((Real.abs_sin_sub_sin_le x y).trans h₃)
    have q := mul_le_mul_of_nonneg_left hhs hT0.le
    have q' := mul_le_mul_of_nonneg_right hT hs.le
    linarith
  · apply (w.distance hxJ).trans
    have hv : |x-y|/h ≤ 2*T := (div_le_iff₀ hh).mpr h₃
    have hv0 : 0 ≤ |x-y|/h := by positivity
    nlinarith

/-- A lower bound for every rescaled factor, from affine dependence on the tilt. -/
theorem Wave.factor_bound (w : Wave p t y δ h A M B) (hT : 1 ≤ T) {x : ℝ}
    (h₁ : h/(2*T) ≤ x) (h₂ : h/(2*T) ≤ π-x) (h₃ : |x-y| ≤ 2*T*h) (i : Fin n) :
    1/(100*T^4)*(1+t i*Real.cos y) ≤ 1+t i*Real.cos x := by
  have hh := w.scales.2.1
  have hT0 : 0 < T := by linarith
  have hw : 0 < h/(2*T) := by positivity
  have hx : x ∈ Set.Ioo 0 π := ⟨by linarith,by linarith⟩
  have hT1 : 1 ≤ T^2 := by nlinarith
  obtain ⟨h₄,h₅⟩ := abs_le.mp h₃
  have hhx : h ≤ 2*T*x := by rwa [div_le_iff₀ (by positivity),mul_comm] at h₁
  have hhx' : h ≤ 2*T*(π-x) := by rwa [div_le_iff₀ (by positivity),mul_comm] at h₂
  have hTh : 2*T*h ≤ 4*T^2*x := by nlinarith
  have hTh' : 2*T*h ≤ 4*T^2*(π-x) := by nlinarith
  let κ := 1/(100*T^4)
  have hκ : 0 < κ := by positivity
  have hπ2 : π^2 ≤ 16 := by nlinarith [Real.pi_pos,Real.pi_lt_four]
  have quad {u v : ℝ} (hu : 0 < u) (hu' : u ≤ π) (hv : 0 ≤ v) (hvu : v ≤ 5*T^2*u) :
      κ*(1-Real.cos v) ≤ 1-Real.cos u := by
    have h₇ := Real.cos_le_one_sub_mul_cos_sq (show |u| ≤ π by rwa [abs_of_pos hu])
    have h₈ := Real.one_sub_sq_div_two_le_cos (x := v)
    have h₉ : u^2/8 ≤ 2/π^2*u^2 := by
      have h₀ : (1:ℝ)/8 ≤ 2/π^2 := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        linarith
      linarith [mul_le_mul_of_nonneg_right h₀ (sq_nonneg u)]
    have h₁₀ : v^2 ≤ 25*T^4*u^2 := by
      calc _ ≤ (5*T^2*u)^2 := by gcongr
        _ = _ := by ring
    calc _ ≤ κ*(25*T^4*u^2/2) := mul_le_mul_of_nonneg_left (by linarith) hκ.le
      _ = u^2/8 := by unfold κ; field_simp; ring
      _ ≤ _ := by linarith
  have hx0 : 0 < π-x := by linarith [hx.2]
  have q₁ := quad (v := y) hx.1 hx.2.le w.angle.1
    (by linarith [mul_le_mul_of_nonneg_right hT1 hx.1.le])
  have q₂ := quad (u := π-x) (v := π-y) hx0 (by linarith [hx.1]) (by linarith [w.angle.2])
    (by linarith [mul_le_mul_of_nonneg_right hT1 hx0.le])
  rw [Real.cos_pi_sub,Real.cos_pi_sub] at q₂
  obtain ⟨t₁,t₂⟩ := abs_le.mp (w.tilt i)
  change κ*_ ≤ _
  linarith [mul_le_mul_of_nonneg_left q₁ (by linarith : 0 ≤ (1-t i)/2),
    mul_le_mul_of_nonneg_left q₂ (by linarith : 0 ≤ (1+t i)/2)]

/-- The logarithmic derivative of the product in the scaled cosine coordinate. -/
theorem Wave.slope_bound (w : Wave p t y δ h A M B) (hT : 1 ≤ T) {x : ℝ}
    (h₁ : h/(2*T) ≤ x) (h₂ : h/(2*T) ≤ π-x) (h₃ : |x-y| ≤ 2*T*h) :
    |δ * ∑ i, t i/(1+t i*Real.cos x)| ≤ 14402*T^6 := by
  have hT0 : 0 < T := by linarith
  have hδ := w.width_pos
  have fac := w.factor_bound hT h₁ h₂ h₃
  have hpos (i : Fin n) : 0 < 1+t i*Real.cos x :=
    (mul_pos (by positivity) (w.factor i)).trans_le (fac i)
  let Y := (Real.cos x-Real.cos y)/δ
  have hY : |Y| ≤ 4*T^2 := by
    unfold Y
    rw [abs_div,abs_of_pos hδ]
    exact (w.sine_bounds hT h₁ h₂ h₃).2.2.2
  let u := fun i => t i*δ/(1+t i*Real.cos y)
  have hG : δ * ∑ i, t i/(1+t i*Real.cos x) =
      (∑ i, u i) - Y*∑ i, u i^2*((1+t i*Real.cos y)/(1+t i*Real.cos x)) := by
    rw [mul_sum,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    have h₄ := (hpos i).ne'
    have h₅ := (w.factor i).ne'
    unfold u Y
    field_simp
    ring
  have hr (i : Fin n) : (1+t i*Real.cos y)/(1+t i*Real.cos x) ≤ 100*T^4 := by
    rw [div_le_iff₀ (hpos i)]
    have := mul_le_mul_of_nonneg_left (fac i) (by positivity : 0 ≤ 100*T^4)
    rwa [← mul_assoc,mul_one_div_cancel (by positivity),one_mul] at this
  have hsum : |∑ i, u i^2*((1+t i*Real.cos y)/(1+t i*Real.cos x))| ≤ 36*(100*T^4) := by
    rw [abs_of_nonneg (sum_nonneg fun i _ => mul_nonneg (sq_nonneg _)
      (div_nonneg (w.factor i).le (hpos i).le))]
    calc _ ≤ ∑ i, u i^2*(100*T^4) :=
          sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hr i) (sq_nonneg _)
      _ = (∑ i, u i^2)*(100*T^4) := (sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right w.spread (by positivity)
  rw [hG]
  apply (abs_sub _ _).trans
  rw [abs_mul]
  have h₈ : 1 ≤ T^6 := one_le_pow₀ hT
  have h₇ : |∑ i, u i| ≤ 2 := w.drift
  have h₉ := mul_le_mul hY hsum (abs_nonneg _) (by positivity)
  calc _ ≤ 2 + 4*T^2*(36*(100*T^4)) := add_le_add h₇ h₉
    _ = 2 + 14400*T^6 := by ring
    _ ≤ _ := by linarith

theorem Wave.radial (w : Wave p t y δ h A M B) {x : ℝ} (hx : x ∈ Set.Ioo 0 π)
    (hpos : ∀ i, 1+t i*Real.cos x ≠ 0) :
    (logDeriv (amplitude p A M) x).re = -(Real.sin x)*(∑ i, t i/(1+t i*Real.cos x))/2 := by
  let f := amplitude p A M
  have hfne : f x ≠ 0 := by
    rw [← norm_ne_zero_iff,show ‖f x‖ = ‖circleValue p x‖ from amplitude_norm p A M x]
    exact norm_ne_zero_iff.mpr (w.regular x hx)
  have hdiff : DifferentiableAt ℝ f x := (amplitude_smooth p A M).differentiable (by norm_num) x
  have e₁ := (radial_derivative hdiff hfne).pow 2
  have e₂ := ((product_deriv hpos).comp x (Real.hasDerivAt_cos x)).const_mul B
  have e₃ : (fun x => ‖f x‖)^2 = fun x => B * F t (Real.cos x) := by
    funext z
    change ‖f z‖^2 = _
    rw [show ‖f z‖ = ‖circleValue p z‖ from amplitude_norm p A M z]
    exact w.spectrum z
  rw [e₃] at e₁
  have e₄ := e₁.unique e₂
  have e₅ : B * F t (Real.cos x) = ‖f x‖^2 := by
    rw [show ‖f x‖ = ‖circleValue p x‖ from amplitude_norm p A M x]
    exact (w.spectrum x).symm
  have e₆ : ‖f x‖^2 ≠ 0 := by positivity
  change (logDeriv f x).re = _
  apply mul_left_cancel₀ (mul_ne_zero two_ne_zero e₆)
  have e₇ : (2:ℕ) * ‖f x‖^(2-1) * ((logDeriv f x).re*‖f x‖) =
      2*‖f x‖^2*(logDeriv f x).re := by push_cast; ring
  rw [← e₇,e₄,← e₅]
  ring

/-- The first derivative bound on the main window after (12). -/
theorem Wave.interior (w : Wave p t y δ h A M B) (hT : 1 ≤ T) {x : ℝ}
    (h₁ : h/(2*T) ≤ x) (h₂ : h/(2*T) ≤ π-x) (h₃ : |x-y| ≤ 2*T*h) :
    ‖deriv (amplitude p A M) x‖ ≤ 30000*T^7/h*‖amplitude p A M x‖ := by
  let s := Real.sqrt (1 - Real.cos y ^ 2 + δ)
  obtain ⟨hs,hh,hhs,_,_,hd,_,_⟩ := w.scales
  have hT0 : 0 < T := by linarith
  have hδ := w.width_pos
  obtain ⟨hx,a₁,a₂,a₃⟩ := w.sine_bounds hT h₁ h₂ h₃
  have hsin := Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
  have hpos (i : Fin n) : 0 < 1+t i*Real.cos x :=
    (mul_pos (by positivity) (w.factor i)).trans_le (w.factor_bound hT h₁ h₂ h₃ i)
  let f := amplitude p A M
  have hfne : f x ≠ 0 := by
    rw [← norm_ne_zero_iff,show ‖f x‖ = ‖circleValue p x‖ from amplitude_norm p A M x]
    exact norm_ne_zero_iff.mpr (w.regular x hx)
  let G := ∑ i, t i/(1+t i*Real.cos x)
  have hG' : |δ*G| ≤ 14402*T^6 := w.slope_bound hT h₁ h₂ h₃
  have hre' : |(logDeriv f x).re| ≤ 21603*T^7/h := by
    rw [w.radial hx (fun i => (hpos i).ne'),le_div_iff₀ hh]
    apply le_of_mul_le_mul_right _ hs
    have he : |-(Real.sin x)*G/2| * h * s = Real.sin x/2*|δ*G| := by
      rw [abs_div,abs_mul,abs_neg,abs_of_pos hsin,abs_mul,abs_of_pos hδ,abs_two]
      change _ = _ * (δ*_)
      rw [hd]
      ring
    change |-(Real.sin x)*G/2| * h * s ≤ _
    rw [he]
    calc _ ≤ 3*T*s/2*(14402*T^6) := mul_le_mul (by linarith) hG' (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have him' : |(logDeriv f x).im| ≤ 4032*T^6/h := by
    have hv := w.phase_velocity hx
    rw [le_div_iff₀ hh]
    apply le_of_mul_le_mul_right _ hsin
    have h₈ : 0 ≤ |Real.cos x-Real.cos y|/δ := by positivity
    have h₉ := pow_le_pow_left₀ h₈ a₃ 2
    calc _ = (|(logDeriv f x).im| * Real.sin x)*h := by ring
      _ ≤ (18*(4*T^2)^2)*h := mul_le_mul_of_nonneg_right (hv.trans (by linarith)) hh.le
      _ ≤ (18*(4*T^2)^2)*(14*T^2*Real.sin x) :=
          mul_le_mul_of_nonneg_left (hhs.trans a₁) (by positivity)
      _ = _ := by ring
  have he : deriv f x = logDeriv f x * f x := by
    rw [logDeriv_apply,div_mul_cancel₀ _ hfne]
  change ‖deriv f x‖ ≤ _
  rw [he,norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  have hT7 : T^6 ≤ T^7 := pow_le_pow_right₀ hT (by norm_num)
  calc _ ≤ 21603*T^7/h + 4032*T^6/h := add_le_add hre' him'
    _ = (21603*T^7+4032*T^6)/h := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith [pow_pos hT0 7]) hh.le

end SharpImpulseThresholdRealTwoTapConvolution
