/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.WaveAmplitude
public import SharpImpulseThresholdRealTwoTapConvolution.CutTail

/-!
# The windowed amplitude of a wave and the decay of its coefficients
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset
open scoped Real

open Complex (I)
local notation "E" x:arg => Complex.exp (((x:ℝ):ℂ)*I)

variable {n : ℕ} {p : ℝ[X]} {t : Fin n → ℝ} {y δ h A M B T : ℝ}

/-- The real coefficient recovered from an amplitude on the half-circle with tangent phase
`A * x + M * sin x`. -/
def windowCoefficient (g : ℝ → ℂ) (A M j : ℝ) : ℝ :=
  (∫ x in (0:ℝ)..π, g x * E (A*x + M*Real.sin x - j*x)).re / π

theorem amplitude_coefficient (hp : p.natDegree ≤ n) {j : ℕ} (hj : j ≤ n) :
    windowCoefficient (amplitude p A M) A M j = p.coeff j := by
  unfold windowCoefficient
  rw [div_eq_iff Real.pi_pos.ne',mul_comm (p.coeff j),← half_inversion hp hj,
    ← Complex.reCLM_apply,← Complex.reCLM.intervalIntegral_comp_comm]
  · apply intervalIntegral.integral_congr
    intro x _
    simp only [Complex.reCLM_apply]
    congr 1
    rw [← amplitude_mul p A M x,mul_assoc,← Complex.exp_conj,← Complex.exp_add]
    congr 2
    simp only [map_mul,Complex.conj_ofReal,Complex.conj_I,map_natCast]
    push_cast
    ring
  · exact ((amplitude_smooth p A M).continuous.mul (by fun_prop)).intervalIntegrable _ _

/-- The windowed amplitude on the main part of the peak, with constants uniform in the wave
and the summed error (9). -/
theorem wave_window : ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} {p : ℝ[X]} {t : Fin n → ℝ}
    {y δ h A M B T : ℝ}, Wave p t y δ h A M B → 1 ≤ T →
    ∃ (a b : ℝ) (χ : ℝ → ℝ) (g g' : ℝ → ℂ), a < b ∧
      (∀ x ∈ Set.Icc a b, h/(2*T) ≤ x ∧ h/(2*T) ≤ π-x ∧ |x-y| ≤ 2*T*h) ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧ (∀ x, g x = (χ x:ℂ) * amplitude p A M x) ∧
      (∀ x, HasDerivAt g (g' x) x) ∧ Continuous g' ∧ (∀ x, x ≤ a ∨ b ≤ x → g x = 0) ∧
      (∀ x, ‖g x‖ ≤ C/Real.sqrt h) ∧ (∀ x, ‖g' x‖ ≤ C*T^7/(h*Real.sqrt h)) ∧
      ∀ {d k : ℕ} {S : Finset ℕ}, 0 < d → sites n d k S →
        (∑ j ∈ S, |p.coeff j - windowCoefficient g A M j|) ≤
          C*(2 + 80*Real.sqrt (k/(d/2:ℝ))) * (Real.exp (-T/64) + 1/Real.sqrt T) := by
  obtain ⟨C,hC,hcut⟩ := window_cut
  let H := Real.exp 1 * Real.sqrt (2 * Real.exp 1 * π)
  have hH : 0 < H := by positivity
  let D := 30000*H + C*H + H + C*(2*((3+36*16384^2)*H))
  have hD₁ : 30000*H + C*H ≤ D := by
    have : 0 ≤ C*(2*((3+36*16384^2)*H)) := by positivity
    unfold D; linarith
  have hD₂ : H ≤ D := by
    have : 0 ≤ C*(2*((3+36*16384^2)*H)) := by positivity
    have : 0 ≤ C*H := by positivity
    unfold D; linarith
  have hD₃ : C*(2*((3+36*16384^2)*H)) ≤ D := by
    have : 0 ≤ C*H := by positivity
    unfold D; linarith
  refine ⟨D,hH.trans_le hD₂,?_⟩
  intro n p t y δ h A M B T w hT
  obtain ⟨_,hh,_,_,_,_,hh',_⟩ := w.scales
  have hsm := amplitude_smooth p A M
  obtain ⟨a,b,χ,χ',hab,hreg,hχ,hχc,h01,hzero,hb,hsum⟩ :=
    hcut hsm w.controlled (by positivity) hh hh' w.angle hT
  have hsh : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  have hT0 : 0 < T := by linarith
  let f := amplitude p A M
  let g := fun x => (χ x:ℂ) * f x
  let g' := fun x => ((χ' x:ℝ):ℂ) * f x + (χ x:ℂ) * deriv f x
  have hg (x : ℝ) : HasDerivAt g (g' x) x :=
    ((hχ x).ofReal_comp).mul (hsm.differentiable (by norm_num) x).hasDerivAt
  have hcχ : Continuous χ := continuous_iff_continuousAt.mpr fun x => (hχ x).continuousAt
  have hcf : Continuous f := hsm.continuous
  have hcf' : Continuous (deriv f) := hsm.continuous_deriv le_rfl
  have hg0 (x : ℝ) (hx : x ≤ a ∨ b ≤ x) : g x = 0 := by
    unfold g
    rw [hzero x hx]
    simp
  have hfb {x : ℝ} (hx : x ∈ Set.Icc a b) : ‖f x‖ ≤ H/Real.sqrt h := by
    obtain ⟨h₁,h₂,_⟩ := hreg x hx
    have hw : 0 < h/(2*T) := by positivity
    rw [le_div_iff₀ hsh]
    apply le_trans _ w.height
    apply mul_le_mul_of_nonneg_right _ hsh.le
    apply (w.decay ⟨by linarith,by linarith⟩).trans
    apply mul_le_of_le_one_right (by positivity)
    apply Real.exp_le_one_iff.mpr
    have : 0 ≤ |x-y|/h := by positivity
    linarith
  refine ⟨a,b,χ,g,g',hab,hreg,h01,fun _ => rfl,hg,by fun_prop,hg0,?_,?_,?_⟩
  · intro x
    by_cases hx : x ∈ Set.Icc a b
    · unfold g
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (h01 x).1]
      apply (mul_le_of_le_one_left (norm_nonneg _) (h01 x).2).trans
      exact (hfb hx).trans (div_le_div_of_nonneg_right hD₂ hsh.le)
    · rw [hg0 x (by rw [Set.mem_Icc,not_and_or,not_le,not_le] at hx; exact hx.imp le_of_lt le_of_lt),
        norm_zero]
      have := hH.trans_le hD₂
      positivity
  · intro x
    by_cases hx : x ∈ Set.Icc a b
    · obtain ⟨h₁,h₂,h₃⟩ := hreg x hx
      apply (norm_add_le _ _).trans
      rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
        Real.norm_eq_abs,abs_of_nonneg (h01 x).1]
      have h₄ : ‖deriv f x‖ ≤ 30000*T^7/h*(H/Real.sqrt h) :=
        (w.interior hT h₁ h₂ h₃).trans (mul_le_mul_of_nonneg_left (hfb hx) (by positivity))
      have hT7 : T ≤ T^7 := le_self_pow₀ hT (by norm_num)
      calc _ ≤ C*T/h*(H/Real.sqrt h) + 30000*T^7/h*(H/Real.sqrt h) := by
            apply add_le_add (mul_le_mul (hb x) (hfb hx) (norm_nonneg _) (by positivity))
            exact (mul_le_of_le_one_left (norm_nonneg _) (h01 x).2).trans h₄
        _ ≤ C*T^7/h*(H/Real.sqrt h) + 30000*T^7/h*(H/Real.sqrt h) := by gcongr
        _ = (30000*H + C*H)*T^7/(h*Real.sqrt h) := by field_simp; ring
        _ ≤ _ := by gcongr
    · have he : g =ᶠ[𝓝 x] fun _ => 0 := by
        rw [Set.mem_Icc,not_and_or,not_le,not_le] at hx
        rcases hx with hx|hx
        · filter_upwards [Iio_mem_nhds hx] with z hz using hg0 z (Or.inl (le_of_lt hz))
        · filter_upwards [Ioi_mem_nhds hx] with z hz using hg0 z (Or.inr (le_of_lt hz))
      have hz : g' x = 0 := by
        have h₅ := (hg x).deriv
        rw [he.deriv_eq,deriv_const] at h₅
        exact h₅.symm
      rw [hz,norm_zero]
      have := hH.trans_le hD₂
      positivity
  · intro d k S hd hS
    have hs := hsum A M hd hS
    have hhe : 2*((3+36*16384^2) * (Real.exp 1 * ‖circleValue p y‖))*Real.sqrt h ≤
        2*((3+36*16384^2)*H) := by
      have := mul_le_mul_of_nonneg_left w.height (by norm_num : (0:ℝ) ≤ 2*(3+36*16384^2))
      linarith
    have hE : 0 ≤ Real.exp (-T/64) + 1/Real.sqrt T := by positivity
    calc _ ≤ ∑ j ∈ S, ‖(∫ x in (0:ℝ)..π, f x * E (A*x + M*Real.sin x - j*x)) -
          ∫ x in (0:ℝ)..π, g x * E (A*x + M*Real.sin x - j*x)‖ := by
          apply sum_le_sum
          intro j hj
          rw [← amplitude_coefficient (A := A) (M := M) w.degree (mem_range_succ_iff.mp (hS.1 hj))]
          unfold windowCoefficient
          rw [← sub_div,← Complex.sub_re,abs_div,abs_of_pos Real.pi_pos]
          apply (div_le_self (abs_nonneg _) (by linarith [Real.pi_gt_three])).trans
          exact Complex.abs_re_le_norm _
      _ ≤ _ := hs
      _ ≤ C*(2 + 80*Real.sqrt (k/(d/2:ℝ)))*(2*((3+36*16384^2)*H))*
          (Real.exp (-T/64) + 1/Real.sqrt T) := by gcongr
      _ = (C*(2*((3+36*16384^2)*H)))*(2 + 80*Real.sqrt (k/(d/2:ℝ)))*
          (Real.exp (-T/64) + 1/Real.sqrt T) := by ring
      _ ≤ _ := by gcongr

/-- The reciprocal envelope in (13), centered at the frequency of the left end of the
window. -/
theorem window_decay (w : Wave p t y δ h A M B) (hT : 1 ≤ T) {a b C : ℝ} {g g' : ℝ → ℂ}
    (hab : a < b)
    (hreg : ∀ x ∈ Set.Icc a b, h/(2*T) ≤ x ∧ h/(2*T) ≤ π-x ∧ |x-y| ≤ 2*T*h)
    (hg : ∀ x, HasDerivAt g (g' x) x) (hc : Continuous g')
    (h0 : ∀ x, x ≤ a ∨ b ≤ x → g x = 0) (hC : 0 < C)
    (hb : ∀ x, ‖g' x‖ ≤ C*T^7/(h*Real.sqrt h)) (j : ℝ) :
    let W := 1/(4*T*h) + |M| * Real.sqrt (1 - Real.cos y ^ 2 + δ)/(14*T^2)*(4*T*h)
    |windowCoefficient g A M j| * (W+|j-(A+M*Real.cos a)|) ≤
      (2+2*(42*T^3))*(12*(4*C*T^8)*Real.sqrt (4*T))*Real.sqrt W := by
  intro W
  let s := Real.sqrt (1 - Real.cos y ^ 2 + δ)
  obtain ⟨hs,hh,_⟩ := w.scales
  have hT0 : 0 < T := by linarith
  have hsh : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  have hcg : Continuous g := continuous_iff_continuousAt.mpr fun x => (hg x).continuousAt
  have hw : 0 < h/(2*T) := by positivity
  have ha := hreg a ⟨le_rfl,hab.le⟩
  have hb' := hreg b ⟨hab.le,le_rfl⟩
  let σ : ℝ := if 0 ≤ M then -1 else 1
  have hσ : |σ| = 1 := by unfold σ; split_ifs <;> norm_num
  have hσM : σ * -M = |M| := by
    unfold σ
    split_ifs with h
    · rw [abs_of_nonneg h]; ring
    · rw [abs_of_neg (not_le.mp h)]; ring
  have hp (x : ℝ) : HasDerivAt (fun x => A*x + M*Real.sin x - j*x) (A + M*Real.cos x - j) x := by
    simpa using (((hasDerivAt_id x).const_mul A).fun_add
      ((Real.hasDerivAt_sin x).const_mul M)).fun_sub ((hasDerivAt_id x).const_mul j)
  have hv (x : ℝ) : HasDerivAt (fun x => A + M*Real.cos x - j) (M * -Real.sin x) x :=
    (((Real.hasDerivAt_cos x).const_mul M).const_add A).sub_const j
  have hu : ‖g b‖ + (∫ x in a..b, ‖g' x‖) ≤ 4*C*T^8/Real.sqrt h := by
    rw [h0 b (Or.inr le_rfl),norm_zero,zero_add]
    have h₁ : (∫ x in a..b, ‖g' x‖) ≤ ∫ _ in a..b, C*T^7/(h*Real.sqrt h) :=
      intervalIntegral.integral_mono_on hab.le (hc.norm.intervalIntegrable _ _)
        intervalIntegrable_const fun x _ => hb x
    rw [intervalIntegral.integral_const,smul_eq_mul] at h₁
    apply h₁.trans
    have h₂ : b-a ≤ 4*T*h := by
      have := (abs_le.mp ha.2.2).1
      have := (abs_le.mp hb'.2.2).2
      linarith
    calc _ ≤ 4*T*h*(C*T^7/(h*Real.sqrt h)) := by gcongr
      _ = _ := by field_simp
  have h₁ := (interval_envelope (C := 42*T^3) (P := |M| * s/(14*T^2)) (r := 4*T*h) hp (by fun_prop)
    hab.le (by positivity) (by
      have := (abs_le.mp ha.2.2).1
      have := (abs_le.mp hb'.2.2).2
      linarith) (by positivity) (by positivity) hσ
    (fun x hx z hz hxz => curvature_slope hv (fun u hu => by
      obtain ⟨_,q₁,q₂,_⟩ := w.sine_bounds hT (hreg u hu).1 (hreg u hu).2.1 (hreg u hu).2.2
      rw [show σ*(M * -Real.sin u) = |M| * Real.sin u by rw [← hσM]; ring]
      constructor
      · rw [div_le_iff₀ (by positivity)]
        linarith [mul_le_mul_of_nonneg_left q₁ (abs_nonneg M)]
      · calc _ ≤ |M| * (3*T*s) := mul_le_mul_of_nonneg_left q₂ (abs_nonneg _)
          _ = _ := by field_simp; ring) hx hz hxz)
    (fun x _ => hg x) (hc.intervalIntegrable _ _) hu (by positivity)).2
  have hint : (∫ x in (0:ℝ)..π, g x * E (A*x + M*Real.sin x - j*x)) =
      ∫ x in a..b, g x * E (A*x + M*Real.sin x - j*x) := by
    have hi (u v : ℝ) : IntervalIntegrable (fun x => g x * E (A*x + M*Real.sin x - j*x))
        volume u v := (show Continuous _ by fun_prop).intervalIntegrable _ _
    have hz (u v : ℝ) (huv : u ≤ v) (hh : v ≤ a ∨ b ≤ u) :
        (∫ x in u..v, g x * E (A*x + M*Real.sin x - j*x)) = 0 := by
      rw [← intervalIntegral.integral_zero (a := u) (b := v)]
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le huv] at hx
      dsimp only
      rw [h0 x (hh.imp hx.2.trans (fun h => h.trans hx.1)),zero_mul]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 b) (hi b π),
      ← intervalIntegral.integral_add_adjacent_intervals (hi 0 a) (hi a b),
      hz 0 a (by linarith [ha.1]) (Or.inl le_rfl),hz b π (by linarith [hb'.2.1]) (Or.inr le_rfl),
      zero_add,add_zero]
  have h₂ : |windowCoefficient g A M j| ≤
      ‖∫ x in a..b, g x * E (A*x + M*Real.sin x - j*x)‖ := by
    unfold windowCoefficient
    rw [hint,abs_div,abs_of_pos Real.pi_pos]
    exact (div_le_self (abs_nonneg _) (by linarith [Real.pi_gt_three])).trans
      (Complex.abs_re_le_norm _)
  have hW : 0 < W := by unfold W; positivity
  rw [abs_sub_comm j]
  apply (mul_le_mul_of_nonneg_right h₂ (by positivity)).trans
  apply h₁.trans_eq
  change (2+2*(42*T^3))*(12*(4*C*T^8/Real.sqrt h)*Real.sqrt (4*T*h))*Real.sqrt W = _
  rw [Real.sqrt_mul (by positivity) h]
  generalize Real.sqrt W = q
  field_simp

end SharpImpulseThresholdRealTwoTapConvolution
