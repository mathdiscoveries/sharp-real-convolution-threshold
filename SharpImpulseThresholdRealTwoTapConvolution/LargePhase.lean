/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.WindowEnvelope
public import SharpImpulseThresholdRealTwoTapConvolution.WideWin
public import SharpImpulseThresholdRealTwoTapConvolution.Sampling

/-!
# The sampled sum of a win with large phase variation
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset
open scoped Real

/-- The truncated amplitude of a wave as a window of quality depending only on the cutoff. -/
theorem wave_quality : ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T → ∃ q : ℝ, 1 ≤ q ∧
    ∀ {n : ℕ} {p : ℝ[X]} {t : Fin n → ℝ} {y δ h A M B : ℝ}, Wave p t y δ h A M B →
    ∃ (g g' : ℝ → ℂ) (a b : ℝ),
      Window g g' a b h (Real.sqrt (1 - Real.cos y ^ 2 + δ)) q ∧
      (∀ x, ‖g x‖ ≤ ‖circleValue p x‖) ∧
      ∀ {d k : ℕ} {S : Finset ℕ}, 0 < d → sites n d k S →
        (∑ j ∈ S, |p.coeff j - windowCoefficient g A M j|) ≤
          C*(2 + 80*Real.sqrt (k/(d/2:ℝ))) * (Real.exp (-T/64) + 1/Real.sqrt T) := by
  obtain ⟨C,hC,hw⟩ := wave_window
  refine ⟨C,hC,fun T hT => ?_⟩
  have hT0 : 0 < T := by linarith
  let q := 4*T + 14*T^2 + C + C*T^7
  have e₁ : 0 < 14*T^2 := by positivity
  have e₂ : 0 < C*T^7 := by positivity
  refine ⟨q,by unfold q; linarith,?_⟩
  intro n p t y δ h A M B w
  obtain ⟨hs,hh,hle,_⟩ := w.scales
  obtain ⟨a,b,χ,g,g',hab,hreg,h01,hdef,hg,hc,h0,hb,hb',hsum⟩ := hw w hT
  have hsh : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  have ha := hreg a ⟨le_rfl,hab.le⟩
  have hb₁ := hreg b ⟨hab.le,le_rfl⟩
  have h2 {x : ℝ} (hx : h/(2*T) ≤ x) : h ≤ q*x := by
    have hx0 : 0 < x := (by positivity : 0 < h/(2*T)).trans_le hx
    rw [div_le_iff₀ (by positivity)] at hx
    calc h ≤ x*(2*T) := hx
      _ ≤ x*q := by
        apply mul_le_mul_of_nonneg_left _ hx0.le
        unfold q
        linarith
      _ = _ := mul_comm _ _
  refine ⟨g,g',a,b,⟨hh,hle,by unfold q; linarith,hab,?_,h2 ha.1,h2 hb₁.2.1,?_,hg,hc,h0,?_,?_⟩,
    ?_,hsum⟩
  · have h₁ := (abs_le.mp ha.2.2).1
    have h₂ := (abs_le.mp hb₁.2.2).2
    calc _ ≤ (4*T)*h := by linarith
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hh.le
        unfold q
        linarith
  · intro x hx
    obtain ⟨h₁,h₂,h₃⟩ := hreg x hx
    obtain ⟨hx',h₄,h₅,_⟩ := w.sine_bounds hT h₁ h₂ h₃
    have hp := Real.sin_pos_of_pos_of_lt_pi hx'.1 hx'.2
    constructor
    · apply h₄.trans (mul_le_mul_of_nonneg_right _ hp.le)
      unfold q
      linarith
    · apply h₅.trans (mul_le_mul_of_nonneg_right _ hs.le)
      unfold q
      linarith
  · intro x
    apply (hb x).trans (div_le_div_of_nonneg_right _ hsh.le)
    unfold q
    linarith
  · intro x
    apply (hb' x).trans (div_le_div_of_nonneg_right _ (by positivity))
    unfold q
    linarith
  · intro x
    rw [hdef,norm_mul,Complex.norm_real,Real.norm_of_nonneg (h01 x).1,amplitude_norm]
    exact mul_le_of_le_one_left (norm_nonneg _) (h01 x).2

/-- Section 6: when the phase variation is large the sampled sum of a win is at most the
square root of the density bound, up to a small error. -/
theorem large_phase {K : ℕ → ℕ} {ρ : ℝ} (hr : 0 < ρ)
    (hk : Tendsto (fun d => (K d:ℝ)/d) atTop (𝓝 ρ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ Λ : ℝ, ∀ᶠ d in atTop, ∀ {n : ℕ} {a b : Fin n → ℝ} {S : Finset ℕ}
      {p : ℝ[X]} {t : Fin n → ℝ} {y δ h A M B : ℝ}, sites n d (K d) S →
      (∑ i ∈ range (n+1), (response a b).coeff i ^ 2) <
        (∑ j ∈ S, |(response a b).coeff j|)^2 → Wave p t y δ h A M B →
      0 < Real.sqrt (∑ i ∈ range (n+1), (response a b).coeff i ^ 2) →
      (∀ j, |(response a b).coeff j| =
        Real.sqrt (∑ i ∈ range (n+1), (response a b).coeff i ^ 2) * |p.coeff j|) →
      Λ ≤ |M| * δ*h → (∑ j ∈ S, |p.coeff j|) ≤ Real.sqrt (ρ/gamma) + ε := by
  have hg : 0 < gamma := by linarith [gamma_lower]
  obtain ⟨C,hC,hq⟩ := wave_quality
  obtain ⟨T,hT,htail⟩ := tail_choice (C*(2+80*Real.sqrt (2*(ρ+1)))) (by positivity : 0 < ε/4)
  obtain ⟨q,hq1,hwin⟩ := hq T hT
  obtain ⟨c,hc,hwide⟩ := wide_win (ρ+1)
  let ε' := ε*Real.sqrt (c/2)/(4*(ρ+1))
  have hε' : 0 < ε' := by positivity
  obtain ⟨Λ,hΛ,hcoef⟩ := coefficient_uniform q hε'
  refine ⟨Λ,?_⟩
  let D := Real.sqrt 2*(2*q^4)*(ρ+1)/((c/2)*Real.sqrt (c/2))
  have h₁ : ∀ᶠ d : ℕ in atTop, D/(d:ℝ) ≤ ε/4 := by
    have : Tendsto (fun d : ℕ => D/(d:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    exact (this.eventually_lt_const (by positivity)).mono fun _ h => h.le
  have h₂ : ∀ᶠ d : ℕ in atTop, Real.sqrt ((K d/(d:ℝ))/gamma) ≤ Real.sqrt (ρ/gamma) + ε/4 :=
    ((hk.div_const gamma).sqrt.eventually_lt_const (by linarith)).mono fun _ h => h.le
  filter_upwards [h₁,h₂,eventually_ge_atTop 12,hk.eventually_lt_const (by linarith : ρ < ρ+1)]
    with d hd₁ hd₂ hd hkd
  intro n a b S p t y δ h A M B hS hw w hH hn hM
  have hd0 : (0:ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  obtain ⟨hs,hh,hle,_,_,hδ,_⟩ := w.scales
  obtain ⟨g,g',a',b',W,hgp,hsum⟩ := hwin w
  let X := |M| * δ
  have hδ0 := w.width_pos
  have hXh : 1 ≤ X*h := hΛ.trans hM
  have hX0 : 0 < X := pos_of_mul_pos_left (by linarith) hh.le
  have hM0 : 0 < |M| := pos_of_mul_pos_left hX0 hδ0.le
  have hX : (c/2)*(d:ℝ)^2 ≤ X := by
    have h₃ := hwide hd hS hkd.le hw w hH hn
    have h₄ : (1+|M| * δ*h)/h ≤ 2*X := by
      rw [div_le_iff₀ hh]
      change 1+X*h ≤ _
      linarith
    linarith
  have hrX : Real.sqrt (c/2)*d ≤ Real.sqrt X := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    exact hX
  have hrX0 : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX0
  have hKd : (K d:ℝ) ≤ (ρ+1)*d := ((div_lt_iff₀ hd0).mp hkd).le
  have htau : (∑ j ∈ S, |p.coeff j - windowCoefficient g A M j|) ≤ ε/4 := by
    apply (hsum (by omega) hS).trans
    apply le_trans _ htail
    have : 0 ≤ Real.exp (-T/64) + 1/Real.sqrt T := by positivity
    have : K d/(d/2:ℝ) ≤ 2*(ρ+1) := by
      rw [show K d/(d/2:ℝ) = 2*(K d/(d:ℝ)) by field_simp]
      linarith
    gcongr
  have hMδ : |M| * (h*Real.sqrt (1 - Real.cos y ^ 2 + δ)) = X := by rw [← hδ]
  let L := 2*q^4/(δ*Real.sqrt δ)
  have hsamp := cosine_samples w.tilt W.envelope_continuous
    (fun x hx => W.envelope_outside hx) (fun x hx => w.envelope_le hgp hx)
    (C := L) (by positivity) (fun x z => by
      have := W.envelope_lipschitz x z
      rwa [← hδ] at this) (by omega : 0 < d) hS.2.2 (abs_pos.mp hM0) A (ε'/Real.sqrt X)
    (fun j => windowCoefficient g A M j) (fun j _ => by
      have := hcoef W (by rw [hMδ]; exact hM) A j
      rwa [hMδ] at this)
  rw [hS.2.1] at hsamp
  have e₁ : K d*(ε'/Real.sqrt X) ≤ ε/4 := by
    calc _ ≤ ((ρ+1)*d)*(ε'/(Real.sqrt (c/2)*d)) := by gcongr
      _ = _ := by unfold ε'; field_simp
  have e₂ : K d*(Real.sqrt (2/|M|)*L*(d/|M|)) ≤ ε/4 := by
    have h₅ : Real.sqrt (2/|M|)*L*(d/|M|) = Real.sqrt 2*(2*q^4)*d/(X*Real.sqrt X) := by
      unfold L X
      rw [Real.sqrt_div (by norm_num),Real.sqrt_mul (abs_nonneg M)]
      field_simp
    rw [h₅]
    calc _ ≤ ((ρ+1)*d)*(Real.sqrt 2*(2*q^4)*d/(((c/2)*(d:ℝ)^2)*(Real.sqrt (c/2)*d))) := by
          have : 0 < q := by linarith
          gcongr
      _ = D/d := by unfold D; field_simp
      _ ≤ _ := hd₁
  calc _ ≤ ∑ j ∈ S, (|p.coeff j - windowCoefficient g A M j| + |windowCoefficient g A M j|) :=
        sum_le_sum fun j _ => by
          simpa using abs_add_le (p.coeff j - windowCoefficient g A M j)
            (windowCoefficient g A M j)
    _ ≤ _ := by
        rw [sum_add_distrib]
        rw [mul_add] at hsamp
        linarith

end SharpImpulseThresholdRealTwoTapConvolution
