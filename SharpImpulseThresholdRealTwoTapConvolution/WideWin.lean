/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.WaveWindow
public import SharpImpulseThresholdRealTwoTapConvolution.DelayExclusion
public import SharpImpulseThresholdRealTwoTapConvolution.RayBounds

/-!
# Strict wins need a frequency spread of order at least the squared gap
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset
open scoped Real

theorem tail_choice (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, 1 ≤ T ∧ C * (Real.exp (-T/64) + 1/Real.sqrt T) ≤ ε := by
  have h₁ : Tendsto (fun T : ℝ => Real.exp (-T/64)) atTop (𝓝 0) := by
    apply Real.tendsto_exp_atBot.comp
    simp_rw [neg_div]
    exact tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const (by norm_num))
  have h₂ : Tendsto (fun T : ℝ => 1/Real.sqrt T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
  have h := (h₁.add h₂).const_mul C
  rw [add_zero,mul_zero] at h
  obtain ⟨T,hT,hT'⟩ := ((eventually_ge_atTop 1).and (h.eventually_lt_const hε)).exists
  exact ⟨T,hT,hT'.le⟩

/-- Normalized form of the direct exclusion near a delay. -/
theorem coefficient_deficit {n c d k : ℕ} {a b : Fin n → ℝ} {S : Finset ℕ} {q : ℝ}
    (hc : c ≤ n) (hd : 12 ≤ d) (hs : sites n d k S)
    (hw : (∑ i ∈ range (n+1), (response a b).coeff i ^ 2) <
      (∑ j ∈ S, |(response a b).coeff j|)^2)
    (hH : 0 < Real.sqrt (∑ i ∈ range (n+1), (response a b).coeff i ^ 2))
    (hq : |(response a b).coeff c| =
      Real.sqrt (∑ i ∈ range (n+1), (response a b).coeff i ^ 2) * |q|) :
    |q| ≤ 1 - 3/10^33 := by
  have h := delay_exclusion hc hd hs hw
  have hE : 0 ≤ ∑ i ∈ range (n+1), (response a b).coeff i ^ 2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  rw [← sq_abs,hq,mul_pow,Real.sq_sqrt hE,mul_assoc] at h
  have h₁ : |q|^2 * (1+1/10^32) < 1 := by
    have := Real.sqrt_pos.mp hH
    exact lt_of_mul_lt_mul_left (by linarith) this.le
  by_contra! h₂
  have h₃ := pow_le_pow_left₀ (by norm_num) h₂.le 2
  have h₄ := mul_le_mul_of_nonneg_right h₃ (by norm_num : (0:ℝ) ≤ 1+1/10^32)
  have h₅ : (1:ℝ) < (1-3/10^33)^2*(1+1/10^32) := by norm_num
  linarith

theorem normalized_sum {n : ℕ} {a b : Fin n → ℝ} {S : Finset ℕ} {p : ℝ[X]} {u : ℝ}
    (hw : u * (∑ i ∈ range (n+1), (response a b).coeff i ^ 2) <
      (∑ j ∈ S, |(response a b).coeff j|)^2)
    (hn : ∀ j, |(response a b).coeff j| =
      Real.sqrt (∑ i ∈ range (n+1), (response a b).coeff i ^ 2) * |p.coeff j|) :
    u < (∑ j ∈ S, |p.coeff j|)^2 := by
  have hE : 0 ≤ ∑ i ∈ range (n+1), (response a b).coeff i ^ 2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  simp_rw [hn,← mul_sum,mul_pow] at hw
  rw [mul_comm u,Real.sq_sqrt hE] at hw
  exact lt_of_mul_lt_mul_left hw hE

/-- Section 5: the frequency spread of a win is at least a fixed multiple of the squared
gap when the count per gap is bounded. -/
theorem wide_win (C₀ : ℝ) : ∃ c : ℝ, 0 < c ∧ ∀ {n d k : ℕ} {a b : Fin n → ℝ} {S : Finset ℕ}
    {p : ℝ[X]} {t : Fin n → ℝ} {y δ h A M B : ℝ}, 12 ≤ d → sites n d k S → k/(d:ℝ) ≤ C₀ →
    (∑ i ∈ range (n+1), (response a b).coeff i ^ 2) <
      (∑ j ∈ S, |(response a b).coeff j|)^2 → Wave p t y δ h A M B →
    0 < Real.sqrt (∑ i ∈ range (n+1), (response a b).coeff i ^ 2) →
    (∀ j, |(response a b).coeff j| =
      Real.sqrt (∑ i ∈ range (n+1), (response a b).coeff i ^ 2) * |p.coeff j|) →
    c*(d:ℝ)^2 ≤ (1+|M| * δ*h)/h := by
  obtain ⟨C,hC,hwin⟩ := wave_window
  obtain ⟨T,hT,htail⟩ := tail_choice (C*(2+80*Real.sqrt (2*C₀))) (by norm_num : (0:ℝ) < 1/10^34)
  have hT0 : 0 < T := by linarith
  let D := (2+2*(42*T^3))*(12*(4*C*T^8)*Real.sqrt (4*T))
  have hD : 0 < D := by positivity
  let x := 1/(10^34*16*D)
  have hx : 0 < x := by positivity
  let c := x^4/(8*(|C₀|+1))
  refine ⟨c,by positivity,?_⟩
  intro n d k a b S p t y δ h A M B hd hS hk hw w hH hn
  by_contra! hsmall
  have hd0 : (0:ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hkd : k/(d/2:ℝ) = 2*(k/(d:ℝ)) := by field_simp
  have hC₀ : 0 ≤ C₀ := (by positivity : (0:ℝ) ≤ k/(d:ℝ)).trans hk
  obtain ⟨_,hh,_,_,_,hδ,_⟩ := w.scales
  obtain ⟨u,v,χ,g,g',huv,hreg,_,_,hg,hc,h0,_,hb',hsum⟩ := hwin w hT
  let W := 1/(4*T*h) + |M| * Real.sqrt (1 - Real.cos y ^ 2 + δ)/(14*T^2)*(4*T*h)
  have hW : 0 < W := by unfold W; positivity
  have hWle : W ≤ (1+|M| * δ*h)/h := by
    have h₁ : 1/(4*T*h) ≤ 1/h := one_div_le_one_div_of_le hh (by nlinarith)
    have h₂ : |M| * Real.sqrt (1 - Real.cos y ^ 2 + δ)/(14*T^2)*(4*T*h) ≤ |M| * δ := by
      nth_rw 2 [hδ]
      rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
      have h₃ : 4*T ≤ 14*T^2 := by nlinarith
      have h₄ : 0 ≤ |M| * Real.sqrt (1 - Real.cos y ^ 2 + δ)*h := by positivity
      calc _ = |M| * Real.sqrt (1 - Real.cos y ^ 2 + δ)*h*(4*T) := by ring
        _ ≤ |M| * Real.sqrt (1 - Real.cos y ^ 2 + δ)*h*(14*T^2) :=
            mul_le_mul_of_nonneg_left h₃ h₄
        _ = _ := by ring
    have h₃ : (1+|M| * δ*h)/h = 1/h+|M| * δ := by field_simp
    rw [h₃]
    exact add_le_add h₁ h₂
  have hτ : (∑ j ∈ S, |p.coeff j - windowCoefficient g A M j|) ≤ 1/10^34 := by
    apply (hsum (by omega) hS).trans
    apply le_trans _ htail
    rw [hkd]
    have : 0 ≤ Real.exp (-T/64) + 1/Real.sqrt T := by positivity
    gcongr
  have hbound (j : ℕ) (hj : j ∈ S) : |windowCoefficient g A M j| ≤ 1-3/10^33+1/10^34 := by
    have h₁ := (single_le_sum (f := fun j : ℕ => |p.coeff j - windowCoefficient g A M j|)
      (fun _ _ => abs_nonneg _) hj).trans hτ
    have h₂ := coefficient_deficit (mem_range_succ_iff.mp (hS.1 hj)) hd hS hw hH (hn j)
    have h₃ := abs_sub_abs_le_abs_sub (windowCoefficient g A M j) (p.coeff j)
    rw [abs_sub_comm (windowCoefficient g A M j)] at h₃
    linarith
  have hsamp := separated_samples hS (D := d/2) (W := W) (A := D) (B := 1-3/10^33+1/10^34)
    (by positivity) (by linarith) hW (A+M*Real.cos u) hD.le (by norm_num)
    (fun j => windowCoefficient g A M j) (fun j hj _ => hbound j hj)
    (fun j _ _ => window_decay w hT huv hreg hg hc h0 hC hb' j)
  have hlog := (weighted_log_bounds (k := k) (D := d/2) (by positivity) hW).2
  have hroot : Real.sqrt (Real.sqrt ((k/(d/2:ℝ))*(W/(d/2:ℝ)^2))) ≤ x := by
    apply Real.sqrt_le_iff.mpr ⟨hx.le,Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩⟩
    have h₁ : W/(d/2:ℝ)^2 ≤ 4*c := by
      rw [div_le_iff₀ (by positivity)]
      linarith [hWle.trans hsmall.le]
    rw [hkd]
    calc _ ≤ 2*C₀*(4*c) := by gcongr
      _ = x^4*(C₀/(|C₀|+1)) := by unfold c; field_simp; ring
      _ ≤ x^4*1 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [div_le_one (by positivity)]
          linarith [le_abs_self C₀]
      _ = _ := by ring
  have hr : 4*D*(Real.sqrt W/(d/2:ℝ)*Real.log (1+k*(d/2:ℝ)/W)) ≤ 1/10^34 := by
    calc _ ≤ 4*D*(4*x) := by
          apply mul_le_mul_of_nonneg_left (hlog.trans _) (by positivity)
          exact mul_le_mul_of_nonneg_left hroot (by norm_num)
      _ = _ := by unfold x; field_simp; norm_num
  have htot : (∑ j ∈ S, |p.coeff j|) < 1 := by
    calc _ ≤ ∑ j ∈ S, (|p.coeff j - windowCoefficient g A M j| + |windowCoefficient g A M j|) :=
          sum_le_sum fun j _ => by
            simpa using abs_add_le (p.coeff j - windowCoefficient g A M j)
              (windowCoefficient g A M j)
      _ ≤ 1/10^34 + (1-3/10^33+1/10^34+1/10^34) := by
          rw [sum_add_distrib]
          exact add_le_add hτ (hsamp.trans (add_le_add_right hr _))
      _ < 1 := by norm_num
  have hone := normalized_sum (u := 1) (by simpa using hw) hn
  have h₀ : 0 ≤ ∑ j ∈ S, |p.coeff j| := sum_nonneg fun _ _ => abs_nonneg _
  nlinarith

end SharpImpulseThresholdRealTwoTapConvolution
