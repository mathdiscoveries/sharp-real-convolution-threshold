/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.EdgeTail
public import SharpImpulseThresholdRealTwoTapConvolution.SmoothStep
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Complex.Basic

/-!
# Error of a smooth cutoff around the peak, summed over separated sites
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset
open scoped Real

open Complex (I)
local notation "E" u:arg => Complex.exp ((u:ℂ)*I)

variable {f : ℝ → ℂ} {y h G T A M : ℝ} {L d k : ℕ} {S : Finset ℕ}

/-- The part of the cutoff error between the endpoint zero and the main window. -/
theorem left_cut (hf : ContDiff ℝ 1 f) (hV : controlled f (deriv f) y h G) (hg : 0 ≤ G)
    (hh : 0 < h) (hh' : h ≤ 3/2) (hy : y ∈ Set.Icc 0 π) (hT : 1 ≤ T)
    {χ χ' : ℝ → ℝ} (hχ : ∀ x, HasDerivAt χ (χ' x) x) (hχc : Continuous χ')
    (h01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ x, |χ' x| ≤ C/(h/(2*T)))
    {α : ℝ} (hα : α = max (h/T) (y-T*h)) (h0 : ∀ x, x ≤ α-h/(2*T) → χ x = 0)
    (hd : 0 < d) (hS : sites L d k S) :
    (∑ j ∈ S, ‖∫ x in (0:ℝ)..α, (((1-χ x:ℝ):ℂ) * f x) * E (A*x + M*Real.sin x - j*x : ℝ)‖) ≤
      1560*(1+C)*(2 + 80*Real.sqrt (k/(d/2:ℝ)))*(G*Real.sqrt h)*
        (Real.exp (-T/64) + 1/Real.sqrt T) := by
  let w := h/(2*T)
  let κ := 2 + 80*Real.sqrt (k/(d/2:ℝ))
  have hκ : 0 < κ := by positivity
  have hT0 : 0 < T := by linarith
  have hw : 0 < w := by positivity
  have hwh : w ≤ h/2 := by
    unfold w
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have h2w : h/T = 2*w := by unfold w; field_simp
  have hcχ : Continuous χ := continuous_iff_continuousAt.mpr fun x => (hχ x).continuousAt
  have hcf := hf.continuous
  have hcf' := hf.continuous_deriv le_rfl
  have hpi := Real.pi_gt_three
  let F := fun x => ((1-χ x:ℝ):ℂ) * f x
  let F' := fun x => ((-χ' x:ℝ):ℂ) * f x + ((1-χ x:ℝ):ℂ) * deriv f x
  have hF (x : ℝ) : HasDerivAt F (F' x) x :=
    (((hχ x).const_sub 1).ofReal_comp).mul (hf.differentiable (by norm_num) x).hasDerivAt
  have hcF : Continuous F := by unfold F; fun_prop
  have hcF' : Continuous F' := by unfold F'; fun_prop
  have ha2 : 2*w ≤ α := by rw [hα,← h2w]; exact le_max_left _ _
  have hαπ : α ≤ π-w := by
    rw [hα]
    apply max_le
    · linarith
    · have : h ≤ T*h := le_mul_of_one_le_left hh.le hT
      linarith [hy.2]
  have hTr : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT0
  have hexp (D : ℝ) := Real.exp_pos (-D/64)
  -- the transition interval
  have htr {D : ℝ} (hD : 0 ≤ D) (hdist : ∀ x ∈ Set.Icc (α-w) α, D*h ≤ |x-y|) :
      (∑ j ∈ S, ‖∫ x in (α-w)..α, F x * E (A*x + M*Real.sin x - j*x : ℝ)‖) ≤
        12 * κ * ((1+C) * (G*Real.exp (-D/64))) * Real.sqrt w := by
    have hv := hV (α-w) α D (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      hD hdist
    have hZ {x : ℝ} (hx : x ∈ Set.Icc (α-w) α) : ‖f x‖ ≤ G*Real.exp (-D/64) := by
      have h₀ : 0 ≤ ∫ x in (α-w)..α, ‖deriv f x‖ :=
        intervalIntegral.integral_nonneg (by linarith) fun _ _ => norm_nonneg _
      linarith [hv x hx]
    have h := piece_samples (A := A) (M := M) (a := α-w) (b := α)
      (U := (1+C) * (G*Real.exp (-D/64))) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (fun x _ => hF x) (hcF'.intervalIntegrable _ _)
      ?_ hd hS
    · rwa [sub_sub_cancel] at h
    · have hN (c : ℝ) (hc : c ∈ Set.Icc 0 1) (z : ℂ) : ‖(c:ℂ)*z‖ ≤ ‖z‖ := by
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc.1]
        exact mul_le_of_le_one_left (norm_nonneg _) hc.2
      have h₁ : ‖F α‖ ≤ ‖f α‖ := hN _ ⟨by linarith [(h01 α).2],by linarith [(h01 α).1]⟩ _
      have h₂ : (∫ x in (α-w)..α, ‖F' x‖) ≤
          ∫ x in (α-w)..α, (‖deriv f x‖ + C/w*(G*Real.exp (-D/64))) := by
        apply intervalIntegral.integral_mono_on (by linarith) (hcF'.norm.intervalIntegrable _ _)
          ((hcf'.norm.add continuous_const).intervalIntegrable _ _)
        intro x hx
        apply (norm_add_le _ _).trans
        have h₃ : ‖((-χ' x:ℝ):ℂ) * f x‖ ≤ C/w*(G*Real.exp (-D/64)) := by
          rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_neg]
          exact mul_le_mul (hb x) (hZ hx) (norm_nonneg _) (by positivity)
        have h₄ : ‖((1-χ x:ℝ):ℂ) * deriv f x‖ ≤ ‖deriv f x‖ :=
          hN _ ⟨by linarith [(h01 x).2],by linarith [(h01 x).1]⟩ _
        change _ ≤ ‖deriv f x‖ + C/w*(G*Real.exp (-D/64))
        linarith
      rw [intervalIntegral.integral_add (hcf'.norm.intervalIntegrable _ _)
        intervalIntegrable_const,intervalIntegral.integral_const,smul_eq_mul,sub_sub_cancel,
        ← mul_assoc,mul_div_cancel₀ _ hw.ne'] at h₂
      linarith [hv α ⟨by linarith,le_rfl⟩]
  -- the part where the cutoff vanishes
  have heq : (∑ j ∈ S, ‖∫ x in (0:ℝ)..(α-w), F x * E (A*x + M*Real.sin x - j*x : ℝ)‖) =
      ∑ j ∈ S, ‖∫ x in (0:ℝ)..(α-w), f x * E (A*x + M*Real.sin x - j*x : ℝ)‖ := by
    apply sum_congr rfl
    intro j _
    congr 1
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    dsimp only [F]
    rw [h0 x hx.2]
    simp
  have hd' (x : ℝ) := (hf.differentiable (by norm_num) x).hasDerivAt
  apply (edge_split hcF S (α-w) α).trans
  rw [heq]
  have hK : 0 ≤ κ*(G*Real.sqrt h) := by positivity
  have hE := (hexp T).le
  have hR : 0 ≤ 1/Real.sqrt T := by positivity
  rcases le_total (y-T*h) (h/T) with hc|hc
  · rw [max_eq_left hc,h2w] at hα
    have h₁ := edge_short (A := A) (M := M) hd' hcf' hV hg hd hS (D := 0) (x := α-w)
      (by linarith) (by linarith) le_rfl (fun z _ => by simp)
    have h₂ := htr le_rfl (fun z _ => by simp)
    have hs : Real.sqrt (α-w) ≤ Real.sqrt h * (1/Real.sqrt T) := by
      rw [mul_one_div,← Real.sqrt_div hh.le,h2w]
      exact Real.sqrt_le_sqrt (by linarith)
    have hs' : Real.sqrt w ≤ Real.sqrt h * (1/Real.sqrt T) := by
      rw [mul_one_div,← Real.sqrt_div hh.le,h2w]
      exact Real.sqrt_le_sqrt (by linarith)
    simp only [neg_zero,zero_div,Real.exp_zero,mul_one] at h₁ h₂
    calc _ ≤ 4*(12*κ*G)*(Real.sqrt h * (1/Real.sqrt T)) +
          12*κ*((1+C)*G)*(Real.sqrt h * (1/Real.sqrt T)) := by
            apply (add_le_add h₁ h₂).trans
            gcongr
      _ = (60+12*C)*(κ*(G*Real.sqrt h))*(1/Real.sqrt T) := by ring
      _ ≤ (1560*(1+C))*(κ*(G*Real.sqrt h))*(Real.exp (-T/64)+1/Real.sqrt T) := by
            gcongr <;> linarith
      _ = _ := by ring
  · rw [max_eq_right hc] at hα
    have h₁ := edge_long (A := A) (M := M) hd' hcf' hV hg hh hh' hd hS hy.2 (x := α-w)
      (by linarith) (by
        have : h ≤ T*h := le_mul_of_one_le_left hh.le hT
        linarith)
    have h₂ := htr (D := T) hT0.le (fun z hz => by
      rw [abs_sub_comm]
      exact (by linarith [hz.2] : T*h ≤ y-z).trans (le_abs_self _))
    have hs' : Real.sqrt w ≤ Real.sqrt h := Real.sqrt_le_sqrt (by linarith)
    have he : Real.exp (-((y-(α-w))/h)/64) ≤ Real.exp (-T/64) := by
      apply Real.exp_le_exp.mpr
      have : T ≤ (y-(α-w))/h := (le_div_iff₀ hh).mpr (by linarith)
      linarith
    calc _ ≤ 1548*(κ*G*Real.sqrt h)*Real.exp (-T/64) +
          12*κ*((1+C)*(G*Real.exp (-T/64)))*Real.sqrt h := by
            apply (add_le_add h₁ h₂).trans
            gcongr
      _ = (1560+12*C)*(κ*(G*Real.sqrt h))*Real.exp (-T/64) := by ring
      _ ≤ (1560*(1+C))*(κ*(G*Real.sqrt h))*(Real.exp (-T/64)+1/Real.sqrt T) := by
            gcongr <;> linarith
      _ = _ := by ring

/-- Reflection about the middle of the half-circle, followed by conjugation. -/
theorem reflected_derivative (hf : ContDiff ℝ 1 f) :
    ContDiff ℝ 1 (fun x => (starRingEnd ℂ) (f (π-x))) ∧
    deriv (fun x => (starRingEnd ℂ) (f (π-x))) = fun x => -(starRingEnd ℂ) (deriv f (π-x)) := by
  constructor
  · exact Complex.conjCLE.contDiff.comp (hf.comp (contDiff_const.sub contDiff_id))
  · funext x
    have h₁ := (hf.differentiable (by norm_num) (π-x)).hasDerivAt.scomp x
      ((hasDerivAt_id x).const_sub π)
    have h₂ := Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x h₁
    have := h₂.deriv
    simpa [Function.comp_def] using this

theorem reflected_control (hf : ContDiff ℝ 1 f) (hV : controlled f (deriv f) y h G) :
    controlled (fun x => (starRingEnd ℂ) (f (π-x)))
      (deriv (fun x => (starRingEnd ℂ) (f (π-x)))) (π-y) h G := by
  intro a b D ha hab hb h₁ h₂ hD hdist z hz
  rw [(reflected_derivative hf).2]
  simp only [norm_neg,RCLike.norm_conj]
  rw [intervalIntegral.integral_comp_sub_left (fun x => ‖deriv f x‖)]
  apply hV (π-b) (π-a) D (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hD
  · intro x hx
    have := hdist (π-x) ⟨by linarith [hx.2],by linarith [hx.1]⟩
    rwa [show π-x-(π-y) = -(x-y) by ring,abs_neg] at this
  · exact ⟨by linarith [hz.2],by linarith [hz.1]⟩

theorem reflected_integral (g : ℝ → ℂ) (A M j β : ℝ) :
    ‖∫ x in β..π, g x * E (A*x + M*Real.sin x - j*x : ℝ)‖ =
      ‖∫ x in (0:ℝ)..(π-β), (starRingEnd ℂ) (g (π-x)) *
        E (A*x + (-M)*Real.sin x - j*x : ℝ)‖ := by
  have h₁ := intervalIntegral.integral_comp_sub_left (a := 0) (b := π-β)
    (fun x => g x * E (A*x + M*Real.sin x - j*x : ℝ)) π
  rw [sub_sub_cancel,sub_zero] at h₁
  rw [← h₁,← RCLike.norm_conj (K := ℂ),← intervalIntegral.intervalIntegral_conj]
  have h₂ (x : ℝ) : (starRingEnd ℂ) (g (π-x) *
      E (A*(π-x) + M*Real.sin (π-x) - j*(π-x) : ℝ)) = E (-(A-j)*π : ℝ) *
        ((starRingEnd ℂ) (g (π-x)) * E (A*x + (-M)*Real.sin x - j*x : ℝ)) := by
    rw [map_mul,← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,mul_left_comm,
      ← Complex.exp_add,Real.sin_pi_sub]
    congr 2
    push_cast
    ring
  simp_rw [h₂]
  rw [intervalIntegral.integral_const_mul,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]

/-- One smooth window around the peak carries all but a uniformly small part of every
separated sum. The constant is absolute. -/
theorem window_cut : ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : ℝ → ℂ} {y h G T : ℝ}, ContDiff ℝ 1 f →
    controlled f (deriv f) y h G → 0 ≤ G → 0 < h → h ≤ 3/2 → y ∈ Set.Icc 0 π → 1 ≤ T →
    ∃ (a b : ℝ) (χ χ' : ℝ → ℝ), a < b ∧
      (∀ x ∈ Set.Icc a b, h/(2*T) ≤ x ∧ h/(2*T) ≤ π-x ∧ |x-y| ≤ 2*T*h) ∧
      (∀ x, HasDerivAt χ (χ' x) x) ∧ Continuous χ' ∧ (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∀ x, x ≤ a ∨ b ≤ x → χ x = 0) ∧ (∀ x, |χ' x| ≤ C*T/h) ∧
      ∀ (A M : ℝ) {L d k : ℕ} {S : Finset ℕ}, 0 < d → sites L d k S →
        (∑ j ∈ S, ‖(∫ x in (0:ℝ)..π, f x * E (A*x + M*Real.sin x - j*x : ℝ)) -
          ∫ x in (0:ℝ)..π, ((χ x:ℂ) * f x) * E (A*x + M*Real.sin x - j*x : ℝ)‖) ≤
        C*(2 + 80*Real.sqrt (k/(d/2:ℝ)))*(G*Real.sqrt h)*
          (Real.exp (-T/64) + 1/Real.sqrt T) := by
  obtain ⟨C,hC,hcut⟩ := smooth_cutoff
  refine ⟨3120*(1+C),by positivity,?_⟩
  intro f y h G T hf hV hg hh hh' hy hT
  have hT0 : 0 < T := by linarith
  have hw : 0 < h/(2*T) := by positivity
  have hpi := Real.pi_gt_three
  have h2w : h/T = 2*(h/(2*T)) := by field_simp
  have hTh : h ≤ T*h := le_mul_of_one_le_left hh.le hT
  have hwh : h/(2*T) ≤ h/2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  let α := max (h/T) (y-T*h)
  let β := min (π-h/T) (y+T*h)
  have hαβ : α ≤ β := by
    apply max_le <;> apply le_min <;> linarith [hy.1,hy.2]
  obtain ⟨χ,χ',hχ,hχc,h01,hone,hzero,hb⟩ := hcut α β (h/(2*T)) hw
  have hα1 : h/T ≤ α := le_max_left _ _
  have hα2 : y-T*h ≤ α := le_max_right _ _
  have hβ1 : β ≤ π-h/T := min_le_left _ _
  have hβ2 : β ≤ y+T*h := min_le_right _ _
  refine ⟨α-h/(2*T),β+h/(2*T),χ,χ',by linarith,?_,hχ,hχc,h01,hzero,?_,?_⟩
  · intro x hx
    refine ⟨by linarith [hx.1],by linarith [hx.2],abs_le.mpr ⟨?_,?_⟩⟩ <;> linarith [hx.1,hx.2]
  · intro x
    apply (hb x).trans
    rw [div_div_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hh.le
    nlinarith [mul_nonneg hC hT0.le]
  · intro A M L d k S hd hS
    have hcf := hf.continuous
    have hcχ : Continuous χ := continuous_iff_continuousAt.mpr fun x => (hχ x).continuousAt
    have hl := left_cut (A := A) (M := M) hf hV hg hh hh' hy hT hχ hχc h01 hC hb rfl
      (fun x hx => hzero x (Or.inl hx)) hd hS
    have hr := left_cut (A := A) (M := -M) (α := π-β) (χ := fun x => χ (π-x))
      (χ' := fun x => -χ' (π-x)) (reflected_derivative hf).1 (reflected_control hf hV) hg hh hh'
      ⟨by linarith [hy.2],by linarith [hy.1]⟩ hT
      (fun x => by
        simpa [Function.comp_def] using (hχ (π-x)).scomp x ((hasDerivAt_id x).const_sub π))
      (by fun_prop) (fun x => h01 _) hC (fun x => by rw [abs_neg]; exact hb _)
      (by
        change π - min (π-h/T) (y+T*h) = _
        rw [← max_sub_sub_left]
        congr 1 <;> ring)
      (fun x hx => hzero _ (Or.inr (by linarith))) hd hS
    have hterm (j : ℕ) : ‖(∫ x in (0:ℝ)..π, f x * E (A*x + M*Real.sin x - j*x : ℝ)) -
          ∫ x in (0:ℝ)..π, ((χ x:ℂ) * f x) * E (A*x + M*Real.sin x - j*x : ℝ)‖ ≤
        ‖∫ x in (0:ℝ)..α, (((1-χ x:ℝ):ℂ) * f x) * E (A*x + M*Real.sin x - j*x : ℝ)‖ +
        ‖∫ x in (0:ℝ)..(π-β), (((1-χ (π-x):ℝ):ℂ) * (starRingEnd ℂ) (f (π-x))) *
          E (A*x + (-M)*Real.sin x - j*x : ℝ)‖ := by
      have hi (u v : ℝ) : IntervalIntegrable (fun x => (((1-χ x:ℝ):ℂ) * f x) *
          E (A*x + M*Real.sin x - j*x : ℝ)) volume u v :=
        (show Continuous _ by fun_prop).intervalIntegrable _ _
      have hmid : (∫ x in α..β, (((1-χ x:ℝ):ℂ) * f x) *
          E (A*x + M*Real.sin x - j*x : ℝ)) = 0 := by
        rw [← intervalIntegral.integral_zero (a := α) (b := β)]
        apply intervalIntegral.integral_congr
        intro x hx
        rw [Set.uIcc_of_le hαβ] at hx
        dsimp only
        rw [hone x hx]
        simp
      have he := reflected_integral (fun x => ((1-χ x:ℝ):ℂ) * f x) A M j β
      simp only [map_mul,Complex.conj_ofReal] at he
      rw [← intervalIntegral.integral_sub
        ((show Continuous _ by fun_prop).intervalIntegrable _ _)
        ((show Continuous _ by fun_prop).intervalIntegrable _ _),
        show (fun x => f x * E (A*x + M*Real.sin x - j*x : ℝ) -
          ((χ x:ℂ) * f x) * E (A*x + M*Real.sin x - j*x : ℝ)) = fun x =>
          (((1-χ x:ℝ):ℂ) * f x) * E (A*x + M*Real.sin x - j*x : ℝ) by
            funext x; push_cast; ring,
        ← intervalIntegral.integral_add_adjacent_intervals (hi 0 β) (hi β π),
        ← intervalIntegral.integral_add_adjacent_intervals (hi 0 α) (hi α β),hmid,add_zero,← he]
      exact norm_add_le _ _
    apply (sum_le_sum fun j _ => hterm j).trans
    rw [sum_add_distrib]
    apply (add_le_add hl hr).trans_eq
    ring

end SharpImpulseThresholdRealTwoTapConvolution
