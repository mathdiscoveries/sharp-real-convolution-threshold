/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.EdgeTail
public import SharpImpulseThresholdRealTwoTapConvolution.Polar

/-!
# Variation of a unimodal amplitude with slowly varying phase
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset
open scoped Real

theorem polynomial_decay {v : ℝ} (hv : 0 ≤ v) :
    (v+v^2/2)^2 ≤ 16384^2 * Real.exp (v/64) := by
  have h₁ := Real.quadratic_le_exp_of_nonneg (show 0 ≤ v/128 by positivity)
  have h₂ : v+v^2/2 ≤ 16384 * Real.exp (v/128) := by nlinarith
  calc _ ≤ (16384 * Real.exp (v/128))^2 := by gcongr
    _ = _ := by rw [mul_pow,← Real.exp_nat_mul]; congr 2; push_cast; ring

variable {f : ℝ → ℂ} {y h G : ℝ}

theorem side_variation (hf : ContDiff ℝ 1 f) (hn : ∀ x ∈ Set.Ioo 0 π, f x ≠ 0)
    (hh : 0 < h) (hg : 0 ≤ G)
    (hdec : ∀ x ∈ Set.Icc 0 π, ‖f x‖ ≤ G * Real.exp (-(|x-y|/h)/32))
    (hv : ∀ x ∈ Set.Ioo 0 π, |(logDeriv f x).im| * Real.sin x ≤
      18 * (|x-y|/h+(|x-y|/h)^2/2)^2)
    {a b D s : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < π) (h₁ : b-a ≤ a) (h₂ : b-a ≤ π-b)
    (hD : ∀ x ∈ Set.Icc a b, D*h ≤ |x-y|) (hs : |s| = 1)
    (hm : MonotoneOn (fun x => s*‖f x‖) (Set.Icc a b)) {z : ℝ} (hz : z ∈ Set.Icc a b) :
    ‖f z‖ + (∫ x in a..b, ‖deriv f x‖) ≤ (3+36*16384^2) * G * Real.exp (-D/64) := by
  have hsub {x : ℝ} (hx : x ∈ Set.Icc a b) : x ∈ Set.Ioo 0 π :=
    ⟨ha.trans_le hx.1,hx.2.trans_lt hb⟩
  have hd (x : ℝ) := (hf.differentiable (by norm_num) x)
  have hDv {x : ℝ} (hx : x ∈ Set.Icc a b) : D ≤ |x-y|/h := (le_div_iff₀ hh).mpr (hD x hx)
  let Z := G * Real.exp (-D/64)
  have hZ : 0 ≤ Z := by positivity
  have hfZ {x : ℝ} (hx : x ∈ Set.Icc a b) : ‖f x‖ ≤ Z := by
    apply (hdec x (Set.Ioo_subset_Icc_self (hsub hx))).trans
    apply mul_le_mul_of_nonneg_left _ hg
    apply Real.exp_le_exp.mpr
    have := hDv hx
    have : 0 ≤ |x-y|/h := by positivity
    linarith
  let m := min a (π-b)
  have hm0 : 0 < m := lt_min ha (by linarith)
  have hsin {x : ℝ} (hx : x ∈ Set.Icc a b) : m/2 ≤ Real.sin x := by
    have := endpoint_sine (Set.Ioo_subset_Icc_self (hsub hx))
    have : m ≤ min x (π-x) := le_min ((min_le_left _ _).trans hx.1)
      ((min_le_right _ _).trans (by linarith [hx.2]))
    linarith
  let g := fun x => s * ((logDeriv f x).re * ‖f x‖)
  have hgd {x : ℝ} (hx : x ∈ Set.Icc a b) : HasDerivAt (fun x => s*‖f x‖) (g x) x :=
    (radial_derivative (hd x) (hn x (hsub hx))).const_mul s
  have hgc : ContinuousOn g (Set.Icc a b) := by
    apply continuousOn_const.mul
    apply ContinuousOn.mul _ hf.continuous.norm.continuousOn
    apply Complex.continuous_re.comp_continuousOn
    exact (hf.continuous_deriv le_rfl).continuousOn.div hf.continuous.continuousOn
      (fun x hx => hn x (hsub hx))
  have hgi : IntervalIntegrable g volume a b := (hgc.mono (by rw [Set.uIcc_of_le hab])).intervalIntegrable
  have hpt (x : ℝ) (hx : x ∈ Set.Ioo a b) : ‖deriv f x‖ ≤ g x + 18*16384^2 * Z * (2/m) := by
    have hx' := Set.Ioo_subset_Icc_self hx
    have hne := hn x (hsub hx')
    have he : deriv f x = logDeriv f x * f x := by
      rw [logDeriv_apply,div_mul_cancel₀ _ hne]
    have hg0 : 0 ≤ g x := by
      have := hm.derivWithin_nonneg (x := x)
      rwa [derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2),(hgd hx').deriv] at this
    have hre : |(logDeriv f x).re| * ‖f x‖ = g x := by
      rw [← abs_of_nonneg hg0]
      unfold g
      rw [abs_mul,abs_mul,hs,one_mul,abs_of_nonneg (norm_nonneg _)]
    have him : |(logDeriv f x).im| * ‖f x‖ ≤ 18*16384^2 * Z * (2/m) := by
      have hsp : 0 < Real.sin x := (by positivity : 0 < m/2).trans_le (hsin hx')
      have hv0 : 0 ≤ |x-y|/h := by positivity
      have h₃ : |(logDeriv f x).im| ≤ 18 * (|x-y|/h+(|x-y|/h)^2/2)^2 / Real.sin x :=
        (le_div_iff₀ hsp).mpr (hv x (hsub hx'))
      have h₄ : 1/Real.sin x ≤ 2/m := by
        rw [div_le_div_iff₀ hsp hm0]
        linarith [hsin hx']
      calc _ ≤ (18 * (16384^2 * Real.exp (|x-y|/h/64)) * (1/Real.sin x)) *
            (G * Real.exp (-(|x-y|/h)/32)) := by
              apply mul_le_mul _ (hdec x (Set.Ioo_subset_Icc_self (hsub hx'))) (norm_nonneg _)
                (by positivity)
              apply h₃.trans
              rw [div_eq_mul_one_div]
              have := polynomial_decay hv0
              gcongr
        _ = 18*16384^2 * (G * Real.exp (-(|x-y|/h)/64)) * (1/Real.sin x) := by
              rw [show -(|x-y|/h)/64 = |x-y|/h/64 + -(|x-y|/h)/32 by ring,Real.exp_add]
              ring
        _ ≤ 18*16384^2 * (G * Real.exp (-D/64)) * (2/m) := by
              have := hDv hx'
              gcongr
    rw [he,norm_mul]
    calc _ ≤ (|(logDeriv f x).re| + |(logDeriv f x).im|) * ‖f x‖ := by
          gcongr
          exact Complex.norm_le_abs_re_add_abs_im _
      _ ≤ _ := by rw [add_mul,hre]; linarith
  have hint : (∫ x in a..b, ‖deriv f x‖) ≤ ∫ x in a..b, (g x + 18*16384^2 * Z * (2/m)) :=
    intervalIntegral.integral_mono_on_of_le_Ioo hab
      ((hf.continuous_deriv le_rfl).norm.intervalIntegrable _ _)
      (hgi.add intervalIntegrable_const) hpt
  rw [intervalIntegral.integral_add hgi intervalIntegrable_const,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => s*‖f x‖)
      (fun x hx => hgd (by rwa [Set.uIcc_of_le hab] at hx)) hgi,
    intervalIntegral.integral_const,smul_eq_mul] at hint
  have he : s*‖f b‖-s*‖f a‖ ≤ 2*Z := by
    have hh₁ := hfZ (Set.right_mem_Icc.mpr hab)
    have hh₂ := hfZ (Set.left_mem_Icc.mpr hab)
    have h₃ : s*‖f b‖ ≤ ‖f b‖ := by
      apply (le_abs_self _).trans_eq
      rw [abs_mul,hs,one_mul,abs_of_nonneg (norm_nonneg _)]
    have h₄ : -(s*‖f a‖) ≤ ‖f a‖ := by
      apply (neg_le_abs _).trans_eq
      rw [abs_mul,hs,one_mul,abs_of_nonneg (norm_nonneg _)]
    linarith
  have hlen : (b-a) * (18*16384^2 * Z * (2/m)) ≤ 36*16384^2 * Z := by
    have : (b-a)/m ≤ 1 := (div_le_one hm0).mpr (le_min h₁ h₂)
    calc _ = 36*16384^2 * Z * ((b-a)/m) := by ring
      _ ≤ 36*16384^2 * Z * 1 := by gcongr
      _ = _ := mul_one _
  have := hfZ hz
  calc _ ≤ Z + (2*Z + 36*16384^2*Z) := by linarith
    _ = _ := by unfold Z; ring

/-- The estimate in §4 for amplitudes on short intervals, including those that contain the
peak. -/
theorem amplitude_controlled (hf : ContDiff ℝ 1 f) (hn : ∀ x ∈ Set.Ioo 0 π, f x ≠ 0)
    (hh : 0 < h) (hg : 0 ≤ G)
    (hm : MonotoneOn (fun x => ‖f x‖) (Set.Icc 0 y))
    (ha : AntitoneOn (fun x => ‖f x‖) (Set.Icc y π))
    (hdec : ∀ x ∈ Set.Icc 0 π, ‖f x‖ ≤ G * Real.exp (-(|x-y|/h)/32))
    (hv : ∀ x ∈ Set.Ioo 0 π, |(logDeriv f x).im| * Real.sin x ≤
      18 * (|x-y|/h+(|x-y|/h)^2/2)^2) :
    controlled f (deriv f) y h (2*((3+36*16384^2) * G)) := by
  intro a b D ha0 hab hb h₁ h₂ _ hD z hz
  let Z := (3+36*16384^2) * G * Real.exp (-D/64)
  have hZ : 0 ≤ Z := by positivity
  have left {a b : ℝ} (ha0 : 0 < a) (hab : a ≤ b) (hb : b < π) (h₁ : b-a ≤ a) (h₂ : b-a ≤ π-b)
      (hD : ∀ x ∈ Set.Icc a b, D*h ≤ |x-y|) (hy' : b ≤ y) (z : ℝ) (hz : z ∈ Set.Icc a b) :
      ‖f z‖ + (∫ x in a..b, ‖deriv f x‖) ≤ Z :=
    side_variation hf hn hh hg hdec hv ha0 hab hb h₁ h₂ hD (s := 1) (by simp)
      (fun u hu v hv' h => by
        simpa using hm ⟨ha0.le.trans hu.1,hu.2.trans hy'⟩ ⟨ha0.le.trans hv'.1,hv'.2.trans hy'⟩ h) hz
  have right {a b : ℝ} (ha0 : 0 < a) (hab : a ≤ b) (hb : b < π) (h₁ : b-a ≤ a) (h₂ : b-a ≤ π-b)
      (hD : ∀ x ∈ Set.Icc a b, D*h ≤ |x-y|) (hy' : y ≤ a) (z : ℝ) (hz : z ∈ Set.Icc a b) :
      ‖f z‖ + (∫ x in a..b, ‖deriv f x‖) ≤ Z :=
    side_variation hf hn hh hg hdec hv ha0 hab hb h₁ h₂ hD (s := -1) (by simp)
      (fun u hu v hv' h => by
        simpa using ha ⟨hy'.trans hu.1,hu.2.trans hb.le⟩ ⟨hy'.trans hv'.1,hv'.2.trans hb.le⟩ h) hz
  have hgoal : 2*((3+36*16384^2) * G) * Real.exp (-D/64) = 2*Z := by unfold Z; ring
  rw [hgoal]
  rcases le_total b y with hb'|hb'
  · linarith [left ha0 hab hb h₁ h₂ hD hb' z hz]
  rcases le_total y a with ha'|ha'
  · linarith [right ha0 hab hb h₁ h₂ hD ha' z hz]
  have hi (u v : ℝ) : IntervalIntegrable (fun x => ‖deriv f x‖) volume u v :=
    (hf.continuous_deriv le_rfl).norm.intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi a y) (hi y b)]
  have hl := left ha0 ha' (hb'.trans_lt hb) (by linarith) (by linarith)
    (fun x hx => hD x ⟨hx.1,hx.2.trans hb'⟩) le_rfl
  have hr := right (ha0.trans_le ha') hb' hb (by linarith) (by linarith)
    (fun x hx => hD x ⟨ha'.trans hx.1,hx.2⟩) le_rfl
  have h0 (u v : ℝ) (h : u ≤ v) : 0 ≤ ∫ x in u..v, ‖deriv f x‖ :=
    intervalIntegral.integral_nonneg h fun _ _ => norm_nonneg _
  rcases le_total z y with hz'|hz'
  · linarith [hl z ⟨hz.1,hz'⟩,hr y ⟨le_rfl,hb'⟩,norm_nonneg (f y)]
  · linarith [hr z ⟨hz',hz.2⟩,hl y ⟨ha',le_rfl⟩,norm_nonneg (f y)]

end SharpImpulseThresholdRealTwoTapConvolution
