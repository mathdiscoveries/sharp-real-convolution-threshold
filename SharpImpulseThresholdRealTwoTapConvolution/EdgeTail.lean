/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.OscSample
public import SharpImpulseThresholdRealTwoTapConvolution.Angular
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Summing oscillatory integrals from an endpoint of the half-circle
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset
open scoped Real

open Complex (I)
local notation "E" u:arg => Complex.exp ((u:ℂ)*I)

/-- Repeated halving absorbs a square-root cost per dyadic step. -/
theorem halving {T : ℝ → ℝ} {X B C : ℝ} (hc : 0 ≤ C)
    (h₁ : ∀ x, 0 < x → x ≤ X → T x ≤ T (x/2) + C * Real.sqrt (x/2))
    (h₂ : ∀ x, 0 < x → x ≤ X → T x ≤ B * x) {x : ℝ} (hx : 0 < x) (hx' : x ≤ X) :
    T x ≤ 4 * C * Real.sqrt x := by
  have h (n : ℕ) : ∀ x, 0 < x → x ≤ X → T x ≤ B * x * (1/2)^n + 4 * C * Real.sqrt x := by
    induction n with
    | zero =>
      intro x hx hx'
      have := h₂ x hx hx'
      have : 0 ≤ 4 * C * Real.sqrt x := by positivity
      simpa using by linarith
    | succ n ih =>
      intro x hx hx'
      have h₃ := h₁ x hx hx'
      have h₄ := ih (x/2) (by linarith) (by linarith)
      have h₅ : 5 * Real.sqrt (x/2) ≤ 4 * Real.sqrt x := by
        apply le_of_sq_le_sq _ (by positivity)
        rw [mul_pow,mul_pow,Real.sq_sqrt (by linarith),Real.sq_sqrt hx.le]
        linarith
      have h₆ := mul_le_mul_of_nonneg_left h₅ hc
      rw [pow_succ]
      linarith
  have hl : Tendsto (fun n : ℕ => B * x * (1/2:ℝ)^n + 4 * C * Real.sqrt x) atTop
      (𝓝 (B * x * 0 + 4 * C * Real.sqrt x)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _).add_const _
  rw [mul_zero,zero_add] at hl
  exact ge_of_tendsto' hl fun n => h n x hx hx'

variable {A M a b U : ℝ} {f f' : ℝ → ℂ} {L d k : ℕ} {S : Finset ℕ}

/-- The estimate for one interval whose length is at most its distance to either endpoint. -/
theorem piece_samples (ha : 0 < a) (hab : a < b) (hb : b < π) (h₁ : b-a ≤ a) (h₂ : b-a ≤ π-b)
    (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x) (hi : IntervalIntegrable f' volume a b)
    (hu : ‖f b‖ + (∫ x in a..b, ‖f' x‖) ≤ U) (hd : 0 < d) (hS : sites L d k S) :
    (∑ j ∈ S, ‖∫ x in a..b, f x * E (A*x + M*Real.sin x - j*x : ℝ)‖) ≤
      12 * (2 + 80*Real.sqrt (k/(d/2:ℝ))) * U * Real.sqrt (b-a) := by
  let m := min a (π-b)
  have hm : 0 < m := lt_min ha (by linarith)
  have hs (x : ℝ) (hx : x ∈ Set.Icc a b) : m/2 ≤ Real.sin x ∧ Real.sin x ≤ 4*(m/2) := by
    have hxJ : x ∈ Set.Icc 0 π := ⟨ha.le.trans hx.1,hx.2.trans hb.le⟩
    constructor
    · have := endpoint_sine hxJ
      have : m ≤ min x (π-x) := le_min ((min_le_left _ _).trans hx.1)
        ((min_le_right _ _).trans (by linarith [hx.2]))
      linarith
    · have h₃ : Real.sin x ≤ x := Real.sin_le hxJ.1
      have h₄ : Real.sin x ≤ π-x := by
        rw [← Real.sin_pi_sub]
        exact Real.sin_le (by linarith [hxJ.2])
      rcases min_choice a (π-b) with h|h
      · change m = a at h
        linarith [hx.2]
      · change m = π-b at h
        linarith [hx.1]
  let σ : ℝ := if 0 ≤ M then -1 else 1
  have hσ : |σ| = 1 := by unfold σ; split_ifs <;> norm_num
  have hσM : σ * -M = |M| := by
    unfold σ
    split_ifs with h
    · rw [abs_of_nonneg h]; ring
    · rw [abs_of_neg (not_le.mp h)]; ring
  have hu0 : 0 ≤ U := (add_nonneg (norm_nonneg _) (intervalIntegral.integral_nonneg hab.le
    fun _ _ => norm_nonneg _)).trans hu
  have hp (x : ℝ) : HasDerivAt (fun x => A*x + M*Real.sin x) (A + M*Real.cos x) x := by
    simpa using ((hasDerivAt_id x).const_mul A).fun_add ((Real.hasDerivAt_sin x).const_mul M)
  have hv (x : ℝ) : HasDerivAt (fun x => A + M*Real.cos x) (M * -Real.sin x) x :=
    ((Real.hasDerivAt_cos x).const_mul M).const_add A
  have hr : 0 < b-a := by linarith
  have h := interval_samples (C := 4) (P := |M| * (m/2)) (r := b-a) hp (by fun_prop) hab.le hr le_rfl
    (by norm_num) (by positivity) hσ (fun x hx y hy hxy => curvature_slope hv (fun z hz => by
      have := hs z hz
      rw [show σ*(M * -Real.sin z) = |M| * Real.sin z by rw [← hσM]; ring]
      constructor
      · exact mul_le_mul_of_nonneg_left this.1 (abs_nonneg _)
      · calc _ ≤ |M| * (4*(m/2)) := mul_le_mul_of_nonneg_left this.2 (abs_nonneg _)
          _ = _ := by ring) hx hy hxy) hf hi hu hu0 hd hS
  apply h.trans
  have hs2 : Real.sqrt (b-a) ≤ 2 := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · norm_num
    · linarith [Real.pi_lt_four]
  calc _ ≤ 12 * U * Real.sqrt (b-a) * (2 + 8*(2+2*4)*Real.sqrt (k/(d/2:ℝ))) := by gcongr
    _ = _ := by ring

/-- Uniform bound on amplitude and variation at a scaled distance from the peak, over
intervals no longer than their distance to either endpoint. -/
def controlled (f f' : ℝ → ℂ) (y h G : ℝ) : Prop :=
  ∀ a b D : ℝ, 0 < a → a ≤ b → b < π → b-a ≤ a → b-a ≤ π-b → 0 ≤ D →
    (∀ x ∈ Set.Icc a b, D*h ≤ |x-y|) →
    ∀ z ∈ Set.Icc a b, ‖f z‖ + (∫ x in a..b, ‖f' x‖) ≤ G * Real.exp (-D/64)

variable {y h G : ℝ}

theorem edge_split (hf : Continuous f) (S : Finset ℕ) (x z : ℝ) :
    (∑ j ∈ S, ‖∫ x in (0:ℝ)..z, f x * E (A*x + M*Real.sin x - j*x : ℝ)‖) ≤
      (∑ j ∈ S, ‖∫ x in (0:ℝ)..x, f x * E (A*x + M*Real.sin x - j*x : ℝ)‖) +
      ∑ j ∈ S, ‖∫ x in x..z, f x * E (A*x + M*Real.sin x - j*x : ℝ)‖ := by
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro j _
  have hi (u v : ℝ) : IntervalIntegrable (fun x => f x * E (A*x + M*Real.sin x - j*x : ℝ))
      volume u v := (show Continuous _ by fun_prop).intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 x) (hi x z)]
  exact norm_add_le _ _

/-- The sum over a short interval at the endpoint zero has a square-root bound. -/
theorem edge_short (hf : ∀ x, HasDerivAt f (f' x) x) (hc : Continuous f')
    (hV : controlled f f' y h G) (hg : 0 ≤ G) (hd : 0 < d) (hS : sites L d k S)
    {D x : ℝ} (hx : 0 < x) (hx' : x ≤ 3/2) (hD : 0 ≤ D) (hy : ∀ z ∈ Set.Icc 0 x, D*h ≤ |z-y|) :
    (∑ j ∈ S, ‖∫ x in (0:ℝ)..x, f x * E (A*x + M*Real.sin x - j*x : ℝ)‖) ≤
      4 * (12 * (2 + 80*Real.sqrt (k/(d/2:ℝ))) * (G * Real.exp (-D/64))) * Real.sqrt x := by
  have hcf : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc 0 x) hcf.continuousOn
  have hpi := Real.pi_gt_three
  apply halving (T := fun x => ∑ j ∈ S, ‖∫ x in (0:ℝ)..x, f x *
    E (A*x + M*Real.sin x - j*x : ℝ)‖) (X := x) (B := S.card * B) (by positivity) ?_ ?_ hx le_rfl
  · intro z hz hz'
    apply (edge_split hcf S (z/2) z).trans
    apply add_le_add_right
    have h := piece_samples (A := A) (M := M) (a := z/2) (b := z) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (fun x _ => hf x) (hc.intervalIntegrable _ _)
      (hV (z/2) z D (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hD
        (fun w hw => hy w ⟨by linarith [hw.1],hw.2.trans hz'⟩) z ⟨by linarith,le_rfl⟩) hd hS
    rwa [show z-z/2 = z/2 by ring] at h
  · intro z hz hz'
    rw [mul_assoc,← nsmul_eq_mul]
    apply sum_le_card_nsmul
    intro j _
    apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := B) ?_).trans_eq
      (by rw [sub_zero,abs_of_pos hz])
    intro w hw
    rw [Set.uIoc_of_le hz.le] at hw
    rw [norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one]
    exact hB w ⟨hw.1.le,hw.2.trans hz'⟩

/-- The sum up to a point before the peak decays with the scaled distance to the peak. -/
theorem edge_long (hf : ∀ x, HasDerivAt f (f' x) x) (hc : Continuous f')
    (hV : controlled f f' y h G) (hg : 0 ≤ G) (hh : 0 < h) (hh' : h ≤ 3/2)
    (hd : 0 < d) (hS : sites L d k S) (hy : y ≤ π)
    {x : ℝ} (hx : 0 < x) (hx' : x ≤ y-h/2) :
    (∑ j ∈ S, ‖∫ x in (0:ℝ)..x, f x * E (A*x + M*Real.sin x - j*x : ℝ)‖) ≤
      1548 * ((2 + 80*Real.sqrt (k/(d/2:ℝ))) * G * Real.sqrt h) *
        Real.exp (-((y-x)/h)/64) := by
  have hcf : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  let κ := 2 + 80*Real.sqrt (k/(d/2:ℝ))
  have hκ : 0 < κ := by positivity
  have main (n : ℕ) : ∀ x, 0 < x → x ≤ y-h/2 → x ≤ h+n*(h/2) →
      (∑ j ∈ S, ‖∫ x in (0:ℝ)..x, f x * E (A*x + M*Real.sin x - j*x : ℝ)‖) ≤
        1548 * (κ * G * Real.sqrt h) * Real.exp (-((y-x)/h)/64) := by
    have hdist {x : ℝ} (hx' : x ≤ y-h/2) (z : ℝ) (hz : z ≤ x) : (y-x)/h*h ≤ |z-y| := by
      rw [div_mul_cancel₀ _ hh.ne',abs_sub_comm]
      exact (by linarith : y-x ≤ y-z).trans (le_abs_self _)
    have hD0 {x : ℝ} (hx' : x ≤ y-h/2) : 0 ≤ (y-x)/h := div_nonneg (by linarith) hh.le
    have base (x : ℝ) (hx : 0 < x) (hx' : x ≤ y-h/2) (hxh : x ≤ h) :
        (∑ j ∈ S, ‖∫ x in (0:ℝ)..x, f x * E (A*x + M*Real.sin x - j*x : ℝ)‖) ≤
        1548 * (κ * G * Real.sqrt h) * Real.exp (-((y-x)/h)/64) := by
      apply (edge_short hf hc hV hg hd hS hx (hxh.trans hh') (hD0 hx')
        (fun z hz => hdist hx' z hz.2)).trans
      have := Real.sqrt_le_sqrt hxh
      calc _ ≤ 4 * (12 * κ * (G * Real.exp (-((y-x)/h)/64))) * Real.sqrt h := by gcongr
        _ = 48 * (κ * G * Real.sqrt h * Real.exp (-((y-x)/h)/64)) := by ring
        _ ≤ 1548 * (κ * G * Real.sqrt h * Real.exp (-((y-x)/h)/64)) := by gcongr; norm_num
        _ = _ := by ring
    induction n with
    | zero => exact fun x hx hx' h => base x hx hx' (by simpa using h)
    | succ n ih =>
      intro x hx hx' hxn
      rcases le_or_gt x h with hxh|hxh
      · exact base x hx hx' hxh
      push_cast at hxn
      have h₁ := ih (x-h/2) (by linarith) (by linarith) (by linarith)
      have h₂ := piece_samples (A := A) (M := M) (a := x-h/2) (b := x) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (fun x _ => hf x) (hc.intervalIntegrable _ _)
        (hV (x-h/2) x ((y-x)/h) (by linarith) (by linarith) (by linarith) (by linarith)
          (by linarith) (hD0 hx') (fun w hw => hdist hx' w hw.2) x ⟨by linarith,le_rfl⟩) hd hS
      rw [show x-(x-h/2) = h/2 by ring] at h₂
      have h₃ : Real.sqrt (h/2) ≤ Real.sqrt h := Real.sqrt_le_sqrt (by linarith)
      have h₄ : Real.exp (-((y-(x-h/2))/h)/64) ≤ (1-1/129) * Real.exp (-((y-x)/h)/64) := by
        have he : Real.exp (-(1/128:ℝ)) ≤ 1-1/129 := by
          rw [Real.exp_neg]
          apply inv_le_of_inv_le₀ (by norm_num)
          have := Real.add_one_le_exp (1/128:ℝ)
          norm_num at this ⊢
          linarith
        rw [show -((y-(x-h/2))/h)/64 = -(1/128:ℝ) + -((y-x)/h)/64 by field_simp; ring,Real.exp_add]
        exact mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
      apply (edge_split hcf S (x-h/2) x).trans
      apply (add_le_add h₁ h₂).trans
      calc _ ≤ 1548 * (κ * G * Real.sqrt h) * ((1-1/129) * Real.exp (-((y-x)/h)/64)) +
            12 * κ * (G * Real.exp (-((y-x)/h)/64)) * Real.sqrt h := by gcongr
        _ = _ := by ring
  obtain ⟨n,hn⟩ := exists_nat_ge ((x-h)/(h/2))
  apply main n x hx hx'
  rw [div_le_iff₀ (by positivity)] at hn
  linarith

end SharpImpulseThresholdRealTwoTapConvolution
