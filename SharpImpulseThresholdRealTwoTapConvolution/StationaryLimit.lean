/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.StationaryCore
public import SharpImpulseThresholdRealTwoTapConvolution.StationaryTail

/-!
# Stationary phase at moving interior points with bounded amplitude variation
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset
open scoped Real


open Complex (I)
local notation "E" x:arg => Complex.exp (((x:ℝ):ℂ)*I)
local notation "Q" x:arg => (-(x:ℝ)^2/2)
local notation "P" N:arg y:arg x:arg => (N*Real.sin x - (N*Real.cos y)*x)
local notation "J" => Set.Icc (0:ℝ) π

theorem moving_tail {f f' : ℝ → ℂ} {N y s R C : ℝ} (hy : y ∈ J)
    (hn : 0 < N) (hs : 0 < s) (hr : 0 < R) (he : s^2 = N*Real.sin y)
    (ha : 0 ≤ y-R/s) (hb : y+R/s ≤ π)
    (hc : Continuous f) (hd : ∀ x ∈ J, HasDerivAt f (f' x) x)
    (hi : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ π → IntervalIntegrable f' volume a b ∧
      ‖f b‖ + (∫ x in a..b, ‖f' x‖) ≤ C) :
    let F := fun x => f x * E (P N y x)
    let A := E (-P N y y) * (s:ℂ)
    ‖A * (∫ x in (0:ℝ)..π, F x) - A * (∫ x in y-R/s..y+R/s, F x)‖ ≤ 64*C/R := by
  intro F A
  have ht (a b : ℝ) (h₁ : 0 ≤ a) (h₂ : a ≤ b) (h₃ : b ≤ π)
      (h₄ : b ≤ y-R/s ∨ y+R/s ≤ a) : ‖∫ x in a..b, F x‖ ≤ C*(32/(s*R)) := by
    apply amplitude_bound h₂ (by fun_prop) (fun x hx => hd x ⟨h₁.trans hx.1,hx.2.trans h₃⟩)
      (hi a b h₁ h₂ h₃).1 (hi a b h₁ h₂ h₃).2
    intro x hx
    exact stationary_tail h₁ hx.1 (hx.2.trans h₃) hy hn hs hr he
      (h₄.imp_left hx.2.trans)
  have hint (x z : ℝ) : IntervalIntegrable F volume x z :=
    (show Continuous F by unfold F; fun_prop).intervalIntegrable _ _
  have hab : y-R/s ≤ y+R/s := by linarith [div_pos hr hs]
  rw [← mul_sub,norm_mul,show ‖A‖ = s by
      rw [norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos hs],
    ← intervalIntegral.integral_add_adjacent_intervals (hint 0 (y+R/s)) (hint _ π),
    ← intervalIntegral.integral_add_adjacent_intervals (hint 0 (y-R/s)) (hint _ (y+R/s)),
    add_right_comm,add_sub_cancel_right]
  apply (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add (ht _ _ le_rfl ha (hab.trans hb) (Or.inl le_rfl))
      (ht _ _ (ha.trans hab) hb le_rfl (Or.inr le_rfl)))) hs.le).trans_eq
  field_simp
  ring

theorem radius_limit {F : ℕ → ℂ} {z w : ℂ} {C : ℝ}
    (hw : ∀ R : ℝ, 0 < R → ‖w - ∫ x in -R..R, E (Q x)‖ ≤ 4/R)
    (h : ∀ R : ℝ, 0 < R → ∃ G : ℕ → ℂ,
      (∀ᶠ i in atTop, ‖F i-G i‖ ≤ 64*C/R) ∧
      Tendsto G atTop (𝓝 (z * ∫ x in -R..R, E (Q x)))) :
    Tendsto F atTop (𝓝 (z*w)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨R,hmax⟩ := exists_gt (max 0 ((64*C+4*‖z‖)/(ε/2)))
  obtain ⟨hR,hR'⟩ := max_lt_iff.mp hmax
  obtain ⟨G,hG,hl⟩ := h R hR
  filter_upwards [hG,Metric.tendsto_nhds.mp hl (ε/2) (by positivity)] with i hi hi'
  let W := ∫ x in -R..R, E (Q x)
  have hh : dist (z*W) (z*w) ≤ ‖z‖*(4/R) := by
    rw [dist_comm,dist_eq_norm,← mul_sub,norm_mul]
    exact mul_le_mul_of_nonneg_left (hw R hR) (norm_nonneg _)
  rw [← dist_eq_norm] at hi
  have hr : 64*C/R + ‖z‖*(4/R) < ε/2 := by
    rw [← mul_div_assoc,← add_div,div_lt_iff₀ hR]
    linarith [(div_lt_iff₀ (by positivity : 0 < ε/2)).mp hR']
  apply lt_of_le_of_lt (dist_triangle (F i) (G i) (z*w))
  have hd := dist_triangle (G i) (z*W) (z*w)
  change dist (G i) (z*W) < ε/2 at hi'
  linarith



theorem stationary_phase {N y s : ℕ → ℝ} {f f' : ℕ → ℝ → ℂ} {z w : ℂ} {C U : ℝ}
    (hw : ∀ R : ℝ, 0 < R → ‖w - ∫ x in -R..R, E (Q x)‖ ≤ 4/R)
    (hn : ∀ i, 0 < N i) (hs : ∀ i, 0 < s i) (hy : ∀ i, y i ∈ J)
    (he : ∀ i, s i^2 = N i * Real.sin (y i))
    (hl : Tendsto (fun i => N i/s i^3) atTop (𝓝 0))
    (hm : ∀ R : ℝ, 0 < R → ∀ᶠ i in atTop, 0 ≤ y i-R/s i ∧ y i+R/s i ≤ π)
    (hc : ∀ i, Continuous (f i)) (hb : ∀ i x, ‖f i x‖ ≤ C)
    (hd : ∀ i x, x ∈ J → HasDerivAt (f i) (f' i x) x)
    (hi : ∀ i a b, 0 ≤ a → a ≤ b → b ≤ π → IntervalIntegrable (f' i) volume a b ∧
      ‖f i b‖ + (∫ x in a..b, ‖f' i x‖) ≤ U)
    (hf : ∀ v : ℝ, Tendsto (fun i => f i (y i + v/s i)) atTop (𝓝 z)) :
    Tendsto (fun i => E (-P (N i) (y i) (y i)) * (s i:ℂ) *
        ∫ x in (0:ℝ)..π, f i x * E (P (N i) (y i) x))
      atTop (𝓝 (z*w)) := by
  apply radius_limit (C := U) hw
  intro R hR
  refine ⟨_,?_,stationary_core hn hs he hl hc hb hf hR⟩
  filter_upwards [hm R hR] with i h
  exact moving_tail (hy i) (hn i) (hs i) hR (he i) h.1 h.2 (hc i) (hd i) (hi i)


end SharpImpulseThresholdRealTwoTapConvolution
