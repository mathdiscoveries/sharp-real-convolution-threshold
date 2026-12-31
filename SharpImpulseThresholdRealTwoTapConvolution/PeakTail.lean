/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.Peak
public import SharpImpulseThresholdRealTwoTapConvolution.Fourier

/-!
# Exponential localization and the entire-function estimate at the peak scale
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset

local notation "J" => Set.Icc (-1 : ℝ) 1
local notation "F" t:arg x:arg => (∏ i, (1 + t i * x))

variable {n : ℕ} {t : Fin n → ℝ} {a b : ℝ}

theorem segment_concavity (t : Fin n → ℝ) (ha : ∀ i, 0 < 1 + t i * a)
    (hb : ∀ i, 0 < 1 + t i * b) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    (1-r) * Real.log (F t a) + r * Real.log (F t b) ≤
      Real.log (F t ((1-r)*a + r*b)) := by
  let z := (1-r)*a + r*b
  have hz (i : Fin n) : 0 < 1 + t i * z := by
    unfold z
    rcases hr.2.eq_or_lt with h | h
    · simpa [h] using hb i
    · nlinarith [mul_nonneg hr.1 (hb i).le, mul_pos (sub_pos.mpr h) (ha i)]
  rw [Real.log_prod (fun i _ => (ha i).ne'), Real.log_prod (fun i _ => (hb i).ne'),
    Real.log_prod (fun i _ => (hz i).ne'), mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have he := strictConcaveOn_log_Ioi.concaveOn.2 (ha i) (hb i)
    (sub_nonneg.mpr hr.2) hr.1 (by ring)
  simp only [smul_eq_mul] at he
  convert he using 2
  unfold z
  ring

/-- Interpolate at the radius of the superlevel set. A strictly larger value there
would persist at a greater distance. -/
theorem peak_tail (ht : ∀ i, |t i| ≤ 1) (ha : a ∈ J) (hp : 0 < F t a)
    {δ : ℝ} (hd : 0 < δ) (hs : ∀ z ∈ J, Real.exp (-1) * F t a ≤ F t z → |z-a| ≤ δ)
    {x : ℝ} (hx : x ∈ J) (hl : δ < |x-a|) :
    F t x ≤ Real.exp (-(|x-a| / δ)) * F t a := by
  by_contra! hn
  have hq := (mul_pos (Real.exp_pos _) hp).trans hn
  let r := δ / |x-a|
  have hr : 0 < r := div_pos hd (hd.trans hl)
  have hu : r < 1 := (div_lt_one (hd.trans hl)).mpr hl
  have he : r * (|x-a| / δ) = 1 := by have := hd.trans hl; unfold r; field_simp
  have hg := Real.log_lt_log (mul_pos (Real.exp_pos _) hp) hn
  rw [Real.log_mul (Real.exp_pos _).ne' hp.ne', Real.log_exp] at hg
  let g := fun s : ℝ => (1-s)*a+s*x
  let f := fun s : ℝ => F t (g s)
  have ha' := peak_positive ht ha hp
  have hx' := peak_positive ht hx hq
  have hi : r ∈ Set.Icc (0:ℝ) 1 := ⟨hr.le,hu.le⟩
  have hpos : 0 < f r := (segment_log t ha' hx' hi).1
  have hgt : Real.exp (-1) * F t a < f r := by
    rw [← Real.log_lt_log_iff (mul_pos (Real.exp_pos _) hp) hpos,
      Real.log_mul (Real.exp_pos _).ne' hp.ne',Real.log_exp]
    refine lt_of_lt_of_le ?_ (segment_concavity t ha' hx' hi)
    linarith only [he,mul_lt_mul_of_pos_left hg hr]
  have hf : Continuous f := by unfold f g; fun_prop
  have hh : ∀ᶠ s in 𝓝[>] r, Real.exp (-1) * F t a < f s :=
    (hf.continuousAt.eventually_const_lt hgt).filter_mono nhdsWithin_le_nhds
  obtain ⟨s,⟨hs₁,hs₂⟩,hs₃⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hu)).and hh).exists
  have hs' := hr.trans hs₁
  have hj : g s ∈ J := convex_Icc _ _ ha hx (sub_nonneg.mpr hs₂.le) hs'.le (by ring)
  have hk := hs _ hj hs₃.le
  rw [show g s-a = s*(x-a) by unfold g; ring, abs_mul, abs_of_pos hs'] at hk
  exact (div_lt_iff₀ (hd.trans hl)).mp hs₁ |>.not_ge hk

/-- Complex growth in (5) from the signed first moment and the quadratic mass alone. -/
theorem peak_complex (u : Fin n → ℝ) (h1 : |∑ i, u i| ≤ 2) (h2 : ∑ i, u i ^ 2 ≤ 36)
    (z : ℂ) :
    ‖∏ i, (1 + (u i : ℂ) * z)‖ ≤ Real.exp (2 * ‖z‖ + 18 * ‖z‖^2) := by
  have hf (i : Fin n) : ‖1 + (u i : ℂ) * z‖ ^ 2 ≤
      Real.exp (2 * u i * z.re + u i ^ 2 * ‖z‖ ^ 2) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    rw [Complex.sq_norm, Complex.sq_norm]
    simp [Complex.normSq_apply]
    exact le_of_eq (by ring)
  have hu := prod_le_prod₀ (s := univ) (fun i _ => sq_nonneg _) (fun i _ => hf i)
  rw [prod_pow, ← norm_prod, ← Real.exp_sum, sum_add_distrib, ← sum_mul, ← sum_mul,
    ← mul_sum] at hu
  have h := (le_abs_self ((∑ i, u i) * z.re)).trans
    ((abs_mul _ _).le.trans (mul_le_mul h1 (Complex.abs_re_le_norm z)
      (abs_nonneg _) (by norm_num)))
  have he : ‖∏ i, (1 + (u i : ℂ) * z)‖^2 ≤ Real.exp (2 * ‖z‖ + 18 * ‖z‖^2)^2 := by
    rw [sq (Real.exp _), ← Real.exp_add]
    apply hu.trans
    rw [Real.exp_le_exp]
    linarith only [h, mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖z‖)]
  exact le_of_sq_le_sq he (Real.exp_pos _).le

end SharpImpulseThresholdRealTwoTapConvolution
