/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.Spread
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# A maximizing center and a farthest point on the superlevel interval
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset

local notation "J" => Set.Icc (-1 : ℝ) 1
local notation "F" t:arg x:arg => (∏ i, (1 + t i * x))

variable {n : ℕ} {t : Fin n → ℝ} {a b : ℝ}

/-- Use the farthest superlevel distance as the length unit, within a factor two of
the full superlevel length. -/
theorem peak_exists (t : Fin n → ℝ) :
    ∃ a ∈ J, ∃ b ∈ J, a ≠ b ∧ 1 ≤ F t a ∧ (∀ x ∈ J, F t x ≤ F t a) ∧
      Real.exp (-1) * F t a ≤ F t b ∧
      ∀ x ∈ J, Real.exp (-1) * F t a ≤ F t x → |x-a| ≤ |b-a| := by
  let f := fun x : ℝ => F t x
  have hf : Continuous f := by unfold f; fun_prop
  have hz : (0:ℝ) ∈ J := by norm_num
  obtain ⟨a,ha,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨0,hz⟩ hf.continuousOn
  have hp : 1 ≤ f a := by simpa [f] using (show f 0 ≤ f a from hm hz)
  have he : Real.exp (-1) * f a < f a := by
    exact mul_lt_of_lt_one_left (by linarith) (Real.exp_lt_one_iff.mpr (by norm_num))
  let E := J ∩ {x | Real.exp (-1) * f a ≤ f x}
  have hc : IsCompact E := isCompact_Icc.inter_right (isClosed_le continuous_const hf)
  obtain ⟨b,hb,hu⟩ := hc.exists_isMaxOn ⟨a, ha, he.le⟩
    (show ContinuousOn (fun x : ℝ => |x-a|) E by fun_prop)
  refine ⟨a,ha,b,hb.1,?_,hp,fun x hx => hm hx,hb.2,fun x hx h => hu ⟨hx,h⟩⟩
  obtain ⟨v,hv,hv'⟩ : ∃ v ∈ J, (v : ℝ) ≠ a := by
    by_cases h : 0 = a
    · exact ⟨1, by norm_num, by linarith⟩
    · exact ⟨0,hz,h⟩
  let g := fun r : ℝ => (1-r) * a + r * v
  have hcont : Continuous (f ∘ g) := hf.comp (by unfold g; fun_prop)
  have hh : Real.exp (-1) * f a < (f ∘ g) 0 := by simpa [g] using he
  have hr : ∀ᶠ r in 𝓝[>] (0:ℝ), Real.exp (-1) * f a < f (g r) :=
    (hcont.continuousAt.eventually_const_lt hh).filter_mono nhdsWithin_le_nhds
  obtain ⟨r, ⟨hr₁,hr₂⟩,hr₃⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1))).and hr).exists
  have hg : g r ∈ J := convex_Icc _ _ ha hv (by linarith : 0 ≤ 1-r) hr₁.le (by ring)
  have hl : |g r-a| ≤ |b-a| := hu ⟨hg,hr₃.le⟩
  have hne : g r - a ≠ 0 := by
    rw [show g r - a = r * (v-a) by unfold g; ring]
    exact mul_ne_zero hr₁.ne' (sub_ne_zero.mpr hv')
  exact fun h => (abs_pos.mpr hne).not_ge (by simpa [h] using hl)

theorem peak_positive (ht : ∀ i, |t i| ≤ 1) (ha : a ∈ J) (hp : 0 < F t a)
    (i : Fin n) : 0 < 1 + t i * a := by
  have h : |t i * a| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul (ht i) (abs_le.mpr ha) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  refine lt_of_le_of_ne (by linarith [(abs_le.mp h).1]) ?_
  intro he
  exact hp.ne' (prod_eq_zero (mem_univ i) he.symm)

theorem segment_log (t : Fin n → ℝ) (ha : ∀ i, 0 < 1 + t i * a)
    (hb : ∀ i, 0 < 1 + t i * b) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    let z := (1-r) * a + r * b
    0 < F t z ∧
    Real.log (F t z) = Real.log (F t a) +
      ∑ i, Real.log (1 + (t i * (b-a) / (1 + t i * a)) * r) := by
  intro z
  have hz (i : Fin n) : 0 < 1 + t i * z := by
    unfold z
    rcases hr.2.eq_or_lt with h | h
    · simpa [h] using hb i
    · nlinarith [mul_nonneg hr.1 (hb i).le, mul_pos (sub_pos.mpr h) (ha i)]
  refine ⟨prod_pos (fun i _ => hz i), ?_⟩
  rw [Real.log_prod (fun i _ => (hz i).ne'), Real.log_prod (fun i _ => (ha i).ne'),
    ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have he : 1 + (t i * (b-a) / (1 + t i * a)) * r = (1 + t i * z) / (1 + t i * a) := by
    have := ha i
    unfold z
    field_simp
    ring
  rw [he,Real.log_div (hz i).ne' (ha i).ne']
  ring

theorem peak_tilts (ht : ∀ i, |t i| ≤ 1) (ha : a ∈ J) (hb : b ∈ J)
    (hp : 0 < F t a) (hm : ∀ x ∈ J, F t x ≤ F t a)
    (hl : Real.exp (-1) * F t a ≤ F t b) :
    let u := fun i => t i * |b-a| / (1 + t i * a)
    |∑ i, u i| ≤ 2 ∧ ∑ i, u i ^ 2 ≤ 36 := by
  have hq := (mul_pos (Real.exp_pos _) hp).trans_le hl
  have hu := peak_positive ht ha hp
  have hv := peak_positive ht hb hq
  have hs := @segment_log n a b t hu hv
  let w := fun i => t i * (b-a) / (1 + t i * a)
  have hpos (i : Fin n) : 0 < 1 + w i * 1 := by
    have := hu i
    unfold w
    field_simp
    linarith [hv i]
  have hm' (r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1) : ∑ i, Real.log (1 + w i * 1 * r) ≤ 0 := by
    simp only [mul_one,w]
    have h := Real.log_le_log (hs hr).1 (hm _ (convex_Icc _ _ ha hb
      (sub_nonneg.mpr hr.2) hr.1 (by ring)))
    rw [(hs hr).2] at h
    linarith
  have hg := Real.log_le_log (mul_pos (Real.exp_pos _) hp) hl
  rw [Real.log_mul (Real.exp_pos _).ne' hp.ne', Real.log_exp] at hg
  have he := (hs (show (1:ℝ) ∈ Set.Icc (0:ℝ) 1 by norm_num)).2
  simp only [sub_self,zero_mul,zero_add,one_mul] at he
  have hl' : -1 ≤ ∑ i, Real.log (1 + w i * 1) := by unfold w; linarith
  have h := scaled_tilt_bounds w (by norm_num : 1 / 2 ≤ |(1:ℝ)|) hpos hm' hl'
  rcases le_total 0 (b-a) with h' | h'
  · simpa only [w,abs_of_nonneg h'] using h
  · simpa only [w,abs_of_nonpos h',mul_neg,neg_div,sum_neg_distrib,abs_neg,neg_sq] using h

end SharpImpulseThresholdRealTwoTapConvolution
