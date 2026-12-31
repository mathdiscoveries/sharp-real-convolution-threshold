/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.PhaseSlope
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# First derivative estimate for oscillatory integrals on a compact interval
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset
open scoped Real


open Complex (I)
open Set (Icc)

variable {a b B A : ℝ} {f : ℝ → ℝ} {g : ℝ → ℂ}

/-- Transfer a uniform primitive estimate through a nonnegative monotone amplitude. -/
theorem monotone_amplitude (hab : a ≤ b) (hg : Continuous g)
    (hf : ∀ x ∈ Icc a b, 0 ≤ f x ∧ f x ≤ B)
    (hm : MonotoneOn f (Icc a b) ∨ AntitoneOn f (Icc a b))
    (hi : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → ‖∫ t in x..y, g t‖ ≤ A) :
    ‖∫ t in a..b, f t • g t‖ ≤ B * A := by
  have ha := hf a ⟨le_rfl,hab⟩
  have hb := hf b ⟨hab,le_rfl⟩
  rcases hm with hm | hm
  · obtain ⟨z,hz,hu⟩ := exists_le_const_mul_norm_intervalIntegral_of_nonneg_of_monotoneOn
      hab ha.1 hm (hg.intervalIntegrable _ _)
    exact hu.trans (mul_le_mul hb.2 (hi _ hz _ ⟨hab,le_rfl⟩ hz.2) (norm_nonneg _) (ha.1.trans ha.2))
  · obtain ⟨z,hz,hu⟩ := exists_le_const_mul_norm_intervalIntegral_of_nonneg_of_antitoneOn
      hab hb.1 hm (hg.intervalIntegrable _ _)
    exact hu.trans (mul_le_mul ha.2 (hi _ ⟨le_rfl,hab⟩ _ hz hz.1) (norm_nonneg _) (ha.1.trans ha.2))

local notation "E" u:arg => Complex.exp ((u:ℂ)*I)

theorem phase_primitive {p v : ℝ → ℝ} (hp : ∀ x, HasDerivAt p (v x) x)
    (hv : Continuous v) {s : ℝ} (hs : |s| = 1) (x y : ℝ) :
    ‖∫ t in x..y, ((s*v t:ℝ) : ℂ) * E (p t)‖ ≤ 2 := by
  have hc : Continuous p := continuous_iff_continuousAt.mpr fun t => (hp t).continuousAt
  let F := fun t => (-(s:ℂ)*I) * E (p t)
  have hf (t : ℝ) : HasDerivAt F (((s*v t:ℝ) : ℂ) * E (p t)) t := by
    convert (((hp t).ofReal_comp.mul_const I).cexp.const_mul (-(s:ℂ)*I)) using 1
    push_cast
    linear_combination ((s:ℂ)*v t*E (p t)) * Complex.I_sq
  have hn (t : ℝ) : ‖F t‖ = 1 := by
    simp [F,Complex.norm_real,Real.norm_eq_abs,hs]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (fun t _ => hf t)
    ((show Continuous (fun t => ((s*v t:ℝ) : ℂ) * E (p t)) by fun_prop).intervalIntegrable _ _)]
  exact (norm_sub_le _ _).trans (by rw [hn,hn]; norm_num)

/-- Use the reciprocal velocity as a monotone amplitude multiplying the
derivative of the exponential. The sign is fixed on this interval. -/
theorem phase_first {p v : ℝ → ℝ} (hp : ∀ x, HasDerivAt p (v x) x)
    (hv : Continuous v) (hab : a ≤ b) (hA : 0 < A) {s : ℝ} (hs : |s| = 1)
    (hl : ∀ x ∈ Icc a b, A ≤ s*v x)
    (hm : MonotoneOn (fun x => s*v x) (Icc a b) ∨ AntitoneOn (fun x => s*v x) (Icc a b)) :
    ‖∫ x in a..b, E (p x)‖ ≤ 2/A := by
  let g := fun x => ((s*v x:ℝ):ℂ) * E (p x)
  let f := fun x => (s*v x)⁻¹
  have hc : Continuous p := continuous_iff_continuousAt.mpr fun t => (hp t).continuousAt
  have hg : Continuous g := by unfold g; fun_prop
  have hn (x : ℝ) (hx : x ∈ Icc a b) := hA.trans_le (hl x hx)
  have he : (∫ x in a..b, E (p x)) = ∫ x in a..b, f x • g x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    dsimp only [f,g]
    rw [Complex.real_smul,Complex.ofReal_inv,inv_mul_cancel_left₀
      (Complex.ofReal_ne_zero.mpr (hn x hx).ne')]
  have hf (x : ℝ) (hx : x ∈ Icc a b) : 0 ≤ f x ∧ f x ≤ A⁻¹ :=
    ⟨(inv_pos.mpr (hn x hx)).le,inv_anti₀ hA (hl _ hx)⟩
  have hm' : MonotoneOn f (Icc a b) ∨ AntitoneOn f (Icc a b) := by
    rcases hm with h | h
    · exact Or.inr fun x hx y hy hxy => inv_anti₀ (hn _ hx) (h hx hy hxy)
    · exact Or.inl fun x hx y hy hxy => inv_anti₀ (hn _ hy) (h hx hy hxy)
  rw [he,div_eq_inv_mul]
  exact monotone_amplitude hab hg hf hm' (fun x _ y _ _ => phase_primitive hp hv hs x y)

end SharpImpulseThresholdRealTwoTapConvolution
