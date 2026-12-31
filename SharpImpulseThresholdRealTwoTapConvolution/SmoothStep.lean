/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.Definitions
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Smooth cutoffs with a uniform derivative bound
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset
open scoped Real

theorem step_derivative : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |deriv Real.smoothTransition x| ≤ C := by
  have hs : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (0:ℝ) 1)
    (hs.continuous_deriv le_rfl).continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (by simp))
  refine ⟨C,hC0,fun x => ?_⟩
  by_cases hx : x ∈ Set.Icc (0:ℝ) 1
  · exact hC x hx
  have hz : deriv Real.smoothTransition x = 0 := by
    rw [Set.mem_Icc,not_and_or,not_le,not_le] at hx
    rcases hx with hx|hx
    · have he : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds hx] with z hz
        exact Real.smoothTransition.zero_of_nonpos hz.le
      rw [he.deriv_eq,deriv_const]
    · have he : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 1 := by
        filter_upwards [Ioi_mem_nhds hx] with z hz
        exact Real.smoothTransition.one_of_one_le hz.le
      rw [he.deriv_eq,deriv_const]
  rw [hz,abs_zero]
  exact hC0

/-- A cutoff equal to one on an interval and zero beyond a margin of width `w`. -/
theorem smooth_cutoff : ∃ C : ℝ, 0 ≤ C ∧ ∀ a b w : ℝ, 0 < w → ∃ χ χ' : ℝ → ℝ,
    (∀ x, HasDerivAt χ (χ' x) x) ∧ Continuous χ' ∧ (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
    (∀ x ∈ Set.Icc a b, χ x = 1) ∧ (∀ x, x ≤ a-w ∨ b+w ≤ x → χ x = 0) ∧
    ∀ x, |χ' x| ≤ C/w := by
  obtain ⟨C,hC,h⟩ := step_derivative
  have hs : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  have hd (x : ℝ) := (hs.differentiable (by norm_num) x).hasDerivAt
  have hc := hs.continuous
  have hc' := hs.continuous_deriv le_rfl
  refine ⟨2*C,by positivity,fun a b w hw => ?_⟩
  let u := fun x : ℝ => (x-a)/w+1
  let v := fun x : ℝ => (b-x)/w+1
  have hu (x : ℝ) : HasDerivAt u (1/w) x :=
    (((hasDerivAt_id x).sub_const a).div_const w).add_const 1
  have hv (x : ℝ) : HasDerivAt v (-1/w) x :=
    (((hasDerivAt_id x).const_sub b).div_const w).add_const 1
  have huc : Continuous u := by unfold u; fun_prop
  have hvc : Continuous v := by unfold v; fun_prop
  let s := Real.smoothTransition
  have h01 (x : ℝ) : 0 ≤ s x ∧ s x ≤ 1 :=
    ⟨Real.smoothTransition.nonneg x,Real.smoothTransition.le_one x⟩
  refine ⟨fun x => s (u x) * s (v x),
    fun x => deriv s (u x) * (1/w) * s (v x) + s (u x) * (deriv s (v x) * (-1/w)),
    fun x => ((hd (u x)).comp x (hu x)).mul ((hd (v x)).comp x (hv x)),?_,?_,?_,?_,?_⟩
  · exact (((hc'.comp huc).mul_const _).mul (hc.comp hvc)).add
      ((hc.comp huc).mul ((hc'.comp hvc).mul_const _))
  · exact fun x => ⟨mul_nonneg (h01 _).1 (h01 _).1,by nlinarith [h01 (u x),h01 (v x)]⟩
  · intro x hx
    have h₁ : s (u x) = 1 := Real.smoothTransition.one_of_one_le (by
      have := div_nonneg (sub_nonneg.mpr hx.1) hw.le
      unfold u; linarith)
    have h₂ : s (v x) = 1 := Real.smoothTransition.one_of_one_le (by
      have := div_nonneg (sub_nonneg.mpr hx.2) hw.le
      unfold v; linarith)
    dsimp only
    rw [h₁,h₂,one_mul]
  · rintro x (hx|hx)
    · have h₁ : s (u x) = 0 := Real.smoothTransition.zero_of_nonpos (by
        have : (x-a)/w ≤ -1 := (div_le_iff₀ hw).mpr (by linarith)
        unfold u; linarith)
      dsimp only
      rw [h₁,zero_mul]
    · have h₁ : s (v x) = 0 := Real.smoothTransition.zero_of_nonpos (by
        have : (b-x)/w ≤ -1 := (div_le_iff₀ hw).mpr (by linarith)
        unfold v; linarith)
      dsimp only
      rw [h₁,mul_zero]
  · intro x
    have hab (z : ℝ) : |s z| ≤ 1 := by rw [abs_of_nonneg (h01 z).1]; exact (h01 z).2
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_div,abs_div,abs_neg,abs_one,abs_of_pos hw]
    calc _ ≤ C*(1/w)*1+1*(C*(1/w)) := by
          have := h (u x); have := h (v x); have := hab (u x); have := hab (v x)
          gcongr
      _ = _ := by ring

end SharpImpulseThresholdRealTwoTapConvolution
