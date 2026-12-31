/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.GaussianTransform
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Energy and uniform Fourier error from dominated convergence
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset
open scoped Real


local notation "E" x:arg => Real.exp (1 - |x| / 32)

theorem profile_integrable : Integrable (fun x : ℝ => E x) := by
  rw [← integrableOn_univ,← (show Set.Iic (0:ℝ) ∪ Set.Ioi 0 = Set.univ from Set.Iic_union_Ioi),integrableOn_union]
  constructor
  · refine ((integrableOn_exp_mul_Iic (by norm_num : (0:ℝ) < 1/32) 0).const_mul
      (Real.exp 1)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
    rw [← Real.exp_add,abs_of_nonpos hx]
    congr 1
    ring
  · refine ((integrableOn_exp_mul_Ioi (by norm_num : (-1:ℝ)/32 < 0) 0).const_mul
      (Real.exp 1)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [← Real.exp_add,abs_of_pos hx]
    congr 1
    ring

theorem profile_dct {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ i, Measurable (f i)) (hg : Measurable g)
    (hb : ∀ i x, |f i x| ≤ M * E x)
    (hl : ∀ x, Tendsto (fun i => f i x) atTop (𝓝 (g x)))
    (he : ∀ i, (∫ x, (f i x)^2) = π) :
    (∫ x, (g x)^2) = π ∧
    (∀ i, Integrable (f i)) ∧ Integrable g ∧
    Tendsto (fun i => ∫ x, |f i x - g x|) atTop (𝓝 0) := by
  have hi := profile_integrable.const_mul M
  have hg' (x : ℝ) : |g x| ≤ M * E x :=
    le_of_tendsto (hl x).abs (Eventually.of_forall fun i => hb i x)
  have hh : Tendsto (fun i => ∫ x, (f i x)^2) atTop (𝓝 (∫ x, (g x)^2)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => M * Real.exp 1 * (M * E x))
    · exact fun i => ((hf i).pow_const 2).aestronglyMeasurable
    · exact hi.const_mul _
    · intro i
      refine Eventually.of_forall fun x => ?_
      rw [Real.norm_eq_abs,abs_pow,sq]
      apply mul_le_mul _ (hb i x) (abs_nonneg _) (by positivity)
      exact (hb i x).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (sub_le_self _ (by positivity))) hM)
    · exact Eventually.of_forall fun x => (hl x).pow 2
  simp_rw [he] at hh
  refine ⟨tendsto_nhds_unique hh tendsto_const_nhds,fun i => hi.mono' (hf i).aestronglyMeasurable
    (Eventually.of_forall fun x => by simpa using hb i x),hi.mono' hg.aestronglyMeasurable
    (Eventually.of_forall fun x => by simpa using hg' x),?_⟩
  rw [← integral_zero ℝ ℝ (μ := volume)]
  apply tendsto_integral_of_dominated_convergence (fun x => M * E x + M * E x)
  · exact fun i => ((hf i).sub hg).norm.aestronglyMeasurable
  · exact hi.add hi
  · intro i
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs,abs_abs]
    exact (abs_sub _ _).trans (add_le_add (hb i x) (hg' x))
  · exact Eventually.of_forall fun x => by simpa using ((hl x).sub_const (g x)).abs


end SharpImpulseThresholdRealTwoTapConvolution
