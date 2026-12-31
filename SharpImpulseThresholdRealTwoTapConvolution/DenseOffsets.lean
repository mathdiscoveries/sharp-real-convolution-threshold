/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
public import Mathlib.Topology.Algebra.Group.SubmonoidClosure
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Almost-everywhere phase alignment by nonnegative integer offsets
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset
open scoped Real


open Complex (I)
local notation "E" x:arg => Complex.exp (((x:ℝ):ℂ)*I)

theorem irrational_angles :
    ∀ᵐ x ∂volume.restrict (Set.Ioo (-1:ℝ) 1),
      Irrational ((-Real.arccos x)/(2*π)) := by
  let f := fun q : ℚ => Real.cos (-(q:ℝ)*(2*π))
  have h : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ Set.range f :=
    ae_iff.mpr (by simpa [Set.range] using (Set.countable_range f).measure_zero volume)
  filter_upwards [ae_restrict_of_ae h,ae_restrict_mem measurableSet_Ioo] with x hx hx'
  intro he
  obtain ⟨q,hq⟩ := he
  apply hx
  refine ⟨q,?_⟩
  unfold f
  rw [hq,neg_mul,div_mul_cancel₀ _ (by positivity),neg_neg,
    Real.cos_arccos hx'.1.le hx'.2.le]

theorem dense_offset {θ : ℝ} (hi : Irrational ((-θ)/(2*π))) (z : ℂ)
    {r : ℝ} (hr : r < ‖z‖) : ∃ l : ℕ, r < (z * E (-(l:ℝ)*θ)).re := by
  have : Fact (0 < 2 * π) := ⟨by positivity⟩
  have hd : DenseRange (· • ((-θ:ℝ) : AddCircle (2*π)) : ℕ → AddCircle (2*π)) :=
    denseRange_zsmul_iff_nsmul.mp (AddCircle.denseRange_zsmul_coe_iff.mpr hi)
  let F := fun a : AddCircle (2*π) => (z * (AddCircle.toCircle a : ℂ)).re
  have hc : Continuous F := Complex.continuous_re.comp
    (continuous_const.mul (continuous_subtype_val.comp AddCircle.continuous_toCircle))
  have he (x : ℝ) : F x = (z * E x).re := by
    unfold F
    rw [AddCircle.toCircle_apply_mk,div_self (by positivity),one_mul,Circle.coe_exp]
  have hz : F (-Complex.arg z : ℝ) = ‖z‖ := by
    rw [he,Complex.ofReal_neg,neg_mul,Complex.exp_neg]
    nth_rw 1 [← Complex.norm_mul_exp_arg_mul_I z]
    rw [mul_assoc,mul_inv_cancel₀ (Complex.exp_ne_zero _),mul_one,Complex.ofReal_re]
  obtain ⟨l,hl⟩ := hd.exists_mem_open (s := F ⁻¹' Set.Ioi r)
    (isOpen_Ioi.preimage hc) ⟨((-Complex.arg z : ℝ) : AddCircle (2*π)), lt_of_lt_of_eq hr hz.symm⟩
  refine ⟨l,?_⟩
  change r < F (l • ((-θ:ℝ) : AddCircle (2*π))) at hl
  rwa [← AddCircle.coe_nsmul,he,nsmul_eq_mul,mul_neg,← neg_mul] at hl



/-- After extracting a limiting complex amplitude, a single fixed offset
suffices for each strict lower test. -/
theorem align_offsets {θ r M : ℝ} (hi : Irrational ((-θ)/(2*π)))
    {z : ℕ → ℂ} {v : ℕ → ℝ} {c : ℕ → ℕ → ℂ}
    (hz : Tendsto (fun i => ‖z i‖) atTop (𝓝 M))
    (hc : ∀ l, Tendsto (fun i => c i l - z i * E (-(l:ℝ)*θ)) atTop (𝓝 0))
    (hv : ∀ l, ∀ᶠ i in atTop, (c i l).re ≤ v i)
    (hr : r < M) : ∀ᶠ i in atTop, r < v i := by
  by_contra! h
  have hb : ∃ᶠ i in atTop, z i ∈ Metric.closedBall (0:ℂ) (M+1) ∧ v i ≤ r := by
    apply (h.and_eventually (hz.eventually_lt_const (by linarith : M < M+1))).mono
    intro i h'
    exact ⟨by simpa using h'.2.le,h'.1⟩
  obtain ⟨φ,hφ,hφ'⟩ := extraction_of_frequently_atTop hb
  obtain ⟨a,_,ψ,hψ,hψ'⟩ := (isCompact_closedBall (0:ℂ) (M+1)).tendsto_subseq
    (x := z ∘ φ) (fun i => (hφ' i).1)
  have ht := hφ.tendsto_atTop.comp hψ.tendsto_atTop
  have ha : ‖a‖ = M := tendsto_nhds_unique hψ'.norm (hz.comp ht)
  obtain ⟨l,hl⟩ := dense_offset hi a (hr.trans_eq ha.symm)
  have hlim := ((hc l).comp ht).add (hψ'.mul_const (E (-(l:ℝ)*θ)))
  simp only [Function.comp_apply,sub_add_cancel,zero_add] at hlim
  have hm := (Complex.continuous_re.continuousAt.tendsto.comp hlim).eventually_const_lt hl
  obtain ⟨i,h₁,h₂⟩ := (hm.and (ht.eventually (hv l))).exists
  exact (hφ' (ψ i)).2.not_gt (h₁.trans_le h₂)


end SharpImpulseThresholdRealTwoTapConvolution
