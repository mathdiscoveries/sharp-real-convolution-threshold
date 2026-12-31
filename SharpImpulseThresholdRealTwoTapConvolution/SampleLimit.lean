/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.ModelSamples
public import SharpImpulseThresholdRealTwoTapConvolution.EndpointLimit
public import SharpImpulseThresholdRealTwoTapConvolution.Tau

/-!
# The accumulated Gaussian error and the endpoint alternative
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset
open scoped Real


theorem sample_limit {k d : ℕ → ℕ} {ρ B u : ℝ} {h ε : ℕ → ℝ}
    (hr : 0 < ρ) (hd : Tendsto d atTop atTop)
    (hk : Tendsto (fun i => (k i:ℝ)/d i) atTop (𝓝 ρ))
    (hh : ∀ i, 0 < h i) (hw : ∀ i, (k i:ℝ)*d i*h i ≤ B)
    (he : Tendsto ε atTop (𝓝 0)) (hu : ρ/tau < u) :
    ∀ᶠ i in atTop, (Real.sqrt ((k i/(d i:ℝ))/tau) + (k i * Real.sqrt (h i)) * ε i)^2 < u := by
  have ht : 0 < tau := by linarith [tau_bounds.1]
  have hB : 0 ≤ B := le_trans (mul_nonneg (by positivity) (hh 0).le) (hw 0)
  have he' : Tendsto (fun i => (k i * Real.sqrt (h i)) * ε i) atTop (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hl := he.abs.const_mul (Real.sqrt ((ρ+1)*B))
    rw [abs_zero,mul_zero] at hl
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hl
    filter_upwards [hk.eventually_lt_const (show ρ < ρ+1 by linarith),
      hd.eventually (eventually_gt_atTop 0)] with i hi hd'
    rw [Real.dist_eq,sub_zero,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (k i:ℝ)*Real.sqrt (h i))]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by positivity),mul_pow,Real.sq_sqrt (hh i).le]
    have hdi : 0 < (d i:ℝ) := by positivity
    convert mul_le_mul hi.le (hw i) (by have := hh i; positivity) (by positivity) using 1
    field_simp
  have hl := (((hk.div_const tau).sqrt).add he').pow 2
  rw [add_zero,Real.sq_sqrt (by positivity)] at hl
  exact hl.eventually_lt_const hu

theorem force_interior {k d : ℕ → ℕ} {ρ B u : ℝ} {y h v : ℕ → ℝ}
    (hr : 0 < ρ) (hd : Tendsto d atTop atTop)
    (hk : Tendsto (fun i => (k i:ℝ)/d i) atTop (𝓝 ρ))
    (hh : ∀ i, 0 < h i) (hw : ∀ i, (k i:ℝ)*d i*h i ≤ B)
    (hy : ∀ i, y i ∈ Set.Icc 0 π)
    (hv : ∀ i, 0 ≤ v i ∧ v i ≤ Real.sqrt (k i / (d i:ℝ)) +
      Real.sqrt (k i * (d i:ℝ) * (2 * (min (y i) (π-y i))^2 +
        1048576 * Real.exp 1 ^ 2 * (h i)^2)))
    (hu : ρ/tau < u) (hf : ∀ i, u < (v i)^2) :
    Tendsto (fun i => Real.sin (y i)/h i) atTop atTop := by
  apply tendsto_atTop.mpr
  intro C
  by_contra! hbad
  obtain ⟨φ,hφ,hφ'⟩ := extraction_of_frequently_atTop hbad
  have ht : ρ < u := lt_trans ((lt_div_iff₀ (by linarith [tau_bounds.1] : 0 < tau)).mpr
    (by nlinarith [tau_bounds.2])) hu
  have he := endpoint_ceiling (K := k ∘ φ) (d := d ∘ φ) (y := y ∘ φ)
    (h := h ∘ φ) (v := v ∘ φ) (C := C) (B := B) hr (hd.comp hφ.tendsto_atTop)
    (hk.comp hφ.tendsto_atTop)
    (Eventually.of_forall fun i => ⟨(hh _).le,hw _⟩)
    (Eventually.of_forall fun i => ⟨hy _,(div_le_iff₀ (hh _)).mp (hφ' i).le⟩)
    (Eventually.of_forall fun i => hv _) u ht
  obtain ⟨i,hi⟩ := he.exists
  exact (hf (φ i)).not_ge hi.le


end SharpImpulseThresholdRealTwoTapConvolution
