/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.Squeeze
public import SharpImpulseThresholdRealTwoTapConvolution.Tau

/-!
# Rounding errors for the site counts and the even spacing
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset
open scoped Real


theorem half_grid_limit {K : ℕ → ℕ} {ρ : ℝ}
    (hk : Tendsto (fun d => (K d : ℝ) / d) atTop (𝓝 ρ)) :
    Tendsto (fun d => (↑(K d / 2) : ℝ) / d) atTop (𝓝 (ρ/2)) := by
  have ht := (hk.div_const (2:ℝ)).sub (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ))
  rw [sub_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht (hk.div_const (2:ℝ)) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with d hd
    have h : (K d:ℝ) ≤ 2 * (↑(K d/2):ℝ) + 2 := by exact_mod_cast (show K d ≤ 2*(K d/2)+2 by omega)
    field_simp
    linarith
  · filter_upwards [eventually_gt_atTop 0] with d hd
    have h : 2 * (↑(K d/2):ℝ) ≤ K d := by exact_mod_cast (show 2*(K d/2) ≤ K d by omega)
    field_simp
    linarith

theorem grid_limits {K : ℕ → ℕ} {ρ : ℝ} (hr : 0 < ρ)
    (hk : Tendsto (fun d => (K d : ℝ) / d) atTop (𝓝 ρ)) :
    Tendsto (fun d => K d / 2) atTop atTop ∧
    Tendsto (fun d => (↑(K d / 2) : ℝ) / (↑(d/2+1 : ℕ) : ℝ)) atTop (𝓝 ρ) := by
  have hd : Tendsto (fun d : ℕ => (d:ℝ)/d) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with d hd
    exact (div_self (by positivity : (d:ℝ) ≠ 0)).symm
  have h := half_grid_limit hk
  have h' := (half_grid_limit (K := id) hd).add
    (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ))
  rw [add_zero] at h'
  constructor
  · apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
    apply (h.pos_mul_atTop (by positivity) tendsto_natCast_atTop_atTop).congr'
    filter_upwards [eventually_gt_atTop 0] with d hd'
    exact div_mul_cancel₀ _ (by positivity : (d:ℝ) ≠ 0)
  · have hx := h.div h' (by norm_num)
    rw [show ρ/2/(1/2) = ρ by ring] at hx
    apply hx.congr'
    filter_upwards [eventually_gt_atTop 0] with d hd'
    simp only [id_eq, ← add_div, Nat.cast_add, Nat.cast_one]
    exact div_div_div_cancel_right₀ (by positivity : (d:ℝ) ≠ 0) _ _

theorem optimal_grid :
    ∃ u : ℝ, 0 < u ∧ u ≤ 1 ∧
      tau⁻¹ = 4 * Real.sqrt (2/π) * gaussianU u ^ 2 / u := by
  obtain ⟨u,hl,hu,he⟩ := tau_at_max
  refine ⟨u,by linarith,by linarith,?_⟩
  rw [he, inv_inv]
  change Real.sqrt (2*π) * (2 / Real.sqrt π * gaussianU u)^2 / u = _
  rw [Real.sqrt_mul (by positivity),Real.sqrt_div (by positivity)]
  have hp := Real.pi_pos
  field_simp
  ring

end SharpImpulseThresholdRealTwoTapConvolution
