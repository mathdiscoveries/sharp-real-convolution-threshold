/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.FresnelTail

/-!
# The Fresnel constant and a quantitative finite-radius error
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset
open scoped Real


open Complex (I)
local notation "E" x:arg => Complex.exp (((x:ℝ):ℂ)*I)
local notation "Q" x:arg => (-(x:ℝ)^2/2)
local notation "B" t:arg => ((t:ℂ)+I/2)
local notation "G" t:arg x:arg => Complex.exp (-(B t) * (x:ℂ)^2)

theorem damping_limit (R : ℝ) (hr : 0 < R) {t : ℕ → ℝ}
    (ht : Tendsto t atTop (𝓝 0)) (hp : ∀ i, 0 < t i) :
    Tendsto (fun i => ∫ x in -R..R, G (t i) x) atTop (𝓝 (∫ x in -R..R, E (Q x))) := by
  simp only [intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
  apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
  · intro i
    fun_prop
  · exact integrableOn_const (by simp)
  · intro i
    refine Eventually.of_forall fun x => ?_
    rw [damping_decomposition,norm_smul,Complex.norm_exp_ofReal_mul_I,mul_one,
      Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hp i).le) (sq_nonneg _)
  · refine Eventually.of_forall fun x => ?_
    simp_rw [damping_decomposition]
    simpa only [neg_zero,zero_mul,Real.exp_zero,one_smul] using ((ht.neg.mul_const (x^2)).rexp.smul_const (E (Q x)))

/-- A complex limit with the required modulus is sufficient because the
window selection absorbs its constant phase. -/
theorem fresnel_constant :
    ∃ z : ℂ, ‖z‖^2 = 2*π ∧ ∀ R : ℝ, 0 < R →
      ‖z - ∫ x in -R..R, E (Q x)‖ ≤ 4/R := by
  let t := fun n : ℕ => 1/((n:ℝ)+1)
  have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hp (i : ℕ) : 0 < t i := by unfold t; positivity
  let f := fun i => ∫ x : ℝ, G (t i) x
  have hf (i : ℕ) : ‖f i‖^2 = π / ‖B (t i)‖ := by
    have hb : 0 < (B (t i)).re := by simp [Complex.div_ofNat_re,hp]
    unfold f
    rw [← norm_pow,integral_gaussian_sq_complex hb,norm_div,Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
  have h₁ : Tendsto (fun i => ‖f i‖^2) atTop (𝓝 (2*π)) := by
    simp_rw [hf]
    have h₂ := (Complex.continuous_ofReal.continuousAt.tendsto.comp ht).add_const (I/2)
    have h₃ := tendsto_const_nhds (x := π) |>.div h₂.norm (by simp)
    simpa [norm_div,div_eq_mul_inv,mul_comm] using! h₃
  have hb : ∃ᶠ i in atTop, f i ∈ Metric.closedBall (0:ℂ) 4 := by
    apply Eventually.frequently
    filter_upwards [h₁.eventually_lt_const (show 2*π < 16 by linarith [Real.pi_le_four])]
      with i hi
    rw [Metric.mem_closedBall,dist_zero_right]
    nlinarith
  obtain ⟨z,_,φ,hφ,hz⟩ := (isCompact_closedBall (0:ℂ) 4).tendsto_subseq' hb
  refine ⟨z,tendsto_nhds_unique (hz.norm.pow 2) (h₁.comp hφ.tendsto_atTop),fun R hR => ?_⟩
  apply le_of_tendsto (hz.sub ((damping_limit R hR ht hp).comp hφ.tendsto_atTop)).norm
  exact Eventually.of_forall fun i => damped_remainder hR (hp _)


end SharpImpulseThresholdRealTwoTapConvolution
