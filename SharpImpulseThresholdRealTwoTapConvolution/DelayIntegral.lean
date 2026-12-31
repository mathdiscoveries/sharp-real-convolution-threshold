/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.DelayLimit
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Fourier coefficients and energy after removing the delay
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset

open scoped Real ComplexConjugate

/-- A common compact range suffices for all continuous observables of the modulation. -/
theorem modulation_integral (N : ℝ) (F : ℝ × ℂ → ℝ) (hf : Continuous F) :
    Tendsto (fun m => ∫ θ in (0:ℝ)..π, F (θ, modulation N m θ)) atTop
      (𝓝 (∫ θ in (0:ℝ)..π, F (θ, Complex.exp (((N * Real.sin θ : ℝ) : ℂ) * Complex.I)))) := by
  let D := Set.Icc 0 π ×ˢ Metric.closedBall (0 : ℂ) (Real.exp |N|)
  have hc : IsCompact D := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hn : D.Nonempty := ⟨(0,0),⟨le_rfl,Real.pi_pos.le⟩,Metric.mem_closedBall_self
    (Real.exp_pos _).le⟩
  obtain ⟨z,_,hz⟩ := hc.exists_isMaxOn hn hf.norm.continuousOn
  simp only [intervalIntegral.integral_of_le Real.pi_pos.le]
  apply tendsto_integral_of_dominated_convergence (fun _ => ‖F z‖)
  · intro m
    exact (hf.comp (continuous_id.prodMk (modulation_continuous N m))).aestronglyMeasurable
  · exact integrableOn_const (by simp)
  · intro m
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    apply hz (a := (θ,modulation N m θ))
    exact ⟨Set.Ioc_subset_Icc_self hθ,by simpa [Metric.mem_closedBall] using modulation_bound N θ m⟩
  · exact Eventually.of_forall fun θ => hf.continuousAt.tendsto.comp
      (tendsto_const_nhds.prodMk_nhds (modulation_limit N θ))

theorem delayed_degree {L : ℕ} (a b : Fin L → ℝ) (N : ℝ) (m : ℕ) :
    (delayed (response a b) N m).natDegree ≤ L+m+m := by
  obtain ⟨u,v,h⟩ := delayed_response a b N m
  rw [← h]
  exact response_degree u v

theorem delayed_energy {L : ℕ} (a b : Fin L → ℝ) (N : ℝ) :
    Tendsto (fun m : ℕ => ∑ j ∈ range (L+m+m+1),
      (delayed (response a b) N m).coeff j ^ 2) atTop
      (𝓝 (∑ j ∈ range (L+1), (response a b).coeff j ^ 2)) := by
  let p := response a b
  let F := fun z : ℝ × ℂ => Complex.normSq (circleValue p z.1 * z.2)
  have hf : Continuous F := by
    have hc := (circle_continuous p).comp (continuous_fst (Y := ℂ))
    exact Complex.continuous_normSq.comp (hc.mul continuous_snd)
  have hn (x : ℂ) (y : ℝ) :
      Complex.normSq (x * Complex.exp (y * Complex.I)) = Complex.normSq x := by
    rw [Complex.normSq_eq_norm_sq,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,
      Complex.normSq_eq_norm_sq]
  have he (m : ℕ) (θ : ℝ) : F (θ,modulation N m θ) =
      Complex.normSq (circleValue (delayed p N m) θ) := by
    unfold F
    rw [← demodulate,← neg_mul,← mul_assoc, ← Complex.ofReal_natCast,← Complex.ofReal_neg,
      ← Complex.ofReal_mul,hn]
  have h := modulation_integral N F hf
  simp_rw [he] at h
  unfold F p at h
  simp only [hn,fun m => half_energy (delayed_degree a b N m),half_energy (response_degree a b)] at h
  simpa only [mul_div_cancel_left₀ _ Real.pi_pos.ne'] using h.div_const π

/-- Inversion for an integer mode of the modulated polynomial, using the real part
of the half-circle integral. -/
def phaseCoefficient (p : ℝ[X]) (N : ℝ) (j : ℤ) :=
  (∫ θ in (0:ℝ)..π, (circleValue p θ *
    Complex.exp (((N * Real.sin θ : ℝ) : ℂ) * Complex.I) *
    Complex.exp (-(j * (θ * Complex.I)))).re) / π

theorem delayed_coefficient {L : ℕ} (a b : Fin L → ℝ) (N : ℝ) (j : ℤ) :
    Tendsto (fun m : ℕ => (delayed (response a b) N m).coeff (j+m).toNat) atTop
      (𝓝 (phaseCoefficient (response a b) N j)) := by
  let p := response a b
  let F := fun z : ℝ × ℂ =>
    (circleValue p z.1 * z.2 * Complex.exp (-(j * (z.1 * Complex.I)))).re
  have hf : Continuous F := by
    have hc := circle_continuous p
    unfold F
    fun_prop
  apply ((modulation_integral N F hf).div_const π).congr'
  filter_upwards [eventually_ge_atTop j.natAbs] with m hm
  have hk : (j+m).toNat ≤ L+m+m := by omega
  have he (θ : ℝ) : F (θ,modulation N m θ) =
      (circleValue (delayed p N m) θ *
      conj (Complex.exp (((j+m).toNat : ℂ) * (θ * Complex.I)))).re := by
    have hcast : ((j+m).toNat : ℂ) = (j : ℂ) + m := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
      push_cast
      rfl
    unfold F
    rw [← demodulate, mul_assoc, ← Complex.exp_add, ← Complex.exp_conj,hcast]
    congr 3
    simp [map_mul, Complex.conj_I]
    ring
  simp_rw [he]
  rw [half_inversion (delayed_degree a b N m) hk, mul_div_cancel_left₀ _ Real.pi_pos.ne']

end SharpImpulseThresholdRealTwoTapConvolution
