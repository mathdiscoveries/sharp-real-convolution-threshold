/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.Polar
public import SharpImpulseThresholdRealTwoTapConvolution.FirstDerivative
public import SharpImpulseThresholdRealTwoTapConvolution.Unimodal

/-!
# Half-circle envelope for a unimodal modulus and constant phase velocity
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset
open scoped Real


open Complex (I)
open scoped ComplexConjugate

local notation "E" x:arg => Complex.exp (((x:ℝ):ℂ)*I)

/-- Inversion with the real part taken after integration. -/
theorem inversion_norm {L j : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ L) (hj : j ≤ L) :
    π * |p.coeff j| ≤ ‖∫ x in (0:ℝ)..π,
      circleValue p x * conj (Complex.exp ((j : ℂ) * (x * I)))‖ := by
  let f := fun x => circleValue p x * conj (Complex.exp ((j:ℂ) * (x * I)))
  have hc := circle_continuous p
  have hf : Continuous f := by unfold f; fun_prop
  have he : (∫ x in (0:ℝ)..π, f x).re = π * p.coeff j := by
    rw [show (∫ x in (0:ℝ)..π, f x).re = ∫ x in (0:ℝ)..π, (f x).re from
      (Complex.reCLM.intervalIntegral_comp_comm (hf.intervalIntegrable 0 π (μ := volume))).symm]
    exact half_inversion hp hj
  have hh := Complex.abs_re_le_norm (∫ x in (0:ℝ)..π, f x)
  rw [he,abs_mul,abs_of_pos Real.pi_pos] at hh
  exact hh

theorem linear_inversion {L j : ℕ} {p : ℝ[X]} {g : ℝ} {z : ℂ}
    (hp : p.natDegree ≤ L) (hj : j ≤ L)
    (hz : ‖z‖ = 1) (he : ∀ t ∈ Set.Ioo 0 π, circleValue p t =
      z * (‖circleValue p t‖:ℂ) * E (g*t)) :
    π * |p.coeff j| ≤ ‖∫ x in (0:ℝ)..π, ‖circleValue p x‖ • E ((g-j)*x)‖ := by
  apply (inversion_norm hp hj).trans
  have h (x : ℝ) (hx : x ∈ Set.Ioo 0 π) :
      circleValue p x * conj (Complex.exp ((j:ℂ) * (x*I))) =
        z * (‖circleValue p x‖ • E ((g-j)*x)) := by
    rw [Complex.real_smul]
    nth_rw 1 [he x hx]
    rw [mul_assoc,← Complex.exp_conj,← Complex.exp_add,mul_assoc]
    congr 3
    simp [map_mul,Complex.conj_I]
    ring
  rw [intervalIntegral.integral_congr_Ioo_of_le Real.pi_pos.le h,
    intervalIntegral.integral_const_mul,norm_mul,hz,one_mul]

theorem linear_primitive {v : ℝ} (hv : v ≠ 0) (x y : ℝ) :
    ‖∫ t in x..y, E (v*t)‖ ≤ 2/|v| := by
  have hd (t : ℝ) : HasDerivAt (fun t => v*t) v t := by
    simpa using (hasDerivAt_id' t).const_mul v
  have h := phase_primitive (v := fun _ => v) hd continuous_const (s := 1) abs_one x y
  simp only [one_mul, intervalIntegral.integral_const_mul,norm_mul,
    Complex.norm_real,Real.norm_eq_abs] at h
  exact (le_div_iff₀' (abs_pos.mpr hv)).mpr h

theorem linear_decay {L j : ℕ} {p : ℝ[X]} {g y : ℝ} {z : ℂ}
    (hp : p.natDegree ≤ L) (hj : j ≤ L)
    (hz : ‖z‖ = 1) (he : ∀ t ∈ Set.Ioo 0 π, circleValue p t =
      z * (‖circleValue p t‖:ℂ) * E (g*t))
    (hy : y ∈ Set.Icc 0 π)
    (hm : MonotoneOn (fun x => ‖circleValue p x‖) (Set.Icc 0 y))
    (hn : AntitoneOn (fun x => ‖circleValue p x‖) (Set.Icc y π)) :
    π * |p.coeff j| * |(j:ℝ)-g| ≤ 4 * ‖circleValue p y‖ := by
  by_cases hv : g-(j:ℝ) = 0
  · rw [abs_sub_comm,hv,abs_zero,mul_zero]
    positivity
  let f := fun x => ‖circleValue p x‖
  let w := fun x => E ((g-j)*x)
  have hw : Continuous w := by unfold w; fun_prop
  have hi (a b : ℝ) : IntervalIntegrable (fun x => f x • w x) volume a b :=
    ((circle_continuous p).norm.smul hw).intervalIntegrable _ _
  have hu (x : ℝ) (hx : x ∈ Set.Icc 0 y) : 0 ≤ f x ∧ f x ≤ f y :=
    ⟨norm_nonneg _,hm hx ⟨hy.1,le_rfl⟩ hx.2⟩
  have hu' (x : ℝ) (hx : x ∈ Set.Icc y π) : 0 ≤ f x ∧ f x ≤ f y :=
    ⟨norm_nonneg _,hn ⟨le_rfl,hy.2⟩ hx hx.1⟩
  have h₁ := monotone_amplitude hy.1 hw hu (Or.inl hm) (fun _ _ _ _ _ => linear_primitive hv _ _)
  have h₂ := monotone_amplitude hy.2 hw hu' (Or.inr hn) (fun _ _ _ _ _ => linear_primitive hv _ _)
  rw [abs_sub_comm,← le_div_iff₀ (abs_pos.mpr hv)]
  apply (linear_inversion hp hj hz he).trans
  change ‖∫ x in (0:ℝ)..π, f x • w x‖ ≤ 4*f y/_
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 y) (hi y π)]
  apply (norm_add_le _ _).trans
  exact (add_le_add h₁ h₂).trans_eq (by ring)

end SharpImpulseThresholdRealTwoTapConvolution
