/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.TernaryData
public import SharpImpulseThresholdRealTwoTapConvolution.Affine

/-!
# Rescaling half-circle inversion to a fixed integration domain
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset
open scoped Real


open Complex (I)
local notation "J" => Set.Ioo (0:ℝ) π
local notation "P" p:arg y:arg h:arg => (fun x : ℝ => Real.sqrt h * Set.indicator J
  (fun θ => ‖circleValue p θ‖) (y+h*x))
local notation "E" x:arg => Complex.exp (((x:ℝ):ℂ)*I)
local notation "T" f:arg u:arg => (∫ x : ℝ, E (-u*x) * (f x:ℂ))

variable {n : ℕ} {p : ℝ[X]} {h : ℝ}

theorem profile_measurable (p : ℝ[X]) (y h : ℝ) : Measurable (P p y h) :=
  measurable_const.mul (((circle_continuous p).norm.measurable.indicator
    measurableSet_Ioo).comp (by fun_prop : Measurable (fun x : ℝ => y+h*x)))

theorem profile_energy (hp : p.natDegree ≤ n)
    (he : (∑ i ∈ range (n+1), p.coeff i ^ 2) = 1) (y : ℝ) (hh : 0 < h) :
    (∫ x, ((P p y h) x)^2) = π := by
  let f := Set.indicator J (fun θ => Complex.normSq (circleValue p θ))
  have hf (x : ℝ) : ((P p y h) x)^2 = h*f (y+h*x) := by
    by_cases hx : y+h*x ∈ J
    · simp [f,Set.indicator_of_mem hx,mul_pow,Real.sq_sqrt hh.le,Complex.normSq_eq_norm_sq]
    · simp [f,Set.indicator_of_notMem hx]
  simp_rw [hf]
  rw [integral_const_mul,Measure.integral_comp_mul_left (fun x => f (y+x)) h,
    integral_add_left_eq_self,smul_eq_mul,abs_of_pos (inv_pos.mpr hh),mul_inv_cancel_left₀ hh.ne']
  unfold f
  rw [integral_indicator measurableSet_Ioo,← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le Real.pi_pos.le,half_energy hp,he,mul_one]

theorem profile_inversion {j : ℕ} {g : ℝ} {z : ℂ}
    (hp : p.natDegree ≤ n) (hj : j ≤ n)
    (hz : ‖z‖ = 1) (he : ∀ t ∈ J, circleValue p t =
      z * (‖circleValue p t‖:ℂ) * E (g*t))
    (y : ℝ) (hh : 0 < h) :
    |p.coeff j| ≤ Real.sqrt h * (‖T (P p y h) (h*(j-g))‖/π) := by
  let f := Set.indicator J (fun x => ‖circleValue p x‖ • E ((g-j)*x))
  have hf (x : ℝ) : E (-(h*(j-g))*x) * ((P p y h) x:ℂ) =
      ((Real.sqrt h:ℂ)*E ((j-g)*y)) * f (y+h*x) := by
    by_cases hx : y+h*x ∈ J
    · simp only [f,Set.indicator_of_mem hx,Complex.real_smul]
      rw [show -(h*(j-g))*x = (j-g)*y+(g-j)*(y+h*x) by ring,
        Complex.ofReal_add,add_mul,Complex.exp_add,Complex.ofReal_mul (Real.sqrt h)]
      ring
    · simp [f,Set.indicator_of_notMem hx]
  simp_rw [hf]
  rw [integral_const_mul,Measure.integral_comp_mul_left (fun x => f (y+x)) h,
    integral_add_left_eq_self,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),Complex.norm_exp_ofReal_mul_I,mul_one,norm_smul,
    Real.norm_eq_abs,abs_abs,abs_of_pos (inv_pos.mpr hh),← mul_div_assoc,← mul_assoc,
    ← sq,Real.sq_sqrt hh.le,mul_inv_cancel_left₀ hh.ne',le_div_iff₀' Real.pi_pos]
  unfold f
  rw [integral_indicator measurableSet_Ioo,← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le Real.pi_pos.le]
  exact linear_inversion hp hj hz he


end SharpImpulseThresholdRealTwoTapConvolution
