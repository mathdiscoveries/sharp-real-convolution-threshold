/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.Fourier
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Smooth amplitudes for fixed polynomial factors and integer offsets
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset
open scoped Real


open Complex (I)
local notation "E" x:arg => Complex.exp (((x:ℝ):ℂ)*I)
local notation "Q" x:arg => (-(x:ℝ)^2/2)
local notation "P" N:arg y:arg x:arg => (N*Real.sin x - (N*Real.cos y)*x)
local notation "J" => Set.Icc (0:ℝ) π

theorem fixed_amplitude (p : ℝ[X]) (l : ℕ) :
    let f := fun x => circleValue p x * E (-(l:ℝ)*x)
    ContDiff ℝ 1 f ∧ ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C := by
  intro f
  have he : f = fun x => (∑ j ∈ range (p.natDegree+1), (p.coeff j : ℂ) *
      Complex.exp ((j : ℂ) * ((x:ℝ) * Complex.I))) * E (-(l:ℝ)*x) := by
    funext x
    exact congrArg (· * E (-(l:ℝ)*x)) (circle_sum le_rfl x)
  rw [he]
  constructor
  · have ho : ContDiff ℝ 1 (fun x : ℝ => (x:ℂ)) := Complex.ofRealCLM.contDiff
    exact (ContDiff.sum fun j _ => contDiff_const.mul
      (contDiff_const.mul (ho.mul contDiff_const)).cexp).mul
        ((ho.comp (contDiff_const.mul contDiff_id)).mul contDiff_const).cexp
  refine ⟨∑ j ∈ range (p.natDegree+1), |p.coeff j|,fun x => ?_⟩
  rw [norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i _
  rw [norm_mul,Complex.norm_exp]
  simp

theorem fixed_variation {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) {C : ℝ} (hc : ∀ x, ‖f x‖ ≤ C) :
    ∃ U : ℝ, ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ π →
      IntervalIntegrable (deriv f) volume a b ∧ ‖f b‖ + (∫ x in a..b, ‖deriv f x‖) ≤ U := by
  have hd := hf.continuous_deriv le_rfl
  refine ⟨C + (∫ x in (0:ℝ)..π, ‖deriv f x‖),fun a b ha hab hb =>
    ⟨hd.intervalIntegrable _ _,add_le_add (hc b) ?_⟩⟩
  exact intervalIntegral.integral_mono_interval ha hab hb
    (Eventually.of_forall fun _ => norm_nonneg _) (hd.norm.intervalIntegrable _ _)


end SharpImpulseThresholdRealTwoTapConvolution
