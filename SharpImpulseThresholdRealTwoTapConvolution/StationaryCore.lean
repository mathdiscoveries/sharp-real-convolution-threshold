/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.SineExpansion
public import SharpImpulseThresholdRealTwoTapConvolution.FresnelFormula

/-!
# Convergence on the central interval of stationary phase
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

theorem stationary_core {N y s : ℕ → ℝ} {f : ℕ → ℝ → ℂ} {z : ℂ} {C R : ℝ}
    (hn : ∀ i, 0 < N i) (hs : ∀ i, 0 < s i)
    (he : ∀ i, s i^2 = N i * Real.sin (y i))
    (hl : Tendsto (fun i => N i/s i^3) atTop (𝓝 0))
    (hc : ∀ i, Continuous (f i)) (hb : ∀ i x, ‖f i x‖ ≤ C)
    (hf : ∀ v : ℝ, Tendsto (fun i => f i (y i + v/s i)) atTop (𝓝 z))
    (hr : 0 < R) :
    Tendsto (fun i => E (-P (N i) (y i) (y i)) * (s i:ℂ) *
        ∫ x in y i - R/s i..y i + R/s i, f i x * E (P (N i) (y i) x))
      atTop (𝓝 (z * ∫ x in -R..R, E (Q x))) := by
  let g := fun i (x : ℝ) => f i (y i + x/s i) *
    E (P (N i) (y i) (y i+x/s i) - P (N i) (y i) (y i))
  have ht : Tendsto (fun i => ∫ x in -R..R, g i x) atTop
      (𝓝 (z * ∫ x in -R..R, E (Q x))) := by
    rw [← intervalIntegral.integral_const_mul]
    simp only [intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
    apply tendsto_integral_of_dominated_convergence (fun _ => C)
    · intro i
      exact (show Continuous (g i) by unfold g; fun_prop).aestronglyMeasurable
    · exact integrableOn_const (by simp)
    · intro i
      refine Eventually.of_forall fun x => ?_
      unfold g
      rw [norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one]
      exact hb i _
    · exact Eventually.of_forall fun x => (hf x).mul (phase_zoom_limit hn hs he hl x)
  apply ht.congr'
  refine Eventually.of_forall fun i => ?_
  dsimp only
  rw [mul_assoc,show ∀ z : ℂ, (s i:ℂ) * z = s i • z from fun z => Complex.real_smul.symm,show y i - R/s i = y i + -R/s i by ring,
    ← intervalIntegral.integral_comp_add_div _ (hs i).ne',← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  unfold g
  dsimp only
  rw [mul_left_comm (Complex.exp _) (f i _),← Complex.exp_add,← add_mul,
    ← Complex.ofReal_add,neg_add_eq_sub]


end SharpImpulseThresholdRealTwoTapConvolution
