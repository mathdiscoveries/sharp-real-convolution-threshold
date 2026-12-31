/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.Rearrange
public import SharpImpulseThresholdRealTwoTapConvolution.Sampling
public import SharpImpulseThresholdRealTwoTapConvolution.Affine
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# A finite sampling bound for dilates of the Gaussian envelope
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset

open scoped Real

local notation "G" x:arg => Real.exp (-(x ^ 2))
local notation "D" => Real.sqrt (2 / π)
local notation "rootG" x:arg => Real.sqrt (D * Real.exp (-2 * x ^ 2))

theorem normal_variation (x y : ℝ) :
    rootG x - rootG y ≤ 2 * Real.sqrt D * |x-y| := by
  let f := fun z : ℝ => G z
  have hd (z : ℝ) : HasDerivAt f (G z * (-(2*z))) z := by
    simpa [f] using (((hasDerivAt_id' z).pow 2).neg.exp)
  have hb (z : ℝ) (_ : z ∈ Set.univ) : ‖deriv f z‖ ≤ 2 := by
    rw [(hd z).deriv,Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _),
      abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),Real.exp_neg,
      inv_mul_le_iff₀ (Real.exp_pos _)]
    have h : |z| ≤ z^2+1 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg (z-1),sq_nonneg (z+1)]
    linarith [Real.add_one_le_exp (z^2)]
  have h := convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun z _ => (hd z).differentiableAt) hb (Set.mem_univ y) (Set.mem_univ x)
  rw [Real.norm_eq_abs,Real.norm_eq_abs] at h
  simp_rw [gaussian_root]
  rw [← mul_sub, mul_comm 2, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans h) (Real.sqrt_nonneg _)

theorem normal_integral_bound {E : Set ℝ} (hm : MeasurableSet E) (hf : volume E ≠ ⊤) :
    (∫ x in E, rootG x) ≤ Real.sqrt ((2 * tau)⁻¹ * volume.real E) := by
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := volume) (s := E)) with h | h
  · have h0 : volume E = 0 := by
      by_contra hn
      exact (measureReal_ne_zero_iff hf).mpr hn h.symm
    rw [setIntegral_measure_zero _ h0]
    exact Real.sqrt_nonneg _
  exact Real.le_sqrt_of_sq_le ((div_le_iff₀ h).mp
    (gaussian_overlap.2 ⟨E,hm.nullMeasurableSet,hf,h,rfl⟩))

/-- Use the Gaussian width as part of the sampling mesh, keeping the reference integral
independent of the mesh. -/
theorem normal_samples {S : Finset ℕ} {d : ℕ} (hd : 0 < d)
    (hs : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → d ≤ Nat.dist i j)
    {h : ℝ} (hh : 0 < h) (a ε : ℝ) (b : ℕ → ℝ)
    (hb : ∀ j ∈ S, |b j| ≤ Real.sqrt (2*h) * rootG (h*(j-a)) + ε) :
    (∑ j ∈ S, |b j|) ≤ Real.sqrt ((S.card / (d : ℝ)) / tau) +
      S.card * (ε + Real.sqrt (2*h) * (2*Real.sqrt D) * (d*h)) := by
  let Δ := d * h
  have hd' : 0 < (d:ℝ) := by positivity
  have hΔ : 0 < Δ := mul_pos hd' hh
  let Y := fun j : ℕ => h*((j:ℝ) - a)
  have sep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Δ ≤ |Y i - Y j| := by
    intro i hi j hj hij
    unfold Y Δ
    rw [← mul_sub,sub_sub_sub_cancel_right,abs_mul,abs_of_pos hh,mul_comm _ h]
    apply mul_le_mul_of_nonneg_left _ hh.le
    have h' := hs i hi j hj hij
    unfold Nat.dist at h'
    rcases le_total i j with hx | hx
    · rw [abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hx)), neg_sub, ← Nat.cast_sub hx]
      exact Nat.cast_le.mpr (by omega)
    · rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hx)), ← Nat.cast_sub hx]
      exact Nat.cast_le.mpr (by omega)
  obtain ⟨E,he,he',hl',hi⟩ := sample_integral_bound (f := fun x => rootG x)
    (by fun_prop) (by positivity : 0 ≤ 2 * Real.sqrt D) normal_variation hΔ sep
  have ht : 0 < tau := by linarith [tau_bounds.1]
  have hroot := (normal_integral_bound he he').trans (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left hl' (by positivity)))
  have ha : Real.sqrt (2*h) * Real.sqrt ((2*tau)⁻¹ * (S.card * Δ)) / Δ =
      Real.sqrt ((S.card / (d : ℝ)) / tau) := by
    rw [← Real.sqrt_mul (by positivity), show ∀ u, Real.sqrt u / Δ = Real.sqrt (u / Δ^2) from
      fun u => by rw [Real.sqrt_div' _ (sq_nonneg Δ),Real.sqrt_sq hΔ.le]]
    congr 1
    unfold Δ
    field_simp
  have hj := sum_le_sum hb
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at hj
  apply hj.trans
  rw [← ha, ← mul_le_mul_iff_right₀ hΔ]
  conv_rhs => rw [mul_add, mul_div_cancel₀ _ hΔ.ne']
  change Δ * (Real.sqrt (2*h) * (∑ j ∈ S, rootG (Y j)) + S.card * ε) ≤
    Real.sqrt (2*h) * Real.sqrt ((2*tau)⁻¹ * (S.card * Δ)) +
    Δ * (S.card * (ε + Real.sqrt (2*h) * (2*Real.sqrt D) * Δ))
  linarith only [mul_le_mul_of_nonneg_left (hi.trans (add_le_add_left hroot _))
    (Real.sqrt_nonneg (2*h))]

end SharpImpulseThresholdRealTwoTapConvolution
