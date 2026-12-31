/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.InteriorLog
public import SharpImpulseThresholdRealTwoTapConvolution.InteriorScale

/-!
# Gaussian limit of squared moduli near moving interior peaks
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset
open scoped Real


local notation "J" => Set.Icc (0:ℝ) π
local notation "F" t:arg x:arg => (∏ i, (1 + t i * x))
local notation "U" t:arg y:arg δ:arg => (fun i => t i * δ / (1 + t i * Real.cos y))

theorem interior_cos {y : ℝ} (hy : y ∈ Set.Ioo 0 π) :
    Real.cos y ∈ Set.Ioo (-1:ℝ) 1 := by
  have h := Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2
  constructor <;> nlinarith [Real.sin_sq_add_cos_sq y]

theorem tilt_ratio {n : ℕ} {t : Fin n → ℝ} (ht : ∀ i, |t i| ≤ 1)
    {x y δ : ℝ} (hy : y ∈ Set.Ioo 0 π) (hx : x ∈ Set.Ioo 0 π) (hd : 0 < δ) :
    F t (Real.cos x) / F t (Real.cos y) =
      Real.exp (∑ i, Real.log (1 + (U t y δ) i * ((Real.cos x - Real.cos y)/δ))) := by
  have h := (segment_log t (fun i => tilt_pos (ht i) (interior_cos hy))
    (fun i => tilt_pos (ht i) (interior_cos hx)) (r := 1) (by norm_num)).2
  simp only [sub_self,zero_mul,zero_add,one_mul,mul_one] at h
  have hp (u : ℝ) (hu : u ∈ Set.Ioo 0 π) : 0 < F t (Real.cos u) :=
    prod_pos fun i _ => tilt_pos (ht i) (interior_cos hu)
  rw [← Real.exp_log (div_pos (hp x hx) (hp y hy)),Real.log_div (hp x hx).ne' (hp y hy).ne',
    h,add_sub_cancel_left]
  congr 1
  apply sum_congr rfl
  intro i _
  have := tilt_pos (ht i) (interior_cos hy)
  congr 2
  field_simp

theorem interior_limit {n : ℕ → ℕ} {t : ∀ i, Fin (n i) → ℝ}
    {y δ h : ℕ → ℝ} {b : ℝ}
    (hy : ∀ i, y i ∈ J) (hd : ∀ i, 0 < δ i)
    (he : ∀ i, h i = δ i / Real.sqrt (1 - Real.cos (y i) ^ 2 + δ i))
    (ht : ∀ i j, |t i j| ≤ 1)
    (hm : ∀ i z, z ∈ Set.Icc (-1:ℝ) 1 → F (t i) z ≤ F (t i) (Real.cos (y i)))
    (hi : Tendsto (fun i => Real.sin (y i)/h i) atTop atTop)
    (hb : Tendsto (fun i => ∑ j, ((U (t i) (y i) (δ i)) j)^2) atTop (𝓝 b)) (v : ℝ) :
    Tendsto (fun i => F (t i) (Real.cos (y i+h i*v))/F (t i) (Real.cos (y i)))
      atTop (𝓝 (Real.exp (-b*v^2/2))) := by
  let r := fun i => 4*(Real.sin (y i)/h i)⁻¹
  let V := fun i => (Real.cos (y i+h i*v) - Real.cos (y i))/δ i
  let u := fun i => U (t i) (y i) (δ i)
  let f := fun i => ∑ j, Real.log (1 + u i j * V i)
  let m := fun i => ∑ j, u i j ^ 2
  let g := fun i => m i * (V i)^2 / 2
  have hr : Tendsto r atTop (𝓝 0) := by simpa [r] using hi.inv_tendsto_atTop.const_mul 4
  have hv : Tendsto V atTop (𝓝 (-v)) := local_cos_limit hy hd he hi v
  have hg : Tendsto g atTop (𝓝 (b*v^2/2)) := by
    simpa only [neg_sq] using (hb.mul (hv.pow 2)).div_const 2
  have hw (i : ℕ) : 0 < h i := (he i).symm ▸ (angular_size (hy i) (hd i)).2.1
  have h₁ := hr.mul hv.abs
  rw [zero_mul] at h₁
  have h₂ := (((hr.const_mul 2).mul (hv.abs.pow 3)).mul hb)
  simp only [mul_zero,zero_mul] at h₂
  have hf : Tendsto (fun i => f i + g i) atTop (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h₂
    filter_upwards [hi.eventually (eventually_gt_atTop 1),h₁.eventually_lt_const
      (by norm_num : (0:ℝ) < 1/2)] with i hi' hr'
    rw [Real.dist_eq,sub_zero]
    have hy' := (interior_window (hy i) (hw i) (v := 0) (by rw [abs_zero]; linarith)).1
    exact log_expansion (interior_sum (ht i) (interior_cos hy') (hm i) (δ i))
      (fun j => tilt_small (ht i j) (hy i) (hd i) (he i) hi') hr'.le
  have hf' : Tendsto f atTop (𝓝 (-b*v^2/2)) := by
    simpa only [add_sub_cancel_right,zero_sub,neg_mul,neg_div] using hf.sub hg
  apply hf'.rexp.congr'
  filter_upwards [hi.eventually (eventually_gt_atTop |v|)] with i h'
  obtain ⟨ha,hx⟩ := interior_window (hy i) (hw i) h'
  exact (tilt_ratio (ht i) ha hx (hd i)).symm


end SharpImpulseThresholdRealTwoTapConvolution
