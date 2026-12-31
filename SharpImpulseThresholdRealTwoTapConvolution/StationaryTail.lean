/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.Angular
public import SharpImpulseThresholdRealTwoTapConvolution.OscAmplitude

/-!
# First derivative bounds away from a stationary angle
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

theorem stationary_slope {x y s N R : ℝ} (hx : x ∈ J) (hy : y ∈ J)
    (hn : 0 < N) (hs : 0 < s) (he : s^2 = N*Real.sin y)
    (hd : R/s ≤ |x-y|) :
    s*R/16 ≤ N*|Real.cos x-Real.cos y| := by
  have h := (cosine_distance hx hy).1
  have h₁ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hs).mp hd) hs.le
  have h₂ := mul_le_mul_of_nonneg_left h hn.le
  have h₃ := mul_le_mul_of_nonneg_left he.le (abs_nonneg (x-y))
  linarith only [h₁,h₂,h₃,mul_nonneg hn.le (sq_nonneg |x-y|)]

theorem stationary_tail {a b y N s R : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ π) (hy : y ∈ J) (hn : 0 < N) (hs : 0 < s) (hr : 0 < R)
    (he : s^2 = N*Real.sin y) (hd : b ≤ y-R/s ∨ y+R/s ≤ a) :
    ‖∫ x in a..b, E (P N y x)‖ ≤ 32/(s*R) := by
  let v := fun x => N*Real.cos x - N*Real.cos y
  have hv : Continuous v := by unfold v; fun_prop
  have hp (x : ℝ) : HasDerivAt (fun x => P N y x) (v x) x := by
    simpa [v] using! ((Real.hasDerivAt_sin x).const_mul N).sub
      ((hasDerivAt_id' x).const_mul (N*Real.cos y))
  have hu : AntitoneOn v (Set.Icc a b) := fun x hx z hz h =>
    sub_le_sub_right (mul_le_mul_of_nonneg_left
      (Real.cos_le_cos_of_nonneg_of_le_pi (ha.trans hx.1) (hz.2.trans hb) h) hn.le) _
  have hA : 0 < s*R/16 := by positivity
  rw [show 32/(s*R) = 2/(s*R/16) by ring]
  rcases hd with hd|hd
  · apply phase_first hp hv hab hA abs_one _ (Or.inr (by simpa using hu))
    intro x hx
    have hx' : x ≤ y := by linarith [hx.2,div_pos hr hs]
    have h := stationary_slope ⟨ha.trans hx.1,hx.2.trans hb⟩ hy hn hs he
      (R := R) (by rw [abs_of_nonpos (sub_nonpos.mpr hx')]; linarith [hx.2])
    rw [abs_of_nonneg (sub_nonneg.mpr
      (Real.cos_le_cos_of_nonneg_of_le_pi (ha.trans hx.1) hy.2 hx')),mul_sub] at h
    simpa [v] using h
  · have hm : MonotoneOn (fun x => -1*v x) (Set.Icc a b) := by
      intro x hx z hz h
      simpa using hu hx hz h
    apply phase_first hp hv hab hA (s := -1) (by norm_num) _ (Or.inl hm)
    intro x hx
    have hx' : y ≤ x := by linarith [hx.1,div_pos hr hs]
    have h := stationary_slope ⟨ha.trans hx.1,hx.2.trans hb⟩ hy hn hs he
      (R := R) (by rw [abs_of_nonneg (sub_nonneg.mpr hx')]; linarith [hx.1])
    rw [abs_of_nonpos (sub_nonpos.mpr
      (Real.cos_le_cos_of_nonneg_of_le_pi hy.1 (hx.2.trans hb) hx')),mul_neg,mul_sub] at h
    simpa [v] using h


end SharpImpulseThresholdRealTwoTapConvolution
