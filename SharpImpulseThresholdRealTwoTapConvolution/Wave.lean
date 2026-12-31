/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.PeakData
public import SharpImpulseThresholdRealTwoTapConvolution.AmplitudeVariation

/-!
# Normalized responses with peak data and the tangent of the phase velocity
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset
open scoped Real

local notation "J" => Set.Icc (0:ℝ) π
local notation "F" t:arg x:arg => (∏ i, (1 + t i * x))

/-- A normalized response with a peak of its spectrum at the angle `y`, the scales `δ` in the
cosine and `h` in the angle, and the phase velocity `A + M * cos` tangent at the peak. The
last field bounds the error of this tangent. -/
structure Wave {n : ℕ} (p : ℝ[X]) (t : Fin n → ℝ) (y δ h A M B : ℝ) : Prop where
  degree : p.natDegree ≤ n
  energy : (∑ i ∈ range (n+1), p.coeff i ^ 2) = 1
  tilt : ∀ i, |t i| ≤ 1
  angle : y ∈ J
  width_pos : 0 < δ
  width_le : δ ≤ 2
  scale : h = δ / Real.sqrt (1 - Real.cos y ^ 2 + δ)
  peak : ∀ x ∈ Set.Icc (-1:ℝ) 1, F t x ≤ F t (Real.cos y)
  factor : ∀ i, 0 < 1 + t i * Real.cos y
  drift : |∑ i, t i * δ / (1 + t i * Real.cos y)| ≤ 2
  spread : (∑ i, (t i * δ / (1 + t i * Real.cos y)) ^ 2) ≤ 36
  level : 0 < B
  spectrum : ∀ x, ‖circleValue p x‖^2 = B * F t (Real.cos x)
  regular : ∀ x ∈ Set.Ioo 0 π, circleValue p x ≠ 0
  top_pos : 0 < ‖circleValue p y‖
  top_le : h * ‖circleValue p y‖^2 ≤ 2 * Real.exp 1 * π
  tail : ∀ x ∈ J, ‖circleValue p x‖^2 ≤
    Real.exp (1 - |x-y| / (16*h)) * ‖circleValue p y‖^2
  increasing : MonotoneOn (fun x => ‖circleValue p x‖) (Set.Icc 0 y)
  decreasing : AntitoneOn (fun x => ‖circleValue p x‖) (Set.Icc y π)
  velocity : ∀ x ∈ Set.Ioo 0 π,
    |(logDeriv (circleValue p) x).im - (A + M * Real.cos x)| * Real.sin x ≤
      18 * ((Real.cos x - Real.cos y)/δ)^2

/-- Every strict win gives a normalized wave with the same relative coefficients. -/
theorem win_wave {n d k : ℕ} {a b : Fin n → ℝ} {S : Finset ℕ} (hs : sites n d k S)
    (hw : (∑ i ∈ range (n+1), (response a b).coeff i ^ 2) <
        (∑ j ∈ S, |(response a b).coeff j|)^2) :
    ∃ (p : ℝ[X]) (t : Fin n → ℝ) (y δ h A M B : ℝ), Wave p t y δ h A M B ∧
      0 < Real.sqrt (∑ i ∈ range (n+1), (response a b).coeff i ^ 2) ∧
      ∀ j, |(response a b).coeff j| =
        Real.sqrt (∑ i ∈ range (n+1), (response a b).coeff i ^ 2) * |p.coeff j| := by
  let H := Real.sqrt (∑ i ∈ range (n+1), (response a b).coeff i ^ 2)
  let p := C H⁻¹ * response a b
  let t := fun i => 2*a i*b i/(a i^2 + b i^2)
  let e := fun i => (b i ^ 2 - a i ^ 2) / (a i ^ 2 + b i ^ 2)
  let B := (H⁻¹)^2 * ∏ i, (a i^2 + b i^2)
  obtain ⟨hab,hh,hp,he,hn⟩ := normalize_win hs hw
  change 0 < H at hh
  change p.natDegree ≤ n at hp
  have hB : 0 < B := mul_pos (by positivity) (prod_pos fun i _ =>
    lt_of_le_of_ne (by positivity) (hab i).symm)
  have hte (i : Fin n) : t i^2 + e i^2 = 1 := tap_circle (hab i)
  have ht' (i : Fin n) : |t i| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith [hte i,sq_nonneg (e i)]
  have hc' : circleValue p = fun x => ((H⁻¹:ℝ):ℂ) * circleValue (response a b) x := by
    funext x
    simp [p,circleValue]
  have hm (x : ℝ) : ‖circleValue p x‖ = H⁻¹ * ‖circleValue (response a b) x‖ := by
    rw [hc',norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  have hf (x : ℝ) : ‖circleValue p x‖^2 = B * F t (Real.cos x) := by
    rw [hm,mul_pow,← Complex.normSq_eq_norm_sq,response_energy hab (t := t) (fun _ => rfl),
      ← mul_assoc]
  obtain ⟨y,hy,δ,hδ,hδ',hq,hmax,hfac,h₁,h₂,hl,_,hr⟩ := angular_peak ht'
  let h := δ / Real.sqrt (1 - Real.cos y ^ 2 + δ)
  have hh' : 0 < h := (angular_size hy hδ).2.1
  let M := ∑ i, -e i * t i / (2 * (1 + t i * Real.cos y)^2)
  let A := (∑ i, (1 + e i / (1 + t i * Real.cos y))/2) - M * Real.cos y
  obtain ⟨hl',hr'⟩ := spectral_unimodal hab (fun _ => rfl) ht' hy hmax
  refine ⟨p,t,y,δ,h,A,M,B,⟨hp,he,ht',hy,hδ,hδ',rfl,hmax,hfac,h₁,h₂,hB,hf,?_,?_,?_,?_,?_,?_,?_⟩,hh,hn⟩
  · intro x hx
    rw [hc']
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) (response_regular hab hx).2
  · exact lt_of_not_ge fun h => (mul_pos hB (zero_lt_one.trans_le hq)).ne'
      ((hf y).symm.trans (by rw [le_antisymm h (norm_nonneg _),zero_pow (by decide)]))
  · apply peak_bound hp he
    simp_rw [hf,intervalIntegral.integral_const_mul]
    convert mul_le_mul_of_nonneg_left hl hB.le using 1
    ring
  · intro x hx
    rw [hf,hf,mul_left_comm (Real.exp _)]
    exact mul_le_mul_of_nonneg_left (hr x hx) hB.le
  · intro x hx v hv h
    dsimp only
    rw [hm,hm]
    exact mul_le_mul_of_nonneg_left (hl' hx hv h) (by positivity)
  · intro x hx v hv h
    dsimp only
    rw [hm,hm]
    exact mul_le_mul_of_nonneg_left (hr' hx hv h) (by positivity)
  · intro x hx
    have hcos : Real.cos x ∈ Set.Ioo (-1:ℝ) 1 := by
      have hs := Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
      constructor <;> nlinarith [Real.sin_sq_add_cos_sq x]
    have hv : (logDeriv (circleValue p) x).im =
        ∑ i, (1 + e i / (1 + t i * Real.cos x))/2 := by
      rw [hc',logDeriv_const_mul _ _ (Complex.ofReal_ne_zero.mpr (by positivity : H⁻¹ ≠ 0)),
        response_velocity hab hx,← sum_div,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
        nsmul_eq_mul,mul_one,add_div]
    have hsin : Real.sin x = Real.sqrt (1 - Real.cos x^2) := by
      rw [← Real.sin_sq,Real.sqrt_sq (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2).le]
    have := phase_error t e _ hte hcos (x₀ := Real.cos y) (δ := δ)
      (y := (Real.cos x - Real.cos y)/δ) (by field_simp) (fun i => (hfac i).ne') (fun _ => rfl) h₂
    rw [hv,hsin]
    convert this using 3
    unfold A
    ring

end SharpImpulseThresholdRealTwoTapConvolution
