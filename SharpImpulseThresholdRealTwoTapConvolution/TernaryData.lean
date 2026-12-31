/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.LinearWidth

/-!
# A normalized half-circle representation of strict ternary wins
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset
open scoped Real


local notation "J" => Set.Icc (0:ℝ) π
local notation "F" t:arg x:arg => (∏ i, (1 + t i * x))
local notation "A" => ((64 * Real.exp 1 + 4) * Real.sqrt (2 * Real.exp 1 * π) / π)
local notation "D" => (16 * A * 10^34)

theorem ternary_data {n d k : ℕ} {a b : Fin n → ℝ} {S : Finset ℕ}
    (hd : 12 ≤ d) (hs : sites n d k S) (ht : ∀ i, a i ∈ ternary ∧ b i ∈ ternary)
    (hw : (∑ i ∈ range (n+1), (response a b).coeff i ^ 2) <
        (∑ j ∈ S, |(response a b).coeff j|)^2)
    {u : ℝ} (hw' : u * (∑ i ∈ range (n+1), (response a b).coeff i ^ 2) <
        (∑ j ∈ S, |(response a b).coeff j|)^2)
    {C₀ : ℝ} (hc : k/(d:ℝ) ≤ C₀) :
    ∃ (p : ℝ[X]) (t : Fin n → ℝ) (y δ h g B : ℝ) (z : ℂ),
      y ∈ J ∧ 0 < δ ∧ h = δ / Real.sqrt (1 - Real.cos y ^ 2 + δ) ∧
      0 < h ∧ (k:ℝ)*d*h ≤ 8*C₀^2*D^4 ∧
      p.natDegree ≤ n ∧ (∑ i ∈ range (n+1), p.coeff i ^ 2) = 1 ∧
      u < (∑ j ∈ S, |p.coeff j|)^2 ∧
      (∀ i, |t i| ≤ 1) ∧
      (∀ x ∈ Set.Icc (-1:ℝ) 1, F t x ≤ F t (Real.cos y)) ∧
      (∑ i, (t i * δ / (1 + t i * Real.cos y)) ^ 2) ≤ 36 ∧
      0 < B ∧ (∀ x, ‖circleValue p x‖^2 = B * F t (Real.cos x)) ∧
      0 < ‖circleValue p y‖ ∧ h * ‖circleValue p y‖^2 ≤ 2 * Real.exp 1 * π ∧
      (∀ x ∈ J, ‖circleValue p x‖^2 ≤
        Real.exp (1 - |x-y| / (16*h)) * ‖circleValue p y‖^2) ∧
      ‖z‖ = 1 ∧ ∀ x ∈ Set.Ioo 0 π, circleValue p x =
        z * (‖circleValue p x‖:ℂ) * Complex.exp (((g*x:ℝ):ℂ)*Complex.I) := by
  let H := Real.sqrt (∑ i ∈ range (n+1), (response a b).coeff i ^ 2)
  let p := C H⁻¹ * response a b
  let t := fun i => 2*a i*b i/(a i^2 + b i^2)
  let B := (H⁻¹)^2 * ∏ i, (a i^2 + b i^2)
  let g := n / (2 : ℝ) + (∑ i, (b i ^ 2 - a i ^ 2) / (a i ^ 2 + b i ^ 2)) / 2
  obtain ⟨hab,hh,hp,he,hn⟩ := normalize_win hs hw
  change 0 < H at hh
  change p.natDegree ≤ n at hp
  have hB : 0 < B := mul_pos (by positivity) (prod_pos fun i _ =>
    lt_of_le_of_ne (by positivity) (hab i).symm)
  have ht' (i : Fin n) : |t i| ≤ 1 := by
    unfold t
    rw [abs_le]
    constructor <;> nlinarith [tap_circle (hab i),
      sq_nonneg ((b i^2 - a i^2) / (a i^2 + b i^2))]
  have hc' (x : ℝ) : circleValue p x = (H⁻¹:ℝ) * circleValue (response a b) x := by
    simp [p,circleValue]
  have hm (x : ℝ) : ‖circleValue p x‖ = H⁻¹ * ‖circleValue (response a b) x‖ := by
    rw [hc',norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  have hf (x : ℝ) : ‖circleValue p x‖^2 = B * F t (Real.cos x) := by
    rw [hm,mul_pow,← Complex.normSq_eq_norm_sq,response_energy hab (t := t) (fun _ => rfl),
      ← mul_assoc]
  obtain ⟨y,hy,δ,hδ,_,hmax,h₂,hpos,hu,hf'⟩ := scaled_peak hp he t ht' hB hf
  let h := δ / Real.sqrt (1 - Real.cos y ^ 2 + δ)
  have hh' := (angular_size hy hδ).2.1
  obtain ⟨z,hz,hz'⟩ := constant_velocity (g := g) (fun _ hx => response_regular hab hx)
    (fun _ hx => ternary_velocity ht hab hx)
  have hz'' (x : ℝ) (hx : x ∈ Set.Ioo 0 π) : circleValue p x =
      z * (‖circleValue p x‖:ℂ) * Complex.exp (((g*x:ℝ):ℂ)*Complex.I) := by
    rw [hm,hc',Complex.ofReal_mul]
    nth_rw 1 [hz' x hx]
    ring
  refine ⟨p,t,y,δ,h,g,B,z,hy,hδ,rfl,hh',?_,hp,he,?_,ht',hmax,h₂,hB,hf,hpos,hu,hf',hz,hz''⟩
  · apply linear_win_width hd hs hw hp hn hy hh' hu hf' (g := g) _ hc
    obtain ⟨hl,hr⟩ := spectral_unimodal hab (fun _ => rfl) ht' hy hmax
    intro j hj
    apply linear_decay hp hj hz hz'' hy
    · intro x hx v hv h
      dsimp only
      rw [hm,hm]
      exact mul_le_mul_of_nonneg_left (hl hx hv h) (by positivity)
    · intro x hx v hv h
      dsimp only
      rw [hm,hm]
      exact mul_le_mul_of_nonneg_left (hr hx hv h) (by positivity)
  · have hH : H^2 = _ := Real.sq_sqrt (show 0 ≤ ∑ i ∈ range (n+1),
        (response a b).coeff i ^ 2 from sum_nonneg fun _ _ => sq_nonneg _)
    simp_rw [hn,← mul_sum,mul_pow] at hw'
    rw [mul_comm u,← hH,Real.sqrt_sq hh.le] at hw'
    exact lt_of_mul_lt_mul_left hw' (sq_nonneg H)


end SharpImpulseThresholdRealTwoTapConvolution
