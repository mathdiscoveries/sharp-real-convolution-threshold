/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.PeakEnvelope
public import SharpImpulseThresholdRealTwoTapConvolution.Narrow

/-!
# Normalized polynomial and peak data for separated strict wins
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset
open scoped Real


local notation "J" => Set.Icc (0:ℝ) π
local notation "F" t:arg x:arg => (∏ i, (1 + t i * x))
local notation "A" => ((64 * Real.exp 1 + 4) * Real.sqrt (2 * Real.exp 1 * π) / π)

variable {n d k : ℕ} {a b : Fin n → ℝ} {S : Finset ℕ}

theorem scaled_peak {p : ℝ[X]} (hp : p.natDegree ≤ n)
    (he : (∑ i ∈ range (n+1), p.coeff i ^ 2) = 1)
    (t : Fin n → ℝ) (ht : ∀ i, |t i| ≤ 1)
    {B : ℝ} (hb : 0 < B)
    (hf : ∀ x, ‖circleValue p x‖^2 = B * F t (Real.cos x)) :
    ∃ y ∈ J, ∃ δ : ℝ, 0 < δ ∧ δ ≤ 2 ∧
      let h := δ / Real.sqrt (1 - Real.cos y ^ 2 + δ)
      (∀ z ∈ Set.Icc (-1:ℝ) 1, F t z ≤ F t (Real.cos y)) ∧
      (∑ i, (t i * δ / (1 + t i * Real.cos y)) ^ 2) ≤ 36 ∧
      0 < ‖circleValue p y‖ ∧ h * ‖circleValue p y‖^2 ≤ 2 * Real.exp 1 * π ∧
      ∀ x ∈ J, ‖circleValue p x‖^2 ≤
        Real.exp (1 - |x-y| / (16*h)) * ‖circleValue p y‖^2 := by
  obtain ⟨y,hy,δ,hd,hd',hq,hm,_,_,h₂,hl,_,hr⟩ := angular_peak ht
  refine ⟨y,hy,δ,hd,hd',hm,h₂,?_,peak_bound hp he ?_,?_⟩
  · exact lt_of_not_ge fun h => (mul_pos hb (zero_lt_one.trans_le hq)).ne'
      ((hf y).symm.trans (by rw [le_antisymm h (norm_nonneg _),zero_pow (by decide)]))
  · simp_rw [hf,intervalIntegral.integral_const_mul]
    convert mul_le_mul_of_nonneg_left hl hb.le using 1
    ring
  · intro x hx
    rw [hf,hf,mul_left_comm (Real.exp _)]
    exact mul_le_mul_of_nonneg_left (hr x hx) hb.le

theorem peak_endpoint {p : ℝ[X]} (hp : p.natDegree ≤ n)
    (he : (∑ i ∈ range (n+1), p.coeff i ^ 2) = 1)
    {y h : ℝ} (hy : y ∈ J) (hh : 0 < h)
    (hu : h * ‖circleValue p y‖^2 ≤ 2 * Real.exp 1 * π)
    (hf : ∀ x ∈ J, ‖circleValue p x‖^2 ≤
      Real.exp (1 - |x-y| / (16*h)) * ‖circleValue p y‖^2)
    (hs : sites n d k S) (hd : 0 < d) :
    (∑ j ∈ S, |p.coeff j|) ≤ Real.sqrt (k / (d : ℝ)) +
      Real.sqrt (k * (d : ℝ) * (2 * (min y (π-y))^2 + 1048576 * Real.exp 1 ^ 2 * h^2)) := by
  simp_rw [← Complex.normSq_eq_norm_sq] at hu hf
  obtain ⟨σ,hσ,hσ'⟩ := endpoint_moment hy hh (Complex.normSq_nonneg _) hu (fun x => Complex.normSq (circleValue p x))
    (Complex.continuous_normSq.comp (circle_continuous p)) (fun _ => Complex.normSq_nonneg _)
    (by rw [half_energy hp,he,mul_one]) hf
  apply signed_integral_bound hs hd hp _ hσ hσ'
  rw [← he]
  apply le_of_eq
  symm
  apply sum_subset (range_mono (by omega))
  intro i _ hi
  simp only [mem_range] at hi
  rw [coeff_eq_zero_of_natDegree_lt (hp.trans_lt (by omega))]
  simp

theorem normalize_win (hs : sites n d k S)
    (hw : (∑ i ∈ range (n+1), (response a b).coeff i ^ 2) <
        (∑ j ∈ S, |(response a b).coeff j|)^2) :
    (∀ i, a i^2+b i^2 ≠ 0) ∧
    let H := Real.sqrt (∑ i ∈ range (n+1), (response a b).coeff i ^ 2)
    let p := C H⁻¹ * response a b
    0 < H ∧ p.natDegree ≤ n ∧ (∑ i ∈ range (n+1), p.coeff i ^ 2) = 1 ∧
    ∀ j, |(response a b).coeff j| = H * |p.coeff j| := by
  constructor
  · intro i hz
    have ha : a i = 0 := by nlinarith [sq_nonneg (b i)]
    have hb : b i = 0 := by nlinarith [sq_nonneg (a i)]
    have h0 : response a b = 0 := by
      unfold response
      exact prod_eq_zero (mem_univ i) (by simp [ha,hb])
    simp [h0] at hw
  intro H p
  have he : 0 < ∑ i ∈ range (n+1), (response a b).coeff i ^ 2 := by
    by_contra! h
    have hz (j : ℕ) (hj : j ∈ S) : |(response a b).coeff j| = 0 := by
      have hi := (single_le_sum (f := fun i => (response a b).coeff i ^ 2)
        (fun _ _ => sq_nonneg _) (hs.1 hj)).trans h
      exact abs_eq_zero.mpr (by nlinarith)
    rw [sum_eq_zero hz] at hw
    linarith [sum_nonneg (s := range (n+1)) (fun i _ => sq_nonneg ((response a b).coeff i))]
  have hh := Real.sqrt_pos.mpr he
  change 0 < H at hh
  refine ⟨hh,(natDegree_C_mul_le _ _).trans (response_degree a b),?_,?_⟩
  · simp_rw [p,coeff_C_mul,mul_pow,← mul_sum,inv_pow]
    rw [show H^2 = _ from Real.sq_sqrt he.le,inv_mul_cancel₀ he.ne']
  · intro j
    rw [coeff_C_mul,abs_mul,abs_inv,abs_of_pos hh,
      ← mul_assoc,mul_inv_cancel₀ hh.ne',one_mul]


end SharpImpulseThresholdRealTwoTapConvolution
