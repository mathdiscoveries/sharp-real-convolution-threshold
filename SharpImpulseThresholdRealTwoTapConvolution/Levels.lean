/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.Rolle

/-!
# At most four intersections of a finite product density with a horizontal line
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset

local notation "I" => Set.Ioo (-1 : ℝ) 1

variable {n : ℕ} {t : Fin n → ℝ}

/-- Deal with the case of zero third derivative. A lone endpoint tilt has no stationary point. -/
theorem endpoint_slope (ht : ∀ i, |t i| ≤ 1) (he : ∀ i, t i = 0 ∨ t i ^ 2 = 1) :
    ∃ s : Finset ℝ, s.card ≤ 3 ∧ ∀ x ∈ I, slope t x = 0 → x ∈ s := by
  by_cases h : (∑ i, t i ^ 2) = 1
  · obtain ⟨j, hj⟩ : ∃ j, t j ≠ 0 := by
      by_contra! hn
      simp [hn] at h
    have hj' := (he j).resolve_left hj
    have hrest : ∑ i ∈ univ.erase j, t i ^ 2 = 0 := by
      have hsum := sum_erase_add univ (fun i => t i ^ 2) (mem_univ j)
      linarith
    have hzero := (sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (t i))).mp hrest
    refine ⟨∅, by simp, ?_⟩
    intro x hx hx'
    unfold slope at hx'
    rw [sum_eq_single_of_mem j (mem_univ _) (fun i hi hij => by
      have hi' := hzero i (mem_erase.mpr ⟨hij, hi⟩)
      have : t i = 0 := by nlinarith
      simp [this])] at hx'
    have hp := (tilt_pos (ht j) hx).ne'
    rw [← neg_eq_iff_add_eq_zero, eq_div_iff hp] at hx'
    exfalso
    apply hp
    nlinarith [congrArg (fun y => y * t j) hx', congrArg (fun y => x ^ 2 * y) hj']
  · have hn (x : ℝ) : curvature t x ≠ 0 := by
      have hh (i : Fin n) :
          (1 - t i ^ 2) / (1 + t i * x) ^ 2 - 1 = -(t i ^ 2) := by
        rcases he i with hi | hi <;> simp [hi]
      unfold curvature
      simp_rw [hh, sum_neg_distrib]
      exact fun h' => h (by linarith)
    obtain ⟨s, hs, hg⟩ := rolle_cover (fun _ hx => slope_deriv ht hx) (k := 0)
      ⟨∅, by simp, fun x _ hx => (hn x hx).elim⟩ 0
    exact ⟨s, by omega, hg⟩

/-- With a nonzero interior tilt the third derivative of the weighted slope is positive. -/
theorem slope_cover (ht : ∀ i, |t i| ≤ 1) :
    ∃ s : Finset ℝ, s.card ≤ 3 ∧ ∀ x ∈ I, slope t x = 0 → x ∈ s := by
  by_cases h : ∀ i, t i = 0 ∨ t i ^ 2 = 1
  · exact endpoint_slope ht h
  push Not at h
  obtain ⟨j, hj, hj'⟩ := h
  have hle (i : Fin n) : t i ^ 2 ≤ 1 := by
    have hi := pow_le_pow_left₀ (abs_nonneg _) (ht i) 2
    simpa using hi
  refine rolle_cover (fun _ hx => slope_deriv ht hx) (rolle_cover (fun _ hx => curvature_deriv ht hx)
    (rolle_cover (fun _ hx => curvature_second ht hx) (k := 0) ⟨∅, by simp, ?_⟩ 0) 0) 0
  intro x hx hz
  exfalso
  apply (ne_of_gt _ hz)
  refine sum_pos' (fun i _ => div_nonneg
    (mul_nonneg (by positivity) (sub_nonneg.mpr (hle i))) (by positivity))
    ⟨j, mem_univ _, ?_⟩
  have hpos := sub_pos.mpr ((hle j).lt_of_ne hj')
  have hden := tilt_pos (ht j) hx
  positivity

/-- A logarithmic primitive whose levels agree with those of the positive weight. -/
def logProfile {n : ℕ} (t : Fin n → ℝ) (x : ℝ) :=
  (∑ i, Real.log (1 + t i * x)) - Real.log (1 - x ^ 2) / 2

theorem logProfile_eq (ht : ∀ i, |t i| ≤ 1) {x : ℝ} (hx : x ∈ I) :
    logProfile t x = Real.log (weight t x) := by
  have hx' : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hp (i : Fin n) (_ : i ∈ univ) := (tilt_pos (ht i) hx).ne'
  rw [weight, Real.log_div (prod_ne_zero_iff.mpr hp) (Real.sqrt_pos.mpr hx').ne',
    Real.log_prod hp, Real.log_sqrt hx'.le]
  rfl

theorem logProfile_deriv (ht : ∀ i, |t i| ≤ 1) (x : ℝ) (hx : x ∈ I) :
    HasDerivAt (logProfile t) (slope t x / (1 - x ^ 2)) x := by
  have hx' : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hi (i : Fin n) := (tilt_deriv (t i) x).log (tilt_pos (ht i) hx).ne'
  have hd := (((hasDerivAt_id' x).pow 2).const_sub 1).log hx'.ne'
  convert (HasDerivAt.fun_sum (u := univ) (fun i _ => hi i)).sub (hd.div_const 2) using 1
  · rfl
  simp only [Pi.pow_apply, slope, add_div, sum_div]
  have he (i : Fin n) : (1 - x ^ 2) * t i / (1 + t i * x) / (1 - x ^ 2) =
      t i / (1 + t i * x) := by
    have := tilt_pos (ht i) hx
    field_simp
  simp_rw [he]
  ring

theorem level_cover (ht : ∀ i, |t i| ≤ 1) (b : ℝ) :
    ∃ s : Finset ℝ, s.card ≤ 4 ∧ ∀ x ∈ I, weight t x = b → x ∈ s := by
  obtain ⟨s, hs, hg⟩ := slope_cover ht
  have hc : ∀ x ∈ I, slope t x / (1 - x ^ 2) = 0 → x ∈ s := by
    intro x hx hz
    have hx' : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    exact hg x hx ((div_eq_zero_iff.mp hz).resolve_right hx'.ne')
  obtain ⟨u, hu, hu'⟩ := rolle_cover (logProfile_deriv ht) ⟨s, hs, hc⟩ (Real.log b)
  exact ⟨u, hu, fun x hx he => hu' x hx (by rw [logProfile_eq ht hx, he])⟩

end SharpImpulseThresholdRealTwoTapConvolution
