/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.TapRemoval
public import SharpImpulseThresholdRealTwoTapConvolution.FlatTilts
public import SharpImpulseThresholdRealTwoTapConvolution.MassBound
public import SharpImpulseThresholdRealTwoTapConvolution.SeparatedTail

/-!
# A uniform exclusion neighborhood of every pure delay
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset
open scoped Real


variable {n c d k : ℕ} {p : ℝ[X]} {a b : Fin n → ℝ} {S : Finset ℕ}

/-- Energy outside a single site controls the entire complementary row. -/
theorem off_center {e : ℝ} (he : 0 ≤ e) (hp : p.natDegree ≤ n) (hc : c ≤ n)
    (hu : (∑ i ∈ range (n+1), p.coeff i ^ 2) ≤ p.coeff c ^ 2 * (1+e^2)) :
    ∀ x : ℤ, x ≠ 0 → |row c p x| ≤ |p.coeff c| * e := by
  intro x hx
  unfold row
  split
  · next h =>
    let j := (x+c).toNat
    by_cases hj : j ≤ n
    · have hsub : ({c,j} : Finset ℕ) ⊆ range (n+1) := by
        simp [Finset.insert_subset_iff,hc,hj]
      have h := sum_le_sum_of_subset_of_nonneg hsub (f := fun i => (p.coeff i)^2)
        (fun _ _ _ => sq_nonneg _)
      rw [sum_pair (by unfold j; omega : c ≠ j)] at h
      change |p.coeff j| ≤ _
      apply le_of_sq_le_sq _ (by positivity)
      rw [sq_abs,mul_pow,sq_abs]
      linarith
    · rw [coeff_eq_zero_of_natDegree_lt (hp.trans_lt (lt_of_not_ge hj)),abs_zero]
      positivity
  · rw [abs_zero]
    positivity

theorem delay_exclusion_pos {e : ℝ} (hc : c ≤ n) (hd : 12 ≤ d) (hs : sites n d k S)
    (he : 0 < e) (he' : e ≤ 1/10^16)
    (hn : (response a b).coeff c ≠ 0)
    (hu : (∑ i ∈ range (n+1), (response a b).coeff i ^ 2) =
      (response a b).coeff c ^ 2 * (1+e^2)) :
    (∑ j ∈ S, |(response a b).coeff j|)^2 ≤
      ∑ i ∈ range (n+1), (response a b).coeff i ^ 2 := by
  have hab (i : Fin n) : a i^2 + b i^2 ≠ 0 := by
    intro hz
    have ha : a i = 0 := by nlinarith [sq_nonneg (b i)]
    have hb : b i = 0 := by nlinarith [sq_nonneg (a i)]
    have h0 : response a b = 0 := by
      unfold response
      exact prod_eq_zero (mem_univ i) (by simp [ha,hb])
    simp [h0] at hn
  obtain ⟨T,q,s,r,A,U,V,hT,hq,hs',hr,hf,hd'⟩ := centered_recurrence hc hab
  have hv := hq.trans (flat_tilts (t := fun i => 2*a i*b i/(a i^2+b i^2)) hab (fun _ => rfl) hc he (by linarith) hn hu.le)
  have hh := off_center he.le (response_degree a b) hc hu.le
  have hp := abs_pos.mpr hn
  have h₀ := congrArg abs (row_zero (response a b) c)
  have ha := signed_bound hp he (by linarith) h₀ hh hv hs' hr hf hd'
  obtain ⟨R,hR,heR,hr'⟩ := tail_radius he he'
  have hm := mass_bound hR he heR hT hv hs' hr hf hd' ha
  rw [h₀] at hm
  have hb (x : ℤ) : |row c (response a b) x| ≤ |(response a b).coeff c| := by
    by_cases hx : x = 0
    · rw [hx,h₀]
    exact (hh x hx).trans (mul_le_of_le_one_right hp.le (by linarith))
  have h := localized_samples hd hs c hp he he' hb hT hR hr' hm
  rw [hu]
  simpa only [row_at,sq_abs] using h

/-- Every strict win at gap at least twelve has a fixed positive relative
energy deficit at every site. This includes zero taps and zero coefficients. -/
theorem delay_exclusion (hc : c ≤ n) (hd : 12 ≤ d) (hs : sites n d k S)
    (hw : (∑ i ∈ range (n+1), (response a b).coeff i ^ 2) <
      (∑ j ∈ S, |(response a b).coeff j|)^2) :
    (response a b).coeff c ^ 2 * (1+1/10^32) <
      ∑ i ∈ range (n+1), (response a b).coeff i ^ 2 := by
  let p := response a b
  let E := ∑ i ∈ range (n+1), p.coeff i ^ 2
  have h : (p.coeff c)^2 ≤ E :=
    single_le_sum (f := fun i => p.coeff i ^ 2) (fun _ _ => sq_nonneg _)
      (mem_range_succ_iff.mpr hc)
  have hlt : (p.coeff c)^2 < E := by
    apply lt_of_le_of_ne h
    intro he
    have hu : E ≤ p.coeff c ^ 2 * (1+(0:ℝ)^2) := by simp [he]
    have hf := off_center le_rfl (response_degree a b) hc hu
    have hx (i : ℕ) (hi : i ∈ S) (hn : i ≠ c) : |p.coeff i| = 0 := by
      have hi' := hf ((i:ℤ)-c) (by omega)
      rw [row_at,mul_zero] at hi'
      exact le_antisymm hi' (abs_nonneg _)
    have hb : (∑ i ∈ S, |p.coeff i|) ≤ |p.coeff c| := by
      by_cases hh : c ∈ S
      · exact (sum_eq_single_of_mem c hh hx).le
      · rw [sum_eq_zero (fun i hi => hx i hi (by rintro rfl; contradiction))]
        exact abs_nonneg _
    have hw' := pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) hb 2
    rw [sq_abs,he] at hw'
    exact hw.not_ge hw'
  change p.coeff c ^ 2 * (1+1/10^32) < E
  by_cases hn : p.coeff c = 0
  · simpa [hn] using hlt
  by_contra! hu
  have hp := sq_pos_of_ne_zero hn
  let e := Real.sqrt (E / p.coeff c ^ 2 - 1)
  have h₁ := sub_pos.mpr ((one_lt_div hp).mpr hlt)
  have he : 0 < e := Real.sqrt_pos.mpr h₁
  have he' : e ≤ 1/10^16 := by
    apply Real.sqrt_le_iff.mpr
    have hh : E / p.coeff c^2 ≤ 1+1/10^32 := (div_le_iff₀ hp).mpr (by linarith)
    exact ⟨by norm_num, by linarith⟩
  apply hw.not_ge
  apply delay_exclusion_pos hc hd hs he he' hn
  change E = p.coeff c ^ 2 * (1+e^2)
  unfold e
  rw [Real.sq_sqrt h₁.le]
  field_simp
  ring

end SharpImpulseThresholdRealTwoTapConvolution
