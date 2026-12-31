/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.Levels
public import SharpImpulseThresholdRealTwoTapConvolution.Maximum

/-!
# Compression of an optimal cutoff set into three intervals
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset

local notation "I" => Set.Ioo (-1 : ℝ) 1

/-- A dip below the cutoff forces two additional crossings between the sample points. -/
theorem three_intervals {f : ℝ → ℝ} (hf : ContinuousOn f I) (b : ℝ)
    (hc : ∃ s : Finset ℝ, s.card ≤ 4 ∧ ∀ x ∈ I, f x = b → x ∈ s) :
    ∃ J : Fin 3 → Set ℝ, (∀ i, Set.OrdConnected (J i)) ∧ (⋃ i, J i) ⊆ I ∧
      (⋃ i, J i) =ᵐ[volume] I ∩ {x | b < f x} := by
  classical
  obtain ⟨s, hs, hs'⟩ := hc
  let r := fun x => (s.filter (· < x)).card
  have hr {x y z : ℝ} (h : z ∈ s) (hx : x < z) (hy : z < y) : r x < r y := by
    apply card_lt_card
    refine (ssubset_iff_of_subset ?_).mpr ⟨z, mem_filter.mpr ⟨h, hy⟩, ?_⟩
    · intro a ha
      obtain ⟨ha, hax⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨ha, hax.trans (hx.trans hy)⟩
    · exact fun hz => hx.asymm (mem_filter.mp hz).2
  let A := fun (i : Fin 3) => {x ∈ I | b < f x ∧ r x / 2 = i.val}
  let J := fun (i : Fin 3) => {z : ℝ | ∃ x ∈ A i, ∃ y ∈ A i, x ≤ z ∧ z ≤ y}
  have hI : (⋃ i, J i) ⊆ I := by
    intro z hz
    obtain ⟨i, x, hx, y, hy, hxy⟩ := Set.mem_iUnion.mp hz
    exact Set.ordConnected_Ioo.out hx.1 hy.1 hxy
  refine ⟨J, ?_, hI, ?_⟩
  · intro i
    constructor
    rintro x ⟨a, ha, _, _, hax, _⟩ y ⟨_, _, d, hd, _, hyd⟩ z ⟨hxz, hzy⟩
    exact ⟨a, ha, d, hd, hax.trans hxz, hzy.trans hyd⟩
  · have havo : ∀ᵐ x : ℝ, x ∉ s := by
      rw [ae_iff]
      simpa using s.finite_toSet.measure_zero volume
    filter_upwards [havo] with z hz
    apply propext
    constructor
    · intro h
      have hi := hI h
      refine ⟨hi, ?_⟩
      change b < f z
      by_contra! he
      have hlt := he.lt_of_ne fun e => hz (hs' z hi e)
      obtain ⟨i, x, ⟨hxi, hx, hxr⟩, y, ⟨hyi, hy, hyr⟩, hxz, hzy⟩ := Set.mem_iUnion.mp h
      obtain ⟨u, hu, hu'⟩ := intermediate_value_Ioo' hxz
        (hf.mono (Set.ordConnected_Ioo.out hxi hi)) (show b ∈ Set.Ioo (f z) (f x) from ⟨hlt, hx⟩)
      obtain ⟨v, hv, hv'⟩ := intermediate_value_Ioo hzy
        (hf.mono (Set.ordConnected_Ioo.out hi hyi)) (show b ∈ Set.Ioo (f z) (f y) from ⟨hlt, hy⟩)
      have huI := Set.ordConnected_Ioo.out hxi hi (Set.Ioo_subset_Icc_self hu)
      have hvI := Set.ordConnected_Ioo.out hi hyi (Set.Ioo_subset_Icc_self hv)
      have h1 := hr (hs' u huI hu') hu.1 hu.2
      have h2 := hr (hs' v hvI hv') hv.1 hv.2
      omega
    · rintro ⟨hi, hg⟩
      have hle : r z ≤ 4 := (card_le_card (filter_subset _ _)).trans hs
      let i : Fin 3 := ⟨r z / 2, by omega⟩
      have hi' : z ∈ A i := ⟨hi, hg, rfl⟩
      exact Set.mem_iUnion.mpr ⟨i, z, hi', z, hi', le_rfl, le_rfl⟩

variable {n : ℕ} {t : Fin n → ℝ}

theorem weight_continuousOn (t : Fin n → ℝ) : ContinuousOn (weight t) I := by
  refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
  intro x hx
  exact (Real.sqrt_pos.mpr (by nlinarith [hx.1, hx.2] : 0 < 1 - x ^ 2)).ne'

theorem score_pos_scalar {c : ℝ} (ht : ∀ i, |t i| ≤ 1) (hc : 0 < score t c) : 0 < c := by
  obtain ⟨E, _, _, hl, he, _⟩ := score_le_overlap ht hc
  obtain ⟨x, hx⟩ := nonempty_of_measureReal_ne_zero hl.ne'
  rw [he] at hx
  have hx' : 0 < 2 * c * Real.sqrt (weight t x) - c ^ 2 := hx.2
  by_contra! h
  exact hx'.not_ge (sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg (by linarith)
    (Real.sqrt_nonneg _)).trans (sq_nonneg _)))

theorem score_intervals (ht : ∀ i, |t i| ≤ 1) {c : ℝ} (hc : 0 < score t c) :
    ∃ J : Fin 3 → Set ℝ, (∀ i, Set.OrdConnected (J i)) ∧ (⋃ i, J i) ⊆ I ∧
      0 < volume.real (⋃ i, J i) ∧
      score t c ≤ overlap (fun x => ∏ i, (1 + t i * x)) (⋃ i, J i) := by
  obtain ⟨E, _, _, hl, he, hu⟩ := score_le_overlap ht hc
  have hp := score_pos_scalar ht hc
  have he' : E = I ∩ {x | (c / 2) ^ 2 < weight t x} := by
    rw [he]
    congr 1
    ext x
    simp only [Set.mem_ofPred_eq, ← Real.lt_sqrt (by positivity : 0 ≤ c / 2)]
    constructor
    · intro h
      nlinarith [mul_pos hp (show 0 < c by assumption),
        mul_nonneg hp.le (show 0 ≤ Real.sqrt (weight t x) by positivity)]
    · intro h
      nlinarith [mul_lt_mul_of_pos_left h hp]
  obtain ⟨J, hj, hs, ha⟩ := three_intervals (weight_continuousOn t) _ (level_cover ht ((c / 2) ^ 2))
  rw [← he'] at ha
  exact ⟨J, hj, hs, by rwa [measureReal_congr ha], by rwa [overlap_congr ha]⟩

end SharpImpulseThresholdRealTwoTapConvolution
