/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.Extension

/-!
# A uniform length bound from reflected mass and finite level sets
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset

local notation "I" => Set.Ioo (-1 : ℝ) 1
local notation "ε" => (1 / 10 ^ 32 : ℝ)
local notation "band" c:arg => Set.Ioo ((1 - ε) * c) ((1 + ε) * c)

variable {n : ℕ} {t : Fin n → ℝ} {x h c : ℝ}

theorem extended_mass (ht : ∀ i, |t i| ≤ 1) (hc : 0 < c) (hh : 0 < h) (hs : h ≤ |x|)
    (hi : ∀ z ∈ Set.Icc (x - 2*h) (x + 2*h), z ∈ I ∧ weight t z ∈ band c) :
    999 * h * c ≤ 2 * ∫ z in I, weight t z := by
  obtain ⟨ha, hb, hl⟩ := flat_center ht hc hh hs hi
  obtain ⟨hx, hz⟩ := hi x ⟨by linarith, by linarith⟩
  have hm (y : ℝ) (hy : y ∈ Set.Icc h (1000*h)) : x - y ∈ I :=
    ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have hp (y : ℝ) (hy : y ∈ Set.Icc h (1000*h)) : x + y ∈ I :=
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hs' : h ≤ 1000*h := by linarith
  have hi₁ : IntervalIntegrable (fun y => weight t (x+y)) volume h (1000*h) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hs']
    exact (weight_continuousOn t).comp (by fun_prop) (fun y hy => hp y hy)
  have hi₂ : IntervalIntegrable (fun y => weight t (x-y)) volume h (1000*h) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hs']
    exact (weight_continuousOn t).comp (by fun_prop) (fun y hy => hm y hy)
  have he := intervalIntegral.integral_mono_on hs' (intervalIntegrable_const (c := c))
    (hi₁.add hi₂) (fun y hy => extended_sum ht hc hh hx hz hl hy.1 hy.2 (hp y hy) (hm y hy))
  simp only [intervalIntegral.integral_const, smul_eq_mul] at he
  rw [intervalIntegral.integral_add hi₁ hi₂, intervalIntegral.integral_comp_add_left,
    intervalIntegral.integral_comp_sub_left] at he
  have bound {a b : ℝ} (ha' : -1 < a) (hab : a ≤ b) (hb' : b < 1) :
      (∫ z in a..b, weight t z) ≤ ∫ z in I, weight t z := by
    rw [intervalIntegral.integral_of_le hab]
    apply setIntegral_mono_set (weight_integrable ht)
      (ae_restrict_of_forall_mem measurableSet_Ioo (fun _ h => (weight_pos ht h).le))
    exact Eventually.of_forall fun z hz' => ⟨ha'.trans hz'.1, hz'.2.trans_lt hb'⟩
  linarith [bound (a := x+h) (by linarith) (by linarith) hb,
    bound (b := x-h) ha (by linarith) (by linarith)]

theorem band_diameter (ht : ∀ i, |t i| ≤ 1) (hc : 0 < c) (hh : 0 < h)
    (he : 400*h*c = ∫ z in I, weight t z) {a b : ℝ}
    (hi : ∀ z ∈ Set.Icc a b, z ∈ I ∧ weight t z ∈ band c) : b - a < 6*h := by
  by_contra! hn
  have hmid : ∃ x : ℝ, h ≤ |x| ∧ a ≤ x - 2*h ∧ x + 2*h ≤ b := by
    by_cases h' : a ≤ -3*h
    · exact ⟨a+2*h, le_abs.mpr (.inr (by linarith)), by linarith, by linarith⟩
    · exact ⟨b-2*h, le_abs.mpr (.inl (by linarith)), by linarith, by linarith⟩
  obtain ⟨x, hx, hl, hr⟩ := hmid
  have hm := extended_mass ht hc hh hx (fun z hz => hi z (Set.Icc_subset_Icc hl hr hz))
  linarith [mul_pos hh hc]

/-- Rank by all crossings of either boundary of the open band. -/
theorem band_length (ht : ∀ i, |t i| ≤ 1) (hc : 0 < c) (hh : 0 < h)
    (he : 400*h*c = ∫ z in I, weight t z) :
    volume.real {z ∈ I | weight t z ∈ band c} ≤ 108*h := by
  classical
  obtain ⟨s, hs, hs'⟩ := level_cover ht ((1 - ε) * c)
  obtain ⟨u, hu, hu'⟩ := level_cover ht ((1 + ε) * c)
  let r := fun x => ((s ∪ u).filter (· < x)).card
  let E := fun i : Fin 9 => {z ∈ I | weight t z ∈ band c ∧ r z = i.val}
  have step (i : Fin 9) {a b : ℝ} (ha : a ∈ E i) (hb : b ∈ E i) : b - a < 6*h := by
    apply band_diameter ht hc hh he
    intro z hz
    have hzI := Set.ordConnected_Ioo.out ha.1 hb.1 hz
    have no (y : ℝ) (hy : y ∈ Set.Ioo a b) (hy' : y ∈ s ∪ u) : False := by
      have hr : r a < r b := by
        apply card_lt_card
        refine (ssubset_iff_of_subset ?_).mpr ⟨y, mem_filter.mpr ⟨hy',hy.2⟩, ?_⟩
        · intro w hw
          obtain ⟨hw,hw'⟩ := mem_filter.mp hw
          exact mem_filter.mpr ⟨hw, hw'.trans_le (hz.1.trans hz.2)⟩
        · exact fun h => hy.1.asymm (mem_filter.mp h).2
      rw [ha.2.2, hb.2.2] at hr
      exact lt_irrefl _ hr
    refine ⟨hzI, ?_, ?_⟩
    · by_contra! hl
      obtain ⟨y, hy, hy'⟩ := intermediate_value_Icc' hz.1
        ((weight_continuousOn t).mono (Set.ordConnected_Ioo.out ha.1 hzI))
        (show (1 - ε) * c ∈ Set.Icc (weight t z) (weight t a) from ⟨hl, ha.2.1.1.le⟩)
      have hyb := hy.2.trans hz.2
      have hya := hy.1.lt_of_ne (by intro e; subst y; exact ha.2.1.1.ne' hy')
      exact no y ⟨hya, hyb.lt_of_ne (by intro e; subst y; exact hb.2.1.1.ne' hy')⟩
        (mem_union_left _ (hs' y (Set.ordConnected_Ioo.out ha.1 hb.1 ⟨hy.1,hyb⟩) hy'))
    · by_contra! hl
      obtain ⟨y, hy, hy'⟩ := intermediate_value_Icc hz.1
        ((weight_continuousOn t).mono (Set.ordConnected_Ioo.out ha.1 hzI))
        (show (1 + ε) * c ∈ Set.Icc (weight t a) (weight t z) from ⟨ha.2.1.2.le, hl⟩)
      have hyb := hy.2.trans hz.2
      have hya := hy.1.lt_of_ne (by intro e; subst y; exact ha.2.1.2.ne hy')
      exact no y ⟨hya, hyb.lt_of_ne (by intro e; subst y; exact hb.2.1.2.ne hy')⟩
        (mem_union_right _ (hu' y (Set.ordConnected_Ioo.out ha.1 hb.1 ⟨hy.1,hyb⟩) hy'))
  have size (i : Fin 9) : volume.real (E i) ≤ 12*h := by
    rcases (E i).eq_empty_or_nonempty with h' | ⟨a,ha⟩
    · rw [h', measureReal_empty]; positivity
    have sub : E i ⊆ Set.Ioo (a-6*h) (a+6*h) :=
      fun b hb => ⟨by linarith [step i hb ha], by linarith [step i ha hb]⟩
    apply (measureReal_mono sub (by simp)).trans
    rw [Real.volume_real_Ioo]
    exact max_le (by linarith) (by linarith)
  have eq : {z ∈ I | weight t z ∈ band c} = ⋃ i, E i := by
    ext z
    constructor
    · rintro ⟨hz,hz'⟩
      have hr : r z ≤ 8 := (card_le_card (filter_subset _ _)).trans
        ((card_union_le _ _).trans (by omega))
      exact Set.mem_iUnion.mpr ⟨⟨r z, by omega⟩, hz, hz', rfl⟩
    · intro hz
      obtain ⟨_,ha,hb,_⟩ := Set.mem_iUnion.mp hz
      exact ⟨ha,hb⟩
  rw [eq]
  refine (measureReal_iUnion_fintype_le E).trans ((sum_le_sum (fun i _ => size i)).trans ?_)
  simp
  linarith

end SharpImpulseThresholdRealTwoTapConvolution
