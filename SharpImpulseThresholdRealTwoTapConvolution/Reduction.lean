/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.Nine

/-!
# The nine-tilt and three-interval reduction with and without a budget
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset

/-- Count fibers in the original list and drop the constant factors at tilt zero. -/
theorem group_tilts {n : ℕ} {t : Fin n → ℝ} (ht : ∀ i, |t i| ≤ 1)
    (hc : (univ.image t).card ≤ 9) :
    ∃ (m : ℕ) (u : Fin m → ℝ) (p : Fin m → ℕ), m ≤ 9 ∧ Function.Injective u ∧
      (∀ i, u i ≠ 0 ∧ |u i| ≤ 1 ∧ 0 < p i) ∧ (∑ i, p i) ≤ n ∧
      (fun x => ∏ i, (1 + t i * x)) = (fun x => ∏ i, (1 + u i * x) ^ p i) := by
  let S := univ.image t
  let D := S.erase 0
  let e := D.equivFin.symm
  let p := fun a : ℝ => (univ.filter (fun i => t i = a)).card
  have hS (i : Fin n) (hi : i ∈ univ) : t i ∈ S := mem_image_of_mem _ hi
  refine ⟨D.card, fun i => (e i).val, fun i => p (e i), card_erase_le.trans hc,
    Subtype.val_injective.comp e.injective, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨hn, h⟩ := mem_erase.mp (e i).property
    obtain ⟨j, hj, he⟩ := mem_image.mp h
    exact ⟨hn, by simpa only [he] using ht j, card_pos.mpr ⟨j, mem_filter.mpr ⟨hj, he⟩⟩⟩
  · rw [Fintype.sum_equiv e _ (fun j => p j) (fun _ => rfl), sum_coe_sort D p]
    calc
      _ ≤ ∑ a ∈ S, p a := sum_le_sum_of_subset (erase_subset _ _)
      _ = n := by
        have h := sum_fiberwise_of_maps_to hS (fun _ => 1 : Fin n → ℕ)
        simpa [p] using h
  · funext x
    let F := fun a : ℝ => (1 + a * x) ^ p a
    rw [Fintype.prod_equiv e _ (fun j => F j) (fun _ => rfl), prod_coe_sort D F]
    have hD : ∏ a ∈ D, F a = ∏ a ∈ S, F a := by
      apply prod_subset (erase_subset _ _)
      intro a ha hn
      have : a = 0 := Classical.byContradiction fun h => hn (mem_erase.mpr ⟨h, ha⟩)
      simp [F, this]
    rw [hD, ← prod_fiberwise_of_maps_to hS (fun i => 1 + t i * x)]
    apply prod_congr rfl
    intro a _
    change _ = (1 + a * x) ^ (univ.filter (fun i => t i = a)).card
    rw [← prod_const]
    exact prod_congr rfl fun _ hi => by rw [(mem_filter.mp hi).2]

/-- Dominate any given product and set by a reduced pair of no larger total multiplicity. -/
theorem reduced_dominates {n : ℕ} {t : Fin n → ℝ} {E : Set ℝ}
    (ht : ∀ i, |t i| ≤ 1) (he : E ⊆ Set.Ioo (-1 : ℝ) 1) (hl : 0 < volume.real E) :
    ∃ v ∈ reducedValues (Set.Iic n), overlap (fun x => ∏ i, (1 + t i * x)) E ≤ v := by
  obtain ⟨u, c, hu, hm⟩ := score_maximum n
  obtain ⟨b, hb, hb'⟩ := overlap_le_score hu Set.Subset.rfl (by norm_num)
  have hc := (positive_full_overlap hu).trans_le (hb'.trans (hm u b hu hb))
  obtain ⟨J, hj, hs, hp, hg⟩ := score_intervals hu hc
  obtain ⟨m, a, p, h9, ha, hp', hn, heq⟩ := group_tilts hu (nine_tilts hu hc hm)
  obtain ⟨d, hd, hd'⟩ := overlap_le_score ht he hl
  exact ⟨_, ⟨m, a, p, _, h9, ha, hp', hn, ⟨J, hj, rfl⟩, hs, hp, congrArg
    (fun F => overlap F (⋃ i, J i)) heq⟩, hd'.trans ((hm t d ht hd).trans hg)⟩

theorem reduced_mono {S T : Set ℕ} (h : S ⊆ T) : reducedValues S ⊆ reducedValues T := by
  rintro v ⟨m, a, p, E, hm, ha, hp, hn, hj, hs, hl, he⟩
  exact ⟨m, a, p, E, hm, ha, hp, h hn, hj, hs, hl, he⟩

/-- The supremum over all finite products and positive-length Lebesgue measurable
subsets is unchanged by restricting to nine distinct nonzero tilts and three intervals. -/
theorem density_reduction :
    sSup (allValues Set.univ) = sSup (reducedValues Set.univ) := by
  apply csSup_eq_csSup_of_forall_exists_le
  · rintro v ⟨n, t, E, _, ht, _, he, hl, rfl⟩
    obtain ⟨w, hw, hw'⟩ := reduced_dominates ht he hl
    exact ⟨w, reduced_mono (Set.subset_univ _) hw, hw'⟩
  · exact fun v hv => ⟨v, reduced_subset _ hv, le_rfl⟩

/-- Under any bound on total multiplicity, including zero, the two optimization
problems attain the same greatest value. -/
theorem bounded_density_maximum (N : ℕ) :
    ∃ v : ℝ, IsGreatest (allValues (Set.Iic N)) v ∧
      IsGreatest (reducedValues (Set.Iic N)) v := by
  obtain ⟨v, hv⟩ := allValues_maximum N
  obtain ⟨n, t, E, hn, ht, _, he, hl, heq⟩ := hv.1
  obtain ⟨w, hw, hw'⟩ := reduced_dominates ht he hl
  have hmem := reduced_mono (Set.Iic_subset_Iic.mpr (Set.mem_Iic.mp hn)) hw
  have h : w = v := le_antisymm (hv.2 (reduced_subset _ hmem)) (heq.le.trans hw')
  exact ⟨v, hv, h ▸ hmem, fun _ hx => hv.2 (reduced_subset _ hx)⟩

end SharpImpulseThresholdRealTwoTapConvolution
