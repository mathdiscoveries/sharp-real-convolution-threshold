/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.WeightedChoice
public import Mathlib.MeasureTheory.Function.Floor

/-!
# A grid estimate for arbitrary measurable selections
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset
open scoped Real


/-- Cells can meet a measurable set in any fraction of their length.
The integral is controlled by a choice of at most the budgeted number of cells. -/
theorem grid_choice {E : Set ℝ} (hm : MeasurableSet E) (he : E ⊆ Set.Ioo (-1:ℝ) 1)
    {Δ : ℝ} (hd : 0 < Δ) {k : ℕ} (hk : volume.real E ≤ k * Δ)
    (f : ℤ → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∃ t : Finset ℤ, t.card ≤ k ∧
      (∫ x in E, f ⌊x/Δ⌋) ≤ Δ * ∑ i ∈ t, f i := by
  let s := Finset.Icc ⌊-1/Δ⌋ ⌊1/Δ⌋
  let D := fun i : ℤ => E ∩ Set.Ico ((i:ℝ)*Δ) (((i:ℝ)+1)*Δ)
  have hD (i : ℤ) (x : ℝ) : x ∈ D i ↔ x ∈ E ∧ ⌊x/Δ⌋ = i := by
    simp only [D,Set.mem_inter_iff,Set.mem_Ico,Int.floor_eq_iff,
      le_div_iff₀ hd,div_lt_iff₀ hd]
  have hU : E = ⋃ i ∈ s, D i := by
    ext x
    simp only [Set.mem_iUnion,hD]
    constructor
    · intro hx
      refine ⟨⌊x/Δ⌋,mem_Icc.mpr ⟨Int.floor_mono (by gcongr; exact (he hx).1.le),
        Int.floor_mono (by gcongr; exact (he hx).2.le)⟩,hx,rfl⟩
    · rintro ⟨i,_,hx,_⟩
      exact hx
  have hdis : Set.PairwiseDisjoint (s : Set ℤ) D := by
    intro i _ j _ h
    exact Set.disjoint_left.mpr fun x hi hj =>
      h (((hD _ _).mp hi).2.symm.trans ((hD _ _).mp hj).2)
  have hmeas (i : ℤ) (_ : i ∈ s) : MeasurableSet (D i) := hm.inter measurableSet_Ico
  have hfin (i : ℤ) (_ : i ∈ s) : volume (D i) ≠ ⊤ :=
    (measure_mono (Set.inter_subset_left.trans he)).trans_lt (by simp) |>.ne
  have hmass : ∑ i ∈ s, volume.real (D i) = volume.real E :=
    (measureReal_biUnion_finset hdis hmeas hfin).symm.trans (congrArg volume.real hU.symm)
  let w := fun i => volume.real (D i) / Δ
  have hw (i : ℤ) (_ : i ∈ s) : w i ∈ Set.Icc (0:ℝ) 1 := by
    refine ⟨div_nonneg measureReal_nonneg hd.le,(div_le_one hd).mpr ?_⟩
    apply (measureReal_mono (Set.inter_subset_right (s := E)) (by simp)).trans
    rw [Real.volume_real_Ico,show ((i:ℝ)+1)*Δ-i*Δ = Δ by ring,max_eq_left hd.le]
  have hw' : ∑ i ∈ s, w i ≤ k := by
    unfold w
    rw [← Finset.sum_div,hmass,div_le_iff₀ hd]
    exact hk
  obtain ⟨t,_,ht,hf'⟩ := weighted_choice f hf hw hw'
  refine ⟨t,ht,?_⟩
  have hc (i : ℤ) : Set.EqOn (fun x : ℝ => f ⌊x/Δ⌋) (fun _ => f i) (D i) :=
    fun x hx => congrArg f ((hD i x).mp hx).2
  have hi (i : ℤ) (his : i ∈ s) : IntegrableOn (fun x : ℝ => f ⌊x/Δ⌋) (D i) :=
    (integrableOn_const (hfin i his)).congr_fun (hc i).symm (hmeas i his)
  rw [hU,integral_biUnion_finset s hmeas hdis hi]
  apply le_trans _ (mul_le_mul_of_nonneg_left hf' hd.le)
  rw [mul_sum]
  apply sum_le_sum
  intro i his
  rw [setIntegral_congr_fun (hmeas i his) (hc i),setIntegral_const,smul_eq_mul,
    ← mul_assoc,show Δ*w i = volume.real (D i) from mul_div_cancel₀ _ hd.ne']


end SharpImpulseThresholdRealTwoTapConvolution
