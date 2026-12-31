/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.DelayIntegral

/-!
# Transferring a separated selection of modulated Fourier coefficients to the gain supremum
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset

/-- The delay puts every selected integer inside the output range once both tails fit. -/
theorem shift_selection {d m L : ℕ} {S : Finset ℤ}
    (hs : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (d : ℤ) ≤ |i-j|)
    (hm : ∀ j ∈ S, j.natAbs ≤ m) :
    let g := fun j : ℤ => (j+m).toNat
    Set.InjOn g S ∧ sites (L+m+m) d S.card (S.image g) := by
  intro g
  have hin : Set.InjOn g S := by
    intro i hi j hj he
    have hi' := hm i hi
    have hj' := hm j hj
    unfold g at he
    omega
  refine ⟨hin,?_,card_image_of_injOn hin,?_⟩
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    have hj' := hm j hj
    rw [mem_range]
    unfold g
    omega
  · intro i hi j hj hne
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hj
    have hu' := hm u hu
    have hv' := hm v hv
    have he := hs u hu v hv (fun h => hne (congrArg g h))
    unfold g Nat.dist
    rcases le_abs.mp he with h | h <;> omega

/-- At fixed frequency scale the original real gain dominates every finite selection
from the limiting circle function, allowing negative modes and unused sites. -/
theorem modulation_gain {L d k : ℕ} (hd : 0 < d) (a b : Fin L → ℝ) (N : ℝ)
    {S : Finset ℤ} (hk : S.card ≤ k)
    (hs : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (d : ℤ) ≤ |i-j|) :
    (∑ j ∈ S, |phaseCoefficient (response a b) N j|) ^ 2 /
      (∑ i ∈ range (L+1), (response a b).coeff i ^ 2) ≤ gain Set.univ d k := by
  by_cases he : (∑ i ∈ range (L+1), (response a b).coeff i ^ 2) = 0
  · rw [he,div_zero]
    exact gain_nonneg _ _ _
  have hlim : Tendsto (fun m : ℕ => ∑ j ∈ S,
        |(delayed (response a b) N m).coeff (j+m).toNat|) atTop
      (𝓝 (∑ j ∈ S, |phaseCoefficient (response a b) N j|)) :=
    tendsto_finsetSum S fun j _ => (delayed_coefficient a b N j).abs
  refine le_of_tendsto ((hlim.pow 2).div (delayed_energy a b N) he) ?_
  filter_upwards [eventually_ge_atTop (S.sup Int.natAbs), eventually_ge_atTop 1] with m hm hm'
  have hmj (j : ℤ) (hj : j ∈ S) : j.natAbs ≤ m := (le_sup hj).trans hm
  obtain ⟨hin,hshift⟩ := shift_selection (L := L) hs hmj
  obtain ⟨u,v,hp⟩ := delayed_response a b N m
  have h := projection_le_gain (a := u) (b := v) (A := Set.univ) (by omega)
    (fun _ => ⟨trivial,trivial⟩) hshift
  rw [hp, sum_image hin] at h
  exact h.trans (gain_mono (Set.mem_univ _) (Set.mem_univ _) hd hk)

end SharpImpulseThresholdRealTwoTapConvolution
