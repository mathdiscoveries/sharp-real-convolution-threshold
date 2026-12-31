/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.Squeeze

/-!
# Passage from uniform bounds on strict wins and finite witnesses to limiting gains
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset

/-- A uniform eventual ceiling above `r` for strict wins suffices for the upper bound
and the exact subcritical conclusion. The other direction needs witnesses only above
the delay baseline. -/
theorem gain_curve_of_samples {A : Set ℝ} (h0 : 0 ∈ A) (h1 : 1 ∈ A)
    (K : ℕ → ℕ) (hK : ∀ d, 4 ≤ d → 2 ≤ K d) (r : ℝ)
    (upper : ∀ u : ℝ, r < u → ∀ᶠ d in atTop, ∀ (L : ℕ) (a b : Fin L → ℝ) (S : Finset ℕ),
      1 ≤ L → (∀ i, a i ∈ A ∧ b i ∈ A) → sites L d (K d) S →
      (∑ j ∈ range (L + 1), (response a b).coeff j ^ 2) <
        (∑ j ∈ S, |(response a b).coeff j|) ^ 2 →
      (∑ j ∈ S, |(response a b).coeff j|) ^ 2 ≤
        u * (∑ j ∈ range (L + 1), (response a b).coeff j ^ 2))
    (lower : ∀ u : ℝ, 1 ≤ u → u < r → ∀ᶠ d in atTop,
      ∃ (L : ℕ) (a b : Fin L → ℝ) (S : Finset ℕ),
        1 ≤ L ∧ (∀ i, a i ∈ A ∧ b i ∈ A) ∧ sites L d (K d) S ∧
        u * (∑ j ∈ range (L + 1), (response a b).coeff j ^ 2) <
          (∑ j ∈ S, |(response a b).coeff j|) ^ 2) :
    Tendsto (fun d => gain A d (K d)) atTop (𝓝 (max 1 r)) ∧
      (r < 1 → ∀ᶠ d in atTop, gain A d (K d) = 1) := by
  have hup (u : ℝ) (hu : 1 ≤ u) (hr : r < u) :
      ∀ᶠ d in atTop, gain A d (K d) ≤ u := by
    filter_upwards [upper u hr] with d hd
    by_contra! hw
    obtain ⟨L, a, b, S, hL, hab, hs, he⟩ :=
      (lt_gain_iff A d _ (zero_le_one.trans hu)).mp hw
    exact he.not_ge (hd L a b S hL hab hs
      ((le_mul_of_one_le_left (sum_nonneg fun _ _ => sq_nonneg _) hu).trans_lt he))
  have hbase : ∀ᶠ d in atTop, 1 ≤ gain A d (K d) := by
    filter_upwards [eventually_ge_atTop 4] with d hd
    exact delay_gain h0 h1 (by omega) (le_trans (by decide : 1 ≤ 2) (hK d hd))
  refine ⟨tendsto_order.mpr ⟨?_, ?_⟩, fun hr => ?_⟩
  · intro u hu
    rcases lt_or_ge u 1 with h | h
    · exact hbase.mono fun _ h' => h.trans_le h'
    · exact (lower u h ((lt_max_iff.mp hu).resolve_left h.not_gt)).mono fun _ h' =>
        (lt_gain_iff _ _ _ (zero_le_one.trans h)).mpr h'
  · intro u hu
    obtain ⟨v, hv, hvu⟩ := exists_between hu
    obtain ⟨hv1, hvr⟩ := max_lt_iff.mp hv
    exact (hup v hv1.le hvr).mono fun _ h => h.trans_lt hvu
  · exact ((hup 1 le_rfl hr).and hbase).mono fun _ h => le_antisymm h.1 h.2

end SharpImpulseThresholdRealTwoTapConvolution
