/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.InteriorCeiling
public import SharpImpulseThresholdRealTwoTapConvolution.TernaryLower
public import SharpImpulseThresholdRealTwoTapConvolution.GainLimits

/-!
# The upper bound on strict ternary wins and the sharp ternary threshold
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset
open scoped Real


theorem ternary_upper {K : ℕ → ℕ} {ρ : ℝ}
    (hr : 0 < ρ) (hk : Tendsto (fun d => (K d:ℝ)/d) atTop (𝓝 ρ))
    (u : ℝ) (hu : ρ/tau < u) :
    ∀ᶠ d in atTop, ∀ (L : ℕ) (a b : Fin L → ℝ) (S : Finset ℕ),
      1 ≤ L → (∀ i, a i ∈ ternary ∧ b i ∈ ternary) → sites L d (K d) S →
      (∑ j ∈ range (L + 1), (response a b).coeff j ^ 2) <
        (∑ j ∈ S, |(response a b).coeff j|) ^ 2 →
      (∑ j ∈ S, |(response a b).coeff j|) ^ 2 ≤
        u * (∑ j ∈ range (L + 1), (response a b).coeff j ^ 2) := by
  by_contra! h
  obtain ⟨d,hds,hbad⟩ := extraction_of_frequently_atTop
    (h.and_eventually ((eventually_ge_atTop 12).and
      (hk.eventually_lt_const (show ρ < ρ+1 by linarith))))
  have hd := hds.tendsto_atTop
  let k := K ∘ d
  have hkr : Tendsto (fun i => (k i:ℝ)/d i) atTop (𝓝 ρ) := hk.comp hd
  choose n a b S _ ht hs hw hw' using fun i => (hbad i).1
  choose p t y δ h g B z hy hδ hscale hh hwidth hp he hwin ht' hmax h₂ hB hf hpos
    ha htail hz hlinear using fun i => ternary_data (hbad i).2.1 (hs i) (ht i) (hw i)
      (hw' i) (hbad i).2.2.le
  have hi := force_interior hr hd hkr hh hwidth hy (v := fun i => ∑ j ∈ S i, |(p i).coeff j|)
    (fun i => ⟨sum_nonneg fun _ _ => abs_nonneg _,
      peak_endpoint (hp i) (he i) (hy i) (hh i) (ha i) (htail i) (hs i)
        (lt_of_lt_of_le (by decide : 0 < 12) (hbad i).2.1)⟩) hu hwin
  let U := fun i => ∑ j, (t i j * δ i / (1 + t i j * Real.cos (y i)))^2
  let M := fun i => Real.sqrt (h i) * ‖circleValue (p i) (y i)‖
  have hmem (i : ℕ) : (U i,M i) ∈ Set.Icc (0:ℝ) 36 ×ˢ
      Set.Icc (0:ℝ) (Real.sqrt (2 * Real.exp 1 * π)) := by
    refine ⟨⟨by dsimp only [U]; positivity,h₂ i⟩,by dsimp only [M]; positivity,?_⟩
    apply le_of_sq_le_sq _ (by positivity)
    dsimp only [M]
    rw [mul_pow,Real.sq_sqrt (hh i).le,Real.sq_sqrt (by positivity)]
    exact ha i
  obtain ⟨⟨q,m⟩,_,φ,hφ,hlim⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq
    (x := fun i => (U i,M i)) hmem
  have hφ' := hφ.tendsto_atTop
  have hl := interior_limit (n := n ∘ φ) (t := fun i => t (φ i)) (y := y ∘ φ)
    (δ := δ ∘ φ) (h := h ∘ φ) (b := q) (fun _ => hy _) (fun _ => hδ _)
    (fun _ => hscale _) (fun _ => ht' _) (fun _ => hmax _) (hi.comp hφ') hlim.fst_nhds
  have hpt := fun v => profile_point (n := n ∘ φ) (t := fun i => t (φ i)) (B := B ∘ φ)
    (p := p ∘ φ) (y := y ∘ φ) (h := h ∘ φ) (m := m)
    (fun _ => hh _) (hi.comp hφ') (fun _ => hy _) (fun _ => hf _) (fun _ => hpos _)
    hlim.snd_nhds (hl v)
  have hfinal := interior_ceiling (k := k ∘ φ) (d := d ∘ φ) (n := n ∘ φ)
    (p := p ∘ φ) (y := y ∘ φ) (h := h ∘ φ) (z := z ∘ φ) (g := g ∘ φ) (S := S ∘ φ)
    (b := q/4) (m := m) hr (hd.comp hφ') (hkr.comp hφ') (fun _ => hh _)
    (fun _ => hwidth _) (fun _ => hs _) (fun _ => hp _) (fun _ => he _) (fun _ => hz _)
    (fun _ => hlinear _) (fun _ => ha _) (fun _ => htail _) hpt hu
  obtain ⟨i,hf'⟩ := hfinal.exists
  exact (hwin (φ i)).not_ge hf'.le

/-- The ternary part of the gain curve includes exact equality below the critical ratio. -/
theorem ternary_gain_limit (ρ : ℝ) (K : ℕ → ℕ) (hr : 0 < ρ)
    (hK : ∀ d, 4 ≤ d → 2 ≤ K d)
    (hk : Tendsto (fun d => (K d:ℝ)/d) atTop (𝓝 ρ)) :
    Tendsto (fun d => gain ternary d (K d)) atTop (𝓝 (max 1 (ρ/tau))) ∧
      (ρ < tau → ∀ᶠ d in atTop, gain ternary d (K d) = 1) := by
  have hh := gain_curve_of_samples (A := ternary) (by simp [ternary]) (by simp [ternary])
    K hK (ρ/tau) (ternary_upper hr hk) (fun u hu hu' =>
      (ternary_lower hr hk hu').mono fun d h =>
        (lt_gain_iff _ _ _ (zero_le_one.trans hu)).mp h)
  exact ⟨hh.1,fun h => hh.2 ((div_lt_one (hr.trans h)).mpr h)⟩

/-- Critical count per gap for all signed ternary two-tap chains of arbitrary finite depth. -/
theorem ternary_threshold_limit :
    Tendsto (fun d : ℕ => (threshold ternary d : ℝ)/d) atTop (𝓝 tau) :=
  threshold_of_gain_curve (by simp [ternary]) (by simp [ternary])
    (by linarith [tau_bounds.1]) ternary_gain_limit


end SharpImpulseThresholdRealTwoTapConvolution
