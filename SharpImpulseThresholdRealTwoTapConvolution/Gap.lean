/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.BandLength

/-!
# A quantitative gap for the unrestricted density supremum
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset

local notation "I" => Set.Ioo (-1 : ℝ) 1
local notation "ε" => (1 / 10 ^ 32 : ℝ)
local notation "band" c:arg => Set.Ioo ((1 - ε) * c) ((1 + ε) * c)
local notation "η" => (1 / 10 ^ 66 : ℝ)

/-- Quantify the loss outside a relative band by comparing square roots. -/
theorem off_band {c w : ℝ} (hc : 0 < c) (hw : 0 < w) (he : w ∉ band (c^2)) :
    benefit c w ≤ (1 - η) * w := by
  have hz := Real.sqrt_pos.mpr hw
  have hs := Real.sq_sqrt hw.le
  have hne : (ε / 4) * Real.sqrt w ≤ |Real.sqrt w - c| := by
    by_contra! h
    obtain ⟨ha,hb⟩ := abs_lt.mp h
    have h1 : c ≤ (1 + ε / 4) * Real.sqrt w := by linarith
    have h2 : (1 - ε / 4) * Real.sqrt w ≤ c := by linarith
    apply he
    have hl := pow_le_pow_left₀ hc.le h1 2
    have hr := pow_le_pow_left₀ (show 0 ≤ (1 - ε / 4) * Real.sqrt w from
      mul_nonneg (by norm_num) hz.le) h2 2
    constructor <;> linarith only [hs,hw,hl,hr]
  have hsq := pow_le_pow_left₀ (by positivity) hne 2
  rw [sq_abs] at hsq
  exact max_le (mul_nonneg (by norm_num) hw.le) (by linarith only [hsq,hs,hw])

theorem score_gap {n : ℕ} {t : Fin n → ℝ} (ht : ∀ i, |t i| ≤ 1) (c : ℝ) :
    score t c ≤ 1 - η / 4 := by
  by_cases hp : 0 < score t c
  · have hc := score_pos_scalar ht hp
    let h := (∫ z in I, weight t z) / (400 * c^2)
    have hh : 0 < h := div_pos (weight_total_pos ht) (by positivity)
    have he : 400*h*c^2 = ∫ z in I, weight t z := by
      unfold h
      field_simp
    let A := {z ∈ I | weight t z ∈ band (c^2)}
    have hl : volume.real A ≤ 108*h := band_length ht (by positivity) hh he
    have hm : MeasurableSet A :=
      measurableSet_Ioo.inter ((weight_measurable t) measurableSet_Ioo)
    have ha : A ⊆ I := fun _ hx => hx.1
    let f := A.indicator (fun _ => 2 * η * c ^ 2)
    have hi : IntegrableOn f I :=
      (integrableOn_const (by simp : volume I ≠ ⊤)).indicator hm
    have hf : (∫ x in I, f x) = volume.real A * (2 * η * c ^ 2) := by
      unfold f
      rw [setIntegral_indicator hm, Set.inter_eq_self_of_subset_right ha,
        setIntegral_const, smul_eq_mul]
    have hu : (∫ x in I, benefit c (weight t x)) ≤
        ∫ x in I, (1 - η) * weight t x + f x := by
      apply integral_mono_ae (benefit_integrable ht c)
        ((Integrable.const_mul (weight_integrable ht) _).add hi)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hw := weight_pos ht hx
      simp only [Pi.add_apply]
      by_cases hx' : x ∈ A
      · have hb := benefit_bound c hw.le
        rw [Real.norm_of_nonneg hw.le,
          Real.norm_of_nonneg (show 0 ≤ benefit c (weight t x) from le_max_left _ _)] at hb
        rw [show f x = 2 * η * c ^ 2 from Set.indicator_of_mem hx' _]
        linarith [hx'.2.2, sq_nonneg c]
      · rw [show f x = 0 from Set.indicator_of_notMem hx' _, add_zero]
        exact off_band hc hw fun h' => hx' ⟨hx,h'⟩
    rw [integral_add (Integrable.const_mul (weight_integrable ht) _) hi,
      integral_const_mul, hf] at hu
    apply (div_le_iff₀ (weight_total_pos ht)).mpr
    linarith only [hu, he, mul_le_mul_of_nonneg_right hl (sq_nonneg c), weight_total_pos ht]
  · exact (not_lt.mp hp).trans (by norm_num)

theorem uniform_density_gap : sSup (allValues Set.univ) ≤ 1 - η / 4 := by
  refine Real.sSup_le ?_ (by norm_num)
  rintro _ ⟨n,t,E,_,ht,_,he,hl,rfl⟩
  obtain ⟨c,_,hc⟩ := overlap_le_score ht he hl
  exact hc.trans (score_gap ht c)

/-- Strictness survives optimization over all finite lengths. -/
theorem gamma_lower : 1 / 2 < gamma := by
  rw [gamma, ← density_reduction, one_div]
  rw [← one_div, ← one_div]
  exact one_div_lt_one_div_of_lt (mul_pos (by norm_num) unrestricted_bounds.1)
    (by linarith [uniform_density_gap])

end SharpImpulseThresholdRealTwoTapConvolution
