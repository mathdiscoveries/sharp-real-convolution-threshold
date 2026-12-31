/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.AngularTail

/-!
# Lower bound for the normalizing integral and uniform concentration on the half-circle
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset

open scoped Real

local notation "J" => Set.Icc (0:ℝ) π
local notation "F" t:arg x:arg => (∏ i, (1 + t i * x))

variable {n : ℕ} {t : Fin n → ℝ} {a b y z δ h s : ℝ}

theorem peak_segment (ht : ∀ i, |t i| ≤ 1)
    (ha : a ∈ Set.Icc (-1:ℝ) 1) (hb : b ∈ Set.Icc (-1:ℝ) 1)
    (hp : 0 < F t a) (hq : Real.exp (-1) * F t a ≤ F t b)
    {x : ℝ} (hx : x ∈ Set.Icc (min a b) (max a b)) :
    Real.exp (-1) * F t a ≤ F t x := by
  rw [← segment_eq_Icc', segment_eq_image] at hx
  obtain ⟨r,hr,rfl⟩ := hx
  simp only [smul_eq_mul]
  have hp' := mul_pos (Real.exp_pos (-1)) hp
  have ha' := peak_positive ht ha hp
  have hb' := peak_positive ht hb (hp'.trans_le hq)
  have hl := Real.log_le_log hp' hq
  rw [← Real.log_le_log_iff hp' (segment_log t ha' hb' hr).1]
  apply le_trans _ (segment_concavity t ha' hb' hr)
  rw [Real.log_mul (Real.exp_pos _).ne' hp.ne', Real.log_exp] at hl ⊢
  linarith [mul_le_mul_of_nonneg_left hl hr.1,hr.2]

theorem angular_lower (ht : ∀ i, |t i| ≤ 1) (hy : y ∈ J) (hz : z ∈ J)
    (ha : Real.cos y = a) (hb : Real.cos z = b) (hp : 0 < F t a)
    (hq : Real.exp (-1) * F t a ≤ F t b) (hd : δ = |b-a|)
    (hs : 0 < s) (hh : 0 < h) (he : δ = h*s)
    (h₁ : h ≤ s) (h₂ : Real.sin y ≤ s) (h₃ : s ≤ Real.sin y + h) :
    h / 2 * (Real.exp (-1) * F t a) ≤ ∫ x in (0:ℝ)..π, F t (Real.cos x) := by
  have hya : a ∈ Set.Icc (-1:ℝ) 1 := ha ▸ ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩
  have hzb : b ∈ Set.Icc (-1:ℝ) 1 := hb ▸ ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩
  have hdist := (scaled_distance hz hy hs hh he h₁ h₂ h₃).1
  have hd' : 0 < δ := he.symm ▸ mul_pos hh hs
  rw [ha,hb,← hd,div_self hd'.ne'] at hdist
  have hw : h/2 ≤ |z-y| := by
    have hnn := div_nonneg (abs_nonneg (z-y)) hh.le
    have ht' : 1/2 ≤ |z-y| / h := by nlinarith
    linarith [(le_div_iff₀ hh).mp ht']
  have hl : h/2 ≤ max y z - min y z := by
    rcases le_total y z with h' | h'
    · rwa [max_eq_right h',min_eq_left h',← abs_of_nonneg (sub_nonneg.mpr h')]
    · rw [max_eq_left h',min_eq_right h']
      rwa [abs_of_nonpos (sub_nonpos.mpr h'),neg_sub] at hw
  have hi (u v : ℝ) : IntervalIntegrable (fun x => F t (Real.cos x)) volume u v :=
    (show Continuous (fun x => F t (Real.cos x)) by fun_prop).intervalIntegrable _ _
  have hpos : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 π)] (fun x => F t (Real.cos x)) := by
    refine Eventually.of_forall fun x => prod_nonneg (fun i _ => ?_)
    have h : |t i * Real.cos x| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul (ht i) (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one).trans_eq
        (one_mul _)
    linarith [(abs_le.mp h).1]
  have hmin : 0 ≤ min y z := le_min hy.1 hz.1
  have hmax : max y z ≤ π := max_le hy.2 hz.2
  have hle : min y z ≤ max y z := min_le_max
  refine le_trans ?_ (intervalIntegral.integral_mono_interval hmin hle hmax hpos (hi _ _))
  refine le_trans ?_ (intervalIntegral.integral_mono_on hle (intervalIntegrable_const
    (c := Real.exp (-1) * F t a)) (hi _ _) ?_)
  · rw [intervalIntegral.integral_const, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right hl (mul_pos (Real.exp_pos _) hp).le
  · intro x hx
    apply peak_segment ht hya hzb hp hq
    rcases le_total y z with h' | h'
    · rw [max_eq_right h',min_eq_left h'] at hx
      exact ⟨(min_le_right _ _).trans (hb ▸ Real.cos_le_cos_of_nonneg_of_le_pi
        (hy.1.trans hx.1) hz.2 hx.2), le_trans (ha ▸ Real.cos_le_cos_of_nonneg_of_le_pi
          hy.1 (hx.2.trans hz.2) hx.1) (le_max_left _ _)⟩
    · rw [max_eq_left h',min_eq_right h'] at hx
      exact ⟨(min_le_left _ _).trans (ha ▸ Real.cos_le_cos_of_nonneg_of_le_pi
        (hz.1.trans hx.1) hy.2 hx.2), le_trans (hb ▸ Real.cos_le_cos_of_nonneg_of_le_pi
          hz.1 (hx.2.trans hy.2) hx.1) (le_max_right _ _)⟩

/-- A common choice of center and radius for the tilt estimates and angular normalization. -/
theorem angular_peak (ht : ∀ i, |t i| ≤ 1) :
    ∃ y ∈ J, ∃ δ : ℝ, 0 < δ ∧ δ ≤ 2 ∧
      let a := Real.cos y
      let s := Real.sqrt (1 - a ^ 2 + δ)
      let h := δ / s
      let u := fun i => t i * δ / (1 + t i * a)
      let Z := ∫ x in (0:ℝ)..π, F t (Real.cos x)
      1 ≤ F t a ∧ (∀ z ∈ Set.Icc (-1:ℝ) 1, F t z ≤ F t a) ∧ (∀ i, 0 < 1 + t i * a) ∧
      |∑ i, u i| ≤ 2 ∧ (∑ i, u i ^ 2) ≤ 36 ∧
      h / 2 * (Real.exp (-1) * F t a) ≤ Z ∧ Z ≤ (32 * Real.exp 1 * h) * F t a ∧
      ∀ x ∈ J, F t (Real.cos x) ≤ Real.exp (1 - |x-y| / (16*h)) * F t a := by
  obtain ⟨a,ha,b,hb,hne,hp,hm,hq,hr⟩ := peak_exists t
  let y := Real.arccos a
  let z := Real.arccos b
  have hy : y ∈ J := ⟨Real.arccos_nonneg _,Real.arccos_le_pi _⟩
  have hz : z ∈ J := ⟨Real.arccos_nonneg _,Real.arccos_le_pi _⟩
  have hya : Real.cos y = a := Real.cos_arccos ha.1 ha.2
  have hzb : Real.cos z = b := Real.cos_arccos hb.1 hb.2
  have hd : 0 < |b-a| := abs_pos.mpr (sub_ne_zero.mpr hne.symm)
  have hu : |b-a| ≤ 2 := abs_le.mpr ⟨by linarith [ha.2,hb.1],by linarith [ha.1,hb.2]⟩
  refine ⟨y,hy,|b-a|,hd,hu,?_⟩
  rw [hya]
  have hsize := angular_size hy hd
  rw [hya] at hsize
  obtain ⟨hs,hh,h₁,h₂,h₃⟩ := hsize
  have he := (div_mul_cancel₀ |b-a| hs.ne').symm
  have hp' := zero_lt_one.trans_le hp
  have hc := peak_tilts ht ha hb hp' hm hq
  have hf := fun x hx => angular_decay ht hy hya hp' hm hr hs hh he h₁ h₂ h₃ (x := x) hx
  exact ⟨hp,hm,peak_positive ht ha hp',hc.1,hc.2,
    angular_lower ht hy hz hya hzb hp' hq rfl hs hh he h₁ h₂ h₃,
    angular_upper hy hh hp' hf,hf⟩

end SharpImpulseThresholdRealTwoTapConvolution
