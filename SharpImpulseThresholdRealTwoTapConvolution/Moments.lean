/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.Weights

/-!
# Rational test functions and elimination of one interior tilt
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset

local notation "I" => Set.Ioo (-1 : ℝ) 1

/-- Direction of the logarithmic change in the product when a tilt is varied. -/
def direction (a x : ℝ) := x / (1 + a * x)

theorem direction_den {a x : ℝ} (ha : |a| < 1) (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    1 - |a| ≤ 1 + a * x ∧ 0 < 1 + a * x := by
  have h : |a * x| ≤ |a| := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (abs_le.mpr hx) (abs_nonneg a)).trans (by simp)
  constructor <;> linarith [(abs_le.mp h).1]

theorem direction_bound {a x : ℝ} (ha : |a| < 1) (hx : x ∈ I) :
    |direction a x| ≤ 1 / (1 - |a|) := by
  obtain ⟨hl, hp⟩ := direction_den ha (Set.Ioo_subset_Icc_self hx)
  rw [direction, abs_div, abs_of_pos hp]
  exact div_le_div₀ zero_le_one (abs_lt.mpr hx).le (by linarith) hl

theorem direction_integrable {f : ℝ → ℝ} (hi : IntegrableOn f I) {a : ℝ} (ha : |a| < 1) :
    IntegrableOn (fun x => f x * direction a x) I :=
  hi.mul_continuousOn_of_subset (continuousOn_id.div (by fun_prop)
    (fun _ hx => (direction_den ha hx).2.ne')) measurableSet_Ioo
    isCompact_Icc Set.Ioo_subset_Icc_self

/-- Multiplication by a linear factor divided by an available tilt cancels one sign
change and costs only that tilt in the remaining moment tests. -/
theorem consume_direction {f : ℝ → ℝ} (hi : IntegrableOn f I)
    (hz : ∫ x in I, f x = 0) {a : ℝ} (ha : |a| < 1)
    (hza : ∫ x in I, f x * direction a x = 0) (r : ℝ) :
    let g := fun x => f x * ((x - r) / (1 + a * x))
    IntegrableOn g I ∧ (∫ x in I, g x = 0) ∧
      ∀ b : ℝ, |b| < 1 → b ≠ a → (∫ x in I, f x * direction b x) = 0 →
        (∫ x in I, g x * direction b x) = 0 := by
  intro g
  have he : (fun x => (1 + a * r) * (f x * direction a x) - r * f x) =ᵐ[volume.restrict I] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have := (direction_den ha (Set.Ioo_subset_Icc_self hx)).2
    dsimp [g, direction]
    field_simp
    ring
  have hia := direction_integrable hi ha
  have hig : IntegrableOn g I :=
    ((Integrable.const_mul hia (1 + a * r)).sub (Integrable.const_mul hi r)).congr he
  refine ⟨hig, ?_, ?_⟩
  · rw [← integral_congr_ae he, integral_sub (Integrable.const_mul hia _)
      (Integrable.const_mul hi _), integral_const_mul, integral_const_mul, hza, hz]
    ring
  intro b hb hne hzb
  have hib := direction_integrable hi hb
  have he' : (fun x => ((1 + a * r) / (a - b)) * (f x * direction b x - f x * direction a x)
      - r * (f x * direction b x)) =ᵐ[volume.restrict I] (fun x => g x * direction b x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have ha' := (direction_den ha (Set.Ioo_subset_Icc_self hx)).2
    have hb' := (direction_den hb (Set.Ioo_subset_Icc_self hx)).2
    have hab := sub_ne_zero.mpr hne.symm
    dsimp [g, direction]
    field_simp
    ring
  rw [← integral_congr_ae he', integral_sub (Integrable.const_mul (Integrable.sub' hib hia) _)
    (Integrable.const_mul hib _), integral_const_mul, integral_const_mul,
    integral_sub hib hia, hza, hzb]
  ring

end SharpImpulseThresholdRealTwoTapConvolution
