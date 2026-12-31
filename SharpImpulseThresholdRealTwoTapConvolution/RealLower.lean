/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.RealSample
public import SharpImpulseThresholdRealTwoTapConvolution.Symmetric
public import SharpImpulseThresholdRealTwoTapConvolution.EndpointLimit

/-!
# Sharp lower bound for the real gain at every positive limiting ratio
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset
open scoped Real

open Complex (I)
local notation "I₀" => Set.Ioo (-1:ℝ) 1

/-- The limiting envelope of the modulated coefficients. -/
local notation "M" a:arg b:arg => (fun x : ℝ => Real.sqrt (2 *
  ‖circleValue (response a b) (Real.arccos x)‖^2 / (π * Real.sqrt (1-x^2))))

variable {n : ℕ} {a b t : Fin n → ℝ}

theorem envelope_eq (hab : ∀ i, a i ^ 2 + b i ^ 2 ≠ 0)
    (ht : ∀ i, t i = 2 * a i * b i / (a i ^ 2 + b i ^ 2)) {x : ℝ} (hx : x ∈ I₀) :
    (M a b) x = Real.sqrt (2 * (∑ j ∈ range (n+1), (response a b).coeff j ^ 2)) *
      Real.sqrt (weight t x / ∫ z in I₀, weight t z) := by
  have hy : Real.arccos x ∈ Set.Ioo 0 π := ⟨Real.arccos_pos.mpr hx.2,
    lt_of_le_of_ne (Real.arccos_le_pi x) (fun h => (Real.arccos_eq_pi.mp h).not_gt hx.1)⟩
  have h := normalized_spectrum hab ht hy
  have hs : 0 < Real.sin (Real.arccos x) := Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2
  rw [Real.cos_arccos hx.1.le hx.2.le,Complex.normSq_eq_norm_sq] at h
  dsimp only
  rw [← Real.sqrt_mul (by positivity),← Real.sin_arccos]
  congr 1
  by_cases he : (∑ j ∈ range (n+1), (response a b).coeff j ^ 2) = 0
  · have hz := half_energy (response_degree a b)
    have hn := response_energy hab ht (Real.arccos x)
    exfalso
    have hB : 0 < ∏ i, (a i ^ 2 + b i ^ 2) := prod_pos fun i _ =>
      lt_of_le_of_ne (by positivity) (hab i).symm
    have htt (i : Fin n) : |t i| ≤ 1 := by
      rw [ht i,abs_le]
      constructor <;> nlinarith [tap_circle (hab i),
        sq_nonneg ((b i^2 - a i^2) / (a i^2 + b i^2))]
    have hw := response_normalization hab ht
    rw [he,mul_zero] at hw
    exact (mul_pos hB (weight_total_pos htt)).ne' hw
  · rw [div_eq_iff he] at h
    rw [h]
    field_simp

/-- For a fixed product and Borel set, windows of slowly growing length attain the
limiting square-root density. -/
theorem real_window_lower {K : ℕ → ℕ} {ρ : ℝ} (hr : 0 < ρ)
    (hk : Tendsto (fun d => (K d : ℝ) / d) atTop (𝓝 ρ))
    (hab : ∀ i, a i ^ 2 + b i ^ 2 ≠ 0)
    (ht : ∀ i, t i = 2 * a i * b i / (a i ^ 2 + b i ^ 2)) (ht' : ∀ i, |t i| ≤ 1)
    {E : Set ℝ} (hm : MeasurableSet E) (he : E ⊆ I₀) (hl : 0 < volume.real E)
    {r : ℝ} (hr' : r < 2 * ρ * overlap (fun x => ∏ i, (1 + t i * x)) E) :
    ∀ᶠ d in atTop, r < gain Set.univ d (K d) := by
  let l := volume.real E
  let H := ∑ j ∈ range (n+1), (response a b).coeff j ^ 2
  have hH : 0 < H := by
    have hB : 0 < ∏ i, (a i ^ 2 + b i ^ 2) := prod_pos fun i _ =>
      lt_of_le_of_ne (by positivity) (hab i).symm
    have := response_normalization hab ht
    have h₂ := mul_pos hB (weight_total_pos ht')
    rw [this] at h₂
    exact pos_of_mul_pos_right h₂ Real.pi_pos.le
  let w := fun d => Nat.sqrt d
  let N := fun d : ℕ => ((d:ℝ)+w d) * K d / l
  let Δ := fun d : ℕ => l / K d
  have hcast : Tendsto (fun d : ℕ => (d:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hKt : Tendsto (fun d => (K d:ℝ)) atTop atTop := by
    apply (hk.pos_mul_atTop hr hcast).congr'
    filter_upwards [eventually_gt_atTop 0] with d hd
    field_simp
  have hwt : Tendsto w atTop atTop :=
    tendsto_atTop_atTop.mpr fun m => ⟨m*m,fun d hd => Nat.le_sqrt.mpr hd⟩
  have hw0 : Tendsto (fun d => (w d:ℝ)/d) atTop (𝓝 0) := by
    have hh : Tendsto (fun d => 1/(w d:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (hcast.comp hwt)
    apply squeeze_zero' (Eventually.of_forall fun d => by positivity) _ hh
    filter_upwards [eventually_gt_atTop 0,hwt.eventually (eventually_gt_atTop 0)] with d hd hd'
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact_mod_cast Nat.sqrt_le d
  have hN : Tendsto N atTop atTop := by
    apply Tendsto.atTop_div_const hl
    exact (tendsto_atTop_mono (fun d => le_add_of_nonneg_right (Nat.cast_nonneg _)) hcast).atTop_mul_atTop₀ hKt
  have hΔ0 : Tendsto Δ atTop (𝓝 0) := tendsto_const_nhds.div_atTop hKt
  have hKp : ∀ᶠ d in atTop, 0 < K d := by
    filter_upwards [hKt.eventually (eventually_gt_atTop 0)] with d hd
    exact_mod_cast hd
  have hΔN : ∀ᶠ d in atTop, 0 < Δ d ∧ 0 < N d ∧ Δ d * N d = (d:ℝ)+w d := by
    filter_upwards [hKp,eventually_gt_atTop 0] with d hd hd'
    have : (0:ℝ) < K d := by exact_mod_cast hd
    have : (0:ℝ) < d := by exact_mod_cast hd'
    refine ⟨by unfold Δ; positivity,by unfold N; positivity,?_⟩
    unfold Δ N
    have := hl.ne'
    change l ≠ 0 at this
    field_simp
  choose j hj hmax using fun d => window_max
    (fun i => Real.sqrt (N d) * |phaseCoefficient (response a b) (N d) i|) d (w d)
  let v := fun d (x : ℝ) => Real.sqrt (N d) *
    |phaseCoefficient (response a b) (N d) (j d ⌊x/Δ d⌋)|
  have hv0 (d : ℕ) (x : ℝ) : 0 ≤ v d x := by unfold v; positivity
  have hpoint : ∀ᵐ x ∂volume.restrict E, ∀ r < (M a b) x, ∀ᶠ d in atTop, r < v d x := by
    have hsub := ae_mono (Measure.restrict_mono he le_rfl) irrational_angles
    filter_upwards [hsub,ae_restrict_mem hm] with x hi hx
    intro r hr
    apply window_envelope (response a b) (he hx) hi (N := N)
      (j := fun d => ⌊x/Δ d⌋ * ((d:ℤ)+w d)) (m := w) (hΔN.mono fun _ h => h.2.1) hN ?_ hwt ?_ hr
    · have hh : Tendsto (fun d => (⌊x/Δ d⌋:ℝ) * Δ d) atTop (𝓝 x) := by
        have h₁ : Tendsto (fun d => x - Δ d) atTop (𝓝 x) := by simpa using hΔ0.const_sub x
        apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ tendsto_const_nhds
        · filter_upwards [hΔN] with d hd
          have := mul_le_mul_of_nonneg_right (Int.sub_one_lt_floor (x/Δ d)).le hd.1.le
          rwa [sub_mul,div_mul_cancel₀ _ hd.1.ne',one_mul] at this
        · filter_upwards [hΔN] with d hd
          have := mul_le_mul_of_nonneg_right (Int.floor_le (x/Δ d)) hd.1.le
          rwa [div_mul_cancel₀ _ hd.1.ne'] at this
      apply hh.congr'
      filter_upwards [hΔN] with d hd
      push_cast
      rw [eq_div_iff hd.2.1.ne',mul_assoc,hd.2.2]
    · intro d i hi
      exact hmax d _ i hi
  have hMint : IntegrableOn (M a b) E := by
    have h₁ : IntegrableOn (fun x => Real.sqrt (2*H) *
        Real.sqrt (weight t x / ∫ z in I₀, weight t z)) I₀ := by
      simp_rw [Real.sqrt_div' _ (weight_total_pos ht').le]
      exact ((root_integrable ht').div_const _).const_mul _
    exact (h₁.congr_fun (fun x hx => (envelope_eq hab ht hx).symm) measurableSet_Ioo).mono_set he
  have hvm (d : ℕ) : Measurable (v d) := by
    have hg : Measurable (fun i : ℤ => Real.sqrt (N d) *
      |phaseCoefficient (response a b) (N d) (j d i)|) := measurable_from_top
    exact hg.comp (Int.measurable_floor.comp (measurable_id.div_const _))
  have hfin : volume E ≠ ⊤ := ((measure_mono he).trans_lt (by simp)).ne
  have hvi (d : ℕ) : IntegrableOn (v d) E := by
    obtain ⟨C,hC⟩ := phase_coefficient_bound (response a b) (N d)
    apply Integrable.mono' (g := fun _ => Real.sqrt (N d) * C) (integrableOn_const hfin)
      (hvm d).aestronglyMeasurable
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (hv0 d x)]
    exact mul_le_mul_of_nonneg_left (hC _) (Real.sqrt_nonneg _)
  have hlim : Tendsto (fun d => ∫ x in E, min (v d x) ((M a b) x)) atTop
      (𝓝 (∫ x in E, (M a b) x)) := by
    apply tendsto_integral_of_dominated_convergence (M a b)
    · exact fun d => (hvm d).aestronglyMeasurable.inf hMint.aestronglyMeasurable
    · exact hMint
    · intro d
      refine Eventually.of_forall fun x => ?_
      rw [Real.norm_eq_abs,abs_of_nonneg (le_min (hv0 d x) (Real.sqrt_nonneg _))]
      exact min_le_right _ _
    · filter_upwards [hpoint] with x hx
      apply tendsto_order.mpr
      refine ⟨fun r hr => (hx r hr).mono fun d hd => lt_min hd hr,fun r hr =>
        Eventually.of_forall fun d => (min_le_right _ _).trans_lt hr⟩
  have hIM : (∫ x in E, (M a b) x) = Real.sqrt (2*H) *
      ∫ x in E, Real.sqrt (weight t x / ∫ z in I₀, weight t z) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun hm fun x hx => envelope_eq hab ht (he hx)
  have hden : Tendsto (fun d => (Δ d^2 * N d) * H) atTop (𝓝 (l/ρ*H)) := by
    have h₁ : Tendsto (fun d : ℕ => l * (1+(w d:ℝ)/d) / ((K d:ℝ)/d)) atTop
        (𝓝 (l*(1+0)/ρ)) := ((hw0.const_add 1).const_mul l).div hk hr.ne'
    rw [add_zero,mul_one] at h₁
    apply (h₁.congr' _).mul_const H
    filter_upwards [hΔN,hKp,eventually_gt_atTop 0] with d hd hd' hd''
    have : (K d:ℝ) ≠ 0 := by exact_mod_cast hd'.ne'
    have : (d:ℝ) ≠ 0 := by exact_mod_cast hd''.ne'
    rw [pow_two,mul_assoc,hd.2.2]
    unfold Δ
    field_simp
  have hq := (hlim.pow 2).div hden (by positivity)
  have hval : (∫ x in E, (M a b) x)^2 / (l/ρ*H) =
      2 * ρ * overlap (fun x => ∏ i, (1 + t i * x)) E := by
    rw [hIM,mul_pow,Real.sq_sqrt (by positivity)]
    unfold overlap
    change _ = 2 * ρ * ((∫ x in E, Real.sqrt (weight t x / ∫ z in I₀, weight t z))^2 / l)
    have := hl.ne'
    change l ≠ 0 at this
    field_simp
  rw [hval] at hq
  filter_upwards [hq.eventually_const_lt hr',hΔN,hKp,eventually_gt_atTop 0] with d hd h₁ h₂ h₃
  apply hd.trans_le
  have hK : (0:ℝ) < K d := by exact_mod_cast h₂
  apply le_trans _ (window_gain hm he h₃ h₁.1 (by
    change l ≤ K d * (l / K d)
    rw [mul_div_cancel₀ _ hK.ne']) a b h₁.2.1 (hj d))
  apply div_le_div_of_nonneg_right _ (by have := h₁.2.1; positivity)
  apply pow_le_pow_left₀ (integral_nonneg fun x => le_min (hv0 d x) (Real.sqrt_nonneg _))
  exact integral_mono_of_nonneg (Eventually.of_forall fun x => le_min (hv0 d x)
    (Real.sqrt_nonneg _)) (hvi d) (Eventually.of_forall fun x => min_le_left _ _)

/-- Real attainment for every finite product and hence for the supremum. -/
theorem real_lower {K : ℕ → ℕ} {ρ : ℝ} (hr : 0 < ρ)
    (hk : Tendsto (fun d => (K d : ℝ) / d) atTop (𝓝 ρ))
    {r : ℝ} (hr' : r < ρ / gamma) :
    ∀ᶠ d in atTop, r < gain Set.univ d (K d) := by
  have hg : ρ / gamma = 2 * ρ * sSup (allValues Set.univ) := by
    rw [density_reduction,gamma,div_inv_eq_mul]
    ring
  have hs : r / (2*ρ) < sSup (allValues Set.univ) := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hne : (allValues Set.univ).Nonempty := by
    obtain ⟨v,hv,_⟩ := allValues_maximum 0
    obtain ⟨m,t,E,_,h⟩ := hv
    exact ⟨v,m,t,E,trivial,h⟩
  obtain ⟨v,hv,hrv⟩ := exists_lt_of_lt_csSup hne hs
  rw [borel_values] at hv
  obtain ⟨m,t,E,_,ht,hm,he,hl,rfl⟩ := hv
  choose a b hab h using fun i => realize_tilt (ht i)
  apply real_window_lower hr hk hab (fun i => (h i).symm) ht hm he hl
  rw [div_lt_iff₀ (by positivity)] at hrv
  linarith

end SharpImpulseThresholdRealTwoTapConvolution
