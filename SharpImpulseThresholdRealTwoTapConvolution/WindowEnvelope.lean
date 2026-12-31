/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.WindowPhase
public import SharpImpulseThresholdRealTwoTapConvolution.WaveWindow

/-!
# The envelope of the windowed coefficients and its uniform error
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset
open scoped Real

open Complex (I)
open scoped ComplexConjugate
local notation "E" x:arg => Complex.exp (((x:ℝ):ℂ)*I)

/-- The limiting size of the coefficients of a windowed amplitude in the cosine coordinate. -/
def windowEnvelope (g : ℝ → ℂ) (x : ℝ) : ℝ :=
  ‖g (Real.arccos x)‖ / Real.sqrt (π * Real.sqrt (1-x^2))

variable {g g' : ℝ → ℂ} {a b h s q : ℝ}

theorem window_envelope_deriv {θ : ℝ} (hg : HasDerivAt g (g' θ) θ) (h : 0 < Real.sin θ) :
    HasDerivAt (fun u => g u * (((Real.sqrt (π*Real.sin u))⁻¹ : ℝ):ℂ))
      (g' θ * (((Real.sqrt (π*Real.sin θ))⁻¹ : ℝ):ℂ) + g θ *
        ((-(π*Real.cos θ/(2*Real.sqrt (π*Real.sin θ)))/(Real.sqrt (π*Real.sin θ))^2 : ℝ):ℂ)) θ := by
  have hp : 0 < π*Real.sin θ := by positivity
  have h₁ := ((((Real.hasDerivAt_sin θ).const_mul π).sqrt hp.ne').fun_inv
    (Real.sqrt_pos.mpr hp).ne').ofReal_comp
  exact hg.mul h₁

theorem Window.envelope_lipschitz (w : Window g g' a b h s q) (x y : ℝ) :
    windowEnvelope g x - windowEnvelope g y ≤ 2*q^4/(h*s*Real.sqrt (h*s)) * |x-y| := by
  have hh := w.pos
  have hs : 0 < s := hh.trans_le w.scale_le
  have hq : 0 < q := zero_lt_one.trans_le w.one_le
  obtain ⟨ha,hb⟩ := w.inside
  let K := fun u : ℝ => g u * (((Real.sqrt (π*Real.sin u))⁻¹ : ℝ):ℂ)
  let G := fun x => K (Real.arccos x)
  have hG (x : ℝ) : windowEnvelope g x = ‖G x‖ := by
    unfold windowEnvelope G K
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity),Real.sin_arccos,
      div_eq_mul_inv]
  have hd (x : ℝ) : ∃ G', HasDerivAt G G' x ∧ ‖G'‖ ≤ 2*q^4/(h*s*Real.sqrt (h*s)) := by
    by_cases hx : Real.arccos x ∈ Set.Icc a b
    · let θ := Real.arccos x
      have hθ : 0 < Real.sin θ := by
        apply Real.sin_pos_of_pos_of_lt_pi (ha.trans_le hx.1) (hx.2.trans_lt hb)
      have hx₁ : x ≠ 1 := by
        rintro rfl
        rw [Real.arccos_one] at hx
        linarith [hx.1]
      have hx₂ : x ≠ -1 := by
        rintro rfl
        rw [Real.arccos_neg_one] at hx
        linarith [hx.2]
      have hK := window_envelope_deriv (w.deriv θ) hθ
      have hc := hK.scomp x (Real.hasDerivAt_arccos hx₂ hx₁)
      refine ⟨_,hc,?_⟩
      rw [← Real.sin_arccos]
      change ‖(-(1/Real.sin θ)) • (g' θ * (((Real.sqrt (π*Real.sin θ))⁻¹ : ℝ):ℂ) + g θ *
        ((-(π*Real.cos θ/(2*Real.sqrt (π*Real.sin θ)))/(Real.sqrt (π*Real.sin θ))^2 : ℝ):ℂ))‖ ≤ _
      have hsθ : 1/Real.sin θ ≤ q/s := by
        rw [div_le_div_iff₀ hθ hs,one_mul]
        exact (w.sine θ hx).1
      have hroot : (Real.sqrt (π*Real.sin θ))⁻¹ ≤ q/Real.sqrt s := by
        have h₁ : Real.sqrt s ≤ q*Real.sqrt (π*Real.sin θ) := by
          apply Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
          rw [mul_pow,Real.sq_sqrt (by positivity)]
          calc _ ≤ q*Real.sin θ := (w.sine θ hx).1
            _ ≤ q^2*(1*Real.sin θ) := by
              rw [one_mul]
              have := le_self_pow₀ w.one_le (n := 2) (by norm_num)
              gcongr
            _ ≤ _ := by
              have := Real.pi_gt_three
              gcongr
              linarith
        rw [inv_eq_one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
        exact h₁
      have hr : 0 < Real.sqrt (π*Real.sin θ) := by positivity
      have hvb : |-(π*Real.cos θ/(2*Real.sqrt (π*Real.sin θ)))/(Real.sqrt (π*Real.sin θ))^2| ≤
          q/s*(q/Real.sqrt s) := by
        rw [abs_div,abs_neg,abs_div,abs_mul,abs_of_pos Real.pi_pos,
          abs_of_pos (by positivity : 0 < 2*Real.sqrt (π*Real.sin θ)),
          abs_of_pos (by positivity : 0 < Real.sqrt (π*Real.sin θ)^2)]
        have h₂ : π*|Real.cos θ|/(2*Real.sqrt (π*Real.sin θ))/(Real.sqrt (π*Real.sin θ))^2 =
            (|Real.cos θ|/2)*(1/Real.sin θ*(Real.sqrt (π*Real.sin θ))⁻¹) := by
          rw [Real.sq_sqrt (by positivity)]
          field_simp
        rw [h₂]
        have h₃ : |Real.cos θ|/2 ≤ 1 := by linarith [Real.abs_cos_le_one θ]
        calc _ ≤ 1*(1/Real.sin θ*(Real.sqrt (π*Real.sin θ))⁻¹) := by gcongr
          _ ≤ _ := by rw [one_mul]; gcongr
      rw [norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos (by positivity)]
      have hsh : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
      have hss : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
      calc _ ≤ q/s*(q/(h*Real.sqrt h)*(q/Real.sqrt s) + q/Real.sqrt h*(q/s*(q/Real.sqrt s))) := by
            apply mul_le_mul hsθ _ (norm_nonneg _) (by positivity)
            apply (norm_add_le _ _).trans
            rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
              Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]
            exact add_le_add
              (mul_le_mul (w.slope θ) hroot (by positivity) (by positivity))
              (mul_le_mul (w.bound θ) hvb (abs_nonneg _) (by positivity))
        _ ≤ q/s*(q/(h*Real.sqrt h)*(q^2/Real.sqrt s) + q/Real.sqrt h*(q/h*(q/Real.sqrt s))) := by
            have := le_self_pow₀ w.one_le (n := 2) (by norm_num)
            have := w.scale_le
            gcongr
        _ = _ := by
            rw [Real.sqrt_mul hh.le]
            field_simp
            ring
    · refine ⟨0,?_,by rw [norm_zero]; positivity⟩
      have he : G =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [Real.continuous_arccos.continuousAt.preimage_mem_nhds
          (isClosed_Icc.isOpen_compl.mem_nhds hx)] with z hz
        unfold G K
        rw [(w.outside hz).1,zero_mul]
      exact (hasDerivAt_const x (0:ℂ)).congr_of_eventuallyEq he
  choose G' hG' hb' using hd
  have h₁ := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (hG' z).hasDerivWithinAt) (fun z _ => hb' z) (Set.mem_univ y) (Set.mem_univ x)
  rw [hG,hG]
  exact (norm_sub_norm_le _ _).trans h₁

theorem Window.envelope_continuous (w : Window g g' a b h s q) :
    Continuous (windowEnvelope g) := by
  apply (LipschitzWith.of_le_add_mul (Real.toNNReal (2*q^4/(h*s*Real.sqrt (h*s)))) ?_).continuous
  intro x y
  have hh := w.pos
  have hs : 0 < s := hh.trans_le w.scale_le
  rw [Real.coe_toNNReal _ (by positivity),Real.dist_eq]
  linarith [w.envelope_lipschitz x y]

theorem Window.envelope_outside (w : Window g g' a b h s q) {x : ℝ}
    (hx : x ∉ Set.Ioo (-1:ℝ) 1) : windowEnvelope g x = 0 := by
  obtain ⟨ha,hb⟩ := w.inside
  unfold windowEnvelope
  rw [w.zero,norm_zero,zero_div]
  rw [Set.mem_Ioo,not_and_or,not_lt,not_lt] at hx
  rcases hx with hx|hx
  · right
    rw [Real.arccos_of_le_neg_one hx]
    exact hb.le
  · left
    rw [Real.arccos_of_one_le hx]
    exact ha.le

/-- The spectrum of a normalized wave as a multiple of its weight. -/
theorem Wave.total {n : ℕ} {p : ℝ[X]} {t : Fin n → ℝ} {y δ h A M B : ℝ}
    (w : Wave p t y δ h A M B) :
    B * (∫ x in Set.Ioo (-1:ℝ) 1, weight t x) = π := by
  have h₁ := half_energy w.degree
  rw [w.energy,mul_one] at h₁
  rw [← h₁,← integral_const_mul]
  simp_rw [Complex.normSq_eq_norm_sq,w.spectrum]
  rw [arcsine_substitution (fun x => B * ∏ i, (1 + t i * x))]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x _
  simp only [weight]
  ring

theorem Wave.envelope_le {n : ℕ} {p : ℝ[X]} {t : Fin n → ℝ} {y δ h A M B : ℝ}
    (w : Wave p t y δ h A M B) (hg : ∀ x, ‖g x‖ ≤ ‖circleValue p x‖) {x : ℝ}
    (hx : x ∈ Set.Ioo (-1:ℝ) 1) :
    windowEnvelope g x ≤ Real.sqrt (weight t x / ∫ z in Set.Ioo (-1:ℝ) 1, weight t z) := by
  have hZ := weight_total_pos w.tilt
  have hr : 0 < Real.sqrt (1-x^2) := Real.sqrt_pos.mpr (by nlinarith [hx.1,hx.2])
  unfold windowEnvelope
  apply Real.le_sqrt_of_sq_le
  rw [div_pow,Real.sq_sqrt (by positivity)]
  calc _ ≤ ‖circleValue p (Real.arccos x)‖^2/(π*Real.sqrt (1-x^2)) := by
        gcongr
        exact hg _
    _ = _ := by
        rw [w.spectrum,Real.cos_arccos hx.1.le hx.2.le,← w.total]
        have hB := w.level
        have he : weight t x = (∏ i, (1 + t i * x))/Real.sqrt (1-x^2) := rfl
        rw [he]
        generalize (∏ i, (1 + t i * x)) = F
        generalize (∫ z in Set.Ioo (-1:ℝ) 1, weight t z) = Z at hZ ⊢
        field_simp

/-- Section 6, uniformly over all windows of fixed quality: the phase integral divided by `π`
is at most the leading term plus a small multiple of its natural size. -/
theorem phase_uniform (q : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ Λ : ℝ, 1 ≤ Λ ∧
    ∀ {g g' : ℝ → ℂ} {a b h s N c : ℝ}, Window g g' a b h s q → 0 < N → Λ ≤ N*s*h^2 →
      ‖∫ x in (0:ℝ)..π, g x * E (N*Real.sin x - c*x)‖/π ≤
        Real.sqrt (2/N) * windowEnvelope g (c/N) + ε/Real.sqrt (N*(h*s)) := by
  let Λ₁ := (|q| + 4*|q|^3)^6/ε^6 + 1
  have hΛ₁ : 1 ≤ Λ₁ := le_add_of_nonneg_left (by positivity)
  have hscale {h s N : ℝ} (hh : 0 < h) (hs : 0 < s) (hN : 0 < N) :
      Real.sqrt (N*(h*s))*Real.sqrt h = Real.sqrt (N*s*h^2) := by
    rw [← Real.sqrt_mul (by positivity)]
    ring_nf
  have hmiss {g g' : ℝ → ℂ} {a b h s N c : ℝ} (w : Window g g' a b h s q) (hN : 0 < N)
      (hΛ : Λ₁ ≤ N*s*h^2) (hm : ∀ x ∈ Set.Icc a b, N*Real.cos x ≠ c) :
      ‖∫ x in (0:ℝ)..π, g x * E (N*Real.sin x - c*x)‖/π ≤
        Real.sqrt (2/N) * windowEnvelope g (c/N) + ε/Real.sqrt (N*(h*s)) := by
    have hh := w.pos
    have hs : 0 < s := hh.trans_le w.scale_le
    have hq : 0 < q := zero_lt_one.trans_le w.one_le
    let Y := N*s*h^2
    have hY : 0 < Y := by positivity
    let η := Y^(-(1/3):ℝ)
    have hη : 0 < η := Real.rpow_pos_of_pos hY _
    have h₁ := w.missed hN hm hη
    have he : 0 ≤ windowEnvelope g (c/N) := by unfold windowEnvelope; positivity
    apply le_trans _ (le_add_of_nonneg_left (by positivity))
    rw [le_div_iff₀ (by positivity)]
    have h₂ : Real.sqrt Y*(q*η^2+4*q^3/(Y*η)) = (q+4*q^3)*Y^(-(1/6):ℝ) := by
      have e₁ : Real.sqrt Y*η^2 = Y^(-(1/6):ℝ) := by
        unfold η
        rw [Real.sqrt_eq_rpow,← Real.rpow_natCast,← Real.rpow_mul hY.le,← Real.rpow_add hY]
        norm_num
      have e₂ : Real.sqrt Y/(Y*η) = Y^(-(1/6):ℝ) := by
        unfold η
        rw [Real.sqrt_eq_rpow]
        nth_rw 2 [← Real.rpow_one Y]
        rw [← Real.rpow_add hY,← Real.rpow_sub hY]
        norm_num
      calc _ = q*(Real.sqrt Y*η^2)+4*q^3*(Real.sqrt Y/(Y*η)) := by ring
        _ = _ := by rw [e₁,e₂]; ring
    have h₃ : (q+4*q^3)*Y^(-(1/6):ℝ) ≤ ε := by
      rw [Real.rpow_neg hY.le,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
      have h₄ : (q+4*q^3)^6/ε^6 ≤ Y := by
        have : Λ₁ = (q+4*q^3)^6/ε^6+1 := by unfold Λ₁; rw [abs_of_pos hq]
        change Λ₁ ≤ Y at hΛ
        linarith
      rw [← div_pow] at h₄
      have h₅ := Real.rpow_le_rpow (by positivity) h₄ (by norm_num : (0:ℝ) ≤ 1/6)
      rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity)] at h₅
      norm_num at h₅
      rw [div_le_iff₀ hε] at h₅
      norm_num
      linarith
    calc _ ≤ ‖∫ x in (0:ℝ)..π, g x * E (N*Real.sin x - c*x)‖ * Real.sqrt (N*(h*s)) := by
          gcongr
          exact div_le_self (norm_nonneg _) (by linarith [Real.pi_gt_three])
      _ ≤ (Real.sqrt h * (q*η^2 + 4*q^3/(Y*η))) * Real.sqrt (N*(h*s)) := by gcongr
      _ = (Real.sqrt (N*(h*s))*Real.sqrt h)*(q*η^2 + 4*q^3/(Y*η)) := by ring
      _ = (q+4*q^3)*Y^(-(1/6):ℝ) := by rw [hscale hh hs hN]; exact h₂
      _ ≤ ε := h₃
  by_contra! hbad
  choose g g' a b h s N c w hN hΛ hlt using fun i : ℕ =>
    hbad (max Λ₁ i) (hΛ₁.trans (le_max_left _ _))
  have hcrit (i : ℕ) : ∃ x ∈ Set.Icc (a i) (b i), N i*Real.cos x = c i := by
    by_contra! hm
    exact (hlt i).not_ge (hmiss (w i) (hN i) ((le_max_left _ _).trans (hΛ i)) hm)
  choose x hx hx' using hcrit
  have hq : 0 < q := zero_lt_one.trans_le (w 0).one_le
  have hh (i : ℕ) : 0 < h i := (w i).pos
  have hs (i : ℕ) : 0 < s i := (hh i).trans_le (w i).scale_le
  have hball (i : ℕ) : (Real.sqrt (h i):ℂ) * g i (x i) ∈ Metric.closedBall (0:ℂ) q := by
    rw [mem_closedBall_zero_iff,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    apply (mul_le_mul_of_nonneg_left ((w i).bound _) (Real.sqrt_nonneg _)).trans_eq
    have := (Real.sqrt_pos.mpr (hh i)).ne'
    field_simp
  obtain ⟨z,_,φ,hφ,hz⟩ := (isCompact_closedBall (0:ℂ) q).tendsto_subseq hball
  have hl : Tendsto (fun i => N i*s i*h i^2) atTop atTop :=
    tendsto_atTop_mono (fun i => (le_max_right _ _).trans (hΛ i)) tendsto_natCast_atTop_atTop
  have hcl := critical_limit (fun i => w (φ i)) (fun i => hN (φ i)) (fun i => hx (φ i))
    (hl.comp hφ.tendsto_atTop) hz
  have hlead := (hz.norm.mul_const (Real.sqrt (2*π)))
  have hdiff := (hcl.sub hlead)
  rw [sub_self] at hdiff
  have hρ : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
  obtain ⟨i,hi⟩ := (hdiff.eventually_lt_const (show 0 < ε*π/Real.sqrt q by positivity)).exists
  apply (hlt (φ i)).not_ge
  let j := φ i
  change _ - ‖(Real.sqrt (h j):ℂ) * g j (x j)‖ * _ < _ at hi
  have hsin : 0 < Real.sin (x j) :=
    pos_of_mul_pos_right ((hs j).trans_le ((w j).sine _ (hx j)).1) hq.le
  have hsj := hs j
  have hhj := hh j
  have hNj := hN j
  let r := Real.sqrt (s j/Real.sin (x j))
  have hr : 0 < r := by positivity
  have hrq : r ≤ Real.sqrt q := by
    apply Real.sqrt_le_sqrt
    rw [div_le_iff₀ hsin]
    exact ((w j).sine _ (hx j)).1
  have hX : Real.sqrt (N j*(h j*s j)) = r*(Real.sqrt (N j*Real.sin (x j))*Real.sqrt (h j)) := by
    unfold r
    rw [← Real.sqrt_mul (by positivity),← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
  have hcN : c j/N j = Real.cos (x j) := by
    rw [← hx' j,mul_div_cancel_left₀ _ hNj.ne']
  have henv : Real.sqrt (N j*(h j*s j))*(Real.sqrt (2/N j)*windowEnvelope (g j) (c j/N j)) =
      r*(‖(Real.sqrt (h j):ℂ) * g j (x j)‖*Real.sqrt (2*π))/π := by
    have hin := (w j).inside
    have hxj := hx j
    unfold windowEnvelope
    rw [hcN,Real.arccos_cos (hin.1.le.trans hxj.1) (hxj.2.trans hin.2.le),
      ← Real.sin_sq,Real.sqrt_sq hsin.le,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _),hX]
    have e₁ : Real.sqrt (N j*Real.sin (x j))*Real.sqrt (2/N j)/Real.sqrt (π*Real.sin (x j)) =
        Real.sqrt (2*π)/π := by
      rw [← Real.sqrt_mul (by positivity),← Real.sqrt_div (by positivity)]
      rw [show Real.sqrt (2*π)/π = Real.sqrt (2*π/π^2) by
        rw [Real.sqrt_div' _ (sq_nonneg π),Real.sqrt_sq Real.pi_pos.le]]
      congr 1
      field_simp
    calc _ = r*Real.sqrt (h j)*‖g j (x j)‖*(Real.sqrt (N j*Real.sin (x j))*Real.sqrt (2/N j)/
          Real.sqrt (π*Real.sin (x j))) := by ring
      _ = _ := by rw [e₁]; ring
  have hXp : 0 < Real.sqrt (N j*(h j*s j)) := by positivity
  rw [← mul_le_mul_iff_right₀ hXp,mul_add,henv,mul_div_cancel₀ _ hXp.ne']
  have hint : ‖∫ u in (0:ℝ)..π, g j u * E (N j*Real.sin u - c j*u)‖ =
      ‖∫ u in (0:ℝ)..π, g j u * E (N j*Real.sin u - (N j*Real.cos (x j))*u)‖ := by
    rw [hx' j]
  rw [hint,hX]
  have hi' := mul_lt_mul_of_pos_left hi hr
  have h₇ : r*(ε*π/Real.sqrt q) ≤ ε*π := by
    calc _ ≤ Real.sqrt q*(ε*π/Real.sqrt q) := by gcongr
      _ = _ := by field_simp
  rw [← mul_le_mul_iff_left₀ Real.pi_pos,add_mul,div_mul_cancel₀ _ Real.pi_pos.ne']
  calc _ = r*(Real.sqrt (N j*Real.sin (x j))*Real.sqrt (h j)*
        ‖∫ u in (0:ℝ)..π, g j u * E (N j*Real.sin u - (N j*Real.cos (x j))*u)‖) := by
        rw [mul_assoc (r * _),div_mul_cancel₀ _ Real.pi_pos.ne']
        ring
    _ ≤ _ := by
        rw [mul_sub] at hi'
        exact (sub_lt_iff_lt_add'.mp (hi'.trans_le h₇)).le

/-- Estimate (15) for the real coefficients recovered from a windowed amplitude. -/
theorem coefficient_uniform (q : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ Λ : ℝ, 1 ≤ Λ ∧
    ∀ {g g' : ℝ → ℂ} {a b h s M : ℝ}, Window g g' a b h s q → Λ ≤ |M| * (h*s)*h →
      ∀ A j : ℝ, |windowCoefficient g A M j| ≤
        Real.sqrt (2/|M|) * windowEnvelope g ((j-A)/M) + ε/Real.sqrt (|M| * (h*s)) := by
  obtain ⟨Λ,hΛ,hp⟩ := phase_uniform q hε
  refine ⟨Λ,hΛ,?_⟩
  intro g g' a b h s M w hM A j
  have hh := w.pos
  have hs : 0 < s := hh.trans_le w.scale_le
  have hM0 : M ≠ 0 := by
    rintro rfl
    rw [abs_zero,zero_mul,zero_mul] at hM
    linarith
  have hM1 : Λ ≤ |M| * s*h^2 := hM.trans_eq (by ring)
  have h₀ : |windowCoefficient g A M j| ≤
      ‖∫ x in (0:ℝ)..π, g x * E (A*x + M*Real.sin x - j*x)‖/π := by
    unfold windowCoefficient
    rw [abs_div,abs_of_pos Real.pi_pos]
    exact div_le_div_of_nonneg_right (Complex.abs_re_le_norm _) Real.pi_pos.le
  apply h₀.trans
  rcases lt_or_gt_of_ne hM0 with hs'|hs'
  · have h₁ := hp w.conj (abs_pos.mpr hM0) hM1 (c := A-j)
    have h₂ : windowEnvelope (fun x => conj (g x)) ((A-j)/|M|) = windowEnvelope g ((j-A)/M) := by
      unfold windowEnvelope
      rw [Complex.norm_conj,abs_of_neg hs',div_neg,← neg_div,neg_sub]
    rw [h₂] at h₁
    apply le_trans (le_of_eq _) h₁
    congr 1
    rw [← Complex.norm_conj,← intervalIntegral.intervalIntegral_conj]
    congr 1
    apply intervalIntegral.integral_congr
    intro x _
    simp only [map_mul]
    rw [← Complex.exp_conj]
    congr 2
    simp only [map_mul,Complex.conj_ofReal,Complex.conj_I]
    rw [abs_of_neg hs']
    push_cast
    ring
  · have h₁ := hp w (abs_pos.mpr hM0) hM1 (c := j-A)
    rw [abs_of_pos hs'] at h₁ ⊢
    apply le_trans (le_of_eq _) h₁
    congr 2
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only
    congr 3
    ring_nf

end SharpImpulseThresholdRealTwoTapConvolution
