/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.LargePhase
public import SharpImpulseThresholdRealTwoTapConvolution.PhaseLimit
public import SharpImpulseThresholdRealTwoTapConvolution.SampleLimit
public import SharpImpulseThresholdRealTwoTapConvolution.ProfileLimit
public import SharpImpulseThresholdRealTwoTapConvolution.InteriorLimit
public import SharpImpulseThresholdRealTwoTapConvolution.PeakData
public import SharpImpulseThresholdRealTwoTapConvolution.EndpointLimit
public import SharpImpulseThresholdRealTwoTapConvolution.Constants

/-!
# The limiting upper bound on strict wins of real chains
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset
open scoped Real

open Complex (I)
local notation "E" x:arg => Complex.exp (((x:ℝ):ℂ)*I)

/-- Section 7 along a sequence of normalized waves with bounded phase variation. -/
theorem bounded_phase {k d n : ℕ → ℕ} {ρ B₀ Λ u : ℝ} {t : ∀ i, Fin (n i) → ℝ}
    {p : ℕ → ℝ[X]} {y δ h A M B : ℕ → ℝ} {S : ℕ → Finset ℕ}
    (hr : 0 < ρ) (hd : Tendsto d atTop atTop) (hd0 : ∀ i, 0 < d i)
    (hk : Tendsto (fun i => (k i:ℝ)/d i) atTop (𝓝 ρ))
    (w : ∀ i, Wave (p i) (t i) (y i) (δ i) (h i) (A i) (M i) (B i))
    (hs : ∀ i, sites (n i) (d i) (k i) (S i))
    (hw : ∀ i, (k i:ℝ)*d i*h i ≤ B₀) (hΛ : ∀ i, |M i*δ i*h i| ≤ Λ)
    (hu : ρ/tau < u) (hwin : ∀ i, u < (∑ j ∈ S i, |(p i).coeff j|)^2) : False := by
  have hh (i : ℕ) : 0 < h i := (w i).scales.2.1
  have hi := force_interior hr hd hk hh hw (fun i => (w i).angle)
    (v := fun i => ∑ j ∈ S i, |(p i).coeff j|)
    (fun i => ⟨sum_nonneg fun _ _ => abs_nonneg _,
      peak_endpoint (w i).degree (w i).energy (w i).angle (hh i) (w i).top_le (w i).tail
        (hs i) (hd0 i)⟩) hu hwin
  let U := fun i => ∑ j, (t i j * δ i / (1 + t i j * Real.cos (y i)))^2
  let N := fun i => Real.sqrt (h i) * ‖circleValue (p i) (y i)‖
  let R := Real.sqrt (2 * Real.exp 1 * π)
  let Z := fun i => amplitude (p i) (A i) (M i) (y i)/
      (‖amplitude (p i) (A i) (M i) (y i)‖:ℂ) *
        E (M i*(Real.sin (y i)-Real.cos (y i)*y i))
  have hN (i : ℕ) : N i ≤ R := by
    apply le_of_sq_le_sq _ (by positivity)
    dsimp only [N]
    rw [mul_pow,Real.sq_sqrt (hh i).le,Real.sq_sqrt (by positivity)]
    exact (w i).top_le
  have hZ (i : ℕ) : ‖Z i‖ = 1 := by
    have h₁ : ‖amplitude (p i) (A i) (M i) (y i)‖ ≠ 0 := by
      rw [amplitude_norm]
      exact (w i).top_pos.ne'
    dsimp only [Z]
    rw [norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,norm_div,Complex.norm_real,norm_norm,
      div_self h₁]
  have hmem (i : ℕ) : ((U i,N i),(M i*δ i*h i,Z i)) ∈ (Set.Icc (0:ℝ) 36 ×ˢ Set.Icc (0:ℝ) R) ×ˢ
      (Set.Icc (-Λ) Λ ×ˢ Metric.closedBall (0:ℂ) 1) := by
    refine ⟨⟨⟨by dsimp only [U]; positivity,(w i).spread⟩,by dsimp only [N]; positivity,hN i⟩,
      abs_le.mp (hΛ i),?_⟩
    rw [mem_closedBall_zero_iff]
    exact (hZ i).le
  obtain ⟨⟨⟨q,m⟩,⟨μ,ζ⟩⟩,_,φ,hφ,hlim⟩ := ((isCompact_Icc.prod isCompact_Icc).prod
    (isCompact_Icc.prod (isCompact_closedBall (0:ℂ) 1))).tendsto_subseq
    (x := fun i => ((U i,N i),(M i*δ i*h i,Z i))) hmem
  have hφ' := hφ.tendsto_atTop
  have hlU := hlim.fst_nhds.fst_nhds
  have hlN := hlim.fst_nhds.snd_nhds
  have hlμ := hlim.snd_nhds.fst_nhds
  have hlZ := hlim.snd_nhds.snd_nhds
  have hζ : ‖ζ‖ = 1 := tendsto_nhds_unique hlZ.norm
    (tendsto_const_nhds.congr fun i => (hZ (φ i)).symm)
  have hl := interior_limit (n := n ∘ φ) (t := fun i => t (φ i)) (y := y ∘ φ)
    (δ := δ ∘ φ) (h := h ∘ φ) (b := q) (fun _ => (w _).angle) (fun _ => (w _).width_pos)
    (fun _ => (w _).scale) (fun _ => (w _).tilt) (fun _ => (w _).peak) (hi.comp hφ') hlU
  have hpt := fun v => profile_point (n := n ∘ φ) (t := fun i => t (φ i)) (B := B ∘ φ)
    (p := p ∘ φ) (y := y ∘ φ) (h := h ∘ φ) (m := m)
    (fun _ => hh _) (hi.comp hφ') (fun _ => (w _).angle) (fun _ => (w _).spectrum)
    (fun _ => (w _).top_pos) hlN (hl v)
  let F := fun i => phaseProfile (p (φ i)) (y (φ i)) (h (φ i))
    (A (φ i)+M (φ i)*Real.cos (y (φ i)))
  let b : ℂ := ((q/4:ℝ):ℂ)+((μ/2:ℝ):ℂ)*I
  let G := fun v : ℝ => ζ * (m * Complex.exp (-b * v^2))
  have hFG (v : ℝ) : Tendsto (fun i => F i v) atTop (𝓝 (G v)) := by
    apply chirp_point (n := n ∘ φ) (t := fun i => t (φ i)) (B := B ∘ φ)
      (p := p ∘ φ) (y := y ∘ φ) (h := h ∘ φ) (δ := δ ∘ φ) (A := A ∘ φ) (M := M ∘ φ)
      (fun _ => w _) (hi.comp hφ') hlμ hlZ
    simp only [phase_profile_norm]
    exact hpt v
  have hbre : b.re = q/4 := by simp [b]
  have hGn (v : ℝ) : ‖G v‖^2 = (m * Real.exp (-b.re * v^2))^2 := by
    dsimp only [G]
    rw [norm_mul,hζ,one_mul,norm_mul,Complex.norm_real,Complex.norm_exp,mul_pow,mul_pow,
      Real.norm_eq_abs,sq_abs]
    congr 4
    rw [← Complex.ofReal_pow,Complex.re_mul_ofReal,Complex.neg_re]
  obtain ⟨hE,hF,hG,hL⟩ := complex_dct (F := F) (G := G) (M := R)
    (Real.sqrt_nonneg _) (fun _ => phase_profile_measurable _ _ _ _)
    (by dsimp only [G]; fun_prop) (fun i v => by
      have := profile_bound (hh (φ i)) (hN (φ i)) (w (φ i)).tail v
      dsimp only [F]
      rw [phase_profile_norm]
      exact (le_abs_self _).trans this) hFG (fun i => by
      dsimp only [F]
      simp_rw [phase_profile_norm]
      exact profile_energy (w (φ i)).degree (w (φ i)).energy _ (hh _))
  simp_rw [hGn] at hE
  obtain ⟨r,hr',hmodel⟩ := chirp_gaussian hζ hE
  have hdh := endpoint_scale_limit hr (hd.comp hφ') (hk.comp hφ') (B := B₀) (h := h ∘ φ)
    (Eventually.of_forall fun i => ⟨(hh _).le,hw _⟩)
  have hlim' := (hL.div_const π).add
    (hdh.const_mul (Real.sqrt (2*r) * (2*Real.sqrt (Real.sqrt (2/π))) * r))
  rw [zero_div,mul_zero,add_zero] at hlim'
  obtain ⟨i,hi'⟩ := (sample_limit hr (hd.comp hφ') (hk.comp hφ') (fun _ => hh _)
    (fun _ => hw _) hlim' hu).exists
  apply (hwin (φ i)).not_ge
  apply le_trans _ hi'.le
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _)
    (chirp_samples (hs (φ i)) (hd0 (φ i)) (w (φ i)).degree (hh (φ i)) hr' (hF i) hG hmodel) 2

/-- The real case of (18): the limiting ceiling for strict wins is the count per gap divided
by the critical constant. -/
theorem real_upper {K : ℕ → ℕ} {ρ : ℝ}
    (hr : 0 < ρ) (hk : Tendsto (fun d => (K d:ℝ)/d) atTop (𝓝 ρ))
    (u : ℝ) (hu : ρ/gamma < u) :
    ∀ᶠ d in atTop, ∀ (L : ℕ) (a b : Fin L → ℝ) (S : Finset ℕ),
      1 ≤ L → (∀ i, a i ∈ Set.univ ∧ b i ∈ Set.univ) → sites L d (K d) S →
      (∑ j ∈ range (L + 1), (response a b).coeff j ^ 2) <
        (∑ j ∈ S, |(response a b).coeff j|) ^ 2 →
      (∑ j ∈ S, |(response a b).coeff j|) ^ 2 ≤
        u * (∑ j ∈ range (L + 1), (response a b).coeff j ^ 2) := by
  have hg : 0 < gamma := by linarith [gamma_lower]
  have hu0 : 0 < u := (by positivity : 0 < ρ/gamma).trans hu
  have hut : ρ/tau < u := by
    apply lt_of_le_of_lt _ hu
    apply div_le_div_of_nonneg_left hr.le hg
    linarith [gamma_upper,tau_bounds.1]
  have hroot : Real.sqrt (ρ/gamma) < Real.sqrt u := Real.sqrt_lt_sqrt (by positivity) hu
  obtain ⟨Λ,hΛ⟩ := large_phase hr hk (sub_pos.mpr hroot)
  obtain ⟨c,hc,hwide⟩ := wide_win (ρ+1)
  by_contra! hbad
  obtain ⟨d,hds,hbad'⟩ := extraction_of_frequently_atTop
    (hbad.and_eventually (hΛ.and ((eventually_ge_atTop 12).and
      (hk.eventually_lt_const (show ρ < ρ+1 by linarith)))))
  have hd := hds.tendsto_atTop
  choose n a b S _ _ hs hw hw' using fun i => (hbad' i).1
  choose p t y δ h A M B w hH hn using fun i => win_wave (hs i) (hw i)
  have hwin (i : ℕ) : u < (∑ j ∈ S i, |(p i).coeff j|)^2 := normalized_sum (hw' i) (hn i)
  have hh (i : ℕ) : 0 < h i := (w i).scales.2.1
  have hvar (i : ℕ) : |M i| * δ i*h i ≤ Λ := by
    by_contra! hlarge
    have h₁ := (hbad' i).2.1 (hs i) (hw i) (w i) (hH i) (hn i) hlarge.le
    rw [add_sub_cancel] at h₁
    have h₂ := pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) h₁ 2
    rw [Real.sq_sqrt hu0.le] at h₂
    exact (hwin i).not_ge h₂
  have hd0 (i : ℕ) : (0:ℝ) < d i := by
    have := (hbad' i).2.2.1
    exact_mod_cast (by omega : 0 < d i)
  apply bounded_phase (k := K ∘ d) (Λ := Λ) (B₀ := (ρ+1)*((1+Λ)/c)) hr hd
    (fun i => by exact_mod_cast hd0 i) (hk.comp hd) w hs ?_ ?_ hut hwin
  · intro i
    have h₁ := hwide (hbad' i).2.2.1 (hs i) (hbad' i).2.2.2.le (hw i) (w i) (hH i) (hn i)
    rw [le_div_iff₀ (hh i)] at h₁
    have h₂ : (d i:ℝ)^2*h i ≤ (1+Λ)/c := by
      rw [le_div_iff₀ hc]
      linarith [hvar i]
    have h₃ : (K (d i):ℝ) ≤ (ρ+1)*d i := ((div_lt_iff₀ (hd0 i)).mp (hbad' i).2.2.2).le
    calc _ ≤ ((ρ+1)*d i)*d i*h i := by
          have := (hh i).le
          have := (hd0 i).le
          dsimp only [Function.comp_apply]
          gcongr
      _ = (ρ+1)*((d i:ℝ)^2*h i) := by ring
      _ ≤ _ := by gcongr
  · intro i
    rw [abs_mul,abs_mul,abs_of_pos (hh i),abs_of_pos (w i).width_pos]
    exact hvar i

end SharpImpulseThresholdRealTwoTapConvolution
