/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.StationaryLimit
public import SharpImpulseThresholdRealTwoTapConvolution.FixedAmplitude
public import SharpImpulseThresholdRealTwoTapConvolution.WindowChoice
public import SharpImpulseThresholdRealTwoTapConvolution.DenseOffsets

/-!
# Limits of the modulated coefficients in windows of integer sites
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset
open scoped Real

open Complex (I)
local notation "E" x:arg => Complex.exp (((x:ℝ):ℂ)*I)
local notation "Q" x:arg => (-(x:ℝ)^2/2)
local notation "P" N:arg y:arg x:arg => (N*Real.sin x - (N*Real.cos y)*x)
local notation "J" => Set.Icc (0:ℝ) π

/-- Stationary phase for a fixed polynomial and a fixed integer offset, as in (19), before
taking real parts. -/
theorem fixed_phase_limit (p : ℝ[X]) (l : ℕ) {w : ℂ}
    (hw : ∀ R : ℝ, 0 < R → ‖w - ∫ x in -R..R, E (Q x)‖ ≤ 4/R)
    {N y : ℕ → ℝ} {y₀ : ℝ} (hn : ∀ i, 0 < N i) (hn' : Tendsto N atTop atTop)
    (hy : ∀ i, y i ∈ Set.Ioo 0 π) (hy₀ : y₀ ∈ Set.Ioo 0 π) (hl : Tendsto y atTop (𝓝 y₀)) :
    Tendsto (fun i => E (-P (N i) (y i) (y i)) * (Real.sqrt (N i * Real.sin (y i)) : ℂ) *
        ∫ x in (0:ℝ)..π, (circleValue p x * E (-(l:ℝ)*x)) * E (P (N i) (y i) x))
      atTop (𝓝 ((circleValue p y₀ * E (-(l:ℝ)*y₀)) * w)) := by
  obtain ⟨hf,C,hC⟩ := fixed_amplitude p l
  obtain ⟨U,hU⟩ := fixed_variation hf hC
  have hsin (i : ℕ) : 0 < Real.sin (y i) := Real.sin_pos_of_pos_of_lt_pi (hy i).1 (hy i).2
  have hsin₀ : 0 < Real.sin y₀ := Real.sin_pos_of_pos_of_lt_pi hy₀.1 hy₀.2
  have hs (i : ℕ) : 0 < Real.sqrt (N i * Real.sin (y i)) :=
    Real.sqrt_pos.mpr (mul_pos (hn i) (hsin i))
  have hls : Tendsto (fun i => Real.sin (y i)) atTop (𝓝 (Real.sin y₀)) :=
    (Real.continuous_sin.tendsto y₀).comp hl
  have hst : Tendsto (fun i => Real.sqrt (N i * Real.sin (y i))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (hn'.atTop_mul_pos hsin₀ hls)
  have hdiv (v : ℝ) : Tendsto (fun i => v / Real.sqrt (N i * Real.sin (y i))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hst
  apply stationary_phase hw hn hs (fun i => Set.Ioo_subset_Icc_self (hy i))
    (fun i => Real.sq_sqrt (mul_pos (hn i) (hsin i)).le) ?_ ?_ (fun _ => hf.continuous)
    (fun _ => hC) (fun _ x _ => (hf.differentiable (by norm_num) x).hasDerivAt)
    (fun _ => hU)
  · intro v
    apply (hf.continuous.tendsto y₀).comp
    simpa using hl.add (hdiv v)
  · have h := (hdiv 1).div hls hsin₀.ne'
    rw [zero_div] at h
    apply h.congr
    intro i
    have h₂ := Real.sq_sqrt (mul_pos (hn i) (hsin i)).le
    have h₃ := (hs i).ne'
    dsimp only [Pi.div_apply]
    rw [div_div,div_eq_div_iff (mul_ne_zero h₃ (hsin i).ne') (pow_ne_zero _ h₃)]
    linear_combination (Real.sqrt (N i * Real.sin (y i))) * h₂
  · intro R _
    have h₁ : Tendsto (fun i => y i - R / Real.sqrt (N i * Real.sin (y i))) atTop (𝓝 y₀) := by
      simpa using hl.sub (hdiv R)
    have h₂ : Tendsto (fun i => y i + R / Real.sqrt (N i * Real.sin (y i))) atTop (𝓝 y₀) := by
      simpa using hl.add (hdiv R)
    filter_upwards [h₁.eventually_const_lt hy₀.1,h₂.eventually_lt_const hy₀.2] with i h h'
    exact ⟨h.le,h'.le⟩

/-- The real part of the oscillatory integral is the modulated coefficient at the shifted
site. -/
theorem phase_coefficient_re (p : ℝ[X]) {N y : ℝ} {j : ℤ} (l : ℕ) (h : N * Real.cos y = j) :
    (∫ x in (0:ℝ)..π, (circleValue p x * E (-(l:ℝ)*x)) * E (P N y x)).re =
      π * phaseCoefficient p N (j+l) := by
  unfold phaseCoefficient
  rw [mul_div_cancel₀ _ Real.pi_pos.ne',← Complex.reCLM_apply,
    ← Complex.reCLM.intervalIntegral_comp_comm]
  · apply intervalIntegral.integral_congr
    intro x _
    simp only [Complex.reCLM_apply]
    congr 1
    rw [h,mul_assoc,mul_assoc,← Complex.exp_add,← Complex.exp_add]
    congr 2
    push_cast
    ring
  · exact (((circle_continuous p).mul (by fun_prop)).mul (by fun_prop)).intervalIntegrable _ _

theorem phase_coefficient_bound (p : ℝ[X]) (N : ℝ) :
    ∃ C : ℝ, ∀ j : ℤ, |phaseCoefficient p N j| ≤ C := by
  obtain ⟨C,hC⟩ := (fixed_amplitude p 0).2
  refine ⟨C,fun j => ?_⟩
  have hc : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  unfold phaseCoefficient
  rw [abs_div,abs_of_pos Real.pi_pos,div_le_iff₀ Real.pi_pos,← Real.norm_eq_abs]
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := C) ?_).trans_eq
    (by rw [sub_zero,abs_of_pos Real.pi_pos])
  intro x _
  have h := hC x
  simp only [Nat.cast_zero,neg_zero,zero_mul,Complex.ofReal_zero,Complex.exp_zero,mul_one] at h
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,
    show -((j:ℂ) * ((x:ℂ) * I)) = ((-(j*x):ℝ):ℂ)*I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I,mul_one]
  exact h

/-- Phase alignment at almost every point: the largest modulus in a window of growing length
is asymptotically at least the full envelope. -/
theorem window_envelope (p : ℝ[X]) {x : ℝ} (hx : x ∈ Set.Ioo (-1:ℝ) 1)
    (hi : Irrational ((-Real.arccos x)/(2*π)))
    {N : ℕ → ℝ} {j : ℕ → ℤ} {m : ℕ → ℕ} {v : ℕ → ℝ}
    (hn : ∀ᶠ i in atTop, 0 < N i) (hn' : Tendsto N atTop atTop)
    (hj : Tendsto (fun i => (j i:ℝ)/N i) atTop (𝓝 x)) (hm : Tendsto m atTop atTop)
    (hv : ∀ i l, l ≤ m i → Real.sqrt (N i) * |phaseCoefficient p (N i) (j i+l)| ≤ v i)
    {r : ℝ} (hr : r < Real.sqrt (2 * ‖circleValue p (Real.arccos x)‖^2 /
      (π * Real.sqrt (1-x^2)))) :
    ∀ᶠ i in atTop, r < v i := by
  obtain ⟨w,hw₁,hw⟩ := fresnel_constant
  obtain ⟨k,hk⟩ := eventually_atTop.mp ((hn.and (hj.eventually (isOpen_Ioo.mem_nhds hx))))
  suffices h : ∀ᶠ i in atTop, r < v (i+k) by
    obtain ⟨a,ha⟩ := eventually_atTop.mp h
    filter_upwards [eventually_ge_atTop (a+k)] with i hi
    have := ha (i-k) (by omega)
    rwa [Nat.sub_add_cancel (by omega)] at this
  have hsh := tendsto_add_atTop_nat k
  let y := fun i => Real.arccos ((j (i+k):ℝ)/N (i+k))
  let y₀ := Real.arccos x
  have hN (i : ℕ) : 0 < N (i+k) := (hk _ (by omega)).1
  have hz (i : ℕ) : (j (i+k):ℝ)/N (i+k) ∈ Set.Ioo (-1:ℝ) 1 := (hk _ (by omega)).2
  have hang {z : ℝ} (hz : z ∈ Set.Ioo (-1:ℝ) 1) : Real.arccos z ∈ Set.Ioo 0 π :=
    ⟨Real.arccos_pos.mpr hz.2,lt_of_le_of_ne (Real.arccos_le_pi z)
      (fun h => (Real.arccos_eq_pi.mp h).not_gt hz.1)⟩
  have hcos (i : ℕ) : N (i+k) * Real.cos (y i) = j (i+k) := by
    rw [Real.cos_arccos (hz i).1.le (hz i).2.le,mul_div_cancel₀ _ (hN i).ne']
  have hy : Tendsto y atTop (𝓝 y₀) := (Real.continuous_arccos.tendsto x).comp (hj.comp hsh)
  have hsin₀ : 0 < Real.sin y₀ := Real.sin_pos_of_pos_of_lt_pi (hang hx).1 (hang hx).2
  let s := fun i => Real.sqrt (N (i+k) * Real.sin (y i))
  have hsin (i : ℕ) : 0 < Real.sin (y i) :=
    Real.sin_pos_of_pos_of_lt_pi (hang (hz i)).1 (hang (hz i)).2
  have hs (i : ℕ) : 0 < s i := Real.sqrt_pos.mpr (mul_pos (hN i) (hsin i))
  let q := fun i => Real.sqrt (N (i+k)) / (π * s i)
  have hq (i : ℕ) : q i = 1 / (π * Real.sqrt (Real.sin (y i))) := by
    unfold q s
    rw [Real.sqrt_mul (hN i).le]
    have := (Real.sqrt_pos.mpr (hN i)).ne'
    have := (Real.sqrt_pos.mpr (hsin i)).ne'
    field_simp
  have hql : Tendsto q atTop (𝓝 (1 / (π * Real.sqrt (Real.sin y₀)))) := by
    apply (tendsto_const_nhds.div (tendsto_const_nhds.mul
      ((Real.continuous_sqrt.comp Real.continuous_sin).tendsto y₀ |>.comp hy))
      (mul_pos Real.pi_pos (Real.sqrt_pos.mpr hsin₀)).ne').congr
    intro i
    exact (hq i).symm
  let F := fun i l => ∫ x in (0:ℝ)..π, (circleValue p x * E (-(l:ℝ)*x)) * E (P (N (i+k)) (y i) x)
  let c := fun (i l : ℕ) => ((Real.sqrt (N (i+k))/π:ℝ):ℂ) * F i l
  let z := fun i => (q i:ℂ) * E (P (N (i+k)) (y i) (y i)) * (circleValue p y₀ * w)
  have hq0 (i : ℕ) : 0 ≤ q i := by rw [hq]; positivity
  apply align_offsets (z := z) (c := c) hi (M := (1 / (π * Real.sqrt (Real.sin y₀))) *
    (‖circleValue p y₀‖ * ‖w‖)) ?_ ?_ ?_ (hr.trans_eq ?_)
  · apply (hql.mul_const _).congr
    intro i
    rw [norm_mul,norm_mul,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (hq0 i)]
  · intro l
    have h := (fixed_phase_limit p l hw hN (hn'.comp hsh) (fun i => hang (hz i)) (hang hx) hy)
    have h' := (h.sub_const ((circleValue p y₀ * E (-(l:ℝ)*y₀)) * w)).norm
    rw [sub_self,norm_zero] at h'
    have h'' := hql.mul h'
    rw [mul_zero] at h''
    apply squeeze_zero_norm _ h''
    intro i
    apply le_of_eq
    have he : c i l - z i * E (-(l:ℝ)*y₀) = (q i:ℂ) * E (P (N (i+k)) (y i) (y i)) *
        (E (-P (N (i+k)) (y i) (y i)) * (s i:ℂ) * F i l -
          (circleValue p y₀ * E (-(l:ℝ)*y₀)) * w) := by
      have hE : E (P (N (i+k)) (y i) (y i)) * E (-P (N (i+k)) (y i) (y i)) = 1 := by
        rw [← Complex.exp_add,← add_mul,← Complex.ofReal_add,add_neg_cancel]
        simp
      have hqs : ((Real.sqrt (N (i+k))/π:ℝ):ℂ) = (q i:ℂ) * (s i:ℂ) := by
        rw [← Complex.ofReal_mul]
        congr 1
        unfold q
        have := (hs i).ne'
        field_simp
      unfold c z
      rw [hqs]
      linear_combination -((q i:ℂ) * (s i:ℂ) * F i l) * hE
    rw [he,norm_mul,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (hq0 i)]
  · intro l
    filter_upwards [(hm.comp hsh).eventually (eventually_ge_atTop l)] with i hi
    apply le_trans _ (hv (i+k) l hi)
    unfold c F
    rw [Complex.re_ofReal_mul,phase_coefficient_re p l (hcos i),← mul_assoc,
      div_mul_cancel₀ _ Real.pi_pos.ne']
    exact mul_le_mul_of_nonneg_left (le_abs_self _) (Real.sqrt_nonneg _)
  · have hsx : Real.sqrt (1-x^2) = Real.sin y₀ := (Real.sin_arccos x).symm
    rw [hsx,show Real.arccos x = y₀ from rfl]
    apply (Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)).mpr
    have hss := Real.sq_sqrt hsin₀.le
    have hpi := Real.pi_pos.ne'
    have h2 := (Real.sqrt_pos.mpr hsin₀).ne'
    rw [show ∀ u v : ℝ, (u*(v*‖w‖))*(u*(v*‖w‖)) = u^2*(v^2*‖w‖^2) by intros; ring,hw₁,
      div_pow,mul_pow,hss]
    field_simp

end SharpImpulseThresholdRealTwoTapConvolution
