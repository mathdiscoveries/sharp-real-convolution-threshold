/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Star
public import SharpImpulseThresholdRealTwoTapConvolution.StationaryLimit
public import SharpImpulseThresholdRealTwoTapConvolution.OscInterval

/-!
# The phase integral of a windowed amplitude for large phase variation
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset
open scoped Real

open Complex (I)
open scoped ComplexConjugate
local notation "E" x:arg => Complex.exp (((x:ℝ):ℂ)*I)

/-- A continuously differentiable complex function `g`, with derivative `g'`, that vanishes
off the interval from `a` to `b`. The interval lies inside `[0, π]` at distance at least
`h / q` from both ends, has length at most `q * h`, and carries sines comparable to `s` with
ratio at most `q`. The function is at most `q / √h` and its derivative at most
`q / (h * √h)`. -/
structure Window (g g' : ℝ → ℂ) (a b h s q : ℝ) : Prop where
  pos : 0 < h
  scale_le : h ≤ s
  one_le : 1 ≤ q
  lt : a < b
  width : b - a ≤ q*h
  left : h ≤ q*a
  right : h ≤ q*(π-b)
  sine : ∀ x ∈ Set.Icc a b, s ≤ q*Real.sin x ∧ Real.sin x ≤ q*s
  deriv : ∀ x, HasDerivAt g (g' x) x
  cont : Continuous g'
  zero : ∀ x, x ≤ a ∨ b ≤ x → g x = 0
  bound : ∀ x, ‖g x‖ ≤ q/Real.sqrt h
  slope : ∀ x, ‖g' x‖ ≤ q/(h*Real.sqrt h)

variable {g g' : ℝ → ℂ} {a b h s q : ℝ}

theorem Window.inside (w : Window g g' a b h s q) : 0 < a ∧ b < π := by
  have hq : 0 < q := zero_lt_one.trans_le w.one_le
  constructor
  · exact pos_of_mul_pos_right (w.pos.trans_le w.left) hq.le
  · linarith [pos_of_mul_pos_right (w.pos.trans_le w.right) hq.le]

theorem Window.outside (w : Window g g' a b h s q) {x : ℝ} (hx : x ∉ Set.Icc a b) :
    g x = 0 ∧ g' x = 0 := by
  rw [Set.mem_Icc,not_and_or,not_le,not_le] at hx
  refine ⟨w.zero x (hx.imp le_of_lt le_of_lt),?_⟩
  have he : g =ᶠ[𝓝 x] fun _ => 0 := by
    rcases hx with hx|hx
    · filter_upwards [Iio_mem_nhds hx] with z hz using w.zero z (Or.inl (le_of_lt hz))
    · filter_upwards [Ioi_mem_nhds hx] with z hz using w.zero z (Or.inr (le_of_lt hz))
  have h₅ := (w.deriv x).deriv
  rw [he.deriv_eq,deriv_const] at h₅
  exact h₅.symm

theorem Window.continuous (w : Window g g' a b h s q) : Continuous g :=
  continuous_iff_continuousAt.mpr fun x => (w.deriv x).continuousAt

theorem Window.lipschitz (w : Window g g' a b h s q) (x y : ℝ) :
    ‖g x - g y‖ ≤ q/(h*Real.sqrt h) * |x-y| := by
  have := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (w.deriv z).hasDerivWithinAt) (fun z _ => w.slope z)
    (Set.mem_univ y) (Set.mem_univ x)
  rwa [Real.norm_eq_abs] at this

theorem Window.variation (w : Window g g' a b h s q) {u v : ℝ} (huv : u ≤ v) :
    ‖g v‖ + (∫ x in u..v, ‖g' x‖) ≤ 2*q^2/Real.sqrt h := by
  have hh := w.pos
  have hq : 0 < q := zero_lt_one.trans_le w.one_le
  have hsh : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  have h₁ : (∫ x in u..v, ‖g' x‖) ≤ q^2/Real.sqrt h := by
    rw [intervalIntegral.integral_of_le huv]
    calc _ ≤ ∫ x in Set.Ioc u v, Set.indicator (Set.Icc a b) (fun _ => q/(h*Real.sqrt h)) x := by
          apply setIntegral_mono_on (w.cont.norm.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
            (((integrableOn_const (by simp)).integrable_indicator measurableSet_Icc).integrableOn)
            measurableSet_Ioc
          intro x _
          by_cases hx : x ∈ Set.Icc a b
          · rw [Set.indicator_of_mem hx]; exact w.slope x
          · rw [Set.indicator_of_notMem hx,(w.outside hx).2,norm_zero]
      _ ≤ ∫ x, Set.indicator (Set.Icc a b) (fun _ => q/(h*Real.sqrt h)) x := by
          apply setIntegral_le_integral
            ((integrableOn_const (by simp)).integrable_indicator measurableSet_Icc)
          exact Eventually.of_forall fun x => Set.indicator_nonneg (fun _ _ => by positivity) x
      _ = (b-a)*(q/(h*Real.sqrt h)) := by
          rw [integral_indicator measurableSet_Icc,setIntegral_const,smul_eq_mul]
          congr 1
          rw [Real.volume_real_Icc,max_eq_left (by linarith [w.lt])]
      _ ≤ (q*h)*(q/(h*Real.sqrt h)) := by
          gcongr
          exact w.width
      _ = _ := by field_simp
  have h₂ : q/Real.sqrt h ≤ q^2/Real.sqrt h := by
    gcongr
    exact le_self_pow₀ w.one_le (by norm_num)
  calc _ ≤ q^2/Real.sqrt h + q^2/Real.sqrt h := add_le_add ((w.bound v).trans h₂) h₁
    _ = _ := by ring

theorem Window.conj (w : Window g g' a b h s q) :
    Window (fun x => conj (g x)) (fun x => conj (g' x)) a b h s q where
  pos := w.pos
  scale_le := w.scale_le
  one_le := w.one_le
  lt := w.lt
  width := w.width
  left := w.left
  right := w.right
  sine := w.sine
  deriv := fun x => (w.deriv x).star
  cont := Complex.continuous_conj.comp w.cont
  zero := fun x hx => by rw [w.zero x hx,map_zero]
  bound := fun x => by rw [Complex.norm_conj]; exact w.bound x
  slope := fun x => by rw [Complex.norm_conj]; exact w.slope x

theorem Window.restrict (w : Window g g' a b h s q) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ x in (0:ℝ)..π, g x * E (f x)) = ∫ x in a..b, g x * E (f x) := by
  obtain ⟨ha,hb⟩ := w.inside
  have hc := w.continuous
  have hi (u v : ℝ) : IntervalIntegrable (fun x => g x * E (f x)) volume u v :=
    (show Continuous _ by fun_prop).intervalIntegrable _ _
  have hz (u v : ℝ) (huv : u ≤ v) (hh : v ≤ a ∨ b ≤ u) :
      (∫ x in u..v, g x * E (f x)) = 0 := by
    rw [← intervalIntegral.integral_zero (a := u) (b := v)]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le huv] at hx
    dsimp only
    rw [w.zero x (hh.imp hx.2.trans (fun h => h.trans hx.1)),zero_mul]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 b) (hi b π),
    ← intervalIntegral.integral_add_adjacent_intervals (hi 0 a) (hi a b),
    hz 0 a ha.le (Or.inl le_rfl),hz b π hb.le (Or.inr le_rfl),zero_add,add_zero]

/-- The phase integral when no angle in the window is critical, using that the amplitude
vanishes at the endpoint where `|N * Real.cos x - c|` is smallest. -/
theorem Window.missed (w : Window g g' a b h s q) {N c : ℝ} (hN : 0 < N)
    (hm : ∀ x ∈ Set.Icc a b, N*Real.cos x ≠ c) {η : ℝ} (hη : 0 < η) :
    ‖∫ x in (0:ℝ)..π, g x * E (N*Real.sin x - c*x)‖ ≤
      Real.sqrt h * (q*η^2 + 4*q^3/((N*s*h^2)*η)) := by
  have hh := w.pos
  have hs : 0 < s := hh.trans_le w.scale_le
  have hq : 0 < q := zero_lt_one.trans_le w.one_le
  have hsh : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  have hr : Real.sqrt h * Real.sqrt h = h := Real.mul_self_sqrt hh.le
  have hc := w.continuous
  have hp (x : ℝ) : HasDerivAt (fun x => N*Real.sin x - c*x) (N*Real.cos x - c) x := by
    simpa using ((Real.hasDerivAt_sin x).const_mul N).fun_sub ((hasDerivAt_id x).const_mul c)
  have hv (x : ℝ) : HasDerivAt (fun x => N*Real.cos x - c) (N * -Real.sin x) x :=
    ((Real.hasDerivAt_cos x).const_mul N).sub_const c
  have hcv : Continuous fun x => N*Real.cos x - c := by fun_prop
  have hslope {x z : ℝ} (hx : x ∈ Set.Icc a b) (hz : z ∈ Set.Icc a b) (hxz : x ≤ z) :
      N*s/q*(z-x) ≤ (N*Real.cos x - c) - (N*Real.cos z - c) := by
    have := (curvature_slope (σ := -1) (P := N*s/q) (C := q^2) hv (fun u hu => by
      obtain ⟨h₁,h₂⟩ := w.sine u hu
      constructor
      · rw [div_le_iff₀ hq]
        linarith [mul_le_mul_of_nonneg_left h₁ hN.le]
      · calc _ = N*Real.sin u := by ring
          _ ≤ N*(q*s) := mul_le_mul_of_nonneg_left h₂ hN.le
          _ = _ := by field_simp) hx hz hxz).1
    linarith
  have hanti : AntitoneOn (fun x => N*Real.cos x - c) (Set.Icc a b) := by
    intro x hx z hz hxz
    have := hslope hx hz hxz
    have : 0 ≤ N*s/q*(z-x) := mul_nonneg (by positivity) (by linarith)
    dsimp only
    linarith
  have hfar {σ u v : ℝ} (hσ : |σ| = 1) (hu : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b)
      (hl : ∀ x ∈ Set.Icc u v, N*s/q*(η*h) ≤ σ*(N*Real.cos x - c)) :
      ‖∫ x in u..v, g x * E (N*Real.sin x - c*x)‖ ≤ Real.sqrt h * (4*q^3/((N*s*h^2)*η)) := by
    have hsub : Set.Icc u v ⊆ Set.Icc a b := Set.Icc_subset_Icc hu hvb
    have hmono : MonotoneOn (fun x => σ*(N*Real.cos x - c)) (Set.Icc u v) ∨
        AntitoneOn (fun x => σ*(N*Real.cos x - c)) (Set.Icc u v) := by
      rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hσ with rfl|rfl
      · right
        simpa using hanti.mono hsub
      · left
        intro x hx z hz hxz
        have := hanti (hsub hx) (hsub hz) hxz
        dsimp only at this ⊢
        linarith
    have h₁ := amplitude_bound huv
      (g := fun x => E (N*Real.sin x - c*x)) (A := 2/(N*s/q*(η*h))) (by fun_prop)
      (fun x _ => w.deriv x) (w.cont.intervalIntegrable _ _) (w.variation huv)
      (fun z hz => phase_first hp hcv hz.1 (by positivity) hσ
        (fun x hx => hl x ⟨hx.1,hx.2.trans hz.2⟩)
        (hmono.imp (fun h => h.mono (Set.Icc_subset_Icc_right hz.2))
          (fun h => h.mono (Set.Icc_subset_Icc_right hz.2))))
    apply h₁.trans_eq
    have : Real.sqrt h ≠ 0 := hsh.ne'
    field_simp
    rw [Real.sq_sqrt hh.le]
    ring
  have hnear {u v e : ℝ} (huv : u ≤ v) (hw : v-u ≤ η*h) (he : g e = 0)
      (hd : ∀ x ∈ Set.Icc u v, |x-e| ≤ η*h) :
      ‖∫ x in u..v, g x * E (N*Real.sin x - c*x)‖ ≤ Real.sqrt h * (q*η^2) := by
    have h₁ := intervalIntegral.norm_integral_le_of_norm_le_const (a := u) (b := v)
      (f := fun x => g x * E (N*Real.sin x - c*x)) (C := q/(h*Real.sqrt h)*(η*h)) (by
        intro x hx
        rw [Set.uIoc_of_le huv] at hx
        rw [norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one]
        have := w.lipschitz x e
        rw [he,sub_zero] at this
        exact this.trans (mul_le_mul_of_nonneg_left (hd x ⟨hx.1.le,hx.2⟩) (by positivity)))
    rw [abs_of_nonneg (by linarith)] at h₁
    apply h₁.trans
    calc _ ≤ q/(h*Real.sqrt h)*(η*h)*(η*h) := by gcongr
      _ = _ := by
        field_simp
        rw [Real.sq_sqrt hh.le]
  have hF : Continuous fun x => g x * E (N*Real.sin x - c*x) := by fun_prop
  rw [w.restrict (f := fun x => N*Real.sin x - c*x) (by fun_prop)]
  have hηh : 0 < η*h := by positivity
  have hK : 0 ≤ Real.sqrt h * (4*q^3/((N*s*h^2)*η)) := by positivity
  have hK' : 0 ≤ Real.sqrt h * (q*η^2) := by positivity
  have hab := w.lt
  have hκ : 0 < N*s/q := by positivity
  rcases le_or_gt 0 (N*Real.cos b - c) with hb|hb
  · let m := max a (b-η*h)
    have hma : a ≤ m := le_max_left _ _
    have hmb : m ≤ b := max_le hab.le (by linarith)
    have hm' : b-η*h ≤ m := le_max_right _ _
    rw [← intervalIntegral.integral_add_adjacent_intervals (hF.intervalIntegrable a m)
      (hF.intervalIntegrable m b)]
    apply (norm_add_le _ _).trans
    rw [mul_add,add_comm (Real.sqrt h * (q*η^2))]
    apply add_le_add
    · rcases le_total (b-η*h) a with hc'|hc'
      · have : m = a := max_eq_left hc'
        rw [this,intervalIntegral.integral_same,norm_zero]
        exact hK
      · have hme : m = b-η*h := max_eq_right hc'
        apply hfar (σ := 1) (by norm_num) le_rfl hma hmb
        intro x hx
        have h₁ := hslope (Set.Icc_subset_Icc_right hmb hx) ⟨hab.le,le_rfl⟩ (hx.2.trans hmb)
        have h₂ : N*s/q*(η*h) ≤ N*s/q*(b-x) := by
          apply mul_le_mul_of_nonneg_left _ hκ.le
          linarith [hx.2]
        linarith
    · apply hnear hmb (by linarith) (w.zero b (Or.inr le_rfl))
      intro x hx
      rw [abs_le]
      constructor <;> linarith [hx.1,hx.2]
  · have ha : N*Real.cos a - c ≤ 0 := by
      by_contra! ha
      obtain ⟨x,hx,hx'⟩ := intermediate_value_Icc' hab.le hcv.continuousOn
        (show (0:ℝ) ∈ Set.Icc (N*Real.cos b - c) (N*Real.cos a - c) from ⟨hb.le,ha.le⟩)
      exact hm x hx (by simpa [sub_eq_zero] using hx')
    let m := min b (a+η*h)
    have hma : a ≤ m := le_min hab.le (by linarith)
    have hmb : m ≤ b := min_le_left _ _
    have hm' : m ≤ a+η*h := min_le_right _ _
    rw [← intervalIntegral.integral_add_adjacent_intervals (hF.intervalIntegrable a m)
      (hF.intervalIntegrable m b)]
    apply (norm_add_le _ _).trans
    rw [mul_add]
    apply add_le_add
    · apply hnear hma (by linarith) (w.zero a (Or.inl le_rfl))
      intro x hx
      rw [abs_le]
      constructor <;> linarith [hx.1,hx.2]
    · rcases le_total b (a+η*h) with hc'|hc'
      · have : m = b := min_eq_left hc'
        rw [this,intervalIntegral.integral_same,norm_zero]
        exact hK
      · have hme : m = a+η*h := min_eq_right hc'
        apply hfar (σ := -1) (by norm_num) hma hmb le_rfl
        intro x hx
        have h₁ := hslope ⟨le_rfl,hab.le⟩ (Set.Icc_subset_Icc_left hma hx) (hma.trans hx.1)
        have h₂ : N*s/q*(η*h) ≤ N*s/q*(x-a) := by
          apply mul_le_mul_of_nonneg_left _ hκ.le
          linarith [hx.1]
        linarith

local notation "P" N:arg y:arg x:arg => (N*Real.sin x - (N*Real.cos y)*x)

/-- The limiting modulus in Section 6 when the rescaled complex amplitudes `√(h i) · g i (c i)`
at the critical angles converge. -/
theorem critical_limit {N c h s a b : ℕ → ℝ} {g g' : ℕ → ℝ → ℂ} {q : ℝ} {z : ℂ}
    (w : ∀ i, Window (g i) (g' i) (a i) (b i) (h i) (s i) q) (hN : ∀ i, 0 < N i)
    (hc : ∀ i, c i ∈ Set.Icc (a i) (b i))
    (hl : Tendsto (fun i => N i * s i * h i^2) atTop atTop)
    (hz : Tendsto (fun i => (Real.sqrt (h i):ℂ) * g i (c i)) atTop (𝓝 z)) :
    Tendsto (fun i => Real.sqrt (N i * Real.sin (c i)) * Real.sqrt (h i) *
      ‖∫ x in (0:ℝ)..π, g i x * E (P (N i) (c i) x)‖) atTop (𝓝 (‖z‖*Real.sqrt (2*π))) := by
  obtain ⟨u,hu,hu'⟩ := fresnel_constant
  have hq : 0 < q := zero_lt_one.trans_le (w 0).one_le
  have hh (i : ℕ) : 0 < h i := (w i).pos
  have hsp (i : ℕ) : 0 < s i := (hh i).trans_le (w i).scale_le
  have hsin (i : ℕ) : s i/q ≤ Real.sin (c i) := by
    rw [div_le_iff₀ hq,mul_comm]
    exact ((w i).sine _ (hc i)).1
  have hsin0 (i : ℕ) : 0 < Real.sin (c i) := (div_pos (hsp i) hq).trans_le (hsin i)
  let r := fun i => Real.sqrt (N i * Real.sin (c i))
  have hr (i : ℕ) : 0 < r i := Real.sqrt_pos.mpr (mul_pos (hN i) (hsin0 i))
  have hr2 (i : ℕ) : r i^2 = N i * Real.sin (c i) :=
    Real.sq_sqrt (mul_pos (hN i) (hsin0 i)).le
  have hrh : Tendsto (fun i => r i * h i) atTop atTop := by
    have h₁ := Real.tendsto_sqrt_atTop.comp (hl.atTop_div_const hq)
    apply tendsto_atTop_mono _ h₁
    intro i
    apply Real.sqrt_le_iff.mpr ⟨mul_nonneg (hr i).le (hh i).le,?_⟩
    rw [mul_pow,hr2]
    calc _ = N i * (s i/q) * h i^2 := by ring
      _ ≤ _ := by
        have := (hN i).le
        gcongr
        exact hsin i
  have hmem (i : ℕ) : c i ∈ Set.Icc 0 π := by
    obtain ⟨h₁,h₂⟩ := (w i).inside
    exact ⟨h₁.le.trans (hc i).1,(hc i).2.trans h₂.le⟩
  have hinv (v : ℝ) : Tendsto (fun i => v/(r i * h i)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hrh
  have hnorm (i : ℕ) (v : ℂ) : ‖(Real.sqrt (h i):ℂ) * v‖ = Real.sqrt (h i) * ‖v‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hsh (i : ℕ) : 0 < Real.sqrt (h i) := Real.sqrt_pos.mpr (hh i)
  have hmain := stationary_phase (N := N) (y := c) (s := r) (C := q) (U := 2*q^2) (z := z)
    (f := fun i x => (Real.sqrt (h i):ℂ) * g i x)
    (f' := fun i x => (Real.sqrt (h i):ℂ) * g' i x) hu' hN hr hmem hr2 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have h₁ := hmain.norm
    rw [norm_mul,← Real.sqrt_sq (norm_nonneg u),hu] at h₁
    refine h₁.congr fun i => ?_
    rw [norm_mul,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,Complex.norm_real,
      Real.norm_of_nonneg (hr i).le,mul_assoc]
    congr 1
    rw [← hnorm,← intervalIntegral.integral_const_mul]
    congr 1
    apply intervalIntegral.integral_congr
    intro x _
    ring
  · have h₁ : Tendsto (fun i => q/(r i * h i)) atTop (𝓝 0) := hinv q
    apply squeeze_zero (fun i => by have := hr i; have := hN i; positivity) _ h₁
    intro i
    have h₂ : h i/q ≤ Real.sin (c i) := le_trans (by
      apply div_le_div_of_nonneg_right (w i).scale_le hq.le) (hsin i)
    have hri := hr i
    have hNi := hN i
    have hhi := hh i
    have hsi := hsin0 i
    rw [pow_succ,hr2,div_le_div_iff₀ (by positivity) (by positivity)]
    rw [div_le_iff₀ hq] at h₂
    calc _ = N i * r i * h i := by ring
      _ ≤ N i * r i * (Real.sin (c i)*q) := by gcongr
      _ = _ := by ring
  · intro R hR
    filter_upwards [(hinv (R*q)).eventually_lt_const zero_lt_one] with i hi
    have hri := hr i
    have hhi := hh i
    rw [div_lt_one (by positivity)] at hi
    have h₁ : R/r i ≤ h i/q := by
      rw [div_le_div_iff₀ hri hq]
      linarith
    have h₂ : h i/q ≤ a i := by rw [div_le_iff₀ hq,mul_comm]; exact (w i).left
    have h₃ : h i/q ≤ π-b i := by rw [div_le_iff₀ hq,mul_comm]; exact (w i).right
    constructor <;> linarith [(hc i).1,(hc i).2]
  · exact fun i => continuous_const.mul (w i).continuous
  · intro i x
    rw [hnorm]
    apply (mul_le_mul_of_nonneg_left ((w i).bound x) (hsh i).le).trans_eq
    have := (hsh i).ne'
    field_simp
  · exact fun i x _ => ((w i).deriv x).const_mul _
  · intro i u v _ huv _
    refine ⟨(continuous_const.mul (w i).cont).intervalIntegrable _ _,?_⟩
    simp_rw [hnorm]
    rw [intervalIntegral.integral_const_mul,← mul_add]
    apply (mul_le_mul_of_nonneg_left ((w i).variation huv) (hsh i).le).trans_eq
    have := (hsh i).ne'
    field_simp
  · intro v
    have h₁ : Tendsto (fun i => (Real.sqrt (h i):ℂ) * g i (c i + v/r i) -
        (Real.sqrt (h i):ℂ) * g i (c i)) atTop (𝓝 0) := by
      apply squeeze_zero_norm _ (hinv (q*|v|))
      intro i
      rw [← mul_sub,hnorm]
      apply (mul_le_mul_of_nonneg_left ((w i).lipschitz _ _) (hsh i).le).trans_eq
      have := (hsh i).ne'
      have := (hh i).ne'
      have := (hr i).ne'
      rw [add_sub_cancel_left,abs_div,abs_of_pos (hr i)]
      field_simp
    simpa using h₁.add hz

end SharpImpulseThresholdRealTwoTapConvolution
