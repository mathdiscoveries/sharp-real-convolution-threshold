/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpImpulseThresholdRealTwoTapConvolution.Definitions
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Certificates for fixed products and separated selections
-/

@[expose] public noncomputable section

namespace SharpImpulseThresholdRealTwoTapConvolution

open Filter MeasureTheory Polynomial Topology Finset

/-- Check a table of upper bounds on prefix scores after charging a fixed price per site. -/
theorem prefix_bound {N d : ℕ} (hd : 0 < d) (w p : ℕ → ℕ) (q : ℕ)
    (hm : ∀ j < N, p j ≤ p (j+1) ∧ w j + p (j+1-d) ≤ p (j+1) + q)
    {S : Finset ℕ} (hs : S ⊆ range N)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → d ≤ Nat.dist i j) :
    ∑ i ∈ S, w i ≤ p N + S.card * q := by
  induction N using Nat.strong_induction_on generalizing S with
  | h N ih =>
    cases N with
    | zero =>
      have hs' : S = ∅ := by simpa using hs
      simp [hs']
    | succ n =>
      have h := hm n (by omega)
      by_cases hn : n ∈ S
      · have hu : S.erase n ⊆ range (n+1-d) := by
          intro i hi
          obtain ⟨hne,hi⟩ := mem_erase.mp hi
          have h1 := mem_range.mp (hs hi)
          have h2 := hsep i hi n hn hne
          unfold Nat.dist at h2
          exact mem_range.mpr (by omega)
        have hb := ih (n+1-d) (by omega) (fun j hj => hm j (by omega)) hu
          (fun i hi j hj => hsep i (mem_of_mem_erase hi) j (mem_of_mem_erase hj))
        rw [← sum_erase_add _ _ hn, ← card_erase_add_one hn, Nat.add_mul, one_mul]
        omega
      · have hu : S ⊆ range n := by
          intro i hi
          have hi' := mem_range.mp (hs hi)
          have : i ≠ n := by intro e; exact hn (e ▸ hi)
          exact mem_range.mpr (by omega)
        exact (ih n (by omega) (fun j hj => hm j (by omega)) hu hsep).trans
          (Nat.add_le_add_right h.1 _)

/-- Check coefficients by the differential identity for the product with positive
and negative taps. The exponents here are written as successors. -/
theorem product_equation (p r : ℕ) :
    let H : ℝ[X] := (1+X)^(p+1) * (1-X)^(r+1)
    derivative H - X * (X * derivative H) =
      C ((p : ℝ) - r) * H - C ((p : ℝ) + r + 2) * (X * H) := by
  dsimp only
  rw [derivative_mul, derivative_pow_succ, derivative_pow_succ, pow_succ, pow_succ]
  simp only [map_add,map_sub,derivative_one,derivative_X,zero_add,zero_sub,map_one,
    map_ofNat]
  ring

theorem product_coefficients (p r N : ℕ) (c : ℕ → ℤ) (h0 : c 0 = 1)
    (h1 : c 1 = (p : ℤ) - r)
    (h : ∀ i < N, c (i+2) * ((i : ℤ)+2) =
      ((p : ℤ) - r) * c (i+1) + ((i : ℤ) - p - r - 2) * c i) :
    ∀ i < N+2, ((1+X)^(p+1) * (1-X)^(r+1) : ℝ[X]).coeff i = (c i : ℝ) := by
  let H : ℝ[X] := (1+X)^(p+1) * (1-X)^(r+1)
  have he (j : ℕ) := congrArg (fun P : ℝ[X] => P.coeff j) (product_equation p r)
  have hz : H.coeff 0 = 1 := by change constantCoeff H = 1; unfold H; rw [map_mul, map_pow, map_pow]; simp
  change ∀ i < N+2, H.coeff i = (c i : ℝ)
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    match i with
    | 0 => simp [hz,h0]
    | 1 =>
      have e := he 0
      simp only [coeff_sub,coeff_X_mul_zero,coeff_derivative,coeff_C_mul, Nat.cast_zero,
        zero_add, mul_one, sub_zero, mul_zero] at e
      change H.coeff 1 = ((p:ℝ)-r) * H.coeff 0 at e
      rw [e,hz,h1]; push_cast; ring
    | i+2 =>
      have e := he (i+1)
      change (derivative H - X * (X * derivative H)).coeff (i+1) =
        (C ((p:ℝ)-r) * H - C ((p:ℝ)+r+2) * (X*H)).coeff (i+1) at e
      have hx : (X * derivative H).coeff i = H.coeff i * i := by
        cases i <;> simp [coeff_derivative]
      rw [coeff_sub,coeff_derivative,coeff_X_mul,hx,coeff_sub,coeff_C_mul,
        coeff_C_mul,coeff_X_mul,ih i (by omega) (by omega),ih (i+1) (by omega) (by omega)] at e
      have hr := congrArg (fun z : ℤ => (z:ℝ)) (h i (by omega))
      push_cast at e hr
      apply mul_right_cancel₀ (by positivity : (i : ℝ) + 2 ≠ 0)
      linarith

theorem table_energy {L : ℕ} (H : ℝ[X]) (c : ℕ → ℤ) (E : ℕ)
    (hc : ∀ i < L+1, H.coeff i = (c i : ℝ))
    (he : (∑ i ∈ range (L+1), (c i).natAbs ^ 2) = E) :
    (∑ i ∈ range (L+1), H.coeff i ^ 2) = (E : ℝ) := by
  rw [← he, Nat.cast_sum]
  apply sum_congr rfl
  intro i hi
  rw [hc i (mem_range.mp hi),Nat.cast_pow, ← Int.cast_natCast, Int.natCast_natAbs,
    Int.cast_abs, sq_abs]

/-- Certify the optimum by exhibiting an attaining selection and a prefix table. -/
theorem table_optimal {L d k : ℕ} (hd : 0 < d) (H : ℝ[X]) (c : ℕ → ℤ)
    (p : ℕ → ℕ) (q m : ℕ) (T : Finset ℕ)
    (hc : ∀ i < L+1, H.coeff i = (c i : ℝ))
    (ht : sites L d k T)
    (hm : ∀ j < L+1, p j ≤ p (j+1) ∧ (c j).natAbs + p (j+1-d) ≤ p (j+1) + q)
    (hp : p (L+1) + k*q = m) (he : (∑ i ∈ T, (c i).natAbs) = m) :
    IsGreatest {v : ℝ | ∃ S, sites L d k S ∧ v = ∑ i ∈ S, |H.coeff i|} (m:ℝ) := by
  have h {S : Finset ℕ} (hs : sites L d k S) :
      (∑ i ∈ S, |H.coeff i|) = ((∑ i ∈ S, (c i).natAbs : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    apply sum_congr rfl
    intro i hi
    rw [hc i (mem_range.mp (hs.1 hi)), ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  refine ⟨⟨T, ht, by rw [h ht,he]⟩, ?_⟩
  rintro v ⟨S,hs,rfl⟩
  have hu := prefix_bound hd (fun i => (c i).natAbs) p q hm hs.1 hs.2.2
  rw [hs.2.1,hp] at hu
  rw [h hs]
  exact Nat.cast_le.mpr hu

theorem check_prefix {m : ℕ} {P : ℕ → Prop} [DecidablePred P]
    (h : (List.range m).all (fun i => decide (P i)) = true) : ∀ i < m, P i := by
  simpa [List.all_eq_true] using h

end SharpImpulseThresholdRealTwoTapConvolution
