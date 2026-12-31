import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.PiTopology
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Topology.Instances.Int
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.ClearExcept
import Mathlib.Algebra.Field.ZMod

/-!
# A period-twelve valuation for a base-two Mahler product

Guo-Niu Han, Nonvanishing of the Hankel determinants of Mahler products,
arXiv:2612.42464v1, Conjecture 2.2, label conj:A3.

Only the power-series and determinant interfaces and the three statements
printed at the end are public. The coefficientwise topology is used for
the product. All divisibility statements in the reduction are over ℤ.
-/

set_option maxHeartbeats 1800000
noncomputable section
namespace HanA3

/-! ## Mahler product and its coefficient equation -/
section Base

open Filter PowerSeries PowerSeries.WithPiTopology Matrix
open scoped Topology PowerSeries.WithPiTopology BigOperators

/-- The factors of the unbounded Mahler product. -/
def factor (ρ : Polynomial ℤ) (k : ℕ) : PowerSeries ℤ :=
  expand (2 ^ k) (by positivity) (ρ : PowerSeries ℤ)

/-- The Mahler product in the coefficientwise topology. -/
def G (ρ : Polynomial ℤ) : PowerSeries ℤ := ∏' k : ℕ, factor ρ k

/-- Hankel determinant with zero-based indices. -/
def H (F : PowerSeries ℤ) (n : ℕ) : ℤ :=
  (Matrix.of fun i j : Fin n => coeff (i.val + j.val) F).det

private theorem tends (ρ : Polynomial ℤ) (h0 : ρ.coeff 0 = 1) :
    Multipliable (factor ρ) := by
  have hh : 1 ≤ ((ρ : PowerSeries ℤ) - 1).order :=
    one_le_order_iff_constCoeff_eq_zero.mpr (by simp [h0])
  let b := fun k : ℕ => expand (2 ^ k) (by positivity) ((ρ : PowerSeries ℤ) - 1)
  have ht : Tendsto (fun k => (b k).order) atTop (𝓝 ⊤) := by
    refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun n =>
      eventually_atTop.mpr ⟨n, fun m hm => ?_⟩
    dsimp [b]
    rw [order_expand, nsmul_eq_mul]
    apply lt_of_lt_of_le (b := ((2 ^ m : ℕ) : ℕ∞))
    · exact_mod_cast hm.trans_lt Nat.lt_two_pow_self
    · exact le_mul_of_one_le_right' hh
  simpa [b, factor] using! multipliable_one_add_of_tendsto_order_atTop_nhds_top ℤ ht

/-- Convergence in the coefficientwise topology. -/
theorem product_converges (ρ : Polynomial ℤ) (h0 : ρ.coeff 0 = 1) :
    HasProd (factor ρ) (G ρ) := (tends ρ h0).hasProd

private theorem initial (ρ : Polynomial ℤ) (h0 : ρ.coeff 0 = 1) :
    coeff 0 (G ρ) = 1 := by
  rw [coeff_zero_eq_constantCoeff, G, (tends ρ h0).map_tprod _ (continuous_constantCoeff ℤ)]
  simp [factor, h0]

private theorem functional (ρ : Polynomial ℤ) (h0 : ρ.coeff 0 = 1) :
    G ρ = (ρ : PowerSeries ℤ) * expand 2 (by decide) (G ρ) := by
  let e := expand (R := ℤ) 2 (by decide)
  have he : Continuous e := by
    apply continuous_iff_continuousAt.mpr
    intro a
    rw [ContinuousAt, tendsto_iff_coeff_tendsto]
    intro d
    simp only [e, coeff_expand]
    by_cases h : 2 ∣ d
    · simp only [if_pos h]
      exact (continuous_coeff ℤ _).continuousAt
    · simp only [if_neg h]
      exact tendsto_const_nhds
  have hs : (fun k => factor ρ (k + 1)) = fun k => e (factor ρ k) := by
    funext k
    simp only [factor, e, pow_succ']
    exact PowerSeries.expand_mul 2 (by decide) (2^k) (by positivity) _
  have hf : Multipliable (fun k => factor ρ (k + 1)) := by
    rw [hs]
    exact (tends ρ h0).map e he
  change (∏' k, factor ρ k) = _ * e (∏' k, factor ρ k)
  rw [(tends ρ h0).map_tprod e he, tprod_eq_zero_mul' hf, hs]
  simp [factor]

/-- Congruence in the polynomial ring. -/
def Allowed (ρ : Polynomial ℤ) : Prop :=
  (16 : Polynomial ℤ) ∣ ρ - (1 + 8 * Polynomial.X + 2 * Polynomial.X ^ 2 - Polynomial.X ^ 4)

/-- Equivalence with the coefficientwise formulation, including degrees past the support. -/
theorem allowed_iff (ρ : Polynomial ℤ) : Allowed ρ ↔
    ∀ i, ρ.coeff i ≡ (1 + 8 * Polynomial.X + 2 * Polynomial.X ^ 2 - Polynomial.X ^ 4 : Polynomial ℤ).coeff i
      [ZMOD 16] := by
  unfold Allowed
  rw [show (16 : Polynomial ℤ) = Polynomial.C (16 : ℤ) by simp,
    Polynomial.C_dvd_iff_dvd_coeff]
  apply forall_congr'
  intro i
  rw [Polynomial.coeff_sub, Int.modEq_comm, Int.modEq_iff_dvd]


private def prev (g : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => g k

private structure Rec (g : ℕ → ℤ) : Prop where
  init : g 0 = 1
  odd (k : ℕ) : g (2*k+1) ≡ 8*g k [ZMOD 16]
  even (k : ℕ) : g (2*k+2) ≡ g (k+1) + 2*g k - prev g k [ZMOD 16]

private theorem recG (ρ : Polynomial ℤ) (h0 : ρ.coeff 0 = 1) (hρ : Allowed ρ) :
    Rec (fun k => coeff k (G ρ)) := by
  obtain ⟨P,hP⟩ := hρ
  let A := expand 2 (by decide) (G ρ)
  let W := (P : PowerSeries ℤ) * A
  have eq : G ρ = A + C 8 * (X * A) + C 2 * (X * (X * A)) - X * (X * (X * (X * A))) + C 16 * W := by
    have hr : (ρ : PowerSeries ℤ) - (1 + 8 * X + 2 * X ^ 2 - X ^ 4) = 16 * (P : PowerSeries ℤ) := by
      have hh := congrArg (Polynomial.coeToPowerSeries.ringHom (R := ℤ)) hP
      simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_one,
        Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X] at hh
      exact hh
    rw [functional ρ h0, sub_eq_iff_eq_add.mp hr]
    change (_ : PowerSeries ℤ) * A = _
    simp only [map_ofNat, W]
    ring
  have ho (k : ℕ) : coeff (2*k+1) A = 0 :=
    coeff_expand_of_not_dvd _ _ _ (by omega)
  have he (k : ℕ) : coeff (2*k) A = coeff k (G ρ) := coeff_expand_mul _ _ _ _

  have hxx (k : ℕ) : coeff (2*k) (X * A) = 0 := by
    cases k with
    | zero => exact coeff_zero_X_mul _
    | succ k => rw [show 2*(k+1) = 2*k+1+1 by omega, coeff_succ_X_mul, ho]
  have hy (k : ℕ) : coeff (2*k) (X * (X * A)) = prev (fun i => coeff i (G ρ)) k := by
    cases k with
    | zero => exact coeff_zero_X_mul _
    | succ k => rw [show 2*(k+1) = 2*k+1+1 by omega, coeff_succ_X_mul, coeff_succ_X_mul, he]; rfl
  have hz (k : ℕ) : coeff (2*k) (X * (X * (X * A))) = 0 := by
    cases k with
    | zero => exact coeff_zero_X_mul _
    | succ k => rw [show 2*(k+1) = 2*k+1+1 by omega, coeff_succ_X_mul, coeff_succ_X_mul, hxx]
  refine ⟨initial ρ h0, fun k => ?_, fun k => ?_⟩
  · conv_lhs => rw [eq]
    rw [map_add, map_sub, map_add, map_add, coeff_C_mul, coeff_C_mul, coeff_C_mul,
      ho, coeff_succ_X_mul, he, coeff_succ_X_mul, hxx, coeff_succ_X_mul, hz]
    unfold Int.ModEq
    omega
  · conv_lhs => rw [eq]
    have h2 : coeff (2*k+2) A = coeff (k+1) (G ρ) := by
      rw [show 2*k+2 = 2*(k+1) by omega, he]
    rw [map_add, map_sub, map_add, map_add, coeff_C_mul, coeff_C_mul, coeff_C_mul,
      h2, show 2*k+2 = 2*k+1+1 by omega, coeff_succ_X_mul, ho,
      coeff_succ_X_mul, coeff_succ_X_mul, he, coeff_succ_X_mul, coeff_succ_X_mul, hy]
    unfold Int.ModEq
    omega

end Base

open Polynomial Matrix

/-! ## Moment functionals and the two decimations -/
section Moment

private abbrev P := Polynomial ℤ
private def M (g : ℕ → ℤ) := prev (fun k => g (2*k))
private def N (g : ℕ → ℤ) (k : ℕ) := (M g (k+2) - 2 * M g (k+1) + M g k) / 2
private def A (g : ℕ → ℤ) (d i : ℕ) : P →ₗ[ℤ] ℤ :=
  lsum fun k => LinearMap.mul ℤ ℤ (g (d*k+i))

variable {g : ℕ → ℤ}

@[simp] private theorem A_X (f : ℕ → ℤ) (d i k : ℕ) :
    A f d i (X^k) = f (d*k+i) := by
  simp [A, lsum_apply, sum_def, support_X_pow]

@[simp] private theorem A_one (f : ℕ → ℤ) (d i : ℕ) :
    A f d i 1 = f i := by simpa using A_X f d i 0

@[simp] private theorem A_C (f : ℕ → ℤ) (d i : ℕ) (a : ℤ) (p : P) :
    A f d i (C a * p) = a * A f d i p := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_mul]

private theorem A_shift (f : ℕ → ℤ) (d i k : ℕ) (p : P) :
    A f d i (X^k * p) = A f d (d*k+i) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add, map_add, map_add, hp, hq]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, mul_left_comm, ← pow_add, A_C, A_C, A_X, A_X]
    ring_nf

private theorem A_comp (f : ℕ → ℤ) (d i k : ℕ) (p : P) :
    A f d i (p.comp (X^k)) = A f (d*k) i p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp, map_add, map_add, hp, hq]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, X_pow_comp, ← pow_mul,
      A_C, A_C, A_X, A_X, mul_assoc]

private theorem A_mul (f : ℕ → ℤ) (d i : ℕ) (p : P) (r : ℕ) :
    A f d i ((r : P) * p) = (r : ℤ) * A f d i p := by
  simpa using A_C f d i (r : ℤ) p

private theorem A_two (f : ℕ → ℤ) (d i : ℕ) (p : P) :
    A f d i (2*p) = 2*A f d i p := by simpa using A_mul f d i p 2

private theorem A_four (f : ℕ → ℤ) (d i : ℕ) (p : P) :
    A f d i (4*p) = 4*A f d i p := by simpa using A_mul f d i p 4

private theorem A_congr (f : ℕ → ℤ) (d i : ℕ) (p q : P) (r : ℕ)
    (h : ∃ s : P, p = q + r*s) : A f d i p ≡ A f d i q [ZMOD r] := by
  obtain ⟨s,rfl⟩ := h
  rw [map_add, A_mul, Int.modEq_comm, Int.modEq_iff_dvd, add_sub_cancel_left]
  exact dvd_mul_right _ _

private theorem Rec.M0 (h : Rec g) : M g 0 = 0 ∧ M g 1 = 1 := ⟨rfl,h.init⟩

private theorem Rec.Meven (h : Rec g) (k : ℕ) :
    M g (2*k) ≡ 2*M g k + 8*(prev g k - prev (prev g) k) [ZMOD 16] := by
  cases k with
  | zero => simp [M,prev]
  | succ k =>
    rw [show 2*(k+1) = (2*k+1)+1 by omega]
    change g (2*(2*k+1)) ≡ 2*g (2*k) + 8*(g k - prev g k) [ZMOD 16]
    rw [show 2*(2*k+1) = 2*(2*k)+2 by omega]
    have a := h.even (2*k)
    have b := h.odd k
    have c : prev g (2*k) ≡ 8*prev g k [ZMOD 16] := by
      cases k with
      | zero => rfl
      | succ k =>
        rw [show 2*(k+1) = (2*k+1)+1 by omega]
        exact h.odd k
    unfold Int.ModEq at *
    omega

private theorem Rec.Modd (h : Rec g) (k : ℕ) :
    M g (2*k+1) ≡ M g (k+1) - M g k [ZMOD 16] := by
  cases k with
  | zero => simp [M,prev]
  | succ k =>
    change g (2*(2*(k+1))) ≡ g (2*(k+1)) - g (2*k) [ZMOD 16]
    rw [show 2*(2*(k+1)) = 2*(2*k+1)+2 by omega]
    have a := h.even (2*k+1)
    have b := h.odd k
    rw [show 2*k+1+1 = 2*(k+1) by omega] at a
    simp only [prev] at a
    unfold Int.ModEq at *
    omega

private theorem Rec.Mpar (h : Rec g) (k : ℕ) : M g k ≡ k [ZMOD 2] := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hz : k = 0
    · subst k; exact Int.ModEq.refl 0
    by_cases ho : k = 1
    · subst k; rw [h.M0.2]; norm_num
    obtain ⟨i,rfl | rfl⟩ : ∃ i, k = 2*i ∨ k = 2*i+1 := ⟨k/2,by omega⟩
    · have := h.Meven i; unfold Int.ModEq at *; omega
    · have := h.Modd i
      have hi := ih i (by omega)
      have hj := ih (i+1) (by omega)
      unfold Int.ModEq at *
      omega

private theorem Rec.Neq (h : Rec g) (k : ℕ) :
    2 * N g k = M g (k+2) - 2 * M g (k+1) + M g k := by
  have a := h.Mpar k
  have b := h.Mpar (k+2)
  unfold Int.ModEq at *
  unfold N
  omega

private theorem Rec.Neven (h : Rec g) (k : ℕ) : N g (2*k) ≡ 2*M g k [ZMOD 4] := by
  have a := h.Neq (2*k)
  have b := h.Meven k
  have c := h.Modd k
  have e := h.Meven (k+1)
  rw [show 2*(k+1) = 2*k+2 by omega] at e
  unfold Int.ModEq at *
  omega

private theorem Rec.Nodd (h : Rec g) (k : ℕ) :
    N g (2*k+1) ≡ N g k - M g (k+1) - M g k [ZMOD 4] := by
  have a := h.Neq (2*k+1)
  have b := h.Neq k
  have c := h.Modd k
  have d := h.Meven (k+1)
  have e := h.Modd (k+1)
  rw [show 2*(k+1) = 2*k+1+1 by omega] at d e
  obtain ⟨u,hu⟩ := Int.modEq_iff_dvd.mp c
  obtain ⟨v,hv⟩ := Int.modEq_iff_dvd.mp d
  obtain ⟨w,hw⟩ := Int.modEq_iff_dvd.mp e
  apply Int.modEq_iff_dvd.mpr
  refine ⟨2*u - 4*v + 2*w + 2*(prev g (k+1) - prev (prev g) (k+1)), ?_⟩
  rw [show 2*k+1+1+1 = 2*k+1+2 by omega, show k+1+1=k+2 by omega] at hw
  apply mul_left_cancel₀ (show (2:ℤ) ≠ 0 by decide)
  linear_combination b - a + hu - 2*hv + hw

end Moment

/-! ## Binary steps for the cubic substitution -/
section Step

variable {g : ℕ → ℤ}
private def Z : P := X^3 + X^2

private theorem Rec.M0poly (h : Rec g) (i : ℕ) (p : P) :
    A (M g) 2 (2*i) p ≡ 2*A (M g) 1 i p [ZMOD 4] := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add]
    exact (hp.add hq).trans (by unfold Int.ModEq; congr 1; ring)
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial]
    simp only [A_C,A_X,one_mul]
    have H : M g (2*n+(2*i)) ≡ 2*M g (n+i) [ZMOD 4] := by
      rw [show 2*n+(2*i) = 2*(n+i) by omega]
      have := h.Meven (n+i)
      simp only [Int.modEq_iff_dvd] at *
      omega
    exact (H.mul_left a).trans (by unfold Int.ModEq; congr 1; ring)

private theorem Rec.M1poly (h : Rec g) (i : ℕ) (p : P) :
    A (M g) 2 (2*i+1) p ≡ A (M g) 1 (i+1) p - A (M g) 1 i p [ZMOD 4] := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add]
    exact (hp.add hq).trans (by unfold Int.ModEq; congr 1; ring)
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial]
    simp only [A_C,A_X,one_mul]
    have H : M g (2*n+(2*i+1)) ≡ M g (n+(i+1)) - M g (n+i) [ZMOD 4] := by
      rw [show 2*n+(2*i+1) = 2*(n+i)+1 by omega, show n+(i+1) = n+i+1 by omega]
      have := h.Modd (n+i)
      simp only [Int.modEq_iff_dvd] at *
      omega
    exact (H.mul_left a).trans (by unfold Int.ModEq; congr 1; ring)

private theorem Rec.N0poly (h : Rec g) (i : ℕ) (p : P) :
    A (N g) 2 (2*i) p ≡ 2*A (M g) 1 i p [ZMOD 4] := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add]
    exact (hp.add hq).trans (by unfold Int.ModEq; congr 1; ring)
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial]
    simp only [A_C,A_X,one_mul]
    have H : N g (2*n+(2*i)) ≡ 2*M g (n+i) [ZMOD 4] := by
      rw [show 2*n+(2*i) = 2*(n+i) by omega]
      have := h.Neven (n+i)
      simp only [Int.modEq_iff_dvd] at *
      omega
    exact (H.mul_left a).trans (by unfold Int.ModEq; congr 1; ring)

private theorem Rec.N1poly (h : Rec g) (i : ℕ) (p : P) :
    A (N g) 2 (2*i+1) p ≡ A (N g) 1 i p - A (M g) 1 (i+1) p - A (M g) 1 i p [ZMOD 4] := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add]
    exact (hp.add hq).trans (by unfold Int.ModEq; congr 1; ring)
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial]
    simp only [A_C,A_X,one_mul]
    have H : N g (2*n+(2*i+1)) ≡ N g (n+i) - M g (n+(i+1)) - M g (n+i) [ZMOD 4] := by
      rw [show 2*n+(2*i+1) = 2*(n+i)+1 by omega, show n+(i+1) = n+i+1 by omega]
      have := h.Nodd (n+i)
      simp only [Int.modEq_iff_dvd] at *
      omega
    exact (H.mul_left a).trans (by unfold Int.ModEq; congr 1; ring)

private theorem Zdouble (n : ℕ) : ∃ p : P, Z^(4*n) = (Z^(2*n)).comp (X^2) + 4*p := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨p,hp⟩ := ih
    have h : Z^4 = (Z^2).comp (X^2) + 4 * (X^11 + X^10 + X^9) := by
      simp only [Z,add_comp,pow_comp,X_comp]
      ring
    refine ⟨p*Z^4 + (Z^(2*n)).comp (X^2) * (X^11 + X^10 + X^9), ?_⟩
    rw [mul_add, mul_one, pow_add, hp, mul_add 2 n, mul_one, pow_add Z (2*n), mul_comp]
    linear_combination (Z^(2*n)).comp (X^2) * h

private theorem Zstep0 (f : ℕ → ℤ) (i n : ℕ) :
    A f 1 i (Z^(2*(2*n))) ≡ A f 2 i (Z^(2*n)) [ZMOD 4] := by
  rw [show 2*(2*n) = 4*n by omega]
  have t := A_congr f 1 i _ _ 4 (Zdouble n)
  rw [A_comp,one_mul] at t
  exact t

private theorem Zstep1 (f : ℕ → ℤ) (i n : ℕ) :
    A f 1 i (Z^(2*(2*n+1))) ≡ A f 2 (4+i) (Z^(2*n)) +
      2*A f 2 (5+i) (Z^(2*n)) + A f 2 (6+i) (Z^(2*n)) [ZMOD 4] := by
  obtain ⟨p,hp⟩ := Zdouble n
  let q := (Z^(2*n)).comp (X^2)
  have h : Z^(2*(2*n+1)) = (X^4*q + 2*(X^5*q) + X^6*q) + 4*(p*Z^2) := by
    rw [show 2*(2*n+1)=4*n+2 by omega,pow_add,hp]
    dsimp [q,Z]
    dsimp [Z] at *
    ring
  rw [h, map_add, A_four, map_add, map_add, A_two, A_shift, A_shift, A_shift]
  simp only [q,one_mul,A_comp,Int.modEq_iff_dvd]
  omega

end Step

/-! ## The twelve moment congruences -/
section Cert

variable {g : ℕ → ℤ}

private structure State (g : ℕ → ℤ) (n : ℕ) (a : ℤ) : Prop where
  hM0 : A (M g) 1 0 (Z^(2*n)) ≡ 0 [ZMOD 4]
  hM1 : A (M g) 1 1 (Z^(2*n)) ≡ a [ZMOD 4]
  hM2 : A (M g) 1 2 (Z^(2*n)) ≡ 2*a [ZMOD 4]
  hM3 : A (M g) 1 3 (Z^(2*n)) ≡ a [ZMOD 4]
  hM4 : A (M g) 1 4 (Z^(2*n)) ≡ 0 [ZMOD 4]
  hM5 : A (M g) 1 5 (Z^(2*n)) ≡ -a [ZMOD 4]
  hM6 : A (M g) 1 6 (Z^(2*n)) ≡ 2*a [ZMOD 4]
  hN0 : A (N g) 1 0 (Z^(2*n)) ≡ 0 [ZMOD 4]
  hN1 : A (N g) 1 1 (Z^(2*n)) ≡ -a [ZMOD 4]
  hN2 : A (N g) 1 2 (Z^(2*n)) ≡ 2*a [ZMOD 4]
  hN3 : A (N g) 1 3 (Z^(2*n)) ≡ 0 [ZMOD 4]
  hN4 : A (N g) 1 4 (Z^(2*n)) ≡ 0 [ZMOD 4]

private theorem Rec.state0 (h : Rec g) : State g 0 1 := by
  obtain ⟨m0,m1⟩ := h.M0
  have m2 := h.Meven 1
  have m3 := h.Modd 1
  have m4 := h.Meven 2
  have m5 := h.Modd 2
  have m6 := h.Meven 3
  have n0 := h.Neven 0
  have n1 := h.Nodd 0
  have n2 := h.Neven 1
  have n3 := h.Nodd 1
  have n4 := h.Neven 2
  constructor <;> norm_num only [mul_zero,pow_zero,A_one,Int.modEq_iff_dvd] at * <;> omega

private theorem Rec.stateEven (h : Rec g) (n : ℕ) (a : ℤ) (t : State g n a) :
    State g (2*n) a := by
  rcases t with ⟨hM0,hM1,hM2,hM3,hM4,hM5,hM6,hN0,hN1,hN2,hN3,hN4⟩
  have pM0 := h.M0poly 0 (Z^(2*n))
  have pM1 := h.M1poly 0 (Z^(2*n))
  have pM2 := h.M0poly 1 (Z^(2*n))
  have pM3 := h.M1poly 1 (Z^(2*n))
  have pM4 := h.M0poly 2 (Z^(2*n))
  have pM5 := h.M1poly 2 (Z^(2*n))
  have pM6 := h.M0poly 3 (Z^(2*n))
  have pN0 := h.N0poly 0 (Z^(2*n))
  have pN1 := h.N1poly 0 (Z^(2*n))
  have pN2 := h.N0poly 1 (Z^(2*n))
  have pN3 := h.N1poly 1 (Z^(2*n))
  have pN4 := h.N0poly 2 (Z^(2*n))
  constructor
  · have := Zstep0 (M g) 0 n
    clear * - this pM0 hM0
    norm_num only [Int.modEq_iff_dvd] at *
    omega
  · have := Zstep0 (M g) 1 n
    clear * - this pM1 hM0 hM1
    norm_num only [Int.modEq_iff_dvd] at *
    omega
  · have := Zstep0 (M g) 2 n
    clear * - this pM2 hM1
    norm_num only [Int.modEq_iff_dvd] at *
    omega
  · have := Zstep0 (M g) 3 n
    clear * - this pM3 hM1 hM2
    norm_num only [Int.modEq_iff_dvd] at *
    omega
  · have := Zstep0 (M g) 4 n
    clear * - this pM4 hM2
    norm_num only [Int.modEq_iff_dvd] at *
    omega
  · have := Zstep0 (M g) 5 n
    clear * - this pM5 hM2 hM3
    norm_num only [Int.modEq_iff_dvd] at *
    omega
  · have := Zstep0 (M g) 6 n
    clear * - this pM6 hM3
    norm_num only [Int.modEq_iff_dvd] at *
    omega
  · have := Zstep0 (N g) 0 n
    clear * - this pN0 hM0
    norm_num only [Int.modEq_iff_dvd] at *
    omega
  · have := Zstep0 (N g) 1 n
    clear * - this pN1 hN0 hM1 hM0
    norm_num only [Int.modEq_iff_dvd] at *
    omega
  · have := Zstep0 (N g) 2 n
    clear * - this pN2 hM1
    norm_num only [Int.modEq_iff_dvd] at *
    omega
  · have := Zstep0 (N g) 3 n
    clear * - this pN3 hN1 hM2 hM1
    norm_num only [Int.modEq_iff_dvd] at *
    omega
  · have := Zstep0 (N g) 4 n
    clear * - this pN4 hM2
    norm_num only [Int.modEq_iff_dvd] at *
    omega

private theorem Rec.stateOdd (h : Rec g) (n : ℕ) (a : ℤ) (t : State g n a) :
    State g (2*n+1) (2*a) := by
  rcases t with ⟨hM0,hM1,hM2,hM3,hM4,hM5,hM6,hN0,hN1,hN2,hN3,hN4⟩
  have pM4 := h.M0poly 2 (Z^(2*n))
  have pM5 := h.M1poly 2 (Z^(2*n))
  have pM6 := h.M0poly 3 (Z^(2*n))
  have pM7 := h.M1poly 3 (Z^(2*n))
  have pM8 := h.M0poly 4 (Z^(2*n))
  have pM9 := h.M1poly 4 (Z^(2*n))
  have pM10 := h.M0poly 5 (Z^(2*n))
  have pM11 := h.M1poly 5 (Z^(2*n))
  have pM12 := h.M0poly 6 (Z^(2*n))
  have pN4 := h.N0poly 2 (Z^(2*n))
  have pN5 := h.N1poly 2 (Z^(2*n))
  have pN6 := h.N0poly 3 (Z^(2*n))
  have pN7 := h.N1poly 3 (Z^(2*n))
  have pN8 := h.N0poly 4 (Z^(2*n))
  have pN9 := h.N1poly 4 (Z^(2*n))
  have pN10 := h.N0poly 5 (Z^(2*n))
  constructor
  · have := Zstep1 (M g) 0 n
    clear * - this pM4 hM2 pM5 hM3 pM6
    norm_num only [Int.modEq_iff_dvd] at *
    omega
  · have := Zstep1 (M g) 1 n
    clear * - this pM5 hM2 hM3 pM6 pM7 hM4
    norm_num only [Int.modEq_iff_dvd] at *
    omega
  · have := Zstep1 (M g) 2 n
    clear * - this pM6 hM3 pM7 hM4 pM8
    norm_num only [Int.modEq_iff_dvd] at *
    omega
  · have := Zstep1 (M g) 3 n
    clear * - this pM7 hM3 hM4 pM8 pM9 hM5
    norm_num only [Int.modEq_iff_dvd] at *
    omega
  · have := Zstep1 (M g) 4 n
    clear * - this pM8 hM4 pM9 hM5 pM10
    norm_num only [Int.modEq_iff_dvd] at *
    omega
  · have := Zstep1 (M g) 5 n
    clear * - this pM9 hM4 hM5 pM10 pM11 hM6
    norm_num only [Int.modEq_iff_dvd] at *
    omega
  · have := Zstep1 (M g) 6 n
    clear * - this pM10 hM5 pM11 hM6 pM12
    norm_num only [Int.modEq_iff_dvd] at *
    omega
  · have := Zstep1 (N g) 0 n
    clear * - this pN4 hM2 pN5 hN2 hM3 pN6
    norm_num only [Int.modEq_iff_dvd] at *
    omega
  · have := Zstep1 (N g) 1 n
    clear * - this pN5 hN2 hM3 hM2 pN6 pN7 hN3 hM4
    norm_num only [Int.modEq_iff_dvd] at *
    omega
  · have := Zstep1 (N g) 2 n
    clear * - this pN6 hM3 pN7 hN3 hM4 pN8
    norm_num only [Int.modEq_iff_dvd] at *
    omega
  · have := Zstep1 (N g) 3 n
    clear * - this pN7 hN3 hM4 hM3 pN8 pN9 hN4 hM5
    norm_num only [Int.modEq_iff_dvd] at *
    omega
  · have := Zstep1 (N g) 4 n
    clear * - this pN8 hM4 pN9 hN4 hM5 pN10
    norm_num only [Int.modEq_iff_dvd] at *
    omega

private theorem Rec.cert (h : Rec g) (n : ℕ) : ∃ a, State g n a := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n; exact ⟨_,h.state0⟩
    obtain ⟨a,ha⟩ := ih (n/2) (by omega)
    rcases show n = 2*(n/2) ∨ n = 2*(n/2)+1 by omega with he|ho
    · rw [he]; exact ⟨_,h.stateEven _ _ ha⟩
    · rw [ho]; exact ⟨_,h.stateOdd _ _ ha⟩

end Cert

/-! ## Reduction to the binary sequence w -/
section Push

variable {g : ℕ → ℤ}

private def eps (j : ℕ) : ℤ := if j = 0 then 1 else 0
private def T (g : ℕ → ℤ) (i j : ℕ) : ℤ := A (N g) 1 i (Z^j)
private def w (g : ℕ → ℤ) (j : ℕ) := T g 1 j + T g 2 j

private theorem Rec.parPair (h : Rec g) (i : ℕ) (p : P) :
    A (M g) 1 (i+1) p + A (M g) 1 i p ≡ p.eval 1 [ZMOD 2] := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add,map_add,eval_add]
    simp only [Int.modEq_iff_dvd] at *
    omega
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, A_C, A_C, A_X, A_X, ← mul_add,
      eval_mul,eval_C,eval_pow,eval_X,one_pow]
    apply Int.ModEq.mul_left
    have a1 := h.Mpar (1*n+(i+1))
    have a2 := h.Mpar (1*n+i)
    simp only [Int.modEq_iff_dvd] at *
    omega

private theorem Zhalf (n : ℕ) : ∃ p : P, Z^(2*n) = (Z^n).comp (X^2) + 2*p := by
    induction n with
    | zero => exact ⟨0,by simp⟩
    | succ n ih =>
      obtain ⟨q,hq⟩ := ih
      refine ⟨q*Z^2 + (Z^n).comp (X^2)*X^5,?_⟩
      rw [mul_add,mul_one,pow_add,hq,pow_succ Z n,mul_comp]
      simp only [Z,add_comp,pow_comp,X_comp]
      ring

private theorem Rec.parStep (h : Rec g) (i n : ℕ) :
    T g (2*i+1) (2*n) ≡ T g i n + eps n [ZMOD 2] := by
  have hp := Zhalf n
  have a := A_congr (N g) 1 (2*i+1) _ _ 2 hp
  rw [A_comp,one_mul] at a
  have b := h.N1poly i (Z^n)
  have c := h.parPair i (Z^n)
  have d : eval 1 (Z^n) ≡ eps n [ZMOD 2] := by
    cases n with
    | zero => simp [eps]
    | succ n =>
      rw [pow_succ,eval_mul,show eval 1 Z = 2 by simp [Z]]
      simp only [eps,Nat.succ_ne_zero,if_false,Int.modEq_iff_dvd]
      omega
  unfold T
  simp only [Int.modEq_iff_dvd] at *
  omega

private theorem Tstep (g : ℕ → ℤ) (i n : ℕ) :
    T g i (n+1) = T g (i+3) n + T g (i+2) n := by
  unfold T
  rw [pow_succ',show Z*Z^n = X^3*Z^n + X^2*Z^n by rw [← add_mul]; rfl,
    map_add,A_shift,A_shift,one_mul,one_mul,add_comm 3,add_comm 2]

private theorem Rec.evenT (h : Rec g) (n : ℕ) :
    T g 0 (2*n) ≡ 0 [ZMOD 2] ∧ T g 1 (2*n) ≡ eps n [ZMOD 2] ∧
    T g 2 (2*n) ≡ 0 [ZMOD 2] ∧ T g 3 (2*n) ≡ 0 [ZMOD 2] ∧
    T g 4 (2*n) ≡ 0 [ZMOD 2] := by
  obtain ⟨a,t⟩ := h.cert n
  have ha := t.hN0
  have hb := t.hN1
  have hc := t.hN2
  have hd := t.hN3
  have he := t.hN4
  have hf : a ≡ eps n [ZMOD 2] := by
    have hg := t.hM1
    have hh := t.hM0
    have hj := h.parPair 0 (Z^(2*n))
    have hk : eval 1 (Z^(2*n)) ≡ eps n [ZMOD 2] := by
      cases n with
      | zero => simp [eps]
      | succ n =>
        rw [show 2*(n+1) = 2*n+1+1 by omega,pow_succ,eval_mul,show eval 1 Z = 2 by simp [Z]]
        simp only [eps,Nat.succ_ne_zero,if_false,Int.modEq_iff_dvd]
        omega
    norm_num only [Int.modEq_iff_dvd] at *
    omega
  unfold T
  norm_num only [Int.modEq_iff_dvd] at *
  omega

private theorem Rec.Nsix (h : Rec g) (n : ℕ) : T g 6 (2*n) ≡ 0 [ZMOD 2] := by
  have hp := Zhalf n
  have a := A_congr (N g) 1 6 _ _ 2 hp
  rw [A_comp,one_mul] at a
  have b := h.N0poly 3 (Z^n)
  unfold T
  norm_num only [Int.modEq_iff_dvd] at *
  omega

private theorem Rec.push (h : Rec g) (n : ℕ) :
    T g 0 n ≡ 0 [ZMOD 2] ∧ T g 1 n ≡ eps n [ZMOD 2] ∧
    T g 3 n ≡ T g 2 n [ZMOD 2] ∧ T g 4 n ≡ T g 2 n [ZMOD 2] := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨i,rfl|rfl⟩ : ∃ i, n = 2*i ∨ n = 2*i+1 := ⟨n/2,by omega⟩
    · have := h.evenT i
      rw [show eps (2*i) = eps i by simp [eps]]
      simp only [Int.modEq_iff_dvd] at *
      omega
    · obtain ⟨_,_,hc,_⟩ := ih i (by omega)
      have a := h.evenT i
      have b := h.parStep 2 i
      have c := h.parStep 3 i
      have d := h.Nsix i
      rw [Tstep,Tstep,Tstep,Tstep,Tstep]
      norm_num only [Int.modEq_iff_dvd,eps,Nat.succ_ne_zero,if_false] at *
      omega

private theorem Rec.wEven (h : Rec g) (n : ℕ) : w g (2*n) ≡ eps n [ZMOD 2] := by
  have := h.evenT n
  unfold w
  simp only [Int.modEq_iff_dvd] at *
  omega

private theorem Rec.wOdd (h : Rec g) (n : ℕ) : w g (2*n+1) ≡ w g n [ZMOD 2] := by
  have a := h.evenT n
  have b := h.parStep 2 n
  have c := (h.push n).2.1
  unfold w
  rw [Tstep,Tstep]
  norm_num only [Int.modEq_iff_dvd] at *
  omega

end Push

/-! ## Chebyshev polynomials and their pairings -/
section Ortho

variable {g : ℕ → ℤ}

/-- Shifted Chebyshev polynomials, starting with the zero polynomial. -/
private def u : ℕ → P
  | 0 => 0
  | 1 => 1
  | n+2 => X*u (n+1) - u n

private theorem uStep (i : ℕ) : u (i+2) = X*u (i+1)-u i := by rw [u]

private def v (n : ℕ) := u (n+1) + u n

private theorem uAdd (i j : ℕ) :
    u (i+j+1) = u (i+1)*u (j+1) - u i*u j := by
  induction j generalizing i with
  | zero => simp [u]
  | succ j ih =>
    rw [show i+(j+1)+1=(i+1)+j+1 by omega,ih,uStep i,uStep j]
    ring

private theorem uEven (i : ℕ) : u (2*i) = 2*(u (i+1)*u i) - X*(u i*u i) := by
  cases i with
  | zero => simp [u]
  | succ i =>
    rw [show 2*(i+1) = (i+1)+i+1 by omega,uAdd,uStep i]
    ring

private theorem uOdd (i : ℕ) : u (2*i+1) = u (i+1)*u (i+1) - u i*u i := by
  rw [two_mul,uAdd]

private theorem uAtZero (i : ℕ) : eval 0 (u i) ≡ i [ZMOD 2] := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    match i with
    | 0 => simp [u]
    | 1 => simp [u]
    | j+2 =>
      have := ih j (by omega)
      rw [u,eval_sub,eval_mul,eval_X,zero_mul]
      simp only [Int.modEq_iff_dvd] at *
      omega

private theorem uAtTwo (i : ℕ) : eval 2 (u i) = i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    match i with
    | 0 => simp [u]
    | 1 => simp [u]
    | j+2 =>
      rw [u,eval_sub,eval_mul,eval_X,ih j (by omega),ih (j+1) (by omega)]
      omega

private theorem A_sq (f : ℕ → ℤ) (i : ℕ) (p : P) :
    A f 1 i (p*p) ≡ A f 2 i p [ZMOD 2] := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [show (p+q)*(p+q)=p*p+q*q+2*(p*q) by ring,map_add,map_add,A_two,map_add]
    simp only [Int.modEq_iff_dvd] at *
    omega
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,show C a*X^n*(C a*X^n)=C a*(C a*X^(2*n)) by
      rw [two_mul,pow_add]; ring,A_C,A_C,A_C,A_X,A_X,one_mul,← mul_assoc]
    apply Int.ModEq.mul_right
    rcases Int.even_or_odd a with ⟨k,hk⟩|⟨k,hk⟩
    · rw [hk,Int.modEq_iff_dvd]
      exact ⟨k-2*k*k,by ring⟩
    · rw [hk,Int.modEq_iff_dvd]
      exact ⟨-k-2*k*k,by ring⟩

private theorem Rec.wSq (h : Rec g) (p : P) :
    A (w g) 1 0 (p*p) ≡ eval 0 p [ZMOD 2] := by
  apply (A_sq _ _ _).trans
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,eval_add]; exact hp.add hq
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,A_C,A_X,eval_mul,eval_C,eval_pow,eval_X,add_zero]
    apply Int.ModEq.mul_left
    simpa [zero_pow_eq,eps] using h.wEven n

private theorem Rec.wXSq (h : Rec g) (p : P) :
    A (w g) 1 0 (X*(p*p)) ≡ A (w g) 1 0 p [ZMOD 2] := by
  rw [show X*(p*p) = X^1*(p*p) by rw [pow_one],A_shift,one_mul,add_zero]
  apply (A_sq _ _ _).trans
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add]; exact hp.add hq
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,A_C,A_X,A_C,A_X,one_mul,add_zero]
    exact (h.wOdd n).mul_left a

private theorem Rec.wu (h : Rec g) (n : ℕ) :
    A (w g) 1 0 (u n) ≡ (if n=0 then 0 else 1) [ZMOD 2] := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n; simp [u]
    obtain ⟨i,rfl|rfl⟩ : ∃ i, n = 2*i ∨ n = 2*i+1 := ⟨n/2,by omega⟩
    · have a := ih i (by omega)
      have b := h.wXSq (u i)
      rw [uEven,map_sub,A_two]
      rw [if_neg (show i ≠ 0 by omega)] at a
      rw [if_neg hn]
      simp only [Int.modEq_iff_dvd] at *
      omega
    · have a := h.wSq (u i)
      have b := h.wSq (u (i+1))
      have c := uAtZero i
      have d := uAtZero (i+1)
      rw [uOdd,map_sub,if_neg hn]
      simp only [Int.modEq_iff_dvd] at *
      omega

private theorem Rec.wuu (h : Rec g) (i j : ℕ) :
    A (w g) 1 0 (u i*u j) ≡ (min i j : ℕ) [ZMOD 2] := by
  induction i generalizing j with
  | zero => simp [u]
  | succ i ih =>
    cases j with
    | zero => simp [u]
    | succ j =>
      have a := h.wu (i+j+1)
      rw [if_neg (by omega),uAdd,map_sub] at a
      have b := ih j
      simp only [Int.modEq_iff_dvd] at *
      omega

private theorem Rec.wvu (h : Rec g) (i j : ℕ) :
    A (w g) 1 0 (v i*u j) ≡ (if i<j then 1 else 0) [ZMOD 2] := by
  have a := h.wuu i j
  have b := h.wuu (i+1) j
  rw [v,add_mul,map_add]
  simp only [Int.modEq_iff_dvd] at *
  split <;> omega

private theorem Rec.wvv (h : Rec g) (i j : ℕ) :
    A (w g) 1 0 (v i*v j) ≡ (if i=j then 1 else 0) [ZMOD 2] := by
  have a := h.wvu i j
  have b := h.wvu i (j+1)
  rw [show v j = u (j+1)+u j from rfl,mul_add,map_add]
  simp only [Int.modEq_iff_dvd] at *
  split_ifs at * <;> omega

private theorem Rec.wXuu (h : Rec g) (i j : ℕ) :
    A (w g) 1 0 (X*(u (i+1)*u (j+1))) ≡ (if i=j then 1 else 0) [ZMOD 2] := by
  have a := h.wuu i (j+1)
  have b := h.wuu (i+2) (j+1)
  rw [← mul_assoc,show X*u (i+1)=u (i+2)+u i by rw [uStep i]; ring,add_mul,map_add]
  simp only [Int.modEq_iff_dvd] at *
  split <;> omega

end Ortho

/-! ## Six shifted functionals and two lifted zeros -/
section Lift

variable {g : ℕ → ℤ}

private def L (g : ℕ → ℤ) (i : ℕ) : P →ₗ[ℤ] ℤ :=
  A (N g) 1 (i+1) - A (N g) 1 i

private def D (g : ℕ → ℤ) := A (N g) 1 1

private theorem Lshift (g : ℕ → ℤ) (i k : ℕ) (p : P) :
    L g i (X^k*p) = L g (k+i) p := by
  simp only [L,LinearMap.sub_apply,A_shift,one_mul,add_assoc]

private theorem Lx (g : ℕ → ℤ) (i : ℕ) (p : P) : L g i (X*p) = L g (i+1) p := by
  simpa [add_comm] using Lshift g i 1 p

private theorem Lz (g : ℕ → ℤ) (i : ℕ) (p : P) :
    L g i ((X*p).comp Z) = L g (3+i) (p.comp Z) + L g (2+i) (p.comp Z) := by
  rw [mul_comp,X_comp,show Z*p.comp Z = X^3*p.comp Z + X^2*p.comp Z by
    rw [← add_mul]; rfl,map_add,Lshift,Lshift]

private theorem Rec.L0 (h : Rec g) (p : P) :
    L g 0 (p.comp Z) ≡ eval 0 p [ZMOD 2] := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [add_comp,map_add,eval_add]
    exact hp.add hq
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,mul_comp,C_comp,X_pow_comp]
    simp only [L,LinearMap.sub_apply,A_C,← mul_sub,eval_mul,eval_C,eval_pow,eval_X,zero_pow_eq]
    apply Int.ModEq.mul_left
    have := h.push n
    norm_num only [T,w,eps,Int.modEq_iff_dvd] at *
    omega

private theorem Rec.L1 (h : Rec g) (p : P) :
    L g 1 (p.comp Z) ≡ A (w g) 1 0 p [ZMOD 2] := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [add_comp,map_add,map_add]
    exact hp.add hq
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,mul_comp,C_comp,X_pow_comp]
    simp only [L,LinearMap.sub_apply,A_C,← mul_sub,A_X,one_mul,add_zero]
    apply Int.ModEq.mul_left
    have := h.push n
    norm_num only [T,w,eps,Int.modEq_iff_dvd] at *
    omega

private theorem Rec.L2 (h : Rec g) (p : P) :
    L g 2 (p.comp Z) ≡ 0 [ZMOD 2] := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [add_comp,map_add]
    simpa using hp.add hq
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,mul_comp,C_comp,X_pow_comp]
    simp only [L,LinearMap.sub_apply,A_C,← mul_sub]
    conv_rhs => rw [← mul_zero a]
    apply Int.ModEq.mul_left
    have := h.push n
    norm_num only [T,w,eps,Int.modEq_iff_dvd] at *
    omega

private theorem Rec.L3 (h : Rec g) (p : P) :
    L g 3 (p.comp Z) ≡ 0 [ZMOD 2] := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [add_comp,map_add]
    simpa using hp.add hq
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,mul_comp,C_comp,X_pow_comp]
    simp only [L,LinearMap.sub_apply,A_C,← mul_sub]
    conv_rhs => rw [← mul_zero a]
    apply Int.ModEq.mul_left
    have := h.push n
    norm_num only [T,w,eps,Int.modEq_iff_dvd] at *
    omega

private theorem Rec.L4 (h : Rec g) (p : P) :
    L g 4 (p.comp Z) ≡ A (w g) 1 0 (X*p) [ZMOD 2] := by
  have a := h.L1 (X*p)
  have b := h.L3 p
  rw [Lz] at a
  norm_num only [Int.modEq_iff_dvd] at *
  omega

private theorem Rec.L5 (h : Rec g) (p : P) :
    L g 5 (p.comp Z) ≡ A (w g) 1 0 (X*p) [ZMOD 2] := by
  have a := h.L2 (X*p)
  have b := h.L4 p
  rw [Lz] at a
  norm_num only [Int.modEq_iff_dvd] at *
  omega

private theorem Rec.DZ (h : Rec g) (p : P) :
    D g (p.comp Z) ≡ eval 0 p [ZMOD 2] := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp,map_add,eval_add]; exact hp.add hq
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,mul_comp,C_comp,X_pow_comp,D,A_C,eval_mul,eval_C,
      eval_pow,eval_X,zero_pow_eq]
    exact ((h.push n).2.1).mul_left a

private theorem uSqLift (n : ℕ) : ∃ p : P, u n*u n = p.comp (X^2) := by
  induction n with
  | zero => exact ⟨0,by simp [u]⟩
  | succ n ih =>
    obtain ⟨q,hq⟩ := ih
    have h : ∃ p : P, u (2*n+1) = p.comp (X^2) := by
      clear hq
      induction n using Nat.strong_induction_on with
      | h n ih =>
        match n with
        | 0 => exact ⟨1,by simp [u]⟩
        | 1 => exact ⟨X-1,by norm_num [u,sub_comp]; ring⟩
        | j+2 =>
          obtain ⟨a,ha⟩ := ih j (by omega)
          obtain ⟨b,hb⟩ := ih (j+1) (by omega)
          refine ⟨(X-2)*b-a,?_⟩
          rw [show 2*(j+2)+1=(2*j+1)+4 by omega,show 2*(j+1)+1=(2*j+1)+2 by omega] at *
          rw [sub_comp,mul_comp,sub_comp,X_comp,ofNat_comp,← ha,← hb]
          generalize 2*j+1 = k
          rw [show k+4=k+2+2 by omega,uStep (k+2),uStep (k+1),uStep k]
          ring
    obtain ⟨p,hp⟩ := h
    exact ⟨p+q,by rw [add_comp,← hp,← hq,uOdd,sub_add_cancel]⟩

private theorem Rec.vanish (h : Rec g) (i : ℕ) (hi : i=3 ∨ i=4) (n : ℕ) :
    A (N g) 1 i ((u n).comp Z * (u n).comp Z) ≡ 0 [ZMOD 4] := by
  obtain ⟨p,hp⟩ := uSqLift n
  rw [← mul_comp,hp,comp_assoc,X_pow_comp]
  clear hp
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp,map_add]; simpa using hp.add hq
  | monomial k a =>
    rw [← C_mul_X_pow_eq_monomial,mul_comp,C_comp,X_pow_comp,← pow_mul,A_C]
    obtain ⟨b,t⟩ := h.cert k
    rcases hi with rfl|rfl
    · simpa using t.hN3.mul_left a
    · simpa using t.hN4.mul_left a

end Lift

/-! ## The two monic bases on triples -/
section Gram

variable {g : ℕ → ℤ}

private def U (i : ℕ) := (u i).comp Z
private def V (i : ℕ) := (v i).comp Z
private def Q (i : ℕ) := X * U (i+1)
private def R (i : ℕ) := X^2 * U (i+1)
private def B (i d : ℕ) := V i + X * U (i+d)

private def base (r i a : ℕ) : P :=
  if a = 2 then R i else if r = 0 then B i a else if a = 0 then V i else Q i

private theorem v0 (i : ℕ) : eval 0 (v i) ≡ 1 [ZMOD 2] := by
  have h := uAtZero i
  have h' := uAtZero (i+1)
  rw [v,eval_add]
  simp only [Int.modEq_iff_dvd] at *
  omega

private theorem Rec.Lvv (h : Rec g) (i j : ℕ) : L g 0 (V i * V j) ≡ 1 [ZMOD 2] := by
  rw [V,V,← mul_comp]
  apply (h.L0 _).trans
  rw [eval_mul]
  simpa using (v0 i).mul (v0 j)

private theorem Rec.Lvu (h : Rec g) (i j : ℕ) :
    L g 1 (V i * U j) ≡ (if i<j then 1 else 0) [ZMOD 2] := by
  rw [V,U,← mul_comp]
  exact (h.L1 _).trans (h.wvu i j)

private theorem Rec.Lbb (h : Rec g) (i d j e : ℕ) (hd : d<2) (he : e<2) :
    L g 0 (B i d * B j e) ≡ (if i=j ∧ d=e then 1 else 0) [ZMOD 2] := by
  rw [show B i d * B j e = V i*V j + X*(V i*U (j+e)) + X*(V j*U (i+d)) +
       X^2*(U (i+d)*U (j+e)) by unfold B; ring]
  simp only [map_add,Lx,Lshift,add_zero]
  have a := h.Lvv i j
  have b := h.Lvu i (j+e)
  have c := h.Lvu j (i+d)
  have z := h.L2 (u (i+d)*u (j+e))
  rw [mul_comp] at z
  change L g 2 (U (i+d)*U (j+e)) ≡ 0 [ZMOD 2] at z
  norm_num only [Int.modEq_iff_dvd] at *
  split_ifs at * <;> omega

private theorem Rec.Lbr (h : Rec g) (i d j : ℕ) :
    L g 0 (B i d * R j) ≡ 0 [ZMOD 2] := by
  rw [show B i d * R j = X^2*(V i * U (j+1)) + X^3*(U (i+d) * U (j+1)) by
    unfold B R; ring,map_add,Lshift,Lshift,add_zero,add_zero,V,U,U,← mul_comp,← mul_comp]
  simpa using (h.L2 (v i*u (j+1))).add (h.L3 (u (i+d) * u (j+1)))

private theorem Rec.Lrr (h : Rec g) (i j : ℕ) :
    L g 0 (R i * R j) ≡ (if i=j then 1 else 0) [ZMOD 2] := by
  rw [show R i * R j = X^4 * (U (i+1)*U (j+1)) by unfold R; ring,
    Lshift,add_zero,U,U,← mul_comp]
  exact (h.L4 _).trans (h.wXuu i j)

private theorem Rec.Lpairs (h : Rec g) (i j : ℕ) :
    L g 1 (V i * V j) ≡ (if i=j then 1 else 0) [ZMOD 2] ∧
    L g 1 (V i * Q j) ≡ 0 [ZMOD 2] ∧
    L g 1 (V i * R j) ≡ 0 [ZMOD 2] ∧
    L g 1 (Q i * Q j) ≡ 0 [ZMOD 2] ∧
    L g 1 (Q i * R j) ≡ (if i=j then 1 else 0) [ZMOD 2] ∧
    L g 1 (R i * R j) ≡ (if i=j then 1 else 0) [ZMOD 2] := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [V,V,← mul_comp]; exact (h.L1 _).trans (h.wvv i j)
  · rw [Q,mul_left_comm,Lx,V,U,← mul_comp]; exact h.L2 _
  · rw [R,mul_left_comm,Lshift,V,U,← mul_comp]; exact h.L3 _
  · rw [show Q i * Q j = X^2 * (U (i+1)*U (j+1)) by unfold Q; ring,
      Lshift,U,U,← mul_comp]
    exact h.L3 _
  · rw [show Q i * R j = X^3 * (U (i+1)*U (j+1)) by unfold Q R; ring,
      Lshift,U,U,← mul_comp]
    exact (h.L4 _).trans (h.wXuu i j)
  · rw [show R i * R j = X^4 * (U (i+1)*U (j+1)) by unfold R; ring,
      Lshift,U,U,← mul_comp]
    exact (h.L5 _).trans (h.wXuu i j)

private theorem Rec.gram0 (h : Rec g) (i a j b : ℕ) (ha : a<3) (hb : b<3) :
    L g 0 (base 0 i a * base 0 j b) ≡ (if i=j ∧ a=b then 1 else 0) [ZMOD 2] := by
  by_cases h1 : a=2 <;> by_cases h2 : b=2
  · subst a; subst b; simpa [base] using h.Lrr i j
  · subst a; simpa [base,h2,Ne.symm h2,mul_comm] using h.Lbr j b i
  · subst b; simpa [base,h1] using h.Lbr i a j
  · simpa [base,h1,h2] using h.Lbb i a j b (by omega) (by omega)

private def fits (a b : ℕ) : Prop := (a=0 ∧ b=0) ∨ 3 ≤ a+b
private instance (a b : ℕ) : Decidable (fits a b) := by unfold fits; infer_instance

private theorem Rec.gram1 (h : Rec g) (r s i a j b : ℕ) (hr : r≠0) (hs : s≠0)
    (ha : a<3) (hb : b<3) :
    L g 1 (base r i a * base s j b) ≡ (if i=j ∧ fits a b then 1 else 0) [ZMOD 2] := by
  obtain ⟨a0,a1,a2,a3,a4,a5⟩ := h.Lpairs i j
  obtain ⟨_,b1,b2,_,b4,_⟩ := h.Lpairs j i
  rw [mul_comm] at b4
  simp only [eq_comm (a:=j) (b:=i)] at b4
  rw [mul_comm] at b1 b2
  interval_cases a <;> interval_cases b <;>
    norm_num [base,hr,hs,fits]
  · exact a0
  · exact a1
  · exact a2
  · exact b1
  · exact a3
  · exact a4
  · exact b2
  · exact b4
  · exact a5

private theorem Rec.qSmall (h : Rec g) (i : ℕ) :
    eval 1 (Q i) = i+1 ∧ D g (Q i) ≡ i [ZMOD 2] := by
  constructor
  · rw [Q,eval_mul,eval_X,one_mul,U,eval_comp,show eval 1 Z = 2 by simp [Z],uAtTwo]
    omega
  · have a := h.DZ (u (i+1))
    have b := h.L1 (u (i+1))
    have c := h.wu (i+1)
    have d := uAtZero (i+1)
    rw [Q,U,D,show X*(u (i+1)).comp Z = X^1*(u (i+1)).comp Z by rw [pow_one],
      A_shift]
    norm_num only [L,LinearMap.sub_apply,D,Nat.succ_ne_zero,if_false,Int.modEq_iff_dvd] at *
    omega

private theorem Rec.qSquare (h : Rec g) (i : ℕ) :
    D g (Q i*Q i) ≡ 0 [ZMOD 4] ∧ L g 1 (Q i*Q i) ≡ 0 [ZMOD 4] := by
  rw [show Q i*Q i = X^2*(U (i+1)*U (i+1)) by unfold Q; ring,D,A_shift,Lshift]
  have a := h.vanish 3 (by decide) (i+1)
  have b := h.vanish 4 (by decide) (i+1)
  norm_num only [U,L,LinearMap.sub_apply,Int.modEq_iff_dvd] at *
  omega

private theorem Rec.vSquare (h : Rec g) (i : ℕ) :
    D g (V i*V i) ≡ 1 [ZMOD 2] := by
  rw [V,← mul_comp]
  apply (h.DZ _).trans
  rw [eval_mul]
  simpa using (v0 i).mul (v0 i)

end Gram

/-! ## Pairings in the original variable -/
section Raw

variable {g : ℕ → ℤ}

private def tau (g : ℕ → ℤ) (i : ℕ) := g i - prev g i

private def dl (p : P) : P := (X-1)*p

private theorem A_dl (f : ℕ → ℤ) (i : ℕ) (p : P) :
    A f 1 i (dl p) = A f 1 (i+1) p - A f 1 i p := by
  rw [dl,sub_mul,one_mul,map_sub]
  simpa [add_comm] using congrArg (fun a => a - A f 1 i p) (A_shift f 1 i 1 p)

private theorem Rec.tauSquare (h : Rec g) (p : P) :
    A (tau g) 1 0 (dl (dl (p*p))) ≡ eval 1 p [ZMOD 2] := by
  rw [show dl (dl (p*p))=dl p*dl p by unfold dl; ring]
  apply (A_sq _ _ _).trans
  have h0 (n : ℕ) : tau g (2*n) ≡ (n:ℤ)+1 [ZMOD 2] := by
    have a := h.Mpar (n+1)
    have b : prev g (2*n) ≡ 0 [ZMOD 2] := by
      cases n with
      | zero => rfl
      | succ n =>
        rw [show 2*(n+1)=2*n+1+1 by omega,prev]
        have := h.odd n
        simp only [Int.modEq_iff_dvd] at *
        omega
    change g (2*n) ≡ _ [ZMOD 2] at a
    unfold tau
    simp only [Int.modEq_iff_dvd] at *
    omega
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [show dl (p+q)=dl p+dl q by unfold dl; ring,map_add,eval_add]
    exact hp.add hq
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,dl,mul_left_comm,sub_mul,one_mul,← pow_succ',A_C,
      map_sub,A_X,A_X,add_zero,add_zero,eval_mul,eval_C,eval_pow,eval_X,one_pow]
    apply Int.ModEq.mul_left
    have x := h0 n
    have y := h0 (n+1)
    simp only [Int.modEq_iff_dvd] at *
    omega

private theorem Rec.rawEven (h : Rec g) (i : ℕ) (p : P) :
    A g 4 (4*i) p ≡ A (M g) 1 (i+1) p - A (M g) 1 i p [ZMOD 16] := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add,map_add,map_add]
    exact (hp.add hq).trans (by unfold Int.ModEq; congr 1; ring)
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,A_C,A_C,A_C,A_X,A_X,A_X,← mul_sub,one_mul,← add_assoc n i]
    apply Int.ModEq.mul_left
    rw [← mul_add,show 4*(n+i)=2*(2*(n+i)) by omega]
    exact h.Modd (n+i)

private theorem Rec.rawTwo (h : Rec g) (p : P) :
    A g 4 2 p ≡ 2*A (M g) 1 1 p + 8*A (tau g) 1 0 p [ZMOD 16] := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add,map_add,map_add]
    exact (hp.add hq).trans (by unfold Int.ModEq; congr 1; ring)
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,A_C,A_C,A_C,A_X,A_X,A_X,one_mul,add_zero]
    rw [show 4*n+2=2*(2*(n+1)-1) by omega]
    have H := h.Meven (n+1)
    rw [show 2*(n+1) = (2*(n+1)-1)+1 by omega] at H
    change g (2*(2*(n+1)-1)) ≡ 2*M g (n+1) + 8*tau g n [ZMOD 16] at H
    exact (H.mul_left a).trans (by unfold Int.ModEq; congr 1; ring)

private theorem Rec.rawSix (h : Rec g) (p : P) :
    A g 4 6 p ≡ 2*A (M g) 1 2 p [ZMOD 8] := by
  have a := h.rawTwo (X^1*p)
  rw [A_shift,A_shift] at a
  norm_num only [Int.modEq_iff_dvd] at *
  omega

private theorem Rec.rawOdd (h : Rec g) {r : ℕ} (hr : r%2=1) (p : P) :
    A g 4 r p ≡ 0 [ZMOD 8] := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; simpa using hp.add hq
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,A_C,A_X]
    obtain ⟨j,hj⟩ : ∃ j, 4*n+r = 2*j+1 := ⟨(4*n+r)/2,by omega⟩
    have t : g (4*n+r) ≡ 0 [ZMOD 8] := by
      rw [hj]
      have := h.odd j
      simp only [Int.modEq_iff_dvd] at *
      omega
    simpa using t.mul_left a

private theorem Rec.Mdl2 (h : Rec g) (i : ℕ) (p : P) :
    A (M g) 1 i (dl (dl p)) = 2 * A (N g) 1 i p := by
  rw [A_dl,A_dl,A_dl]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add]; omega
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial]
    simp only [A_C,A_X,one_mul]
    rw [mul_left_comm 2 a,h.Neq,← add_assoc,← add_assoc,show n+i+1+1=n+i+2 by omega]
    ring

private theorem Rec.headE (h : Rec g) (i : ℕ) (p : P) :
    A g 4 (4*i) (dl p) ≡ 2 * A (N g) 1 i p [ZMOD 16] := by
  rw [← h.Mdl2,A_dl]
  exact h.rawEven i (dl p)

private theorem Rec.tailE (h : Rec g) (i : ℕ) (p : P) :
    A g 4 (4*i) (dl (dl p)) ≡ 2 * L g i p [ZMOD 16] := by
  have a := h.rawEven i (dl (dl p))
  rw [h.Mdl2,h.Mdl2,← mul_sub] at a
  exact a

private theorem Rec.head2 (h : Rec g) (p : P) :
    A g 4 2 (dl p) ≡ 2 * eval 1 p [ZMOD 4] := by
  have a := h.rawTwo (dl p)
  rw [A_dl] at a
  have b := h.parPair 1 p
  simp only [Int.modEq_iff_dvd] at *
  omega

private theorem Rec.head6 (h : Rec g) (p : P) :
    A g 4 6 (dl p) ≡ 2 * eval 1 p [ZMOD 4] := by
  have a := h.rawSix (dl p)
  rw [A_dl] at a
  have b := h.parPair 2 p
  simp only [Int.modEq_iff_dvd] at *
  omega

private theorem Rec.tail2 (h : Rec g) (p : P) :
    A g 4 2 (dl (dl p)) ≡ 4 * D g p [ZMOD 8] := by
  have a := h.rawTwo (dl (dl p))
  rw [h.Mdl2] at a
  unfold D
  simp only [Int.modEq_iff_dvd] at *
  omega

private theorem Rec.tail6 (h : Rec g) (p : P) :
    A g 4 6 (dl (dl p)) ≡ 4 * A (N g) 1 2 p [ZMOD 8] := by
  have a := h.rawSix (dl (dl p))
  rw [h.Mdl2] at a
  simp only [Int.modEq_iff_dvd] at *
  omega

private theorem Rec.tailSquare (h : Rec g) (p : P) :
    A g 4 2 (dl (dl (p*p))) ≡ 4 * D g (p*p) + 8 * eval 1 p [ZMOD 16] := by
  have a := h.rawTwo (dl (dl (p*p)))
  rw [h.Mdl2] at a
  have b := h.tauSquare p
  unfold D
  simp only [Int.modEq_iff_dvd] at *
  omega

end Raw

/-! ## Corrections by the first four monomials -/
section Pair

variable {g : ℕ → ℤ}

private def dot (g : ℕ → ℤ) (a b : P) := A g 1 0 (a*b)
private def tail (r : ℕ) (p : P) := X^r * (dl p).comp (X^4)
private def bump (g : ℕ → ℤ) (r : ℕ) (p : P) : P :=
  if r=0 then 0 else if r=1 then C (D g p) * X^1 + C (eval 1 p) * X^3
  else if r=2 then C (eval 1 p) * X^0 + C (D g p) * X^2
  else C (eval 1 p) * X^1 + C (D g p) * X^3
private def F (g : ℕ → ℤ) (r : ℕ) (p : P) := tail r p - 2*bump g r p

private theorem dot_comm (g : ℕ → ℤ) (p q : P) : dot g p q = dot g q p := by
  rw [dot,dot,mul_comm]

private theorem dot_hh (g : ℕ → ℤ) (i j : ℕ) : dot g (X^i) (X^j) = g (i+j) := by
  rw [dot,← pow_add,A_X,one_mul,add_zero]

private theorem dot_ht (g : ℕ → ℤ) (i j : ℕ) (p : P) :
    dot g (X^i) (tail j p) = A g 4 (i+j) (dl p) := by
  rw [dot,tail,← mul_assoc,← pow_add,A_shift,A_comp,one_mul,one_mul,add_zero]

private theorem dot_tt (g : ℕ → ℤ) (i j : ℕ) (p q : P) :
    dot g (tail i p) (tail j q) = A g 4 (i+j) (dl (dl (p*q))) := by
  rw [dot,tail,tail,mul_mul_mul_comm,← pow_add,← mul_comp,A_shift,A_comp,
    one_mul,one_mul,add_zero,show dl p * dl q=dl (dl (p*q)) by unfold dl; ring]

private theorem dot_lin (g : ℕ → ℤ) (a b : ℤ) (i j : ℕ) (q : P) :
    dot g (C a * X^i + C b * X^j) q = a*dot g (X^i) q + b*dot g (X^j) q := by
  rw [dot,add_mul,map_add,mul_assoc,mul_assoc,A_C,A_C]
  rfl

private theorem dot_F (g : ℕ → ℤ) (r : ℕ) (p q : P) :
    dot g (F g r p) q = dot g (tail r p) q - 2*dot g (bump g r p) q := by
  rw [dot,F,sub_mul,map_sub,mul_assoc,A_two]
  rfl

private theorem dot_FF (g : ℕ → ℤ) (r s : ℕ) (p q : P) :
    dot g (F g r p) (F g s q) =
      dot g (tail r p) (tail s q) - 2*dot g (bump g r p) (tail s q)
        - 2*dot g (bump g s q) (tail r p) + 4*dot g (bump g r p) (bump g s q) := by
  rw [dot_F,dot_comm g (tail r p),dot_F,dot_comm g (bump g r p),dot_F,
    dot_comm g (tail s q) (tail r p),dot_comm g (tail s q) (bump g r p),dot_comm g (bump g s q) (bump g r p)]
  ring

private theorem Rec.first6 (h : Rec g) :
    g 0 = 1 ∧ g 1 ≡ 0 [ZMOD 8] ∧ g 2 ≡ 2 [ZMOD 8] ∧
    g 3 ≡ 0 [ZMOD 8] ∧ g 4 ≡ 1 [ZMOD 8] ∧ g 5 ≡ 0 [ZMOD 8] ∧ g 6 ≡ 4 [ZMOD 8] := by
  have a := h.init
  have b := h.odd 0
  have c := h.even 0
  have d := h.odd 1
  have e := h.even 1
  have f := h.odd 2
  have t := h.even 2
  change g 2 ≡ g 1 + 2*g 0 - 0 [ZMOD 16] at c
  change g 4 ≡ g 2 + 2*g 1 - g 0 [ZMOD 16] at e
  change g 6 ≡ g 3 + 2*g 2 - g 1 [ZMOD 16] at t
  norm_num only [Int.modEq_iff_dvd] at *
  omega

private theorem Rec.head (h : Rec g) (r : ℕ) (hr : r≤6) (p : P) :
    A g 4 r (dl p) ≡ 0 [ZMOD 2] := by
  by_cases ho : r%2=1
  · have := h.rawOdd ho (dl p)
    simp only [Int.modEq_iff_dvd] at *
    omega
  have a := h.headE 0 p
  have b := h.headE 1 p
  have c := h.head2 p
  have e := h.head6 p
  rcases show r=0 ∨ r=2 ∨ r=4 ∨ r=6 by omega with rfl|rfl|rfl|rfl <;>
    norm_num only [Int.modEq_iff_dvd] at * <;> omega

private theorem Rec.headF (h : Rec g) (r i : ℕ) (hr : r<4) (hi : i<4) (p : P) :
    dot g (F g r p) (X^i) ≡ 0 [ZMOD 2] := by
  rw [dot_F,dot_comm g (tail r p), dot_ht]
  have := h.head (i+r) (by omega) p
  simp only [Int.modEq_iff_dvd] at *
  omega

private theorem Rec.headF4 (h : Rec g) (r i : ℕ) (hr : 1≤r) (hr' : r<4) (hi : i<4) (p : P) :
    dot g (F g r p) (X^i) ≡ 0 [ZMOD 4] := by
  obtain ⟨z0,z1,z2,z3,z4,z5,z6⟩ := h.first6
  have a1 := h.rawOdd (r:=1) (by decide) (dl p)
  have a3 := h.rawOdd (r:=3) (by decide) (dl p)
  have a5 := h.rawOdd (r:=5) (by decide) (dl p)
  have a2 := h.head2 p
  have a4 := h.headE 1 p
  have a6 := h.head6 p
  rw [dot_F,dot_comm g (tail r p),dot_ht]
  have z (k : ℕ) (hk : k≤6) (b : ℤ) :
      2*(b*g k) ≡ (if k=0 ∨ k=4 then 2*b else 0) [ZMOD 4] := by
    have v : g k ≡ (if k=0 ∨ k=4 then 1 else 0) [ZMOD 2] := by
      interval_cases k <;> norm_num [Int.modEq_iff_dvd] at * <;> omega
    have v' := v.mul_left b
    split_ifs at * <;> simp only [mul_zero,mul_one,Int.modEq_iff_dvd] at v' ⊢ <;> omega
  have t (a b : ℤ) (k l : ℕ) (hk : k≤3) (hl : l≤3) :
      2*dot g (C a * X^k + C b * X^l) (X^i) ≡
      (if k+i=0 ∨ k+i=4 then 2*a else 0) + (if l+i=0 ∨ l+i=4 then 2*b else 0) [ZMOD 4] := by
    rw [dot_lin,dot_hh,dot_hh,mul_add]
    exact (z _ (by omega) _).add (z _ (by omega) _)
  have t1 := t (D g p) (eval 1 p) 1 3 (by decide) (by decide)
  have t2 := t (eval 1 p) (D g p) 0 2 (by decide) (by decide)
  have t3 := t (eval 1 p) (D g p) 1 3 (by decide) (by decide)
  clear * - t1 t2 t3 a1 a2 a3 a4 a5 a6 hr hr' hi
  interval_cases r <;> interval_cases i <;>
    norm_num [bump,D,Int.modEq_iff_dvd] at * <;> omega

private theorem Rec.bumpTail (h : Rec g) (r s : ℕ) (hs : s<4) (p q : P) :
    dot g (bump g r p) (tail s q) ≡ 0 [ZMOD 2] := by
  have t (a b : ℤ) (k l : ℕ) (hk : k≤3) (hl : l≤3) :
      dot g (C a*X^k + C b*X^l) (tail s q) ≡ 0 [ZMOD 2] := by
    rw [dot_lin,dot_ht,dot_ht]
    simpa using ((h.head (k+s) (by omega) q).mul_left a).add
      ((h.head (l+s) (by omega) q).mul_left b)
  unfold bump
  split_ifs
  · simp [dot]
  · exact t _ _ _ _ (by decide) (by decide)
  · exact t _ _ _ _ (by decide) (by decide)
  · exact t _ _ _ _ (by decide) (by decide)

private theorem Rec.FFpar (h : Rec g) (r s : ℕ) (hr : r<4) (hs : s<4) (p q : P) :
    dot g (F g r p) (F g s q) ≡ A g 4 (r+s) (dl (dl (p*q))) [ZMOD 4] := by
  rw [dot_FF,dot_tt]
  have a := h.bumpTail r s hs p q
  have b := h.bumpTail s r hr q p
  simp only [Int.modEq_iff_dvd] at *
  omega

end Pair

/-! ## The exceptional pairings to one more digit -/
section Correct

variable {g : ℕ → ℤ}

private theorem Rec.FFlift (h : Rec g) (r s : ℕ) (hs : 1≤s) (hs' : s<4) (p q : P) :
    dot g (F g r p) (F g s q) ≡
    A g 4 (r+s) (dl (dl (p*q))) - 2*dot g (bump g s q) (tail r p) [ZMOD 8] := by
  have t (a b : ℤ) (k l : ℕ) (hk : k<4) (hl : l<4) :
      dot g (C a*X^k+C b*X^l) (F g s q) ≡ 0 [ZMOD 4] := by
    rw [dot_lin,dot_comm g (X^k),dot_comm g (X^l)]
    simpa using ((h.headF4 s k hs hs' hk q).mul_left a).add
      ((h.headF4 s l hs hs' hl q).mul_left b)
  have a : dot g (bump g r p) (F g s q) ≡ 0 [ZMOD 4] := by
    unfold bump
    split_ifs
    · simp [dot]
    · exact t _ _ _ _ (by decide) (by decide)
    · exact t _ _ _ _ (by decide) (by decide)
    · exact t _ _ _ _ (by decide) (by decide)
  rw [dot_F,dot_comm g (tail r p),dot_F,dot_comm g (tail s q),dot_tt]
  simp only [Int.modEq_iff_dvd] at *
  omega

private theorem Rec.FFodd (h : Rec g) (r s : ℕ) (hr : r<4) (hs : s<4)
    (ho : (r+s)%2=1) (p q : P) :
    dot g (F g r p) (F g s q) ≡ 0 [ZMOD 8] := by
  have t (x y : ℕ) (hx : x<4) (hy : y<4) (hy' : 1≤y) (ht : (x+y)%2=1) (p q : P) :
      dot g (F g x p) (F g y q) ≡ 0 [ZMOD 8] := by
    have b : dot g (bump g y q) (tail x p) ≡ 0 [ZMOD 8] := by
      have u (a b : ℤ) (k l : ℕ) (hk : (k+x)%2=1) (hl : (l+x)%2=1) :
          dot g (C a*X^k+C b*X^l) (tail x p) ≡ 0 [ZMOD 8] := by
        rw [dot_lin,dot_ht,dot_ht]
        simpa using ((h.rawOdd hk (dl p)).mul_left a).add ((h.rawOdd hl (dl p)).mul_left b)
      unfold bump
      split_ifs
      · omega
      · exact u _ _ _ _ (by omega) (by omega)
      · exact u _ _ _ _ (by omega) (by omega)
      · exact u _ _ _ _ (by omega) (by omega)
    have a := h.FFlift x y hy' hy p q
    have c := h.rawOdd ht (dl (dl (p*q)))
    simp only [Int.modEq_iff_dvd] at *
    omega
  by_cases h1 : s=0
  · rw [dot_comm]
    exact t s r hs hr (by omega) (by omega) q p
  · exact t r s hr hs (by omega) ho p q

private theorem Rec.FF11 (h : Rec g) (p : P) :
    dot g (F g 1 p) (F g 1 p) ≡ 4 * D g (p*p) + 8 * eval 1 p +
      8*(D g p*D g p) + 8*(D g p*eval 1 p) [ZMOD 16] := by
  rw [dot_FF,dot_tt]
  have a := h.tailSquare p
  have b : dot g (bump g 1 p) (tail 1 p) ≡ 4*(D g p*eval 1 p) [ZMOD 4] := by
    rw [show bump g 1 p = C (D g p)*X^1 + C (eval 1 p)*X^3 by simp [bump],
      dot_lin,dot_ht,dot_ht]
    have x := (h.head2 p).mul_left (D g p)
    have y := (h.headE 1 p).mul_left (eval 1 p)
    change eval 1 p * A g 4 4 (dl p) ≡ eval 1 p * (2*D g p) [ZMOD 16] at y
    rw [show D g p * (2*eval 1 p) = 2*(D g p*eval 1 p) by ring] at x
    rw [show eval 1 p * (2*D g p) = 2*(D g p*eval 1 p) by ring] at y
    norm_num only [Int.modEq_iff_dvd] at *
    omega
  have c : dot g (bump g 1 p) (bump g 1 p) ≡
      2*(D g p*D g p)+2*(D g p*eval 1 p) [ZMOD 4] := by
    rw [show bump g 1 p = C (D g p)*X^1 + C (eval 1 p)*X^3 by simp [bump],dot_lin,
      dot_comm g (X^1),dot_comm g (X^3),dot_lin,dot_lin,dot_hh,dot_hh,dot_hh,dot_hh]
    obtain ⟨_,_,h2,_,h4,_,h6⟩ := h.first6
    have t := h2.mul_left (D g p*D g p)
    have u := h4.mul_left (D g p*eval 1 p)
    have v := h6.mul_left (eval 1 p*eval 1 p)
    norm_num only [Int.modEq_iff_dvd] at *
    rw [show D g p*(D g p*g 2 + eval 1 p*g 4) + eval 1 p*(D g p*g 4 + eval 1 p*g 6) =
      D g p*D g p*g 2 + 2*(D g p*eval 1 p*g 4) + eval 1 p*eval 1 p*g 6 by ring]
    omega
  norm_num only [Int.modEq_iff_dvd] at *
  omega

private theorem Rec.FV (h : Rec g) (j : ℕ) :
    dot g (F g 1 (V j)) (F g 1 (V j)) ≡ 4 [ZMOD 8] := by
  have a := h.FF11 (V j)
  have b := h.vSquare j
  simp only [Int.modEq_iff_dvd] at *
  omega

private theorem Rec.FQ (h : Rec g) (j : ℕ) :
    dot g (F g 1 (Q j)) (F g 1 (Q j)) ≡ 8 [ZMOD 16] := by
  have a := h.FF11 (Q j)
  have b := (h.qSquare j).1
  obtain ⟨c,d⟩ := h.qSmall j
  have t : D g (Q j) + eval 1 (Q j) ≡ 1 [ZMOD 2] := by
    simp only [Int.modEq_iff_dvd] at *
    omega
  have u := t.mul_left (D g (Q j))
  rw [mul_add,mul_one] at u
  simp only [Int.modEq_iff_dvd] at *
  omega

private theorem Rec.FQpair (h : Rec g) (r s : ℕ) (hr : 1≤r) (hs : 1≤s) (he : r+s=4) (j : ℕ) :
    dot g (F g r (Q j)) (F g s (Q j)) ≡ 4 [ZMOD 8] := by
  let p := Q j
  have a := h.FFlift r s hs (by omega) p p
  rw [he] at a
  have b := h.tailE 1 (p*p)
  have c := (h.qSquare j).2
  change L g 1 (p*p) ≡ 0 [ZMOD 4] at c
  have d : dot g (bump g s p) (tail r p) ≡ 2 [ZMOD 4] := by
    obtain ⟨e,f⟩ := h.qSmall j
    have t : D g p + eval 1 p ≡ 1 [ZMOD 2] := by
      unfold p
      simp only [Int.modEq_iff_dvd] at *
      omega
    have t' : D g p * D g p + eval 1 p * eval 1 p ≡ 1 [ZMOD 2] := by
      have z := t.mul t
      rw [show (D g p + eval 1 p)*(D g p + eval 1 p) =
        D g p*D g p + eval 1 p*eval 1 p + 2*(D g p*eval 1 p) by ring] at z
      simp only [Int.modEq_iff_dvd] at *
      omega
    have p2 := (h.head2 p).mul_left (eval 1 p)
    have p6 := (h.head6 p).mul_left (eval 1 p)
    have p4 := (h.headE 1 p).mul_left (D g p)
    change D g p * A g 4 4 (dl p) ≡ D g p * (2*D g p) [ZMOD 16] at p4
    rw [mul_left_comm] at p2 p6 p4
    clear * - p2 p6 p4 t' hr hs he
    rcases show (r=1 ∧ s=3) ∨ (r=2 ∧ s=2) ∨ (r=3 ∧ s=1) by omega with
      ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      norm_num only [bump,if_true,if_false,dot_lin,dot_ht,Int.modEq_iff_dvd] at * <;>
      omega
  change dot g (F g r p) (F g s p) ≡ 4 [ZMOD 8]
  norm_num only [Int.modEq_iff_dvd] at *
  omega

end Correct

/-! ## Partners in blocks of twelve -/
section Index

private def r (i : ℕ) := i%4
private def a (i : ℕ) := ((i-4)/4)%3
private def j (i : ℕ) := (i-4)/12
private def idn (k b s : ℕ) := 4 + 12*k + 4*b + s

private theorem idn_ra (k b s : ℕ) (hb : b<3) (hs : s<4) :
    j (idn k b s) = k ∧ a (idn k b s) = b ∧ r (idn k b s) = s := by
  unfold idn j a r
  omega

private theorem ri (i : ℕ) : r i < 4 := Nat.mod_lt _ (by decide)
private theorem ai (i : ℕ) : a i < 3 := Nat.mod_lt _ (by decide)

private theorem decode (i : ℕ) (hi : 4≤ i) : i = idn (j i) (a i) (r i) := by
  unfold idn j a r
  omega

private def pat (i : ℕ) := if a i = 0 then 0 else 3-a i
private def mate (i : ℕ) := if r i = 0 then i else idn (j i) (pat i) (4-r i)
private def extra (i : ℕ) := idn (j i) 2 (4-r i)

private def bad (n i : ℕ) : Prop := 4 ≤ i ∧ n ≤ mate i
private def sp (n i : ℕ) : Prop := bad n i ∧ a i=1 ∧ r i=1 ∧ (n≤ i+2 ∨ i+4<n)
private instance (n i : ℕ) : Decidable (bad n i) := by unfold bad; infer_instance
private instance (n i : ℕ) : Decidable (sp n i) := by unfold sp; infer_instance

private theorem mate_ge (i : ℕ) (hi : 4 ≤ i) : 4 ≤ mate i := by
  unfold mate idn
  split <;> omega

private theorem mate_idx (i : ℕ) (h : r i ≠ 0) : j (mate i) = j i ∧
    a (mate i) = pat i ∧ r (mate i) = 4-r i := by
  rw [mate,if_neg h]
  have := ai i
  apply idn_ra
  · unfold pat; split <;> omega
  · omega

private theorem mate_inv (i : ℕ) (hi : 4 ≤ i) : mate (mate i) = i := by
  by_cases e : r i=0
  · simp [mate,e]
  obtain ⟨x,y,z⟩ := mate_idx i e
  have h := ri i
  have t := ai i
  have p : pat (mate i) = a i := by
    rw [pat,y,pat]
    split_ifs <;> omega
  rw [mate,if_neg (by omega),x,p,z,show 4-(4-r i)=r i by omega]
  exact (decode i hi).symm

private theorem bad_types {n i : ℕ} (hi : i<n) (b : bad n i) :
    (a i=0 ∧ r i=1 ∧ n≤ i+2) ∨ (a i=1 ∧ r i=1 ∧ n≤ i+6) ∨
    (a i=1 ∧ r i=2 ∧ n≤ i+4) ∨ (a i=1 ∧ r i=3 ∧ n≤ i+2) := by
  have d := decode i b.1
  have x := ri i
  have y := ai i
  unfold bad mate pat idn at *
  split_ifs at * <;> omega

private theorem bad_form {n i : ℕ} (hi : i<n) (b : bad n i) :
    (a i=0 ∧ r i=1 ∧ n≤ i+2) ∨ (a i=1 ∧ 1≤r i ∧ r i<4 ∧ n≤ i+8-2*r i) := by
  have := bad_types hi b
  omega

private theorem sp_odd {n i : ℕ} (h : sp n i) : i%2=1 := by
  have e := h.2.2.1
  unfold r at e
  omega

private theorem blocks {n i k : ℕ} (hi : i<n) (hk : k<n) (bi : bad n i) (bk : bad n k) :
    j i=j k ∧ a i=a k := by
  have h := bad_types hi bi
  have h' := bad_types hk bk
  have w := decode i bi.1
  have w' := decode k bk.1
  unfold idn at *
  omega

private theorem sp_unique {n i k : ℕ} (hi : i<n) (hk : k<n) (bi : sp n i) (bk : bad n k)
    (ok : k%2=1) : i=k := by
  have t := blocks hi hk bi.1 bk
  have a1 := decode i bi.1.1
  have a2 := decode k bk.1
  have b := bad_types hk bk
  rcases bi with ⟨_,_,_,_⟩
  unfold idn r at *
  omega

private theorem bad_pair {n i : ℕ} (_hi : i<n) (b : bad n i) (e : a i=1) (t : r i=1)
    (ns : ¬ sp n i) : i+2<n ∧ bad n (i+2) ∧ a (i+2)=1 ∧ r (i+2)=3 := by
  have w := decode i b.1
  have y : i+2 = idn (j i) 1 3 := by unfold idn at *; omega
  have x := idn_ra (j i) 1 3 (by decide) (by decide)
  rw [← y] at x
  have hs : ¬(n≤ i+2 ∨ i+4<n) := fun h => ns ⟨b,e,t,h⟩
  have h4 := b.1
  refine ⟨by omega,⟨by omega,?_⟩,x.2⟩
  rw [mate,if_neg (by omega),pat,x.1,x.2.1,x.2.2]
  norm_num [idn] at *
  omega

private theorem bad_back {n i : ℕ} (hi : i<n) (b : bad n i) (t : r i=3) :
    4≤ i-2 ∧ bad n (i-2) ∧ a (i-2)=1 ∧ r (i-2)=1 ∧ ¬ sp n (i-2) := by
  have w := decode i b.1
  have z := bad_types hi b
  have y : i-2 = idn (j i) 1 1 := by unfold idn at *; omega
  have x := idn_ra (j i) 1 1 (by decide) (by decide)
  rw [← y] at x
  have l : 4≤ i-2 := by unfold idn at *; omega
  refine ⟨l,⟨l,?_⟩,x.2.1,x.2.2,?_⟩
  · rw [mate,if_neg (by omega),pat,x.1,x.2.1,x.2.2]
    norm_num [idn] at *
    omega
  · unfold sp; omega

private theorem pos_iff {i k : ℕ} (hi : 4≤ i) (hk : 4≤k) :
    ((r i+r k=0 ∧ j i=j k ∧ a i=a k) ∨
     (r i+r k=4 ∧ j i=j k ∧ fits (a i) (a k))) ↔
    (k=mate i ∨ (r i≠0 ∧ a i=2 ∧ k=extra i)) := by
  have a1 := decode i hi
  have a2 := decode k hk
  have b := ai i
  have c := ai k
  have d := ri i
  have e := ri k
  unfold fits mate extra pat idn at *
  split_ifs <;> omega

end Index

/-! ## Exact integer row and column division -/
section Scale

variable {g : ℕ → ℤ} {n i k : ℕ}
private def basisP (g : ℕ → ℤ) (i : ℕ) : P :=
  if i<4 then X^i else F g (r i) (base (r i) (j i) (a i))

private def ent (g : ℕ → ℤ) (i k : ℕ) := dot g (basisP g i) (basisP g k)

private theorem ent_comm (g : ℕ → ℤ) (i k : ℕ) : ent g i k = ent g k i := dot_comm _ _ _

private def link (i k : ℕ) : Prop := k=mate i ∨ (r i≠0 ∧ a i=2 ∧ k=extra i)
private instance (i k : ℕ) : Decidable (link i k) := by unfold link; infer_instance

private theorem Rec.pattern (h : Rec g) (hi : 4≤ i) (hk : 4≤k) :
    ent g i k ≡ (if link i k then 2 else 0) [ZMOD 4] := by
  rw [ent,basisP,basisP,if_neg (by omega),if_neg (by omega)]
  have x := ri i
  have y := ri k
  apply (h.FFpar _ _ x y _ _).trans
  let p := base (r i) (j i) (a i) * base (r k) (j k) (a k)
  change A g 4 (r i+r k) (dl (dl p)) ≡ _ [ZMOD 4]
  simp only [link,← pos_iff hi hk]
  by_cases z : r i+r k=0
  · have s := h.tailE 0 p
    have t := h.gram0 (j i) (a i) (j k) (a k) (ai i) (ai k)
    have w : L g 0 p ≡ (if j i=j k ∧ a i=a k then 1 else 0) [ZMOD 2] := by
      simpa only [p,show r i=0 by omega,show r k=0 by omega] using t
    clear t
    simp only [z,show (0:ℕ) ≠ 4 by decide,false_and,true_and,or_false]
    norm_num only [Int.modEq_iff_dvd] at *
    split_ifs at * <;> omega
  by_cases u : r i+r k=4
  · have s := h.tailE 1 p
    have w : L g 1 p ≡ (if j i=j k ∧ fits (a i) (a k) then 1 else 0) [ZMOD 2] :=
      h.gram1 _ _ _ _ _ _ (by omega) (by omega) (ai i) (ai k)
    rw [u]
    simp only [show (4:ℕ) ≠ 0 by decide,false_and,true_and,false_or]
    norm_num only [Int.modEq_iff_dvd] at *
    split_ifs at * <;> omega
  simp only [z,u,false_and,or_self,if_false]
  rcases show r i+r k=2 ∨ r i+r k=6 ∨ (r i+r k)%2=1 by omega with e|e|e
  · rw [e]; have := h.tail2 p; simp only [Int.modEq_iff_dvd] at *; omega
  · rw [e]; have := h.tail6 p; simp only [Int.modEq_iff_dvd] at *; omega
  · have := h.rawOdd e (dl (dl p)); simp only [Int.modEq_iff_dvd] at *; omega

private theorem Rec.cross (h : Rec g) (hi : 4≤ i) (hk : 4≤k) (ho : (i+k)%2=1) :
    ent g i k ≡ 0 [ZMOD 8] := by
  rw [ent,basisP,basisP,if_neg (by omega),if_neg (by omega)]
  exact h.FFodd _ _ (ri i) (ri k) (by unfold r; omega) _ _

private theorem Rec.headTail (h : Rec g) (hi : 4≤ i) (hk : k<4) :
    ent g i k ≡ 0 [ZMOD 2] := by
  rw [ent,basisP,basisP,if_neg (by omega),if_pos hk]
  exact h.headF _ _ (ri i) hk _

private theorem Rec.badHead (h : Rec g) (hi : i<n) (bi : bad n i) (hk : k<4) :
    ent g i k ≡ 0 [ZMOD 4] := by
  have w := bad_types hi bi
  have z := bi.1
  rw [ent,basisP,basisP,if_neg (by omega),if_pos hk]
  exact h.headF4 _ _ (by omega) (ri i) hk _

private theorem Rec.badTail (h : Rec g) (hi : i<n) (bi : bad n i) (hk : k<n) (lk : 4≤k) :
    ent g i k ≡ 0 [ZMOD 4] := by
  have a1 := bad_types hi bi
  have a2 := bi.2
  have e : ¬link i k := by unfold link; omega
  simpa only [if_neg e] using h.pattern bi.1 lk

private theorem Rec.spSelf (h : Rec g) (ha : a i=1) (hr : r i=1) (hi : 4≤ i) :
    ent g i i ≡ 8 [ZMOD 16] := by
  simpa [ent,basisP,show ¬i<4 by omega,ha,hr,base] using h.FQ (j i)

private theorem Rec.badSelf (h : Rec g) (hi : i<n) (bi : bad n i) (ht : a i=0 ∨ r i=2) :
    ent g i i ≡ 4 [ZMOD 8] := by
  have w := bad_types hi bi
  have e := bi.1
  rcases ht with t|t
  · simpa [ent,basisP,show ¬i<4 by omega,t,show r i=1 by omega,base] using h.FV (j i)
  · simpa [ent,basisP,show ¬i<4 by omega,t,show a i=1 by omega,base] using
      h.FQpair 2 2 (by decide) (by decide) (by decide) (j i)

private theorem Rec.badOff (h : Rec g) (hi : i<n) (hk : k<n) (bi : bad n i) (bk : bad n k)
    (e : r i+r k=4) : ent g i k ≡ 4 [ZMOD 8] := by
  have w := blocks hi hk bi bk
  have x := bad_types hi bi
  have y := bad_types hk bk
  have d := bi.1
  have f := bk.1
  have b1 : r i ≠ 0 := by omega
  have b2 : r k ≠ 0 := by omega
  simpa [ent,basisP,show ¬i<4 by omega,show ¬k<4 by omega,show a i=1 by omega,
    show a k=1 by omega,w.1,base,b1,b2] using h.FQpair (r i) (r k) (by omega) (by omega) e (j k)

private def rows (n i : ℕ) : ℤ := if i<4 then 1 else if bad n i then 4 else 2
private def cols (n i : ℕ) : ℤ := if sp n i then 2 else 1
private def small (g : ℕ → ℤ) (n i k : ℕ) := ent g i k / (rows n i * cols n k)
private def md (g : ℕ → ℤ) (n i k : ℕ) : ZMod 2 := small g n i k

private theorem Rec.scale (h : Rec g) (hi : i<n) (hk : k<n) :
    ent g i k = rows n i * (cols n k * small g n i k) := by
  rw [← mul_assoc,small]
  symm
  apply Int.mul_ediv_cancel'
  unfold rows cols
  by_cases li : i<4
  · rw [if_pos li]
    split
    · rename_i z
      have := h.badHead hk z.1 li
      rw [ent_comm]
      simp only [Int.modEq_iff_dvd] at *
      omega
    · simp
  rw [if_neg li]
  by_cases b : bad n i
  · rw [if_pos b]
    split
    · rename_i t
      by_cases o : i%2=1
      · have wi := sp_unique hk hi t b o
        subst i
        have := h.spSelf t.2.1 t.2.2.1 t.1.1
        simp only [Int.modEq_iff_dvd] at *
        omega
      · have := sp_odd t
        have := h.cross b.1 t.1.1 (by omega)
        simp only [Int.modEq_iff_dvd] at *
        omega
    · by_cases lk : k<4
      · have := h.badHead hi b lk
        simp only [Int.modEq_iff_dvd] at *
        omega
      · have := h.badTail hi b hk (by omega)
        simp only [Int.modEq_iff_dvd] at *
        omega
  rw [if_neg b]
  split
  · rename_i t
    have := h.badTail hk t.1 hi (by omega)
    rw [ent_comm]
    simp only [Int.modEq_iff_dvd] at *
    omega
  · by_cases lk : k<4
    · have := h.headTail (by omega : 4≤ i) lk
      simp only [Int.modEq_iff_dvd] at *
      omega
    · have := h.pattern (by omega : 4≤ i) (by omega : 4≤k)
      simp only [Int.modEq_iff_dvd] at *
      split at this <;> omega

end Scale

/-! ## Entries after reduction modulo two -/
section Mod

variable {g : ℕ → ℤ} {n i k : ℕ}
private abbrev K := ZMod 2

private theorem castZ {x : ℤ} (hx : 2 ∣ x) : (x : K) = 0 := by
  exact (ZMod.intCast_eq_zero_iff_even).mpr (even_iff_two_dvd.mpr hx)

private theorem castO {x : ℤ} (hx : 2 ∣ 1-x) : (x : K) = 1 := by
  rw [← Int.cast_one, ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd]
  exact hx

private theorem Rec.mdHead (h : Rec g) (hi : i<4) (hk : k<4) :
    md g n i k = if i+k=0 ∨ i+k=4 then 1 else 0 := by
  have ns : ¬ sp n k := fun t => by have := t.1.1; omega
  simp only [md,small,rows,cols,if_pos hi,if_neg ns,mul_one,Int.ediv_one,
    ent,basisP,if_pos hk,dot_hh]
  obtain ⟨a0,a1,a2,a3,a4,a5,a6⟩ := h.first6
  have t : i+k≤6 := by omega
  generalize i+k=m at *
  interval_cases m <;> norm_num [Int.modEq_iff_dvd] at * <;>
    first | apply castZ; omega | apply castO; omega

private theorem Rec.mdTop (h : Rec g) (hi : i<4) (hk : k<n) (lk : 4≤ k) :
    md g n i k = 0 := by
  unfold md small rows cols
  rw [if_pos hi,ent_comm]
  apply castZ
  split
  · rename_i t
    have := h.badHead hk t.1 hi
    simp only [Int.modEq_iff_dvd] at *
    omega
  · have := h.headTail lk hi
    simp only [Int.modEq_iff_dvd] at *
    omega

private theorem Rec.mdReg (h : Rec g) (li : 4≤ i) (lk : 4≤ k)
    (bi : ¬bad n i) (sk : ¬sp n k) :
    md g n i k = if link i k then 1 else 0 := by
  have t := h.pattern li lk
  simp only [md,small,rows,cols,if_neg (show ¬i<4 by omega),if_neg bi,if_neg sk]
  split_ifs at * <;> simp only [Int.modEq_iff_dvd] at *
  · apply castO; omega
  · apply castZ; omega

private theorem Rec.mdCross (h : Rec g) (li : 4≤ i) (lk : 4≤ k) (ok : k%2=0)
    (oi : i%2=1) : md g n i k = 0 := by
  have x := h.cross li lk (by omega)
  have ns : ¬sp n k := fun t => by have := sp_odd t; omega
  simp only [md,small,rows,cols,if_neg (show ¬i<4 by omega),if_neg ns]
  apply castZ
  simp only [Int.modEq_iff_dvd] at *
  split <;> omega

private theorem Rec.mdEvenBad (h : Rec g) (li : 4≤ i) (lk : 4≤ k) (oi : i%2=0)
    (ok : k%2=1) (ns : ¬ sp n k) : md g n i k = 0 := by
  have x := h.cross li lk (by omega)
  simp only [md,small,rows,cols,if_neg (show ¬i<4 by omega),if_neg ns]
  apply castZ
  simp only [Int.modEq_iff_dvd] at *
  split <;> omega

private theorem Rec.mdBadSelf (h : Rec g) (hi : i<n) (b : bad n i) (e : a i=0 ∨ r i=2) :
    md g n i i = 1 := by
  have t := h.badSelf hi b e
  have l := b.1
  have ns : ¬sp n i := fun z => by have := z.2; omega
  simp only [md,small,rows,cols,if_neg (show ¬i<4 by omega),if_pos b,if_neg ns]
  apply castO
  simp only [Int.modEq_iff_dvd] at *
  omega

private theorem Rec.mdBadOff (h : Rec g) (hi : i<n) (hk : k<n) (bi : bad n i) (bk : bad n k)
    (e : r i+r k=4) (ns : ¬sp n k) : md g n i k = 1 := by
  have t := h.badOff hi hk bi bk e
  have l := bi.1
  simp only [md,small,rows,cols,if_neg (show ¬i<4 by omega),if_pos bi,if_neg ns]
  apply castO
  simp only [Int.modEq_iff_dvd] at *
  omega

private theorem Rec.mdFirstQ (h : Rec g) (bi : bad n i) (ei : a i=1) (oi : r i=1)
    (ns : ¬sp n i) : md g n i i = 0 := by
  have t := h.spSelf ei oi bi.1
  have l := bi.1
  simp only [md,small,rows,cols,if_neg (show ¬i<4 by omega),if_pos bi,if_neg ns]
  apply castZ
  simp only [Int.modEq_iff_dvd] at *
  omega

private theorem Rec.mdSpecial (h : Rec g) (s : sp n i) : md g n i i = 1 := by
  have t := h.spSelf s.2.1 s.2.2.1 s.1.1
  have l := s.1.1
  simp only [md,small,rows,cols,if_neg (show ¬i<4 by omega),if_pos s.1,if_pos s]
  apply castO
  simp only [Int.modEq_iff_dvd] at *
  omega

private theorem Rec.mdOddDiag (h : Rec g) (li : 4≤ i) (oi : i%2=1) (bi : ¬bad n i) :
    md g n i i = 0 := by
  rw [h.mdReg li li bi (fun s => bi s.1),if_neg]
  rw [link,← pos_iff li li]
  unfold r
  omega

private theorem mdSymm {d : ℕ} (hd : d<n) (sd : sp n d) (hi : i<n) (hk : k<n)
    (li : 4≤ i) (lk : 4≤ k) (oi : i%2=1) (ok : k%2=1) :
    md g n i k = md g n k i := by
  have f (x : ℕ) (hx : x<n) (lx : 4≤x) (ox : x%2=1) :
      rows n x = 2 * cols n x := by
    have t : bad n x ↔ sp n x := by
      constructor
      · intro b
        rw [← sp_unique hd hx sd b ox]
        exact sd
      · exact fun s => s.1
    unfold rows cols
    simp only [if_neg (show ¬ x<4 by omega),t]
    split <;> norm_num
  rw [md,md,small,small,ent_comm,f _ hi li oi,f _ hk lk ok,mul_right_comm]

end Mod

/-! ## Clearing the ordinary coordinates of a kernel vector -/
section Kernel

variable {g : ℕ → ℤ} {n : ℕ}

private def ker (g : ℕ → ℤ) (z : Fin n → K) : Prop :=
  ∀ i : Fin n, (∑ k : Fin n, md g n i k * z k) = 0

private theorem oneRow {z : Fin n → K} (hz : ker g z) (i k : Fin n)
    (h : md g n i k = 1) (t : ∀ l : Fin n, l≠k → md g n i l=0 ∨ z l=0) : z k=0 := by
  have a := hz i
  rw [Finset.sum_eq_single k, h, one_mul] at a
  · exact a
  · intro l _ hl
    exact mul_eq_zero.mpr (t l hl)
  · simp

private theorem Rec.killHead (h : Rec g) {z : Fin n → K} (hn : 4≤n) (hz : ker g z)
    (k : Fin n) (hk : k.val<4) : z k=0 := by
  let i : Fin n := ⟨(4-k.val)%4,by omega⟩
  have t : i.val=(4-k.val)%4 := rfl
  apply oneRow hz i k
  · rw [h.mdHead (by omega) hk,if_pos (by omega)]
  · intro l hl
    left
    by_cases a : l.val<4
    · rw [h.mdHead (by omega) a,if_neg (by omega)]
    · exact h.mdTop (by omega) l.isLt (by omega)

private theorem doubleSum (B : Fin n → Fin n → K) (hs : ∀ i k, B i k=B k i) :
    (∑ i, ∑ k, B i k) = ∑ i, B i i := by
  let f := fun i k => if i<k then B i k else 0
  have t (i k : Fin n) : B i k = (if i=k then B i i else 0)+f i k+f k i := by
    unfold f
    rcases lt_trichotomy i k with l|l|l
    · simp [l,l.ne,not_lt_of_ge l.le]
    · subst k; simp
    · simp [l,l.ne',not_lt_of_ge l.le,hs k i]
  calc
    _ = ∑ i, ∑ k, ((if i=k then B i i else 0)+f i k+f k i) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro k _
        exact t i k
    _ = _ := by
        simp only [Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,if_true]
        have c : (∑ i, ∑ k, f k i) = ∑ i, ∑ k, f i k := Finset.sum_comm
        rw [c,add_assoc,← two_mul,show (2:K) = 0 by decide,zero_mul,add_zero]

private theorem Rec.killSpecial (h : Rec g) {z : Fin n → K} (hn : 4≤n) (hz : ker g z)
    (d : Fin n) (sd : sp n d) : z d=0 := by
  let keep (i : Fin n) := 4≤ i.val ∧ i.val%2=1
  let inst : DecidablePred keep := fun i => by unfold keep; infer_instance
  let x (i : Fin n) := if keep i then z i else 0
  let B (i k : Fin n) := x i * (md g n i k * x k)
  have symm (i k : Fin n) : B i k = B k i := by
    by_cases e : keep i
    · by_cases f : keep k
      · unfold B
        rw [mdSymm d.isLt sd i.isLt k.isLt e.1 f.1 e.2 f.2]
        ring
      · simp [B,x,f]
    · simp [B,x,e]
  have zero (i : Fin n) : (∑ k, B i k) = 0 := by
    by_cases e : keep i
    · unfold B
      rw [← Finset.mul_sum]
      have t : (∑ k : Fin n, md g n i k * x k) = (∑ k : Fin n, md g n i k * z k) := by
        apply Finset.sum_congr rfl
        intro k _
        by_cases f : keep k
        · simp [x,f]
        by_cases m : k.val<4
        · simp [x,f,h.killHead hn hz k m]
        · have y := h.mdCross e.1 (by omega : 4≤ k.val)
            (by unfold keep at f; omega) e.2 (n:=n)
          simp [y]
      rw [t,hz i,mul_zero]
    · simp [B,x,e]
  have diag (i : Fin n) (hne : i≠d) : B i i=0 := by
    by_cases e : keep i
    · have b : ¬ bad n i := by
        intro bi
        exact hne (Fin.ext (sp_unique d.isLt i.isLt sd bi e.2).symm)
      simp [B,h.mdOddDiag e.1 e.2 b]
    · simp [B,x,e]
  have a := doubleSum B symm
  rw [Finset.sum_eq_single d (fun i _ hi => diag i hi) (by simp)] at a
  have w : keep d := ⟨sd.1.1,sp_odd sd⟩
  simp only [zero,Finset.sum_const_zero] at a
  simpa [B,x,w,h.mdSpecial sd] using a.symm

private theorem Rec.killRegular (h : Rec g) {z : Fin n → K} (hn : 4≤n) (hz : ker g z)
    (k : Fin n) (lk : 4≤k.val) (bk : ¬bad n k) : z k=0 := by
  have step (l : Fin n) (ll : 4≤ l.val) (bl : ¬bad n l)
      (e : ∀ s : Fin n, 4≤ s.val → a s=2 → a l=1 → z s=0) : z l=0 := by
    let i : Fin n := ⟨mate l,by unfold bad at bl; omega⟩
    have li : 4≤ i.val := mate_ge _ ll
    have mi : mate i = l.val := mate_inv _ ll
    have bi : ¬ bad n i := by unfold bad; omega
    apply oneRow hz i l
    · rw [h.mdReg li ll bi (fun s => bl s.1),if_pos (show link i l from Or.inl mi.symm)]
    · intro s hs
      by_cases ls : s.val<4
      · exact Or.inr (h.killHead hn hz s ls)
      by_cases ss : sp n s
      · exact Or.inr (h.killSpecial hn hz s ss)
      rw [h.mdReg li (by omega) bi ss]
      by_cases t : link i s
      · rcases t with t|⟨t,u,w⟩
        · exact (hs (Fin.ext (t.trans mi))).elim
        have x := (mate_idx _ t).2.1
        rw [mi,pat,u] at x
        have y : a s = 2 := by
          rw [w,extra]
          exact (idn_ra _ 2 (4-r i) (by decide) (by omega)).2.1
        exact Or.inr (e s (by omega) y (by simpa using x))
      · exact Or.inl (if_neg t)
  apply step k lk bk
  intro s ls es _
  have bs : ¬bad n s := by
    intro t
    have := bad_types s.isLt t
    omega
  exact step s ls bs (fun _ _ _ f => by omega)

end Kernel

/-! ## The remaining coordinates and the odd determinant -/
section Nonsing

variable {g : ℕ → ℤ} {n : ℕ}

private theorem badSame {i k : ℕ} (hi : i<n) (hk : k<n) (bi : bad n i) (bk : bad n k)
    (e : r i=r k) : i=k := by
  have t := blocks hi hk bi bk
  exact (decode i bi.1).trans ((by rw [t.1,t.2,e] :
    idn (j i) (a i) (r i) = idn (j k) (a k) (r k)).trans (decode k bk.1).symm)

private theorem Rec.killAll (h : Rec g) {z : Fin n → K} (hn : 4≤n) (hz : ker g z) :
    z=0 := by
  have nz (l : Fin n) (hl : z l≠0) : bad n l ∧ ¬sp n l := by
    refine ⟨?_,fun s => hl (h.killSpecial hn hz l s)⟩
    by_contra bl
    by_cases m : l.val<4
    · exact hl (h.killHead hn hz l m)
    · exact hl (h.killRegular hn hz l (by omega) bl)
  have kill3 (k : Fin n) (bk : bad n k) (t : r k=3) : z k=0 := by
    obtain ⟨le,b,e,o,ns⟩ := bad_back k.isLt bk t
    let i : Fin n := ⟨k.val-2,by omega⟩
    have a1 : a i=1 := e
    have r1 : r i=1 := o
    have bi : bad n i := b
    have sk : ¬sp n k := fun s => by have := s.2.2.1; omega
    apply oneRow hz i k (h.mdBadOff i.isLt k.isLt bi bk (by omega) sk)
    intro l hl
    by_cases zl : z l=0
    · exact Or.inr zl
    left
    have bl := (nz l zl).1
    have ne : r k ≠ r l := fun he => hl (Fin.ext (badSame k.isLt l.isLt bk bl he).symm)
    have ll := bad_types l.isLt bl
    by_cases m : r l=1
    · have eq : i=l := Fin.ext (badSame i.isLt l.isLt bi bl (by omega))
      rw [← eq]
      exact h.mdFirstQ bi a1 r1 ns
    · exact h.mdCross bi.1 bl.1 (by unfold r at *; omega) (by unfold r at *; omega)
  funext k
  change z k = 0
  by_contra zk
  obtain ⟨bk,sk⟩ := nz k zk
  have tk := bad_types k.isLt bk
  by_cases simple : a k=0 ∨ r k=2
  · apply zk
    apply oneRow hz k k (h.mdBadSelf k.isLt bk simple)
    intro l hl
    by_cases zl : z l=0
    · exact Or.inr zl
    have ⟨bl,sl⟩ := nz l zl
    have ne : r k ≠ r l := fun he => hl (Fin.ext (badSame k.isLt l.isLt bk bl he).symm)
    have ll := bad_types l.isLt bl
    have t := blocks k.isLt l.isLt bk bl
    left
    exact h.mdEvenBad bk.1 bl.1 (by unfold r at *; omega) (by unfold r at *; omega) sl
  by_cases e : r k=3
  · exact zk (kill3 k bk e)
  have a1 : a k=1 := by omega
  have r1 : r k=1 := by omega
  obtain ⟨lt,b,_,t⟩ := bad_pair k.isLt bk a1 r1 sk
  let i : Fin n := ⟨k.val+2,lt⟩
  have bi : bad n i := b
  have r3 : r i=3 := t
  apply zk
  apply oneRow hz i k (h.mdBadOff i.isLt k.isLt bi bk (by omega) sk)
  intro l hl
  by_cases zl : z l=0
  · exact Or.inr zl
  have bl := (nz l zl).1
  have ne : r k ≠ r l := fun he => hl (Fin.ext (badSame k.isLt l.isLt bk bl he).symm)
  have ll := bad_types l.isLt bl
  by_cases f : r l=3
  · exact Or.inr (kill3 l bl f)
  · exact Or.inl (h.mdCross bi.1 bl.1 (by unfold r at *; omega) (by unfold r at *; omega))

private def core (g : ℕ → ℤ) (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i k => small g n i k

private theorem Rec.nonsing (h : Rec g) (hn : 4≤n) : ¬ (2 : ℤ) ∣ (core g n).det := by
  intro hc
  let U := (Int.castRingHom K).mapMatrix (core g n)
  have hu : U.det = 0 := by
    unfold U
    rw [← RingHom.map_det]
    exact castZ hc
  obtain ⟨z,zn,hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hu
  apply zn
  apply h.killAll hn
  intro i
  exact congrFun hz i

end Nonsing

/-! ## Degrees and the determinant of the change of basis -/
section Degree

private def top (p : P) (n : ℕ) := p.Monic ∧ p.natDegree = n

variable {p q : P} {n m : ℕ}

private theorem top.addL (h : top p n) (e : q.natDegree<n) : top (p+q) n := by
  have t := e.trans_eq h.2.symm
  exact ⟨h.1.add_of_left (degree_lt_degree t),
    (natDegree_add_eq_left_of_natDegree_lt t).trans h.2⟩

private theorem top.subL (h : top p n) (e : q.natDegree<n) : top (p-q) n := by
  rw [sub_eq_add_neg]
  exact h.addL (by rw [natDegree_neg]; exact e)

private theorem top.mul (h : top p n) (e : top q m) : top (p*q) (n+m) :=
  ⟨h.1.mul e.1,by rw [natDegree_mul h.1.ne_zero e.1.ne_zero,h.2,e.2]⟩

private theorem top.comp (h : top p n) (e : top q m) (hm : m≠0) : top (p.comp q) (n*m) :=
  ⟨h.1.comp e.1 (by rw [e.2]; exact hm),by rw [natDegree_comp,h.2,e.2]⟩

private theorem topX (n : ℕ) : top (X^n) n := ⟨monic_X_pow _,natDegree_X_pow n⟩
private theorem topY : top X 1 := by simpa using topX 1

private theorem topU (i : ℕ) : top (u (i+1)) i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => simpa [u] using topX 0
    | succ i =>
      have t := topY.mul (ih i (by omega))
      rw [uStep]
      conv_rhs => rw [add_comm i 1]
      apply t.subL
      cases i with
      | zero => simp [u]
      | succ i => rw [(ih i (by omega)).2]; omega

private theorem topV (i : ℕ) : top (v i) i := by
  cases i with
  | zero => simpa [u,v] using topX 0
  | succ i => exact (topU (i+1)).addL (by rw [(topU i).2]; omega)

private theorem topZ : top Z 3 := (topX 3).addL (by rw [natDegree_X_pow]; decide)
private theorem tU (i : ℕ) : top (U (i+1)) (3*i) := by
  rw [mul_comm]
  exact (topU i).comp topZ (by decide)
private theorem tV (i : ℕ) : top (V i) (3*i) := by
  rw [mul_comm]
  exact (topV i).comp topZ (by decide)

private theorem topBase (s b i : ℕ) (hb : b<3) : top (base s i b) (3*i+b) := by
  have t0 : top (B i 0) (3*i) := by
    cases i with
    | zero => simpa [B,U,u] using tV 0
    | succ i =>
      apply (tV (i+1)).addL
      rw [(topY.mul (tU i)).2]
      omega
  have t1 : top (B i 1) (3*i+1) := by
    rw [B,add_comm,add_comm (3*i) 1]
    exact (topY.mul (tU i)).addL (by rw [(tV i).2]; omega)
  have tq : top (Q i) (3*i+1) := by rw [add_comm]; exact topY.mul (tU i)
  have tr : top (R i) (3*i+2) := by rw [add_comm]; exact (topX 2).mul (tU i)
  by_cases hs : s=0 <;> interval_cases b <;> norm_num [base,hs]
  · exact t0
  · exact t1
  · exact tr
  · exact tV i
  · exact tq
  · exact tr

private theorem degBump (g : ℕ → ℤ) (s : ℕ) (p : P) : (2*bump g s p).natDegree ≤ 3 := by
  have t (x y : ℤ) (k l : ℕ) (hk : k≤3) (hl : l≤3) :
      (C x*X^k + C y*X^l).natDegree ≤ 3 := by
    apply le_trans (natDegree_add_le _ _)
    exact max_le ((natDegree_C_mul_le _ _).trans (by simpa using hk))
      ((natDegree_C_mul_le _ _).trans (by simpa using hl))
  rw [show (2:P) = C (2:ℤ) by simp]
  apply le_trans (natDegree_C_mul_le _ _)
  unfold bump
  split_ifs
  · simp
  · exact t _ _ _ _ (by decide) (by decide)
  · exact t _ _ _ _ (by decide) (by decide)
  · exact t _ _ _ _ (by decide) (by decide)

private theorem topBasis (g : ℕ → ℤ) (i : ℕ) : top (basisP g i) i := by
  by_cases small : i<4
  · rw [basisP,if_pos small]; exact topX i
  rw [basisP,if_neg small,F,tail]
  have t : top (X - 1) 1 := by
    simpa using (show top (X-C (1:ℤ)) 1 from ⟨monic_X_sub_C 1,natDegree_X_sub_C 1⟩)
  have b := topBase (r i) (a i) (j i) (ai i)
  have d := (topX (r i)).mul ((t.mul b).comp (topX 4) (by decide))
  have e := decode i (by omega)
  unfold idn at e
  rw [show r i+(1+(3*j i+a i))*4=i by omega] at d
  exact d.subL ((degBump _ _ _).trans_lt (by omega))

private def changeM (g : ℕ → ℤ) (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i k => (basisP g i).coeff k

private theorem detChange (g : ℕ → ℤ) (n : ℕ) : (changeM g n).det = 1 := by
  have h : (changeM g n).IsLowerTriangular := by
    intro i k hik
    change (basisP g i).coeff k = 0
    exact coeff_eq_zero_of_natDegree_lt (p:=basisP g i) (by rw [(topBasis g i).2]; exact hik)
  rw [Matrix.det_of_isLowerTriangular _ h]
  apply Finset.prod_eq_one
  intro i _
  have a := topBasis g i
  change (basisP g i).coeff i = 1
  simpa only [a.2] using a.1.coeff_natDegree

private theorem dotSum (g : ℕ → ℤ) (n : ℕ) (p q : P) (h : p.natDegree < n) :
    dot g p q = ∑ i : Fin n, p.coeff i * dot g (X^i.val) q := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow' h]
  simp only [dot,Finset.sum_mul,map_sum,mul_assoc,A_C]
  exact (Fin.sum_univ_eq_sum_range (fun i => p.coeff i * A g 1 0 (X^i*q)) n).symm

private def hank (g : ℕ → ℤ) (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i k => g (i.val+k.val)

private theorem changeDet (g : ℕ → ℤ) (n : ℕ) :
    (hank g n).det = (Matrix.of fun i k : Fin n => ent g i k).det := by
  have e : (Matrix.of fun i k : Fin n => ent g i k) =
      changeM g n * hank g n * (changeM g n)ᵀ := by
    ext i k
    rw [Matrix.of_apply,ent,dot_comm,dotSum _ n _ _ (by rw [(topBasis g k).2]; exact k.isLt),
      Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro l _
    rw [dot_comm,dotSum _ n _ _ (by rw [(topBasis g i).2]; exact i.isLt),mul_comm]
    simp only [dot_hh,Matrix.mul_apply,Matrix.transpose_apply,changeM,hank,Matrix.of_apply]
  rw [e,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,detChange,one_mul,mul_one]

private theorem factorDet {g : ℕ → ℤ} (h : Rec g) (n : ℕ) :
    (hank g n).det = (∏ i : Fin n, rows n i * cols n i) * (core g n).det := by
  rw [changeDet]
  have e : (Matrix.of fun i k : Fin n => ent g i k) =
      Matrix.of fun i k : Fin n => rows n i * (cols n k * core g n i k) := by
    ext i k
    exact h.scale i.isLt k.isLt
  rw [e,Finset.prod_mul_distrib,mul_assoc]
  let A' : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i k => cols n k * core g n i k
  exact (Matrix.det_mul_column (fun i : Fin n => rows n i) A').trans
    (congrArg ((∏ i : Fin n, rows n i) * ·)
      (Matrix.det_mul_row (fun i : Fin n => cols n i) (core g n)))

end Degree

/-! ## Counting the extracted powers of two -/
section Count

/-- The excess for residues 0 through 11. -/
def E (n : ℕ) : ℕ :=
  match n%12 with
  | 0 | 1 | 2 | 11 => 3
  | 3 | 10 => 2
  | 6 | 7 => 1
  | _ => 0

private def cost (n i : ℕ) : ℕ :=
  (if bad n i then 1 else 0) + (if sp n i then 1 else 0)

private theorem costShift (n i : ℕ) (hi : 4≤ i) : cost (n+12) (i+12) = cost n i := by
  have x : r (i+12) = r i := by unfold r; omega
  have y : a (i+12) = a i := by unfold a; omega
  have z : j (i+12) = j i+1 := by unfold j; omega
  have m : mate (i+12) = mate i + 12 := by
    simp only [mate,pat,x,y,z,idn]
    split <;> omega
  have b : bad (n+12) (i+12) ↔ bad n i := by unfold bad; omega
  have t : sp (n+12) (i+12) ↔ sp n i := by
    simp only [sp,x,y,b,show n+12≤ i+12+2 ↔ n≤ i+2 by omega,
      show i+12+4<n+12 ↔ i+4<n by omega]
  simp only [cost,b,t]

private theorem costFirst (n i : ℕ) (hn : 16≤n) (hi : i<12) :
    cost n (4+i) = 0 := by
  have x : mate (4+i)<16 := by
    interval_cases i <;> decide
  have b : ¬bad n (4+i) := by unfold bad; omega
  have t : ¬sp n (4+i) := fun s => b s.1
  simp [cost,b,t]

private theorem costSum (m : ℕ) :
    (∑ i ∈ Finset.range m, cost (4+m) (4+i)) = E (4+m) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases e : m<12
    · interval_cases m <;> decide
    obtain ⟨k,rfl⟩ : ∃ k, m=12+k := ⟨m-12,by omega⟩
    rw [Finset.sum_range_add]
    have h0 : (∑ i ∈ Finset.range 12, cost (4+(12+k)) (4+i)) = 0 :=
      Finset.sum_eq_zero (fun i hi => costFirst _ _ (by omega) (Finset.mem_range.mp hi))
    rw [h0,zero_add]
    have h1 (i : ℕ) : cost (4+(12+k)) (4+(12+i)) = cost (4+k) (4+i) := by
      rw [show 4+(12+k)=4+k+12 by omega,show 4+(12+i)=4+i+12 by omega,costShift _ _ (by omega)]
    simp_rw [h1]
    rw [ih k (by omega)]
    unfold E
    rw [show (4+(12+k))%12=(4+k)%12 by omega]

private theorem factors (m : ℕ) :
    (∏ i : Fin (4+m), rows (4+m) i * cols (4+m) i) = (2:ℤ)^(m+E (4+m)) := by
  rw [Fin.prod_univ_eq_prod_range (fun i => rows (4+m) i * cols (4+m) i),
    Finset.prod_range_add]
  have t : (∏ i ∈ Finset.range 4, rows (4+m) i * cols (4+m) i) = 1 := by
    apply Finset.prod_eq_one
    intro i hi
    have li := Finset.mem_range.mp hi
    have s : ¬ sp (4+m) i := fun w => by have := w.1.1; omega
    simp [rows,cols,li,s]
  rw [t,one_mul]
  have h (i : ℕ) : rows (4+m) (4+i)*cols (4+m) (4+i) = (2:ℤ)^(1+cost (4+m) (4+i)) := by
    simp only [rows,cols,cost,if_neg (show ¬4+i<4 by omega)]
    split_ifs <;> norm_num
  simp_rw [h]
  rw [Finset.prod_pow_eq_pow_sum,Finset.sum_add_distrib,costSum]
  simp

private theorem valOfOdd (s : ℕ) (x : ℤ) (hx : ¬(2:ℤ) ∣ x) :
    2^s*x ≠ 0 ∧ padicValInt 2 (2^s*x) = s := by
  have nz : x ≠ 0 := fun e => hx (e ▸ dvd_zero _)
  have nz' : (2:ℤ)^s ≠ 0 := by positivity
  refine ⟨mul_ne_zero nz' nz,?_⟩
  rw [padicValInt.mul nz' nz,padicValInt.eq_zero_of_not_dvd (p:=2) hx,add_zero]
  clear nz'
  induction s with
  | zero => exact padicValInt.eq_zero_of_not_dvd (by norm_num)
  | succ s ih =>
    rw [pow_succ,padicValInt.mul (by positivity) (by decide),ih]
    exact congrArg (s+·) (padicValInt.self (p:=2) (by decide))

private theorem Rec.large {g : ℕ → ℤ} (h : Rec g) (m : ℕ) :
    (hank g (4+m)).det ≠ 0 ∧ padicValInt 2 (hank g (4+m)).det = m+E (4+m) := by
  rw [factorDet h,factors]
  exact valOfOdd _ _ (h.nonsing (by omega))

end Count

/-! ## Small orders and the complete theorem -/
section End

variable {g : ℕ → ℤ}

private theorem valTwo (x : ℤ) (hx : x ≡ 2 [ZMOD 4]) :
    x≠0 ∧ padicValInt 2 x = 1 := by
  have e : x = 2^1*(x/2) := by
    rw [pow_one]
    simp only [Int.modEq_iff_dvd] at *
    omega
  have o : ¬(2 : ℤ) ∣ x/2 := by
    simp only [Int.modEq_iff_dvd] at *
    omega
  exact e.symm ▸ valOfOdd 1 (x/2) o

private theorem Rec.smallTwo (h : Rec g) : (hank g 2).det ≡ 2 [ZMOD 4] := by
  obtain ⟨z0,z1,z2,_,_,_,_⟩ := h.first6
  rw [Matrix.det_fin_two]
  change g 0 * g 2 - g 1 * g 1 ≡ 2 [ZMOD 4]
  rw [z0,one_mul]
  have := z2.sub (z1.mul z1)
  simp only [Int.modEq_iff_dvd] at *
  omega

private theorem Rec.smallThree (h : Rec g) : (hank g 3).det ≡ 2 [ZMOD 4] := by
  obtain ⟨z0,z1,z2,z3,z4,_,_⟩ := h.first6
  rw [Matrix.det_fin_three]
  change g 0*g 2*g 4 - g 0*g 3*g 3 - g 1*g 1*g 4 +
    g 1*g 3*g 2 + g 2*g 1*g 3 - g 2*g 2*g 2 ≡ 2 [ZMOD 4]
  rw [z0,one_mul,one_mul]
  have c := (((((z2.mul z4).sub (z3.mul z3)).sub ((z1.mul z1).mul z4)).add
    ((z1.mul z3).mul z2)).add ((z2.mul z1).mul z3)).sub ((z2.mul z2).mul z2)
  simp only [Int.modEq_iff_dvd] at *
  omega

private theorem Rec.allOrders (h : Rec g) (n : ℕ) (hn : 1≤n) :
    (hank g n).det ≠ 0 ∧ (padicValInt 2 (hank g n).det : ℤ) = (n:ℤ)-4+E n := by
  by_cases l : 4≤n
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le l
    obtain ⟨nz,e⟩ := h.large m
    exact ⟨nz,by omega⟩
  interval_cases n
  · rw [Matrix.det_fin_one]
    change g 0 ≠ 0 ∧ (padicValInt 2 (g 0) : ℤ) = _
    rw [h.init,padicValInt.eq_zero_of_not_dvd (by norm_num)]
    decide
  · obtain ⟨nz,t⟩ := valTwo _ h.smallTwo
    exact ⟨nz,by rw [t]; decide⟩
  · obtain ⟨nz,t⟩ := valTwo _ h.smallThree
    exact ⟨nz,by rw [t]; decide⟩

/-- Guo-Niu Han, Conjecture 2.2 in arXiv:2612.42464v1.
The equality uses integer subtraction even for the first three orders. -/
theorem han_A3 (ρ : Polynomial ℤ) (h0 : ρ.coeff 0 = 1) (hρ : Allowed ρ)
    (n : ℕ) (hn : 1≤n) :
    H (G ρ) n ≠ 0 ∧ (padicValInt 2 (H (G ρ) n) : ℤ) = (n:ℤ)-4+E n :=
  (recG ρ h0 hρ).allOrders n hn

#print axioms product_converges
#print axioms allowed_iff
#print axioms han_A3

end End

end HanA3
