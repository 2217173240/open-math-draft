import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.PiTopology
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Topology.Instances.Int
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open Filter PowerSeries PowerSeries.WithPiTopology Matrix
open scoped Topology PowerSeries.WithPiTopology BigOperators
set_option maxHeartbeats 2000000
noncomputable section
namespace HanC2

/-!
# Han's Conjecture 2.6

A finite recurrence verifies polynomial moments at all powers of a cubic.
Continuants give a monic basis. Over the ring of residues modulo eight,
alternating reductions control the Schur corrections to its diagonal.
-/

/-- The factors of the unbounded Mahler product. -/
def factor (ρ : Polynomial ℤ) (k : ℕ) : PowerSeries ℤ :=
  expand (2 ^ k) (by positivity) (ρ : PowerSeries ℤ)

/-- The Mahler product in the coefficientwise topology. -/
def G (ρ : Polynomial ℤ) : PowerSeries ℤ := ∏' k : ℕ, factor ρ k

/-- Remove the constant coefficient and shift down by one. -/
def f (ρ : Polynomial ℤ) : PowerSeries ℤ :=
  PowerSeries.mk fun k => coeff (k + 1) (G ρ)

/-- Hankel determinant with zero-based indices. -/
def H (F : PowerSeries ℤ) (n : ℕ) : ℤ :=
  (Matrix.of fun i j : Fin n => coeff (i.val + j.val) F).det

/-- The six excesses are 2, 2, 0, 1, 0, 2 in that order. -/
def E (n : ℕ) : ℕ := if n % 6 = 2 ∨ n % 6 = 4 then 0 else if n % 6 = 3 then 1 else 2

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

/-- This identity characterizes the shift used for the Hankel determinants. -/
theorem shifted (ρ : Polynomial ℤ) (h0 : ρ.coeff 0 = 1) : X * f ρ = G ρ - 1 := by
  ext k
  cases k with
  | zero => simp only [coeff_zero_X_mul, map_sub, initial ρ h0, coeff_zero_one, sub_self]
  | succ k => simp [coeff_succ_X_mul, f]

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
  (16 : Polynomial ℤ) ∣ ρ - (1 - 2 * Polynomial.X - Polynomial.X ^ 2)

/-- Equivalence with the coefficientwise formulation, including degrees past the support. -/
theorem allowed_iff (ρ : Polynomial ℤ) : Allowed ρ ↔
    ∀ i, ρ.coeff i ≡ (1 - 2 * Polynomial.X - Polynomial.X ^ 2 : Polynomial ℤ).coeff i
      [ZMOD 16] := by
  unfold Allowed
  rw [show (16 : Polynomial ℤ) = Polynomial.C (16 : ℤ) by simp,
    Polynomial.C_dvd_iff_dvd_coeff]
  apply forall_congr'
  intro i
  rw [Polynomial.coeff_sub, Int.modEq_comm, Int.modEq_iff_dvd]

private structure Rec (g : ℕ → ℤ) : Prop where
  init : g 0 = 1
  odd (k : ℕ) : 16 ∣ g (2 * k + 1) + 2 * g k
  even (k : ℕ) : 16 ∣ g (2 * k + 2) - g (k + 1) + g k

private theorem recG (ρ : Polynomial ℤ) (h0 : ρ.coeff 0 = 1) (hρ : Allowed ρ) :
    Rec (fun k => coeff k (G ρ)) := by
  obtain ⟨P,hP⟩ := hρ
  let A := expand 2 (by decide) (G ρ)
  let W := (P : PowerSeries ℤ) * A
  have eq : G ρ = A - C 2 * (X * A) - (X * (X * A)) + C 16 * W := by
    have hr : (ρ : PowerSeries ℤ) - (1 - 2 * X - X ^ 2) = 16 * (P : PowerSeries ℤ) := by
      have hh := congrArg (Polynomial.coeToPowerSeries.ringHom (R := ℤ)) hP
      simp only [map_sub, map_mul, map_pow, map_ofNat, map_one,
        Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X] at hh
      exact hh
    rw [functional ρ h0, sub_eq_iff_eq_add.mp hr]
    change (_ : PowerSeries ℤ) * A = _
    simp only [map_ofNat, W]
    ring
  have ho (k : ℕ) : coeff (2*k+1) A = 0 :=
    coeff_expand_of_not_dvd _ _ _ (by omega)
  have he (k : ℕ) : coeff (2*k) A = coeff k (G ρ) := coeff_expand_mul _ _ _ _
  refine ⟨initial ρ h0, fun k => ⟨coeff (2*k+1) W, ?_⟩, fun k => ⟨coeff (2*k+2) W, ?_⟩⟩
  · conv_lhs => lhs; rw [eq]
    have hx : coeff (2*k) (X*A) = 0 := by
      cases k with
      | zero => exact coeff_zero_X_mul _
      | succ k => rw [show 2*(k+1) = 2*k+1+1 by omega, coeff_succ_X_mul, ho]
    rw [map_add, map_sub, map_sub, coeff_C_mul, coeff_C_mul, ho,
      coeff_succ_X_mul, coeff_succ_X_mul, hx, he]
    ring
  · conv_lhs => lhs; lhs; rw [eq]
    have he' : coeff (2*k+2) A = coeff (k+1) (G ρ) := by
      rw [show 2*k+2 = 2*(k+1) by omega, he]
    rw [map_add, map_sub, map_sub, coeff_C_mul, coeff_C_mul, he',
      show 2*k+2 = 2*k+1+1 by omega, coeff_succ_X_mul, coeff_succ_X_mul, ho,
      coeff_succ_X_mul, he]
    ring


local notation "PZ" => Polynomial ℤ
local notation "z" => (Polynomial.X : PZ)
local notation "R" => ZMod 8
local notation "K" => ZMod 2
private def red : R →+* K := ZMod.castHom (by decide : 2 ∣ 8) _
private def mod4 : R →+* ZMod 4 := ZMod.castHom (by decide : 4 ∣ 8) _
private def F : PZ →+* PZ := Polynomial.eval₂RingHom Polynomial.C (z^2)
private def T : PZ := z^2 * (z+1)
private theorem Fz : F z = z^2 := by simp [F]
private def lin (a : ℕ → ℤ) : PZ →ₗ[ℤ] ℤ :=
  Polynomial.lsum (fun i => LinearMap.toSpanSingleton ℤ ℤ (a i))
private theorem linPow (a : ℕ → ℤ) (k : ℕ) : lin a (z^k) = a k := by
  rw [lin, Polynomial.lsum_apply, Polynomial.sum_def, Polynomial.support_X_pow]
  simp [Polynomial.coeff_X_pow, LinearMap.toSpanSingleton_apply]
private def extG (g : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => g n
private def L (g : ℕ → ℤ) := lin (extG g)
private def J (g : ℕ → ℤ) : PZ →ₗ[ℤ] R :=
  (Int.castRingHom R).toAddMonoidHom.toIntLinearMap.comp (L g)
private def U (g : ℕ → ℤ) (p : PZ) := L g (z * (z-1) * p)
private def V (g : ℕ → ℤ) := lin (fun k => (g (k+2) - 2*g (k+1) + g k) / 2)

variable {g : ℕ → ℤ}
private theorem Lpow (g : ℕ → ℤ) (n : ℕ) : L g (z^n) = extG g n := linPow _ _
private theorem Jpow (g : ℕ → ℤ) (n : ℕ) : J g (z^n) = (extG g n : R) := by
  change ((L g (z^n) : ℤ) : R) = _
  rw [Lpow]

private theorem Rec.extEven (h : Rec g) (i : ℕ) :
    16 ∣ extG g (2*i) + 2*extG g i := by
  cases i with
  | zero => simp [extG]
  | succ k => rw [show 2*(k+1) = 2*k+1+1 by omega]; exact h.odd k

private theorem Rec.extOdd (h : Rec g) (i : ℕ) :
    16 ∣ extG g (2*i+1) - extG g (i+1) + extG g i := by
  cases i with
  | zero => simp [extG]
  | succ k => rw [show 2*(k+1) = 2*k+2 by omega]; exact h.even k

private theorem Rec.parity (h : Rec g) (i : ℕ) : g i % 2 = if i%2=0 then 1 else 0 := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hi : i = 0
    · simp [hi,h.init]
    by_cases ho : i % 2 = 0
    · obtain ⟨k,rfl⟩ : ∃ k, i = 2*k+2 := ⟨i/2-1, by omega⟩
      have a := ih (k+1) (by omega)
      have b := ih k (by omega)
      have c := h.even k
      split_ifs at * <;> omega
    · obtain ⟨k,rfl⟩ : ∃ k, i = 2*k+1 := ⟨i/2, by omega⟩
      have c := h.odd k
      omega

private theorem Rec.twice (h : Rec g) (p : PZ) :
    L g (z*(z-1)^2*p) = 2*V g p := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb => rw [mul_add, map_add, map_add, ha, hb, mul_add]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_left_comm, ← Polynomial.smul_eq_C_mul,
      ← Polynomial.smul_eq_C_mul, map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul, Int.cast_id,
      mul_left_comm (2 : ℤ)]
    congr 1
    rw [show z*(z-1)^2*z^n = z^(n+2+1) - 2*z^(n+1+1) + z^(n+1) by ring, two_mul,
      map_add, map_sub, map_add, Lpow, Lpow, Lpow, V, linPow]
    simp only [extG]
    have a := h.parity n
    have b := h.parity (n+2)
    split_ifs at * <;> omega

private theorem Rec.halve (h : Rec g) (p : PZ) :
    16 ∣ L g (F p) + 2*L g p ∧
    16 ∣ L g (z*F p) - L g (z*p) + L g p := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb =>
    simp only [map_add, mul_add]
    obtain ⟨a1,a2⟩ := ha
    obtain ⟨b1,b2⟩ := hb
    constructor <;> omega
  | monomial n a =>
    have hc : F (Polynomial.C a) = Polynomial.C a := by simp [F]
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Fz, hc, ← pow_mul,
      mul_left_comm z (Polynomial.C a), mul_left_comm z (Polynomial.C a), ← pow_succ', ← pow_succ',
      ← Polynomial.smul_eq_C_mul, ← Polynomial.smul_eq_C_mul, ← Polynomial.smul_eq_C_mul,
      ← Polynomial.smul_eq_C_mul]
    simp only [map_zsmul, Lpow]
    simp only [zsmul_eq_mul, Int.cast_id]
    constructor
    · rw [mul_left_comm (2:ℤ), ← mul_add]
      exact dvd_mul_of_dvd_right (h.extEven n) _
    · rw [← mul_sub, ← mul_add]
      exact dvd_mul_of_dvd_right (h.extOdd n) _

/- The nine rows are closed under both binary digits. The transition
   identity follows from T^8 = F(T^4) modulo eight. -/
private def row (g : ℕ → ℤ) (n i : ℕ) : R := J g (z^i * T^(4*n))
private def half (r : ℕ → R) (i : ℕ) :=
  if i%2=0 then -(2*r (i/2)) else r (i/2+1) - r (i/2)
private def jump (r : ℕ → R) (i : ℕ) :=
  half r (i+8) + 4*half r (i+9) + 6*half r (i+10) + 4*half r (i+11) + half r (i+12)
private def dataRow : Fin 9 → Fin 16 → R :=
  ![![0,1,6,5,4,7,6,7,0,3,2,7,4,1,2,1],
    ![0,6,4,6,0,2,4,2,0,2,4,2,0,0,0,4],
    ![0,6,4,6,0,2,4,2,0,2,4,2,0,6,4,6],
    ![0,4,0,4,0,4,0,4,0,4,0,4,0,2,4,6],
    ![0,4,0,4,0,4,0,4,0,4,0,4,0,0,0,0],
    ![0,4,0,4,0,4,0,4,0,4,0,4,0,4,0,4],
    ![0,0,0,0,0,0,0,0,0,0,0,0,0,6,4,2],
    ![0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,4],
    ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
private def code (s : Fin 9) (i : ℕ) := dataRow s ⟨i%16, by omega⟩
private def left : Fin 9 → Fin 9 := ![0,2,2,5,5,5,8,8,8]
private def right : Fin 9 → Fin 9 := ![1,3,4,6,7,8,6,7,8]

private theorem closedL : ∀ s : Fin 9, ∀ i : Fin 16,
    half (code s) i.val = code (left s) i.val := by decide
private theorem closedR : ∀ s : Fin 9, ∀ i : Fin 16,
    jump (code s) i.val = code (right s) i.val := by decide

private theorem liftPow (n : ℕ) :
    ∃ p : PZ, T^(4*(2*n)) = F (T^(4*n)) + 8*p := by
  have ht : T^8 = F (T^4) + 8*(z^17+3*z^18+7*z^19+8*z^20+7*z^21+3*z^22+z^23) := by
    simp only [T, map_pow, map_mul, map_add, map_one, Fz]
    ring
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨p,hp⟩ := ih
    rw [show 4*(2*(n+1)) = 4*(2*n)+8 by omega, pow_add, hp, ht,
      show 4*(n+1) = 4*n+4 by omega, pow_add, map_mul]
    exact ⟨p*T^8 + F (T^(4*n))*(z^17+3*z^18+7*z^19+8*z^20+7*z^21+3*z^22+z^23),
      by rw [ht]; ring⟩

private theorem Rec.rowEven (h : Rec g) (n i : ℕ) :
    row g (2*n) i = half (row g n) i := by
  obtain ⟨p,hp⟩ := liftPow n
  have h8 (q : PZ) : J g (8*q) = 0 := by
    rw [show 8*q = (8:ℕ) • q by rw [nsmul_eq_mul]; norm_num, map_nsmul, nsmul_eq_mul]
    rw [Nat.cast_ofNat, show (8 : R) = 0 by decide, zero_mul]
  rw [row, hp, mul_add, mul_left_comm _ (8:PZ), map_add, h8, add_zero]
  have he : 8 ∣ L g (F (z^(i/2)*T^(4*n))) + 2 * L g (z^(i/2)*T^(4*n)) :=
    dvd_trans (by decide : (8:ℤ) ∣ 16) (h.halve _).1
  have ho : 8 ∣ L g (z*F (z^(i/2)*T^(4*n))) - L g (z*(z^(i/2)*T^(4*n))) +
      L g (z^(i/2)*T^(4*n)) := dvd_trans (by decide : (8:ℤ) ∣ 16) (h.halve _).2
  unfold half row
  split_ifs with hi
  · rw [show z^i * F (T^(4*n)) = F (z^(i/2)*T^(4*n)) by
          rw [map_mul, map_pow F z, Fz, ← pow_mul, show 2*(i/2)=i by omega], ← add_eq_zero_iff_eq_neg]
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_ofNat] using!
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mpr he
  · rw [show z^i * F (T^(4*n)) = z * F (z^(i/2)*T^(4*n)) by
          rw [map_mul, map_pow F z, Fz, ← pow_mul, ← mul_assoc, ← pow_succ', show 2*(i/2)+1=i by omega],
        pow_succ', mul_assoc]
    have e : J g (z*F (z^(i/2)*T^(4*n))) - J g (z*(z^(i/2)*T^(4*n))) +
        J g (z^(i/2)*T^(4*n)) = 0 := by
      simpa only [Int.cast_add, Int.cast_sub] using! (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mpr ho
    linear_combination e

private theorem Rec.rowOdd (h : Rec g) (n i : ℕ) :
    row g (2*n+1) i = jump (row g n) i := by
  simp only [jump, ← h.rowEven, row]
  rw [show 4*(2*n+1) = 4+4*(2*n) by omega, pow_add,
    show z^i*(T^4*T^(4*(2*n))) = z^(i+8)*T^(4*(2*n)) + (4:ℕ) • (z^(i+9)*T^(4*(2*n))) +
      (6:ℕ) • (z^(i+10)*T^(4*(2*n))) + (4:ℕ) • (z^(i+11)*T^(4*(2*n))) +
      z^(i+12)*T^(4*(2*n)) by
        simp only [nsmul_eq_mul, Nat.cast_ofNat]; unfold T; ring]
  simp only [map_add, map_nsmul]
  simp only [nsmul_eq_mul, Nat.cast_ofNat]

private def state : ℕ → Fin 9
  | 0 => 0
  | n+1 => if (n+1)%2=0 then left (state ((n+1)/2)) else right (state ((n+1)/2))
termination_by n => n
private theorem stateL (n : ℕ) : state (2*n) = left (state n) := by
  cases n with
  | zero => rw [Nat.mul_zero, state]; rfl
  | succ n =>
    rw [show 2*(n+1) = 2*n+1+1 by omega, state, if_pos (by omega), show (2*n+1+1)/2=n+1 by omega]
private theorem stateR (n : ℕ) : state (2*n+1) = right (state n) := by
  rw [state, if_neg (by omega), show (2*n+1)/2=n by omega]
private theorem Rec.rowStart (h : Rec g) (i : ℕ) (hi : i < 16) :
    row g 0 i = code 0 i := by
  simp only [row, Nat.mul_zero, pow_zero, mul_one, Jpow]
  have hs : ∀ j : Fin 16, code 0 j.val = half (code 0) j.val :=
    fun j => (closedL 0 j).symm
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hz : i ≤ 1
    · interval_cases i <;> simp only [extG, h.init, Int.cast_zero, Int.cast_one] <;> decide
    rw [hs ⟨i,hi⟩]
    change _ = half _ i
    unfold half
    rw [← ih (i/2) (by omega) (by omega)]
    split_ifs with he
    · have e := h.extEven (i/2)
      rw [show 2*(i/2)=i by omega] at e
      rw [← add_eq_zero_iff_eq_neg]
      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mpr
        (dvd_trans (by decide : (8:ℤ) ∣ 16) e)
    · rw [← ih (i/2+1) (by omega) (by omega)]
      have e := h.extOdd (i/2)
      rw [show 2*(i/2)+1=i by omega] at e
      rw [← sub_eq_zero, sub_sub_eq_add_sub, add_sub_right_comm]
      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mpr
        (dvd_trans (by decide : (8:ℤ) ∣ 16) e)

private theorem Rec.cert (h : Rec g) (n i : ℕ) (hi : i < 16) :
    row g n i = code (state n) i := by
  induction n using Nat.strong_induction_on generalizing i with
  | h n ih =>
    by_cases hn : n = 0
    · rw [hn, state]; exact h.rowStart _ hi
    have step (j : ℕ) (hj : j ≤ 27) :
        half (row g (n/2)) j = half (code (state (n/2))) j := by
      simp only [half, ih (n/2) (by omega) (j/2) (by omega),
        ih (n/2) (by omega) (j/2+1) (by omega)]
    by_cases he : n%2 = 0
    · have e := h.rowEven (n/2) i
      rw [show 2*(n/2) = n by omega, step _ (by omega)] at e
      have es := stateL (n/2)
      rw [show 2*(n/2) = n by omega] at es
      rw [e, es]
      exact closedL _ ⟨i,hi⟩
    · have e := h.rowOdd (n/2) i
      rw [show 2*(n/2)+1 = n by omega, jump, step _ (by omega), step _ (by omega),
          step _ (by omega), step _ (by omega), step _ (by omega)] at e
      have es := stateR (n/2)
      rw [show 2*(n/2)+1 = n by omega] at es
      rw [e, es]
      exact closedR _ ⟨i,hi⟩

private theorem stateZero (n : ℕ) : state n = 0 ↔ n = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · rw [hn, state]; simp
    rw [show n = n-1+1 by omega, state, Nat.sub_add_cancel (by omega : 1 ≤ n)]
    split_ifs
    · rw [show ∀ s : Fin 9, left s = 0 ↔ s = 0 by decide, ih _ (by omega)]
      omega
    · exact iff_of_false ((show ∀ s : Fin 9, right s ≠ 0 by decide) _) hn

private def mark (s : Fin 9) : K := ![1,1,0,1,0,0,1,0,0] s
private def a (k : ℕ) := mark (state k)
private theorem a0 : a 0 = 1 := by rw [a, state]; rfl
private theorem aOdd (k : ℕ) : a (2*k+1) = a k := by
  rw [a, stateR]; exact (show ∀ s, mark (right s) = mark s by decide) _
private theorem aEven (k : ℕ) : a (2*k) = if k=0 then 1 else 0 := by
  rw [a, stateL, show ∀ s, mark (left s) = if s=0 then 1 else 0 by decide]
  simp only [stateZero]

private def W (g : ℕ → ℤ) : PZ →ₗ[ℤ] ZMod 4 :=
  (Int.castRingHom (ZMod 4)).toAddMonoidHom.toIntLinearMap.comp (V g)
private def M (g : ℕ → ℤ) : PZ →ₗ[ℤ] K :=
  (Int.castRingHom K).toAddMonoidHom.toIntLinearMap.comp (V g)
private def N (g : ℕ → ℤ) (p : PZ) := (U g p : K)
private def two4 : ZMod 4 →+* K := ZMod.castHom (by decide : 2 ∣ 4) _
private theorem toM (g : ℕ → ℤ) (p : PZ) : two4 (W g p) = M g p := by
  change two4 (V g p) = ↑(V g p)
  rw [map_intCast]

private def look (s : Fin 9) (i : ℕ) : ℕ → R
  | 0 => code s i
  | j+1 => look s (i+2) j + look s (i+3) j
private theorem Rec.lookup (h : Rec g) (n i j : ℕ) (hi : i+3*j < 16) :
    J g (z^i*T^(4*n+j)) = look (state n) i j := by
  induction j generalizing i with
  | zero => exact h.cert n i hi
  | succ j ih =>
    rw [look, show z^i*T^(4*n+(j+1)) = z^(i+2)*T^(4*n+j) + z^(i+3)*T^(4*n+j) by
          rw [← Nat.add_assoc, pow_succ]; unfold T; ring,
      map_add, ih _ (by omega), ih _ (by omega)]

private def half4 (c : R) : ZMod 4 := ↑(c.val / 2)
private def sample (s : Fin 9) (i j : ℕ) :=
  half4 (look s (i+3) j - 2 * look s (i+2) j + look s (i+1) j)
private theorem Rec.readV (h : Rec g) (n i j : ℕ) (hi : i ≤ 3) (hj : j ≤ 3) :
    W g (z^i*T^(4*n+j)) = sample (state n) i j := by
  have e := congrArg (fun x : ℤ => (x : R)) (h.twice (z^i*T^(4*n+j)))
  change J g _ = ((2 * V g _ : ℤ) : R) at e
  rw [show z*(z-1)^2*(z^i*T^(4*n+j)) = z^(i+3)*T^(4*n+j) - 2*(z^(i+2)*T^(4*n+j)) +
        z^(i+1)*T^(4*n+j) by ring, two_mul, map_add, map_sub, map_add, ← two_mul,
      h.lookup _ _ _ (by omega), h.lookup _ _ _ (by omega), h.lookup _ _ _ (by omega),
      Int.cast_mul, Int.cast_ofNat] at e
  rw [sample, e, show ∀ c : R, half4 (2*c) = mod4 c by decide, map_intCast]
  rfl

private def dt (s : Fin 9) (j : ℕ) : K := if s=0 ∧ j=0 then 1 else 0
private def at4 (s : Fin 9) (j : ℕ) : K :=
  if j=3 then mark s else if s=0 ∧ j<2 then 1 else 0
private theorem at4eq (n j : ℕ) (hj : j ≤ 3) : at4 (state n) j = a (4*n+j) := by
  unfold at4
  simp only [stateZero]
  interval_cases j
  · rw [show 4*n+0=2*(2*n) by omega,aEven]; simp
  · rw [show 4*n+1=2*(2*n)+1 by omega,aOdd,aEven]; simp
  · rw [show 4*n+2=2*(2*n+1) by omega,aEven]; simp
  · rw [show 4*n+3=2*(2*n+1)+1 by omega,aOdd,aOdd]; simp [a]

private theorem checkSample : ∀ s : Fin 9, ∀ j : Fin 4,
    two4 (sample s 0 j.val) = dt s j.val ∧
    two4 (sample s 1 j.val) = at4 s j.val + dt s j.val ∧
    two4 (sample s 2 j.val) = at4 s j.val + dt s j.val ∧
    sample s 3 j.val = sample s 2 j.val ∧
    (j.val % 2 = 0 → sample s 2 j.val = if s=0 ∧ j.val=0 then 2 else 0) := by decide

private theorem Rec.moments (h : Rec g) (k : ℕ) :
    M g (T^k) = (if k=0 then 1 else 0) ∧
    M g (z*T^k) = a k + (if k=0 then 1 else 0) ∧
    M g (z^2*T^k) = a k + (if k=0 then 1 else 0) ∧
    W g (z^3*T^k) = W g (z^2*T^k) ∧
    (k%2=0 → W g (z^2*T^k) = if k=0 then 2 else 0) := by
  obtain ⟨n,j,hj,rfl⟩ : ∃ n j : ℕ, j ≤ 3 ∧ k = 4*n+j := ⟨k/4,k%4,by omega,by omega⟩
  have e := checkSample (state n) ⟨j,by omega⟩
  change two4 (sample _ 0 j) = _ ∧ _ at e
  simp only [← h.readV n 0 j (by decide) hj, ← h.readV n 1 j (by decide) hj,
    ← h.readV n 2 j (by decide) hj, ← h.readV n 3 j (by decide) hj, toM, pow_zero,
    pow_one, one_mul, dt, stateZero, at4eq _ _ hj,
    show n=0 ∧ j=0 ↔ 4*n+j=0 by omega, show j%2=0 ↔ (4*n+j)%2=0 by omega] at e
  exact e

private theorem Rec.uval (h : Rec g) (p : PZ) :
    N g p = (Polynomial.eval 1 p : ℤ) := by
  induction p using Polynomial.induction_on' with
  | add x y hx hy =>
    simp only [N,U,mul_add,map_add,Int.cast_add] at *
    rw [hx,hy,Polynomial.eval_add,Int.cast_add]
  | monomial n b =>
    have he : ((g (n+1) - g n : ℤ) : K) = 1 := by
      change _ = ((1:ℤ) : K)
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
      have x := h.parity n
      have y := h.parity (n+1)
      norm_num
      split_ifs at * <;> omega
    rw [N,U, ← Polynomial.C_mul_X_pow_eq_monomial, mul_left_comm, show z*(z-1)*z^n =
        z^(n+1+1)-z^(n+1) by ring, ← Polynomial.smul_eq_C_mul, map_zsmul, zsmul_eq_mul,
      map_sub,Lpow,Lpow]
    simp only [extG,Int.cast_mul,Int.cast_id,he,mul_one, Polynomial.eval_mul,
      Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,one_pow]
private def S : ℕ → PZ
  | 0 => 0
  | 1 => 1
  | n+2 => T*S (n+1)+S n

private theorem Snext (n : ℕ) : S (n+2) = T*S (n+1)+S n := by rw [S]

private theorem doubling (i : ℕ) :
    S (2*i+1) = S (i+1)^2 + S i^2 ∧
    S (2*i+2) = T*S (i+1)^2 + 2*(S (i+1)*S i) := by
  induction i with
  | zero => simp [S]
  | succ i ih =>
    rw [show 2*(i+1) = 2*i+2 by omega, Snext (2*i+2), Snext (2*i+1), ih.2, ih.1, Snext i]
    constructor <;> ring

private theorem onS (A : PZ → Prop) (az : A 0)
    (aa : ∀ p r, A p → A r → A (p+r)) (ap : ∀ k : ℕ, A (T^k)) (i : ℕ) : A (S i) := by
  suffices ∀ k : ℕ, A (T^k*S i) by simpa using this 0
  induction i using Nat.twoStepInduction with
  | zero => intro k; simpa [S] using az
  | one => simpa [S] using ap
  | more i hi hj =>
    intro k
    rw [S, mul_add, ← mul_assoc, ← pow_succ]
    exact aa _ _ (hj (k+1)) (hi k)

private theorem onSS (A : PZ → Prop) (az : A 0)
    (aa : ∀ p r, A p → A r → A (p+r)) (ap : ∀ k : ℕ, A (T^k))
    (i j : ℕ) : A (S i*S j) := by
  apply onS (fun p => A (p*S j)) (by simpa using az)
    (fun p r ha hb => by simpa only [add_mul] using aa _ _ ha hb) _ i
  intro k
  apply onS (fun p => A (T^k*p)) (by simpa using az)
    (fun p r ha hb => by simpa only [mul_add] using aa _ _ ha hb) _ j
  intro l
  simpa only [pow_add] using ap (k+l)


private def χ (i : ℕ) : K := if i%2=0 then 0 else 1
private theorem χnext (i : ℕ) : χ (i+1) + χ i = 1 := by
  unfold χ; split_ifs <;> first | omega | decide
private def A (g : ℕ → ℤ) : PZ →ₗ[ℤ] K :=
  (M g).comp (LinearMap.mul ℤ PZ (z-1))
private theorem Ae (g : ℕ → ℤ) (p : PZ) : A g p = M g (z*p) - M g p := by
  change M g ((z-1)*p) = _
  rw [sub_mul, one_mul, map_sub]
private theorem Ktwo (b : PZ →ₗ[ℤ] K) (p : PZ) : b (2*p) = 0 := by
  rw [two_mul, map_add]; exact (show ∀ x : K, x+x = 0 by decide) _
private theorem Rec.Apow (h : Rec g) (k : ℕ) : A g (T^k) = a k := by
  rw [Ae, (h.moments k).2.1, (h.moments k).1,add_sub_cancel_right]
private theorem Rec.SM (h : Rec g) (i : ℕ) :
    M g (S i) = χ i ∧ N g (S i) = χ i := by
  have aux (i : ℕ) : M g (T*S i) = 0 := by
    refine onS (fun p => M g (T*p)=0) (by simp)
      (fun p q x y => by rw [mul_add,map_add,x,y,add_zero]) ?_ _
    intro k
    rw [← pow_succ', (h.moments _).1, if_neg (by omega)]
  simp only [h.uval]
  induction i using Nat.twoStepInduction with
  | zero => simp [S,χ]
  | one =>
    have e := (h.moments 0).1
    simpa [χ,S] using e
  | more i hi hj =>
    have hc : χ (i+2) = χ i := by unfold χ; split_ifs <;> first | omega | rfl
    rw [Snext, map_add, aux, zero_add, hc, hi.1,Polynomial.eval_add,
        Polynomial.eval_mul,Int.cast_add,Int.cast_mul,hi.2]
    have ht : ((Polynomial.eval 1 T : ℤ) : K) = 0 := by
      simp [T]; decide
    rw [ht, zero_mul, zero_add]; trivial

private theorem Rec.squares (h : Rec g) (i : ℕ) :
    M g (S i ^ 2) = M g (S i) ∧ A g (S i ^ 2) = M g (S i) ∧
      A g (T*S i ^ 2) = A g (S i) := by
  refine onS (fun p => M g (p^2) = M g p ∧ A g (p^2) = M g p ∧ A g (T*p^2) = A g p)
    (by simp) ?_ ?_ i
  · rintro p q ⟨a1,a2,a3⟩ ⟨b1,b2,b3⟩
    rw [show (p+q)^2 = p^2+q^2+2*(p*q) by ring, mul_add T, mul_add T,
      mul_left_comm T 2]
    simp only [map_add, Ktwo,add_zero,a1,a2,a3,b1,b2,b3,and_self]
  intro k
  rw [← pow_mul', ← pow_succ', h.Apow, h.Apow, h.Apow, aOdd, aEven,
      (h.moments _).1,(h.moments _).1]
  simp

private theorem Rec.AS (h : Rec g) (i : ℕ) : A g (S (i+1)) = 1 := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases he : i%2=0
    · obtain ⟨k,rfl⟩ : ∃ k, i=2*k := ⟨i/2,by omega⟩
      rw [(doubling k).1,map_add,(h.squares _).2.1,(h.squares _).2.1,
          (h.SM _).1,(h.SM _).1,χnext]
    · obtain ⟨k,rfl⟩ : ∃ k, i=2*k+1 := ⟨i/2,by omega⟩
      rw [(doubling k).2,map_add,Ktwo,add_zero,(h.squares _).2.2,ih k (by omega)]

private theorem contAdd (i j : ℕ) : S (i+1)*S (j+1)+S i*S j = S (i+j+1) := by
  induction i generalizing j with
  | zero => simp [S]
  | succ i ih =>
    rw [show i+1+j+1=i+(j+1)+1 by omega, ← ih (j+1), Snext i,Snext j]
    ring

private theorem Rec.prod (h : Rec g) (i j : ℕ) :
    A g (S i*S j) = χ (min i j) := by
  induction i generalizing j with
  | zero => simp [S,χ]
  | succ i ih =>
    cases j with
    | zero => simp [S,χ]
    | succ j =>
      have e := congrArg (A g) (contAdd i j)
      rw [map_add, h.AS, ih] at e
      rw [show min (i+1) (j+1) = min i j + 1 by omega]
      exact add_right_cancel (e.trans (χnext _).symm)

private def B (i : ℕ) := S (i+1)+S i
private def Cc (i : ℕ) := z*S (i+1)
private def Dd (i : ℕ) := z^2*S (i+1)

private theorem Rec.aa (h : Rec g) (i j : ℕ) :
    A g (B i * B j) = if i=j then 1 else 0 := by
  simp only [B, add_mul, mul_add,map_add,h.prod]
  rcases lt_trichotomy i j with x|x|x
  · rw [min_eq_left (by omega : i+1 ≤ j+1), min_eq_left (by omega : i+1 ≤ j),
      min_eq_left (by omega : i ≤ j+1), min_eq_left x.le,if_neg x.ne]
    exact (show ∀ a : K, a+a=0 by decide) _
  · subst j
    simp only [min_self, min_eq_right (by omega : i ≤ i+1),min_eq_left (by omega : i ≤ i+1),
      if_true,χnext]
    exact (show ∀ a : K, 1+(a+a)=1 by decide) _
  · rw [min_eq_right (by omega : j+1 ≤ i+1),min_eq_right (by omega : j ≤ i+1),
      min_eq_right (by omega : j+1 ≤ i),min_eq_right x.le,if_neg x.ne']
    exact (show ∀ a b : K, a+a+(b+b) = 0 by decide) _ _

private theorem Rec.mix (h : Rec g) (i j : ℕ) :
    A g (T*(S (i+1)*S (j+1))) = if i=j then 1 else 0 := by
  rw [show T*(S (i+1)*S (j+1)) = S (i+2)*S (j+1) - S i*S (j+1) by rw [Snext i]; ring,
    map_sub,h.prod,h.prod]
  rcases lt_trichotomy i j with x|x|x
  · rw [min_eq_left (by omega : i+2 ≤ j+1), min_eq_left (by omega : i ≤ j+1),if_neg x.ne]
    have e : χ (i+2) = χ i := by unfold χ; split_ifs <;> first | omega | rfl
    rw [e,sub_self]
  · subst j
    rw [min_eq_right (by omega : i+1 ≤ i+2),min_eq_left (by omega : i ≤ i+1), if_pos rfl]
    exact (show ∀ a b : K, a+b=1 → a-b=1 by decide) _ _ (χnext i)
  · rw [min_eq_right (by omega : j+1 ≤ i+2),min_eq_right (by omega : j+1 ≤ i),
      if_neg x.ne',sub_self]

private theorem Rec.zeros (h : Rec g) (i j : ℕ) :
    A g (z*(S i*S j)) = 0 ∧ A g (z^2*(S i*S j)) = 0 ∧
    A g (z*(T*(S i*S j))) = 0 ∧ W g (z^3*(S i*S j)) = W g (z^2*(S i*S j)) := by
  have e (k : ℕ) : A g (z*T^k) = 0 := by
    rw [Ae, ← mul_assoc, ← sq, (h.moments k).2.2.1,(h.moments k).2.1,sub_self]
  refine onSS (fun p => A g (z*p) = 0 ∧ A g (z^2*p) = 0 ∧ A g (z*(T*p)) = 0 ∧
      W g (z^3*p) = W g (z^2*p)) (by simp) ?_ ?_ i j
  · rintro p q ⟨a1,a2,a3,a4⟩ ⟨b1,b2,b3,b4⟩
    simp only [mul_add,map_add,a1,a2,a3,a4,b1,b2,b3,b4,add_zero,and_self]
  · intro k
    refine ⟨e k, ?_, by rw [← pow_succ',e], (h.moments k).2.2.2.1⟩
    rw [Ae, ← mul_assoc, ← pow_succ', ← toM, (h.moments k).2.2.2.1,toM,sub_self]

private theorem Rec.gram (h : Rec g) (i j : ℕ) :
    A g (B i*Cc j) = 0 ∧ A g (B i*Dd j) = 0 ∧ A g (Cc i*Cc j) = 0 ∧
    A g (Cc i*Dd j) = (if i=j then 1 else 0) ∧
    A g (Dd i*Dd j) = (if i=j then 1 else 0) := by
  have c : A g (z^3*(S (i+1)*S (j+1))) = if i=j then 1 else 0 := by
    rw [show z^3*(S (i+1)*S (j+1)) = T*(S (i+1)*S (j+1))-z^2*(S (i+1)*S (j+1)) by
      unfold T;ring, map_sub, h.mix, (h.zeros _ _).2.1, sub_zero]
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [B,Cc,mul_left_comm,add_mul,mul_add,map_add,(h.zeros _ _).1,(h.zeros _ _).1,add_zero]
  · rw [B,Dd,mul_left_comm,add_mul,mul_add,map_add,(h.zeros _ _).2.1,(h.zeros _ _).2.1,add_zero]
  · rw [show Cc i*Cc j = z^2*(S (i+1)*S (j+1)) by unfold Cc; ring, (h.zeros _ _).2.1]
  · rw [show Cc i*Dd j = z^3*(S (i+1)*S (j+1)) by unfold Cc Dd; ring, c]
  · rw [show Dd i*Dd j = z*(T*(S (i+1)*S (j+1))) - z^3*(S (i+1)*S (j+1)) by
          unfold Dd T; ring, map_sub, (h.zeros _ _).2.2.1, c]
    exact (show ∀ x : K, 0-x=x by decide) _

private theorem Rec.norms (h : Rec g) (i : ℕ) :
    (∀ k : ℕ, W g (z^2*T^(2*k)*S i^2) = if k=0 ∧ i%2=1 then 2 else 0) ∧
    (∀ k : ℕ, W g (z^2*T^(2*k+1)*S i*S (i+1)) = 0) := by
  induction i using Nat.twoStepInduction with
  | zero => simp [S]
  | one =>
    constructor
    · intro k
      simpa [S] using (h.moments (2*k)).2.2.2.2 (by omega)
    · intro k
      rw [show z^2*T^(2*k+1)*S 1*S 2 = z^2*T^(2*(k+1)) by simp [S];ring,
        (h.moments _).2.2.2.2 (by omega), if_neg (by omega)]
  | more i hi hj =>
    have first (k : ℕ) :
        W g (z^2*T^(2*k)*S (i+2)^2) = if k=0 ∧ (i+2)%2=1 then 2 else 0 := by
      rw [show z^2*T^(2*k)*S (i+2)^2 = z^2*T^(2*(k+1))*S (i+1)^2 + z^2*T^(2*k)*S i^2 +
        2*(z^2*T^(2*k+1)*S i*S (i+1)) by rw [Snext];ring, two_mul (z^2*T^(2*k+1)*S i*S (i+1)),map_add,map_add,map_add,
        hj.1,hi.1,hi.2]
      rw [if_neg (by omega : ¬(k+1=0 ∧ (i+1)%2=1)),zero_add,zero_add,add_zero]
      simp only [show (i+2)%2=i%2 by omega]
    refine ⟨first,fun k => ?_⟩
    rw [show z^2*T^(2*k+1)*S (i+2)*S (i+2+1) = z^2*T^(2*(k+1))*S (i+2)^2 +
      z^2*T^(2*k+1)*S (i+1)*S (i+2) by rw [Snext (i+1)]; ring,
      map_add,first, hj.2, if_neg (by omega),add_zero]

private theorem Rec.normB (h : Rec g) (i : ℕ) : M g (B i * B i) = 1 := by
  rw [show B i*B i = S (i+1)^2+S i^2+2*(S (i+1)*S i) by unfold B;ring,
    map_add,map_add,Ktwo,add_zero,(h.squares _).1,(h.squares _).1,(h.SM _).1,(h.SM _).1,χnext]

private theorem Rec.normC (h : Rec g) (i : ℕ) :
    M g (Cc i) - N g (Cc i) = 1 ∧
    W g (Cc i * Cc i) = (if N g (Cc i) = 1 then 2 else 0) ∧
    W g (z*(Cc i * Cc i)) = W g (Cc i * Cc i) := by
  have hn : N g (Cc i) = χ (i+1) := by
    rw [h.uval,Cc,Polynomial.eval_mul,Polynomial.eval_X,one_mul,← h.uval,(h.SM _).2]
  rw [hn, Cc, show z*S (i+1)*(z*S (i+1)) = z^2*(S (i+1)*S (i+1)) by ring]
  refine ⟨?_,?_,?_⟩
  · rw [← (h.SM (i+1)).1, ← Ae, h.AS]
  · have e := (h.norms (i+1)).1 0
    simp only [Nat.mul_zero, pow_zero, mul_one, true_and, sq] at e
    rw [← sq z] at e
    rw [e, χ]
    split_ifs <;> first | omega | rfl | contradiction
  · rw [← mul_assoc, ← pow_succ', (h.zeros _ _).2.2.2]
private def Mon (p : PZ) (d : ℕ) := p.Monic ∧ p.natDegree = d

private theorem monAdd {p r : PZ} {d : ℕ} (hp : Mon p d) (hr : r.natDegree < d) :
    Mon (p+r) d := by
  rw [← hp.2] at hr ⊢
  exact ⟨hp.1.add_of_left (Polynomial.degree_lt_degree hr),
    Polynomial.natDegree_add_eq_left_of_natDegree_lt hr⟩

private theorem monMul {p r : PZ} {d e : ℕ} (hp : Mon p d) (hr : Mon r e) :
    Mon (p*r) (d+e) :=
  ⟨hp.1.mul hr.1, by rw [Polynomial.natDegree_mul hp.1.ne_zero hr.1.ne_zero, hp.2, hr.2]⟩


private theorem monZ : Mon z 1 := ⟨Polynomial.monic_X,Polynomial.natDegree_X⟩
private theorem monT : Mon T 3 :=
  monMul (d:=2) (e:=1) ⟨Polynomial.monic_X_pow _,Polynomial.natDegree_X_pow _⟩
    (monAdd monZ (by simp))
private theorem monS (i : ℕ) : Mon (S (i+1)) (3*i) := by
  induction i using Nat.twoStepInduction with
  | zero => simp [Mon,S]
  | one => simpa [S] using monT
  | more i hi hj =>
    rw [Snext (i+1), show 3*(i+2)=3+3*(i+1) by omega]
    exact monAdd (monMul monT hj) (by rw [hi.2];omega)
private theorem monB (i : ℕ) : Mon (B i) (3*i) := by
  cases i with
  | zero => simp [B,S,Mon]
  | succ i => exact monAdd (monS (i+1)) (by rw [(monS i).2];omega)
private theorem monCc (i : ℕ) : Mon (Cc i) (3*i+1) := by
  rw [add_comm]; exact monMul monZ (monS i)
private theorem monDd (i : ℕ) : Mon (Dd i) (3*i+2) := by
  rw [add_comm]
  exact monMul ⟨Polynomial.monic_X_pow _,Polynomial.natDegree_X_pow _⟩ (monS i)

private def poly (i : ℕ) : PZ :=
  if i%3=0 then B (i/3) else if i%3=1 then Cc (i/3) else Dd (i/3)
private theorem monPoly (i : ℕ) : Mon (poly i) i := by
  unfold poly
  split_ifs
  · exact (congrArg (Mon _) (show 3*(i/3)=i by omega)).mp (monB (i/3))
  · exact (congrArg (Mon _) (show 3*(i/3)+1=i by omega)).mp (monCc (i/3))
  · exact (congrArg (Mon _) (show 3*(i/3)+2=i by omega)).mp (monDd (i/3))

private def Y (p : PZ) := F ((z-1)*p)
private def y (i : ℕ) : PZ :=
  if i%2=0 then Y (poly (i/2)) else z * Y (poly (i/2))
private def basis : ℕ → PZ
  | 0 => 1
  | 1 => z
  | i+2 => y i
private theorem monY (i : ℕ) : Mon (Y (poly i)) ((1+i)*2) := by
  have hm : Mon (z-1) 1 := by rw [sub_eq_add_neg]; exact monAdd monZ (by simp)
  have hb := monMul hm (monPoly i)
  change Mon (((z-1)*poly i).comp (z^2)) _
  exact ⟨hb.1.comp (Polynomial.monic_X_pow _) (by simp),
    by rw [Polynomial.natDegree_comp, hb.2, Polynomial.natDegree_X_pow]⟩
private theorem monBasis (i : ℕ) : Mon (basis i) i := by
  match i with
  | 0 => simp [basis,Mon]
  | 1 => exact monZ
  | k+2 =>
    rw [basis,y]
    split_ifs
    · convert monY (k/2) using 1; omega
    · convert monMul monZ (monY (k/2)) using 1; omega

private def I (g : ℕ → ℤ) : PZ →ₗ[ℤ] ℤ := (L g).comp (LinearMap.mul ℤ PZ (z^2))
private theorem Ipow (g : ℕ → ℤ) (k : ℕ) : I g (z^k) = g (k+1) := by
  change L g (z^2*z^k) = _
  rw [← pow_add, add_comm 2, Lpow]
  rfl
private def hank (g : ℕ → ℤ) (n : ℕ) := Matrix.of fun i j : Fin n => g (i.val+j.val+1)
private theorem expandI (g : ℕ → ℤ) (p q : PZ) {n : ℕ} (hp : p.natDegree < n) :
    (∑ k : Fin n, p.coeff k.val * I g (z^k.val*q)) = I g (p*q) := by
  rw [Fin.sum_univ_eq_sum_range (fun k => p.coeff k * I g (z^k*q))]
  conv_rhs => rw [p.as_sum_range_C_mul_X_pow' hp, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_assoc, ← Polynomial.smul_eq_C_mul, map_zsmul, zsmul_eq_mul,Int.cast_id]
private theorem basisDet (g : ℕ → ℤ) (n : ℕ) :
    (Matrix.of fun i j : Fin n => I g (basis i.val*basis j.val)).det = (hank g n).det := by
  let P := Matrix.of fun i j : Fin n => (basis i.val).coeff j.val
  have hP : P.det = 1 := by
    rw [det_of_isLowerTriangular P (by
      intro i j hij
      change (basis i.val).coeff j.val = 0
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [(monBasis _).2]; exact hij))]
    refine Finset.prod_eq_one fun i _ => ?_
    change (basis i.val).coeff i.val = 1
    conv_lhs => rhs; rw [← (monBasis i.val).2]
    exact (monBasis i.val).1.leadingCoeff
  have hd (i : Fin n) : (basis i.val).natDegree < n := by rw [(monBasis i.val).2];exact i.isLt
  have hQ (i j : Fin n) : (hank g n * Pᵀ) i j = I g (z^i.val*basis j.val) := by
    rw [Matrix.mul_apply,mul_comm (z^i.val),← expandI _ _ _ (hd j)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm, mul_comm (z^k.val),← pow_add,Ipow];rfl
  have hA : (Matrix.of fun i j : Fin n => I g (basis i.val*basis j.val)) =
      P * (hank g n * Pᵀ) := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [hQ]
    exact (expandI g _ _ (hd i)).symm
  rw [hA,det_mul,det_mul,det_transpose,hP,mul_one,one_mul]

/- The two initial rows are retained at full scale. -/
private theorem cut {x v : ℤ} (e : 16 ∣ x-2*v) :
    x = 2*(x/2) ∧ ((x/2 : ℤ) : R) = v := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
  norm_num; constructor <;> omega
private theorem Rec.evalF (h : Rec g) (p : PZ) :
    16 ∣ I g (F p) + 2*L g (z*p) ∧ 16 ∣ I g (z * F p) - U g p := by
  change 16 ∣ L g (z^2 * F p) + 2*L g (z*p) ∧ 16 ∣ L g (z^2*(z*F p)) - L g (z*(z-1)*p)
  obtain ⟨he,ho⟩ := h.halve (z*p)
  rw [map_mul F,Fz] at he ho
  rw [show z^2*(z*F p) = z*(z^2*F p) by ring, show z*(z-1)*p = z*(z*p)-z*p by ring,
    map_sub,sub_sub_eq_add_sub,add_sub_right_comm]
  exact ⟨he,ho⟩

private theorem Rec.edge (h : Rec g) (p : PZ) :
    (I g (Y p) = 2*(I g (Y p)/2) ∧ ((I g (Y p)/2 : ℤ) : R) = ↑(-U g p)) ∧
    (I g (z*Y p) = 2*(I g (z*Y p)/2) ∧ ((I g (z*Y p)/2 : ℤ) : R) = ↑(V g p)) := by
  obtain ⟨he,ho⟩ := h.evalF ((z-1)*p)
  rw [U,show z*(z-1)*((z-1)*p) = z*(z-1)^2*p by ring,h.twice] at ho
  exact ⟨cut (by unfold Y U; rw [mul_neg,sub_neg_eq_add,mul_assoc z (z-1)];exact he),cut ho⟩

private theorem Rec.twiceU (h : Rec g) (p : PZ) : U g ((z-1)*p) = 2*V g p := by
  rw [U,show z*(z-1)*((z-1)*p) = z*(z-1)^2*p by ring,h.twice]
private theorem Rec.shiftU (h : Rec g) (p : PZ) : U g (z*p) = U g p + 2*V g p := by
  rw [← h.twiceU, U,U,U,show z*(z-1)*(z*p) = z*(z-1)*p+z*(z-1)*((z-1)*p) by ring,map_add]

private theorem YY (p q : PZ) : Y p * Y q = Y ((z-1)*(p*q)) := by
  rw [Y,Y,Y,← map_mul]; congr 1;ring
private theorem zY (p : PZ) : z*(z*Y p) = Y (z*p) := by
  rw [Y,Y,mul_left_comm (z-1) z,map_mul F z,Fz,← mul_assoc,← sq]

private def divI (g : ℕ → ℤ) (p : PZ) := I g p / 2
private def fixup (a b c d : R) : R := 2*((a*4+b*5)*c + (a*5+b*2)*d)
private def Q (g : ℕ → ℤ) (p q : PZ) : R :=
  ↑(divI g (p*q)) - fixup (divI g p) (divI g (z*p)) (divI g q) (divI g (z*q))
private theorem Qsym (g : ℕ → ℤ) (p q : PZ) : Q g p q = Q g q p := by
  unfold Q fixup;rw [mul_comm p q];ring
private theorem Qred (g : ℕ → ℤ) (p q : PZ) : red (Q g p q) = (divI g (p*q) : K) := by
  unfold Q fixup
  rw [map_sub,map_mul,map_intCast,map_ofNat,show (2:K) = 0 by decide,zero_mul,sub_zero]
private theorem Rec.parEE (h : Rec g) (p q : PZ) : red (Q g (Y p) (Y q)) = 0 := by
  rw [Qred,YY,← map_intCast red, divI, (h.edge _).1.2,h.twiceU]
  rw [map_intCast]
  simp only [Int.cast_neg,Int.cast_mul,Int.cast_ofNat,show (2:K)=0 by decide,
    zero_mul,neg_zero]
private theorem Rec.parOO (h : Rec g) (p q : PZ) : red (Q g (z*Y p) (z*Y q)) = 0 := by
  rw [Qred, show z*Y p*(z*Y q) = z*(z*Y p)*Y q by ring,zY, ← Qred, h.parEE]
private theorem Rec.parEO (h : Rec g) (p q : PZ) :
    red (Q g (Y p) (z*Y q)) = A g (p*q) := by
  rw [Qred,mul_left_comm,YY,← map_intCast red,divI,(h.edge _).2.2,map_intCast];rfl

private theorem Rec.Bdiag (h : Rec g) (i : ℕ) : mod4 (Q g (Y (B i)) (Y (B i))) = 2 := by
  rw [Q,divI,YY,(h.edge _).1.2,h.twiceU,Int.cast_neg,Int.cast_mul,Int.cast_ofNat]
  have e : red (V g (B i*B i)) = 1 := by rw [map_intCast];exact h.normB _
  exact (show ∀ v a b : R, red v = 1 → mod4 (-(2*v)-fixup a b a b)=2 by decide) _ _ _ e

private theorem Rec.Cdiag (h : Rec g) (i : ℕ) :
    Q g (Y (Cc i)) (Y (Cc i)) = 4 ∧ mod4 (Q g (Y (Cc i)) (z*Y (Cc i))) = 2 := by
  let p := Cc i
  have nc := h.normC i
  have eq : red (V g p) - red (U g p) = 1 := by rw [map_intCast,map_intCast];exact nc.1
  have ex : mod4 (V g (p*p)) = if red (U g p) = 1 then 2 else 0 := by
    rw [map_intCast,map_intCast];exact nc.2.1
  have ey : mod4 (V g (z*(p*p))) = mod4 (V g (p*p)) := by
    rw [map_intCast,map_intCast];exact nc.2.2
  have m : V g ((z-1)*(p*p)) = V g (z*(p*p)) - V g (p*p) := by
    rw [sub_mul,one_mul,map_sub]
  change Q g (Y p) (Y p) = 4 ∧ mod4 (Q g (Y p) (z*Y p)) = 2
  unfold Q divI
  rw [mul_left_comm (Y p) z, YY,zY,(h.edge _).1.2,(h.edge _).1.2,(h.edge _).2.2,
    (h.edge _).2.2,(h.edge _).1.2,h.twiceU,h.shiftU,m]
  simp only [Int.cast_mul,Int.cast_neg,Int.cast_add,Int.cast_sub,Int.cast_ofNat]
  constructor
  · exact (show ∀ u v w : R, red v - red u = 1 →
        mod4 w = (if red u = 1 then 2 else 0) → -(2*w) - fixup (-u) v (-u) v = 4
        by decide) _ _ _ eq ex
  · rw [map_sub,map_sub,ey,sub_self]
    exact (show ∀ u v : R, red v - red u = 1 →
        0 - mod4 (fixup (-u) v v (-(u+2*v))) = 2 by decide) _ _ eq

private theorem Rec.yEdges (h : Rec g) (i : ℕ) (j : Fin 2) :
    I g (basis j.val*y i) = 2 * divI g (basis j.val*y i) := by
  unfold y divI
  fin_cases j <;> simp only [basis,one_mul] <;> split_ifs
  · exact (h.edge _).1.1
  · exact (h.edge _).2.1
  · exact (h.edge _).2.1
  · rw [zY];exact (h.edge _).1.1
private theorem Rec.yPair (h : Rec g) (i j : ℕ) :
    I g (y i*y j) = 2 * divI g (y i*y j) := by
  unfold y divI
  split_ifs
  · rw [YY];exact (h.edge _).1.1
  · rw [mul_left_comm,YY];exact (h.edge _).2.1
  · rw [mul_assoc,YY];exact (h.edge _).2.1
  · rw [show z*Y (poly (i/2))*(z*Y (poly (j/2))) = z*(z*Y (poly (i/2)))*Y (poly (j/2))
      by ring,zY,YY];exact (h.edge _).1.1

private def raw (g : ℕ → ℤ) (n : ℕ) : Matrix (Fin 2 ⊕ Fin n) (Fin 2 ⊕ Fin n) ℤ :=
  fromBlocks
    (Matrix.of fun i j : Fin 2 => I g (basis i.val*basis j.val))
    (Matrix.of fun (i : Fin 2) (j : Fin n) => I g (basis i.val*y j.val))
    (Matrix.of fun (i : Fin n) (j : Fin 2) => divI g (basis j.val*y i.val))
    (Matrix.of fun i j : Fin n => divI g (y i.val*y j.val))

private theorem Rec.scaled (h : Rec g) (n : ℕ) :
    (hank g (2+n)).det = 2^n * (raw g n).det := by
  let w : Fin 2 ⊕ Fin n → ℤ := Sum.elim (fun _ => 1) (fun _ => 2)
  have hw : ∏ i, w i = 2^n := by simp [Fintype.prod_sum_type,w]
  rw [← basisDet, ← det_submatrix_equiv_self (finSumFinEquiv (m:=2) (n:=n)), ← hw,
    ← det_mul_column]
  congr 1
  ext (i|i) (j|j) <;> simp only [submatrix_apply,of_apply,finSumFinEquiv_apply_left,
    finSumFinEquiv_apply_right,Fin.val_castAdd,Fin.val_natAdd, raw, fromBlocks_apply₁₁,
    fromBlocks_apply₁₂,fromBlocks_apply₂₁,fromBlocks_apply₂₂,w,Sum.elim_inl,Sum.elim_inr,one_mul]
  · rw [Nat.add_comm 2,basis]
  · rw [Nat.add_comm 2,basis,mul_comm,h.yEdges]
  · rw [Nat.add_comm 2,Nat.add_comm 2,basis,basis,h.yPair]

private def corner : Matrix (Fin 2) (Fin 2) R := !![-2,-3;-3,4]
private def cornerInv : Matrix (Fin 2) (Fin 2) R := !![4,5;5,2]
private def edgeMat (g : ℕ → ℤ) (n : ℕ) : Matrix (Fin n) (Fin 2) R :=
  Matrix.of fun i j => ↑(divI g (basis j.val*y i.val))
private def tailMat (g : ℕ → ℤ) (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => ↑(divI g (y i.val*y j.val))
private def box (g : ℕ → ℤ) (m n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => Q g (y (m+i.val)) (y (m+j.val))
private def total (g : ℕ → ℤ) (n : ℕ) := (box g 0 n).det

private theorem Rec.small (h : Rec g) : (g 1 : R) = -2 ∧ (g 2 : R) = -3 ∧ (g 3 : R) = 4 := by
  have e := h.odd 0
  have f := h.even 0
  have w := h.odd 1
  norm_num [h.init] at e f w
  change (g 1 : R) = ((-2:ℤ) : R) ∧ (g 2 : R) = ((-3:ℤ) : R) ∧ (g 3 : R) = ((4:ℤ) : R)
  simp only [ZMod.intCast_eq_intCast_iff_dvd_sub]
  norm_num; omega
private theorem Rec.cornerEq (h : Rec g) (i j : Fin 2) :
    (I g (basis i.val*basis j.val) : R) = corner i j := by
  have e (k : Fin 2) : basis k.val = z^k.val := by fin_cases k <;> simp [basis]
  rw [e,e,← pow_add,Ipow]
  fin_cases i <;> fin_cases j <;> first | exact h.small.1 | exact h.small.2.1 | exact h.small.2.2

private theorem Rec.reduced (h : Rec g) (n : ℕ) :
    ((raw g n).det : R) = 7*total g n := by
  let B := edgeMat g n
  have eq : (Int.castRingHom R).mapMatrix (raw g n) =
      fromBlocks corner ((2:R) • Bᵀ) B (tailMat g n) := by
    ext (i|i) (j|j)
    · exact h.cornerEq i j
    · change (I g (basis i.val*y j.val) : R) = 2*↑(divI g (basis i.val*y j.val))
      rw [h.yEdges,Int.cast_mul,Int.cast_ofNat]
    · rfl
    · rfl
  have einv : corner*cornerInv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp only [Matrix.mul_apply,Fin.sum_univ_two] <;> decide
  let _ : Invertible corner := invertibleOfRightInverse corner cornerInv einv
  change Int.castRingHom R (raw g n).det = _
  rw [RingHom.map_det,eq,det_fromBlocks₁₁,invOf_eq_right_inv einv,
    show corner.det = 7 by rw [det_fin_two];decide]
  congr 1
  unfold total
  congr 1
  ext i j
  simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, B, edgeMat, tailMat, box,
    Matrix.of_apply, Matrix.smul_apply, transpose_apply, smul_eq_mul, Nat.zero_add,
    basis,one_mul,cornerInv,Matrix.cons_val_zero,Matrix.cons_val_one,
    Q,fixup]
  ring

/- In each block of six the binary Gram matrix splits after two
   coordinates. The two diagonal blocks are nonsingular and alternating. -/
private theorem Rec.polyProd (h : Rec g) (i j : ℕ) :
    A g (poly i*poly j) =
      if i/3=j/3 ∧ (i%3+j%3=0 ∨ 3 ≤ i%3+j%3) then 1 else 0 := by
  have bc (i j : ℕ) : A g (Cc i*B j) = 0 := by rw [mul_comm];exact (h.gram j i).1
  have bd (i j : ℕ) : A g (Dd i*B j) = 0 := by rw [mul_comm];exact (h.gram j i).2.1
  have dc (i j : ℕ) : A g (Dd i*Cc j) = if i=j then 1 else 0 := by
    rw [mul_comm, (h.gram j i).2.2.2.1]
    split_ifs <;> first | omega | rfl
  unfold poly
  split_ifs <;> simp only [h.aa,bc,bd,dc,(h.gram _ _).1,(h.gram _ _).2.1,
    (h.gram _ _).2.2.1,(h.gram _ _).2.2.2.1,(h.gram _ _).2.2.2.2] <;>
    (try split_ifs) <;> first | rfl | omega

private def bit (i j : ℕ) : K :=
  if i%2 ≠ j%2 ∧ i/6=j/6 ∧ (i%6+j%6=1 ∨ 7 ≤ i%6+j%6) then 1 else 0
private theorem Rec.bits (h : Rec g) (i j : ℕ) :
    red (Q g (y i) (y j)) = bit i j := by
  have eo (p q : PZ) : red (Q g (z*Y p) (Y q)) = A g (p*q) := by
    rw [Qsym, h.parEO, mul_comm q p]
  unfold y
  split_ifs <;> simp only [h.parEE,h.parOO,h.parEO,eo,h.polyProd,bit] <;>
    split_ifs <;> first | rfl | omega

private theorem Rec.diagB (h : Rec g) (k : ℕ) : mod4 (Q g (y (6*k)) (y (6*k))) = 2 := by
  have e : y (6*k) = Y (B k) := by
    rw [y,if_pos (by omega),poly,if_pos (by omega), show 6*k/2/3=k by omega]
  rw [e,h.Bdiag]
private theorem Rec.diagC (h : Rec g) (k : ℕ) :
    Q g (y (6*k+2)) (y (6*k+2)) = 4 ∧
    mod4 (Q g (y (6*k+2)) (y (6*k+3))) = 2 := by
  have e : y (6*k+2) = Y (Cc k) := by
    rw [y,if_pos (by omega),poly,if_neg (by omega), if_pos (by omega),show (6*k+2)/2/3=k by omega]
  have f : y (6*k+3) = z * Y (Cc k) := by
    rw [y,if_neg (by omega),poly,if_neg (by omega),if_pos (by omega),show (6*k+3)/2/3=k by omega]
  rw [e,f];exact h.Cdiag _

private theorem off (m i j : ℕ) (hm : m%6=0 ∨ m%6=2) (hi : i<m) : bit i (m+j) = 0 := by
  unfold bit; rw [if_neg (by omega)]

private theorem diagonalSum {ι : Type} [DecidableEq ι] (b : ι → ι → K)
    (hb : ∀ i j, i ≠ j → b i j+b j i=0) (s : Finset ι) :
    (∑ i ∈ s, ∑ j ∈ s, b i j) = ∑ i ∈ s, b i i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi, Finset.sum_add_distrib, ih]
    have e : (∑ j ∈ s, b i j) + ∑ j ∈ s, b j i = 0 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun j hj => hb i j (by rintro rfl;contradiction)
    rw [← add_assoc,add_assoc (b i i),e,add_zero]

/-- Diagonal corrections vanish because the reduction is alternating. -/
private theorem corr {m n : ℕ} (H : Matrix (Fin m) (Fin m) R)
    (hs : Hᵀ = H) (hd : ∀ i, red (H i i) = 0) (Z : Matrix (Fin m) (Fin n) R)
    (j : Fin n) : red ((Zᵀ * (H * Z)) j j) = 0 := by
  let b (i k : Fin m) := red (Z i j) * (red (H i k) * red (Z k j))
  have hsym (i k : Fin m) : H k i = H i k := congrArg (fun x : Matrix (Fin m) (Fin m) R => x i k) hs
  have hb (i k : Fin m) (_ : i ≠ k) : b i k + b k i = 0 := by
    have he : b i k = b k i := by unfold b;rw [hsym i k];ring
    rw [he]; exact (show ∀ x : K, x+x=0 by decide) _
  simp only [Matrix.mul_apply,transpose_apply,map_sum,map_mul, Finset.mul_sum]
  rw [diagonalSum b hb]
  simp [b,hd]

private theorem boxSym (g : ℕ → ℤ) (m n : ℕ) : (box g m n)ᵀ = box g m n := by
  ext i j
  exact Qsym g _ _

private structure Small (g : ℕ → ℤ) (m n : ℕ) (X : Matrix (Fin n) (Fin n) R) : Prop where
  factor : total g (m+n) = total g m * X.det
  sym (i j) : X j i = X i j
  diag (i) : X i i = Q g (y (m+i.val)) (y (m+i.val))
  congr4 (i j) : mod4 (X i j) = mod4 (Q g (y (m+i.val)) (y (m+j.val)))
  parity (i j) : red (X i j) = bit (m+i.val) (m+j.val)

private theorem Rec.schur (h : Rec g) {m : ℕ} (hm : m%6=0 ∨ m%6=2)
    (hu : red (total g m) = 1) (n : ℕ) :
    ∃ X : Matrix (Fin n) (Fin n) R, Small g m n X := by
  let H := box g 0 m
  let D := box g m n
  let C := Matrix.of fun (i : Fin m) (j : Fin n) => Q g (y i.val) (y (m+j.val))
  have hH : IsUnit H.det := by
    have u : H.det * H.det = 1 := (show ∀ v : R, red v = 1 → v*v = 1 by decide) _ hu
    exact ⟨⟨_,_,u,u⟩,rfl⟩
  let _ := ((Matrix.isUnit_iff_isUnit_det H).mpr hH).invertible
  have e : (box g 0 (m+n)).submatrix finSumFinEquiv finSumFinEquiv = fromBlocks H C Cᵀ D := by
    ext (i|i) (j|j) <;>
      simp only [submatrix_apply,finSumFinEquiv_apply_left,finSumFinEquiv_apply_right,
        Fin.val_castAdd, Fin.val_natAdd, H,C,D,box,Matrix.of_apply, Nat.zero_add,
        fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,fromBlocks_apply₂₂,transpose_apply]
    exact Qsym g _ _
  have evenC (i : Fin m) (j : Fin n) : ∃ x : R, C i j = 2*x := by
    apply (show ∀ u : R, red u = 0 → ∃ x, u=2*x by decide)
    change red (Q g (y i.val) (y (m+j.val))) = 0
    rw [h.bits,off m _ _ hm i.isLt]
  choose f hY using evenC
  let Y := Matrix.of f
  have cy : C = (2:R) • Y := by ext i j;exact hY i j
  let Z := ⅟H * Y
  have hz : H * Z = Y := by rw [show Z=⅟H * Y from rfl,← Matrix.mul_assoc,mul_invOf_self,Matrix.one_mul]
  have hs : Hᵀ = H := boxSym _ _ _
  let Vv := Zᵀ * (H * Z)
  have vv : Vvᵀ = Vv := by
    unfold Vv
    rw [transpose_mul,transpose_mul,transpose_transpose,hs,Matrix.mul_assoc]
  have corrEq : Cᵀ * ⅟H * C = (4:R) • Vv := by
    rw [cy,transpose_smul, Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul,show (2:R)*2=4 by decide]
    have zz : Yᵀ * Z = Vv := by
      unfold Vv
      conv_lhs => lhs; rw [← hz]
      rw [transpose_mul, hs, Matrix.mul_assoc]
    rw [← zz]
  have ev (i : Fin m) : red (H i i) = 0 := by
    change red (Q g _ _) = _
    rw [h.bits,bit,if_neg (by simp)]
  have dd (j : Fin n) : (4:R) * Vv j j = 0 :=
    (show ∀ a : R, red a = 0 → 4*a=0 by decide) _ (corr H hs ev Z j)
  refine ⟨D - (4:R) • Vv, ?_, ?_, ?_, ?_, ?_⟩
  · unfold total
    rw [← det_submatrix_equiv_self (finSumFinEquiv (m:=m) (n:=n)),e,det_fromBlocks₁₁,corrEq]
  · intro i j
    have ht : (D-(4:R) • Vv)ᵀ = D-(4:R) • Vv := by
      rw [transpose_sub,transpose_smul,vv,show Dᵀ=D from boxSym _ _ _]
    exact congrArg (fun W : Matrix (Fin n) (Fin n) R => W i j) ht
  · intro j; rw [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,dd,sub_zero];rfl
  · intro i j
    rw [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,map_sub,map_mul,map_ofNat,
      show (4:ZMod 4)=0 by decide,zero_mul,sub_zero];rfl
  · intro i j
    rw [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,map_sub,map_mul,map_ofNat,
      show (4:K)=0 by decide,zero_mul,sub_zero]
    exact h.bits _ _

private def patternMat (m n : ℕ) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => bit (m+i.val) (m+j.val)
private theorem Small.pattern {m n : ℕ} {X : Matrix (Fin n) (Fin n) R}
    (s : Small g m n X) (k r : ℕ) (hm : m=6*k+r) :
    red X.det = (patternMat r n).det := by
  rw [RingHom.map_det]
  congr 1
  ext i j
  change red (X i j) = bit _ _
  rw [s.parity,hm]
  unfold bit
  split_ifs <;> first | rfl | omega
private theorem det2 : (patternMat 0 2).det = 1 := by
  rw [det_fin_two]
  decide
private theorem det4 : (patternMat 2 4).det = 1 := by
  rw [det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, det_fin_three]
  decide
private theorem Rec.full (h : Rec g) (k : ℕ) :
    red (total g (6*k)) = 1 ∧ red (total g (6*k+2)) = 1 := by
  induction k with
  | zero =>
    have e : red (total g (6*0)) = 1 := by simp [total]
    obtain ⟨X,s⟩ := h.schur (by omega) e 2
    exact ⟨e, by rw [s.factor,map_mul,e,s.pattern 0 0 rfl,det2,one_mul]⟩
  | succ k ih =>
    obtain ⟨X,s⟩ := h.schur (by omega) ih.2 4
    have e : red (total g (6*(k+1))) = 1 := by
      rw [show 6*(k+1)=6*k+2+4 by omega,s.factor,map_mul,ih.2,s.pattern k 2 rfl,det4,one_mul]
    obtain ⟨Y,t⟩ := h.schur (by omega) e 2
    exact ⟨e,by rw [t.factor,map_mul,e,t.pattern (k+1) 0 rfl,det2,one_mul]⟩

private theorem det3 (X : Matrix (Fin 3) (Fin 3) R) (hs : ∀ i j, X j i = X i j)
    (ha : X 0 0 = 4) (hb : red (X 0 1) = 0) (hc : red (X 0 2) = 0)
    (hd : red (X 1 1) = 0) (he : red (X 1 2) = 1) (hf : red (X 2 2) = 0) :
    X.det = 4 := by
  have h0 : ∀ x y w : R, red x = 0 → red y = 0 → red w = 0 → x*y*w = 0 := by decide
  have h1 : ∀ x y w : R, red x = 0 → red w = 0 → x*y*w+w*x*y=0 := by decide
  have h2 : ∀ x : R, red x = 1 → 4*x*x = 4 := by decide
  rw [det_fin_three,hs 0 1,hs 0 2,hs 1 2,ha,h0 _ _ _ (by decide) hd hf,
    h2 _ he,h0 _ _ _ hb hb hf,h0 _ _ _ hc hd hc, add_assoc,h1 _ _ _ hb hc]
  decide

private theorem Rec.gaps (h : Rec g) (k : ℕ) :
    mod4 (total g (6*k+1)) = 2 ∧ total g (6*k+2+1) = 4 ∧
    total g (6*k+2+2) = 4 ∧ total g (6*k+2+3) = 4 := by
  obtain ⟨ha,hb⟩ := h.full k
  have e : ∀ x : R, red x = 1 → x*4 = 4 := by decide
  refine ⟨?_,?_,?_,?_⟩
  · obtain ⟨X,s⟩ := h.schur (by omega) ha 1
    rw [s.factor,det_fin_one,s.diag,Fin.val_zero, Nat.add_zero,map_mul,h.diagB]
    exact (show ∀ x : R, red x = 1 → mod4 x * 2 = 2 by decide) _ ha
  · obtain ⟨X,s⟩ := h.schur (by omega) hb 1
    rw [s.factor,det_fin_one,s.diag,Fin.val_zero,Nat.add_zero,(h.diagC _).1,e _ hb]
  · obtain ⟨X,s⟩ := h.schur (by omega) hb 2
    have e01 : mod4 (X 0 1) = 2 := by rw [s.congr4];exact (h.diagC k).2
    have e11 : red (X 1 1) = 0 := by rw [s.parity,bit,if_neg (by simp)]
    rw [s.factor,det_fin_two,s.sym 0 1,s.diag,Fin.val_zero,Nat.add_zero,(h.diagC _).1,
        (show ∀ x y : R, mod4 x=2 → red y=0 → 4*y-x*x=4 by decide) _ _ e01 e11,e _ hb]
  · obtain ⟨X,s⟩ := h.schur (by omega) hb 3
    have hdet : X.det = 4 := by
      apply det3 X s.sym
      · rw [s.diag];exact (h.diagC k).1
      all_goals
        rw [s.parity]
        norm_num [bit] <;> omega
    rw [s.factor,hdet,e _ hb]

private theorem oddInt {x : ℤ} (h : red (x:R) = 1) : (2:ℤ)^0 ∣ x ∧ ¬(2:ℤ)^(0+1) ∣ x := by
  rw [map_intCast] at h
  have e : (x : K) ≠ 0 := by rw [h];decide
  rw [ne_eq,ZMod.intCast_zmod_eq_zero_iff_dvd] at e
  norm_num at e ⊢
  exact e
private theorem twoInt {x : ℤ} (h : mod4 (x:R) = 2) : (2:ℤ)^1 ∣ x ∧ ¬(2:ℤ)^(1+1) ∣ x := by
  rw [map_intCast] at h
  change (x : ZMod 4) = ((2:ℤ):ZMod 4) at h
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h
  norm_num at h ⊢
  omega
private theorem fourInt {x : ℤ} (h : (x:R) = 4) : (2:ℤ)^2 ∣ x ∧ ¬(2:ℤ)^(2+1) ∣ x := by
  change (x:R) = ((4:ℤ):R) at h
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h
  norm_num at h ⊢
  omega

private theorem Rec.excess (h : Rec g) (n : ℕ) :
    (2:ℤ)^E (2+n) ∣ (raw g n).det ∧ ¬(2:ℤ)^(E (2+n)+1) ∣ (raw g n).det := by
  obtain ⟨k,j,hj,rfl⟩ : ∃ k j : ℕ, j ≤ 5 ∧ n=6*k+j := ⟨n/6,n%6,by omega,by omega⟩
  have ho (u : R) (hu : red u=1) : red (7*u)=1 := by rw [map_mul,hu,mul_one];decide
  have hf : (7:R)*4=4 := by decide
  obtain ⟨a1,a2⟩ := h.full k
  obtain ⟨b,c,d,e⟩ := h.gaps k
  interval_cases j
  · rw [show E (2+(6*k+0))=0 by unfold E;split_ifs <;> omega]
    apply oddInt;rw [h.reduced];exact ho _ a1
  · rw [show E (2+(6*k+1))=1 by unfold E;split_ifs <;> omega]
    apply twoInt;rw [h.reduced,map_mul,b];decide
  · rw [show E (2+(6*k+2))=0 by unfold E;split_ifs <;> omega]
    apply oddInt;rw [h.reduced];exact ho _ a2
  · rw [show E (2+(6*k+3))=2 by unfold E;split_ifs <;> omega]
    apply fourInt;rw [h.reduced,c,hf]
  · rw [show E (2+(6*k+4))=2 by unfold E;split_ifs <;> omega]
    apply fourInt;rw [h.reduced,d,hf]
  · rw [show E (2+(6*k+5))=2 by unfold E;split_ifs <;> omega]
    apply fourInt;rw [h.reduced,e,hf]
private theorem apply_val (b e : ℕ) (d : ℤ)
    (hd : (2 : ℤ)^e ∣ d ∧ ¬ (2 : ℤ)^(e+1) ∣ d) :
    2^b*d ≠ 0 ∧ padicValInt 2 (2^b*d) = b + e := by
  have h0 : d ≠ 0 := fun h => hd.2 (h.symm ▸ dvd_zero _)
  have hne : 2^b*d ≠ 0 := mul_ne_zero (by positivity) h0
  have lo : (2 : ℤ)^(b+e) ∣ 2^b*d := by
    rw [pow_add]
    exact mul_dvd_mul_left _ hd.1
  have hi : ¬ (2 : ℤ)^(b+e+1) ∣ 2^b*d := by
    rw [Nat.add_assoc, pow_add, mul_dvd_mul_iff_left (by positivity : (2:ℤ)^b ≠ 0)]
    exact hd.2
  have hval (k : ℕ) : (2 : ℤ)^k ∣ 2^b*d ↔ k ≤ padicValInt 2 (2^b*d) := by
    simpa only [Nat.cast_ofNat, hne, false_or] using padicValInt_dvd_iff (p := 2) k (2^b*d)
  rw [hval] at lo hi
  exact ⟨hne, by omega⟩


/-- Han's Conjecture 2.6, including nonvanishing. We add the excess before
subtracting two in natural numbers, so this also has the intended value at one. -/
theorem han_C2 (ρ : Polynomial ℤ) (h0 : ρ.coeff 0 = 1) (hρ : Allowed ρ)
    (n : ℕ) (hn : 1 ≤ n) :
    H (f ρ) n ≠ 0 ∧ padicValInt 2 (H (f ρ) n) = n + E n - 2 := by
  let g := fun k => coeff k (G ρ)
  have h : Rec g := recG ρ h0 hρ
  have he : H (f ρ) n = (hank g n).det := by simp [H,f,hank,g]
  rw [he]
  by_cases h1 : n = 1
  · rw [h1,det_fin_one]
    have e : mod4 (g 1 : R) = 2 := by rw [h.small.1];decide
    have u := apply_val 0 1 (g 1) (twoInt e)
    rw [pow_zero,one_mul] at u
    exact u
  obtain ⟨m,rfl⟩ : ∃ m, n=2+m := ⟨n-2,by omega⟩
  rw [h.scaled,show 2+m+E (2+m)-2=m+E (2+m) by omega]
  exact apply_val _ _ _ (h.excess m)

#print axioms product_converges
#print axioms shifted
#print axioms allowed_iff
#print axioms han_C2

end HanC2
