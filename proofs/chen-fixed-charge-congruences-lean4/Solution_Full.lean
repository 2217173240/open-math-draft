import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Tactic.IntervalCases
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Data.Nat.Prime.Int
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic.FieldSimp
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.GCongr
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Group
import Mathlib.Data.Fintype.Card
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Mathlib.NumberTheory.ModularForms.NormTrace
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.NumberTheory.ModularForms.Derivative
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.RingTheory.Polynomial.Basic

/-! Realization and finite level action from level/Level.lean. -/
section

/-! Exact product-to-theta bridge for the coefficient convention of Chen 4.3.
The five statement definitions are identical to the earlier reductions.
All Laurent products at a fixed degree are finite. -/

namespace Chen43

open Finset

/-- The coefficient at x^z q^n after the positive q-degrees through m. -/
def layer (k : ℕ) : ℕ → ℕ → ℤ → ℕ
  | 0, n, z => if n = 0 ∧ 0 ≤ z then k.choose z.toNat else 0
  | m+1, n, z =>
    ∑ a ∈ range (n / (m+1) + 1),
      ∑ b ∈ range ((n - a*(m+1)) / (m+1) + 1),
        k.choose a * k.choose b *
          layer k m (n - (a+b)*(m+1)) (z - a + b)

/-- cψ indexed by j = k/2 - beta. All factors of higher q-degree are irrelevant. -/
def cp (k j n : ℕ) := layer k n n j

def Eligible (p k : ℕ) : Prop :=
  (p = 5 ∧ (k % 5 = 1 ∨ k % 5 = 2)) ∨
  (p = 7 ∧ (k % 7 = 1 ∨ k % 7 = 4 ∨ k % 7 = 5)) ∨
  (p = 11 ∧ (k % 11 = 1 ∨ k % 11 = 5 ∨ k % 11 = 7))

/-- Chen's defining congruence, written with twice beta for both parities. -/
def Canonical (p k j δ : ℕ) : Prop :=
  24*k*δ + 2*k^2 ≡ 3*(k-2*j)^2 [MOD p]

def Congruence (p k j δ : ℕ) : Prop := ∀ n : ℕ, p ∣ cp k j (p*n+δ)

noncomputable section
namespace Theta
open AddMonoidAlgebra

/-- Integer charge cost, with the unsymmetrized initial factor at q-degree zero. -/
def cost (z : ℤ) : ℕ := (z * (z - 1) / 2).toNat

theorem twice_cost (z : ℤ) : 2 * (cost z : ℤ) = z * (z-1) := by
  have e := Int.mul_ediv_cancel' (even_iff_two_dvd.mp (Int.even_mul_pred_self z))
  have h : 0 ≤ z * (z-1) := by
    rcases le_or_gt z 0 with hz | hz
    · exact mul_nonneg_of_nonpos_of_nonpos hz (by omega)
    · exact mul_nonneg (by omega) (by omega)
  unfold cost
  omega

#print axioms twice_cost

theorem charge_range (z : ℤ) {n : ℕ} (e : cost z ≤ n) :
    -(n : ℤ) ≤ z ∧ z ≤ (n : ℤ) + 1 := by
  have h := twice_cost z
  have le : (cost z : ℤ) ≤ n := by exact_mod_cast e
  constructor
  · by_contra! h'
    nlinarith [mul_nonneg_of_nonpos_of_nonpos (show z ≤ 0 by omega)
      (show z+1 ≤ 0 by omega)]
  · by_contra! h'
    nlinarith [mul_nonneg (show 0 ≤ z - 1 by omega) (show 0 ≤ z - 2 by omega)]

#print axioms charge_range

section Rect
variable {R : Type*} [CommRing R]

/-- E m is the finite product of the first m Euler factors. -/
def E (q : R) : ℕ → R
  | 0 => 1
  | m+1 => E q m * (1-q^(m+1))

/-- Laurent polynomial in x with coefficients in R. -/
def factor (q : R) (m : ℕ) (z : ℤ) : AddMonoidAlgebra R ℤ := single z (q^m) + 1

/-- The first a positive factors and first b negative factors of one color. -/
def rect (q : R) (a b : ℕ) : AddMonoidAlgebra R ℤ :=
  (∏ i ∈ range a, factor q i 1) * ∏ i ∈ range b, factor q (i+1) (-1)

private lemma pos_step (q : R) (a b : ℕ) :
    rect q (a+1) b = factor q a 1 * rect q a b := by
  rw [rect, rect, prod_range_succ]
  ac_rfl

private lemma neg_step (q : R) (a b : ℕ) :
    rect q a (b+1) = factor q (b+1) (-1) * rect q a b := by
  rw [rect, rect, prod_range_succ]
  ac_rfl

private lemma pos_at (q : R) (a b : ℕ) (z : ℤ) :
    (rect q (a+1) b).coeff z =
      (rect q a b).coeff z + q^a * (rect q a b).coeff (z-1) := by
  rw [pos_step, factor, add_mul, one_mul, coeff_add, Finsupp.add_apply,
    coeff_single_mul_apply, show -(1:ℤ)+z = z-1 by omega, add_comm]

private lemma neg_at (q : R) (a b : ℕ) (z : ℤ) :
    (rect q a (b+1)).coeff z =
      (rect q a b).coeff z + q^(b+1) * (rect q a b).coeff (z+1) := by
  rw [neg_step, factor, add_mul, one_mul, coeff_add, Finsupp.add_apply,
    coeff_single_mul_apply, show -(-1:ℤ)+z = z+1 by omega, add_comm]

theorem outside (q : R) (a b : ℕ) (z : ℤ) (h : z < -(b:ℤ) ∨ (a:ℤ) < z) :
    (rect q a b).coeff z = 0 := by
  induction a generalizing z with
  | zero =>
    induction b generalizing z with
    | zero =>
      have hn : (0:ℤ) ≠ z := by omega
      rw [show rect q 0 0 = 1 by simp [rect], one_def,coeff_single,Finsupp.single_apply,if_neg hn]
    | succ b ih => rw [neg_at, ih _ (by omega), ih _ (by omega), mul_zero, add_zero]
  | succ a ih => rw [pos_at, ih _ (by omega), ih _ (by omega), mul_zero, add_zero]

#print axioms outside

private lemma extend (q : R) (f u : R) (r s : ℕ) (hz : r = 0 → f = 0)
    (h : ∀ i : ℕ, r = i+1 → f * E q i * E q s = u) :
    f * E q r * E q s = u * (1-q^r) := by
  cases r with
  | zero => simp [hz rfl]
  | succ i => rw [E, ← h i rfl]; ring

private lemma combine (q : R) (f g : R) (r s m i j t : ℕ) (hrs : r+s=m+1)
    (hex : i+t=j+r)
    (hf : f * E q r * E q s = q^j * E q m * (1-q^r))
    (hg : g * E q s * E q r = q^t * E q m * (1-q^s)) :
    (f + q^i * g) * E q r * E q s = q^j * E q (m+1) := by
  calc
    _ = f * E q r * E q s + q^i * (g * E q s * E q r) := by ring
    _ = q^j * E q m * (1-q^r) + q^(i+t) * E q m * (1-q^s) := by
      rw [hf, hg, pow_add]; ring
    _ = _ := by rw [hex, pow_add, show E q (m+1) = E q m * (1-q^(m+1)) from rfl, ← hrs, pow_add]; ring

/-- The finite Jacobi identity for a rectangle, with all denominators cleared.
Both endpoint coefficients are included. -/
theorem rectangle (q : R) (a b : ℕ) (z : ℤ) (r s : ℕ)
    (hr : (r:ℤ) = a-z) (hs : (s:ℤ) = b+z) :
    (rect q a b).coeff z * E q r * E q s = q^cost z * E q (a+b) := by
  induction a generalizing z r s with
  | zero =>
    induction b generalizing z r s with
    | zero =>
      have hz : z = 0 := by omega
      have hr' : r = 0 := by omega
      have hs' : s = 0 := by omega
      rw [hz, hr', hs']
      rw [show rect q 0 0 = 1 by simp [rect],one_def,coeff_single,Finsupp.single_apply,if_pos rfl]
      simp [E, cost]
    | succ b ih =>
      rw [neg_at, mul_right_comm, Nat.zero_add]
      apply combine q _ _ s r b (b+1) (cost z) (cost (z+1)) (by omega)
      · have h : (↑(b+1) : ℤ) + cost (z+1) = (cost z : ℤ) + s := by
          push_cast at hs ⊢
          nlinarith [twice_cost z, twice_cost (z+1)]
        exact_mod_cast h
      · apply extend
        · intro h
          exact outside _ _ _ _ (by omega)
        · intro i hi
          rw [mul_right_comm]
          simpa only [Nat.zero_add] using ih z r i hr (by omega)
      · apply extend
        · intro h
          exact outside _ _ _ _ (by omega)
        · intro i hi
          simpa only [Nat.zero_add] using ih (z+1) i s (by omega) (by omega)
  | succ a ih =>
    rw [pos_at, Nat.succ_add]
    apply combine q _ _ r s (a+b) a (cost z) (cost (z-1)) (by omega)
    · have h : (a:ℤ) + cost (z-1) = (cost z : ℤ) + r := by
        push_cast at hr
        nlinarith [twice_cost z, twice_cost (z-1)]
      exact_mod_cast h
    · apply extend
      · intro h
        exact outside _ _ _ _ (by omega)
      · intro i hi
        exact ih z i s (by omega) hs
    · apply extend
      · intro h
        exact outside _ _ _ _ (by omega)
      · intro i hi
        rw [mul_right_comm]
        exact ih (z-1) r i (by omega) (by omega)

#print axioms rectangle
end Rect

/-- Formal series over the integers. The coefficient ring keeps x finite at each cutoff. -/
abbrev PS := PowerSeries ℤ
abbrev LP := AddMonoidAlgebra PS ℤ

local notation "Q" => (PowerSeries.X : PS)
local notation "cf" => (PowerSeries.coeff (R := ℤ))

private def truncIdeal (n : ℕ) : Ideal PS := Ideal.span {Q^(n+1)}
private abbrev cut (n : ℕ) := Ideal.Quotient.mk (truncIdeal n)

private lemma cut_iff (f g : PS) (n : ℕ) :
    cut n f = cut n g ↔ ∀ i ≤ n, cf i f = cf i g := by
  rw [Ideal.Quotient.eq, truncIdeal, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
  simp only [Nat.lt_succ_iff, map_sub, sub_eq_zero]

private lemma high (n m : ℕ) (h : n < m) : cut n (Q^m) = 0 := by
  rw [← map_zero (cut n), cut_iff]
  intro i hi
  rw [PowerSeries.coeff_X_pow, if_neg (by omega), map_zero]

private lemma e_unit (m : ℕ) : IsUnit (E Q m) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  have h : PowerSeries.constantCoeff (E Q m) = 1 := by
    induction m with
    | zero => simp [E]
    | succ m ih => simp [E,ih]
  rw [h]
  exact isUnit_one

private lemma e_stable (n m : ℕ) (h : n ≤ m) :
    cut n (E Q m) = cut n (E Q n) := by
  induction m, h using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [E, map_mul, map_sub, high _ _ (by omega), map_one, sub_zero, mul_one, ih]

/-- The stabilized Euler product as a formal power series. -/
def euler : PS := PowerSeries.mk fun n => cf n (E Q n)

private lemma e_limit (n : ℕ) : cut n euler = cut n (E Q n) := by
  rw [cut_iff]
  intro i hi
  rw [euler, PowerSeries.coeff_mk]
  exact ((cut_iff _ _ i).mp (e_stable i n hi) i le_rfl).symm

/-- Box containing the charges of every monomial through degree n. -/
def box (n : ℕ) := Icc (-(n:ℤ)) ((n:ℤ)+1)

/-- Finite slice of the univariate Jacobi sum, still keeping signed charge. -/
def thetaBox (n : ℕ) : LP := ∑ z ∈ box n, single z (Q^cost z)

private lemma box_coeff (n : ℕ) (z : ℤ) :
    (thetaBox n).coeff z = if z ∈ box n then Q^cost z else 0 := by
  simp only [thetaBox, coeff_sum, Finsupp.finsetSum_apply, coeff_single, Finsupp.single_apply]
  simp

private lemma middle (n : ℕ) (z : ℤ) (hz : z ∈ box n) :
    cut n (E Q n * (rect Q (2*n+1) (2*n)).coeff z) = cut n (Q^cost z) := by
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hz
  let r := ((↑(2*n+1 : ℕ) : ℤ) - z).toNat
  let s := ((↑(2*n : ℕ) : ℤ) + z).toNat
  have h := congrArg (cut n) (rectangle Q (2*n+1) (2*n) z r s
    (by dsimp [r]; omega) (by dsimp [s]; omega))
  simp only [map_mul] at h
  rw [e_stable n r (by dsimp [r]; omega), e_stable n s (by dsimp [s]; omega),
    e_stable n (2*n+1+2*n) (by omega)] at h
  rw [mul_comm, map_mul]
  exact ((e_unit n).map (cut n)).mul_right_cancel h

private lemma outer (n : ℕ) (z : ℤ) (hz : z ∉ box n) :
    cut n ((rect Q (2*n+1) (2*n)).coeff z) = 0 := by
  by_cases h : z < -(↑(2*n : ℕ) : ℤ) ∨ (↑(2*n+1 : ℕ) : ℤ) < z
  · rw [outside _ _ _ _ h, map_zero]
  let r := ((↑(2*n+1 : ℕ) : ℤ) - z).toNat
  let s := ((↑(2*n : ℕ) : ℤ) + z).toNat
  have he := congrArg (cut n) (rectangle Q (2*n+1) (2*n) z r s
    (by dsimp [r]; omega) (by dsimp [s]; omega))
  have ht : n < cost z := by
    by_contra! h'
    exact hz (mem_Icc.mpr (charge_range z h'))
  simp only [map_mul, high n _ ht, zero_mul] at he
  apply ((e_unit r).map (cut n)).mul_right_cancel
  apply ((e_unit s).map (cut n)).mul_right_cancel
  rw [he,zero_mul,zero_mul]

private lemma box_identity (n : ℕ) :
    mapRingHom ℤ (cut n) (single 0 euler * rect Q (2*n+1) (2*n)) =
    mapRingHom ℤ (cut n) (thetaBox n) := by
  ext z
  rw [coeff_mapRingHom, coeff_mapRingHom, coeff_single_zero_mul, box_coeff]
  by_cases hz : z ∈ box n
  · rw [if_pos hz,map_mul,e_limit,← map_mul,middle _ _ hz]
  · rw [if_neg hz,map_mul,outer _ _ hz,mul_zero,map_zero]

/-- Coefficientwise Jacobi identity at every color count, without completing in x. -/
theorem colored_product (k n : ℕ) (z : ℤ) :
    cf n (euler^k * ((rect Q (2*n+1) (2*n))^k).coeff z) =
    cf n (((thetaBox n)^k).coeff z) := by
  have h := congrArg (fun f : AddMonoidAlgebra (PS ⧸ truncIdeal n) ℤ => (f^k).coeff z) (box_identity n)
  rw [← map_pow, ← map_pow, coeff_mapRingHom, coeff_mapRingHom,
    mul_pow, single_pow, smul_zero, coeff_single_zero_mul] at h
  exact (cut_iff _ _ n).mp h n le_rfl

#print axioms colored_product

/-! Compatibility with the original two nested binomial sums. -/

private lemma factor_all (k m n : ℕ) (u z : ℤ) (f : LP) :
    cf n (((factor Q m u)^k * f).coeff z) =
      ∑ a ∈ range (k+1), (k.choose a : ℤ) *
        (if a*m ≤ n then cf (n-a*m) (f.coeff (z-a*u)) else 0) := by
  rw [factor,add_pow,sum_mul,coeff_sum,Finsupp.finsetSum_apply,map_sum]
  apply sum_congr rfl
  intro a _
  rw [one_pow,mul_one,mul_comm _ (↑(k.choose a) : LP),mul_assoc,← nsmul_eq_mul,
    coeff_smul,Finsupp.smul_apply,map_nsmul,nsmul_eq_mul,single_pow,coeff_single_mul_apply,
    ← pow_mul, Nat.mul_comm m a,PowerSeries.coeff_X_pow_mul']
  simp only [nsmul_eq_mul, sub_eq_neg_add, add_comm]

private lemma factor_step (k m n : ℕ) (hm : 0 < m) (u z : ℤ) (f : LP) :
    cf n (((factor Q m u)^k * f).coeff z) =
      ∑ a ∈ range (n/m+1), (k.choose a : ℤ) * cf (n-a*m) (f.coeff (z-a*u)) := by
  rw [factor_all]
  let g := fun a : ℕ => (k.choose a : ℤ) *
        (if a*m ≤ n then cf (n-a*m) (f.coeff (z-a*u)) else 0)
  trans ∑ a ∈ range (max k (n/m)+1), g a
  · apply sum_subset (range_mono (by omega))
    intro a _ ha
    rw [mem_range] at ha
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
  · symm
    apply sum_subset_zero_on_sdiff (range_mono (by omega))
    · intro a ha
      have h := (mem_sdiff.mp ha).2
      rw [mem_range] at h
      dsimp only [g]
      rw [if_neg (by intro he; have := (Nat.le_div_iff_mul_le hm).mpr he; omega), mul_zero]
    · intro a ha
      rw [mem_range] at ha
      dsimp only [g]
      rw [if_pos ((Nat.le_div_iff_mul_le hm).mp (by omega))]

private lemma initial (k n : ℕ) (z : ℤ) :
    cf n (((rect Q 1 0)^k).coeff z) = (layer k 0 n z : ℤ) := by
  have h : rect Q 1 0 = factor Q 0 1 := by simp [rect]
  rw [h, ← mul_one ((factor Q 0 1)^k), factor_all,layer]
  simp only [mul_zero, Nat.zero_le, if_true, tsub_zero, mul_one,
    one_def, coeff_single, Finsupp.single_apply]
  by_cases he : n = 0 ∧ 0 ≤ z
  · rw [if_pos he, sum_eq_single z.toNat]
    · simp [he.1,Int.toNat_of_nonneg he.2]
    · intro a _ ha
      rw [if_neg (by intro h'; omega), map_zero, mul_zero]
    · intro ha
      rw [mem_range] at ha
      rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
  · rw [if_neg he, Nat.cast_zero]
    apply sum_eq_zero
    intro a _
    split
    · rw [PowerSeries.coeff_one,if_neg (by omega),mul_zero]
    · rw [map_zero,mul_zero]

private lemma layer_at (k m n : ℕ) (z : ℤ) :
    cf n (((rect Q (m+1) m)^k).coeff z) = (layer k m n z : ℤ) := by
  induction m generalizing n z with
  | zero => exact initial k n z
  | succ m ih =>
    rw [pos_step, neg_step, mul_pow, mul_pow, factor_step _ _ _ (by omega), layer, Nat.cast_sum]
    apply sum_congr rfl
    intro a _
    rw [factor_step _ _ _ (by omega), mul_sum, Nat.cast_sum]
    apply sum_congr rfl
    intro b _
    simp only [mul_one, mul_neg_one, sub_neg_eq_add, Nat.sub_sub, ← add_mul, ih,
      Nat.cast_mul, mul_assoc]

private lemma layer_stable (k m n : ℕ) (z : ℤ) (h : n ≤ m) :
    layer k m n z = layer k n n z := by
  induction m,h using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [layer,Nat.div_eq_of_lt (show n < m+1 by omega)]
    simp [Nat.div_eq_of_lt (show n < m+1 by omega),ih]

/-- The signed charge series agrees with cp at every natural charge. -/
def charges (k : ℕ) (z : ℤ) : PS := PowerSeries.mk fun n => (layer k n n z : ℤ)

theorem charges_cp (k j n : ℕ) : cf n (charges k j) = (cp k j n : ℤ) := by
  rw [charges,PowerSeries.coeff_mk,cp]

#print axioms charges_cp

theorem product_layer (k m n : ℕ) (z : ℤ) (h : n ≤ m) :
    cf n (((rect Q (m+1) m)^k).coeff z) = cf n (charges k z) := by
  rw [layer_at,layer_stable _ _ _ _ h,charges,PowerSeries.coeff_mk]

#print axioms product_layer

private lemma theta_coeff (k n : ℕ) (z : ℤ) :
    cf n (euler^k * charges k z) = cf n (((thetaBox n)^k).coeff z) := by
  rw [← colored_product]
  have h : cut n (charges k z) = cut n (((rect Q (2*n+1) (2*n))^k).coeff z) :=
    (cut_iff _ _ n).mpr (fun i hi => (product_layer k _ i z (by omega)).symm)
  exact (cut_iff _ _ n).mp (by rw [map_mul,map_mul,h]) n le_rfl

/-- Every point in the charge hyperplane at the prescribed degree. -/
def shell (k : ℕ) (z : ℤ) (n : ℕ) : Finset (Fin k → ℤ) :=
  (Fintype.piFinset (fun _ : Fin k => box n)).filter fun v =>
    (∑ i, v i) = z ∧ (∑ i, cost (v i)) = n

/-- There is no box constraint in the membership criterion. -/
theorem mem_shell {k n : ℕ} {z : ℤ} (v : Fin k → ℤ) :
    v ∈ shell k z n ↔ (∑ i, v i) = z ∧ (∑ i, cost (v i)) = n := by
  rw [shell, mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨?_,h⟩⟩
  rw [Fintype.mem_piFinset]
  intro i
  apply mem_Icc.mpr
  apply charge_range
  rw [← h.2]
  exact single_le_sum (f := fun i => cost (v i)) (fun _ _ => Nat.zero_le _) (mem_univ i)

#print axioms mem_shell

private lemma expand_box (k n : ℕ) :
    thetaBox n ^ k =
      ∑ v ∈ Fintype.piFinset (fun _ : Fin k => box n),
        single (∑ i, v i) (Q^(∑ i, cost (v i))) := by
  have h := prod_univ_sum (fun _ : Fin k => box n)
    (fun (_ : Fin k) (z : ℤ) => (single z (Q^cost z) : LP))
  simp only [prod_const, card_univ, Fintype.card_fin, prod_single, prod_pow_eq_pow_sum] at h
  exact h

/-- All coefficients of the actual product after multiplying by the k-th Euler power. -/
theorem lattice_coeff (k n : ℕ) (z : ℤ) :
    cf n (euler^k * charges k z) = ((shell k z n).card : ℤ) := by
  rw [theta_coeff,expand_box,coeff_sum,Finsupp.finsetSum_apply,map_sum,shell,
    natCast_card_filter]
  refine sum_congr rfl ?_
  intro v _
  rw [coeff_single,Finsupp.single_apply]
  split
  · next h => simp [h,PowerSeries.coeff_X_pow,eq_comm]
  · next h => simp [h]

#print axioms lattice_coeff

/-- Formal theta series of all integer vectors on the affine hyperplane of charge z. -/
def lattice (k : ℕ) (z : ℤ) : PS :=
  PowerSeries.mk fun n => ((shell k z n).card : ℤ)

/-- Exact formal realization for the original coefficient convention, for every k and j. -/
theorem product_to_theta (k j : ℕ) :
    euler^k * PowerSeries.mk (fun n => (cp k j n : ℤ)) = lattice k j := by
  have h : PowerSeries.mk (fun n => (cp k j n : ℤ)) = charges k j := by
    apply PowerSeries.ext
    intro i
    rw [charges_cp,PowerSeries.coeff_mk]
  rw [h]
  apply PowerSeries.ext
  intro n
  rw [lattice_coeff,lattice,PowerSeries.coeff_mk]

#print axioms product_to_theta

/-- The normalized lattice exponent, without any division or rational rounding. -/
theorem shell_norm {k n : ℕ} {z : ℤ} {v : Fin k → ℤ} (hv : v ∈ shell k z n) :
    (k:ℤ) * (∑ i, v i ^ 2) - z^2 = 2*k*n + z*(k-z) := by
  obtain ⟨hz,hn⟩ := (mem_shell _).mp hv
  have hi : ∑ i, v i ^ 2 = 2*(n:ℤ)+z := by
    rw [← hn, ← hz, Nat.cast_sum,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [twice_cost]; ring
  rw [hi]
  ring

#print axioms shell_norm

/-! Evaluation on the open unit disk. -/

open Filter Topology

private def term (q : ℂ) (f : PS) (n : ℕ) : ℂ := (cf n f : ℂ) * q^n

private lemma term_one (q : ℂ) : HasSum (term q 1) 1 := by
  refine (hasSum_ite_eq (0:ℕ) (1:ℂ)).congr_fun ?_
  intro i
  by_cases hi : i = 0 <;> simp [term,hi]

private lemma term_pow (q : ℂ) (m : ℕ) : HasSum (term q (Q^m)) (q^m) := by
  refine (hasSum_ite_eq m (q^m)).congr_fun ?_
  intro i
  by_cases hi : i = m <;> simp [term,hi,PowerSeries.coeff_X_pow]

private lemma term_mul {q x y : ℂ} {f g : PS} (a : HasSum (term q f) x)
    (b : HasSum (term q g) y) : HasSum (term q (f*g)) (x*y) := by
  have h : term q (f*g) =
      fun n => ∑ t ∈ antidiagonal n, term q f t.1 * term q g t.2 := by
    funext n
    simp only [term, PowerSeries.coeff_mul, Int.cast_sum, Int.cast_mul, sum_mul]
    apply sum_congr rfl
    intro t ht
    have h' : t.1+t.2=n := mem_antidiagonal.mp ht
    rw [← h',pow_add]
    ring
  rw [h,← a.tsum_eq,← b.tsum_eq,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm a.summable.norm b.summable.norm]
  exact (summable_norm_sum_mul_antidiagonal_of_summable_norm
    a.summable.norm b.summable.norm).of_norm.hasSum

private lemma term_power {q x : ℂ} {f : PS} (a : HasSum (term q f) x) (k : ℕ) :
    HasSum (term q (f^k)) (x^k) := by
  induction k with
  | zero => simpa using term_one q
  | succ k ih => rw [pow_succ,pow_succ]; exact term_mul ih a

private lemma term_finite (q : ℂ) (m : ℕ) : HasSum (term q (E Q m)) (E q m) := by
  induction m with
  | zero => exact term_one q
  | succ m ih =>
    rw [E,E]
    apply term_mul ih
    refine ((term_one q).sub (term_pow q (m+1))).congr_fun ?_
    intro i
    simp [term,sub_mul]

private def BoundedCoeff (r M : ℝ) (f : PS) : Prop :=
  ∀ n, ‖(cf n f : ℂ)‖ * r^n ≤ M

private lemma one_bound (r : ℝ) : BoundedCoeff r 1 1 := by
  intro n
  by_cases hn : n = 0 <;> simp [hn]

private lemma shift_bound {r M : ℝ} {f : PS} (hr : 0 ≤ r) (hf : BoundedCoeff r M f)
    (m n : ℕ) : ‖(cf n (Q^m*f) : ℂ)‖ * r^n ≤ r^m * M := by
  have hM : 0 ≤ M := le_trans (by positivity) (hf 0)
  rw [PowerSeries.coeff_X_pow_mul']
  split
  · next h =>
    calc
      _ = r^m * (‖(cf (n-m) f : ℂ)‖ * r^(n-m)) := by
        rw [← mul_assoc, mul_comm (r^m),mul_assoc,← pow_add,Nat.add_sub_of_le h]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hf _) (by positivity)
  · simp only [Int.cast_zero,norm_zero,zero_mul]
    positivity

private def major (r : ℝ) (m : ℕ) : ℝ := ∏ i ∈ range m, (1+r^(i+1))

private def limitMajor (r : ℝ) : ℝ := Real.exp (∑' i : ℕ, r^(i+1))

private lemma major_pos {r : ℝ} (hr : 0 ≤ r) (m : ℕ) : 0 ≤ major r m :=
  prod_nonneg fun _ _ => by positivity

private lemma major_le {r : ℝ} (hr : 0 ≤ r) (hlt : r < 1) (m : ℕ) :
    major r m ≤ limitMajor r := by
  have hs : Summable fun i : ℕ => r^(i+1) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hr hlt)
  refine le_trans ?_ (Real.exp_le_exp.mpr (hs.sum_le_tsum (range m) (fun i _ => by positivity)))
  rw [Real.exp_sum]
  apply prod_le_prod (fun i _ => by positivity)
  intro i _
  rw [add_comm]
  exact Real.add_one_le_exp _

private lemma finite_bound {r : ℝ} (hr : 0 ≤ r) (m : ℕ) :
    BoundedCoeff r (major r m) (E Q m) := by
  induction m with
  | zero => simpa [major,E] using one_bound r
  | succ m ih =>
    intro n
    rw [E, mul_sub, mul_one, mul_comm _ (Q^(m+1)), map_sub, Int.cast_sub]
    apply le_trans (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (by positivity : 0 ≤ r^n))
    rw [add_mul]
    apply le_trans (add_le_add (ih n) (shift_bound hr ih (m+1) n))
    simp only [major,prod_range_succ]
    exact le_of_eq (by ring)

private lemma rate_bound {q : ℂ} {r M : ℝ} (hr : 0 < r) {f : PS}
    (b : BoundedCoeff r M f) (n : ℕ) :
    ‖term q f n‖ ≤ M*(‖q‖/r)^n := by
  calc
    _ = (‖(cf n f : ℂ)‖ * r^n) * (‖q‖/r)^n := by
      rw [term,norm_mul,norm_pow,div_pow]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (b n) (by positivity)

/-- The integer Euler series just constructed evaluates to the usual Euler product. -/
theorem euler_hasSum {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ => (cf n euler : ℂ)*q^n) (∏' i : ℕ, (1-q^(i+1))) := by
  obtain ⟨r,hr,hlt⟩ := exists_between hq
  have hp := (norm_nonneg q).trans_lt hr
  have hs := (summable_geometric_of_lt_one (by positivity : 0 ≤ ‖q‖/r)
    ((div_lt_one hp).mpr hr)).mul_left (limitMajor r)
  have hb (m : ℕ) : BoundedCoeff r (limitMajor r) (E Q m) :=
    fun n => (finite_bound hp.le m n).trans (major_le hp.le hlt m)
  have hlim : BoundedCoeff r (limitMajor r) euler := by
    intro n
    rw [euler, PowerSeries.coeff_mk]
    exact hb n n
  have ht : Tendsto (fun m => ∑' n, term q (E Q m) n) atTop
      (𝓝 (∑' n, term q euler n)) := by
    refine tendsto_tsum_of_dominated_convergence hs ?_ (.of_forall fun m => rate_bound hp (hb m))
    intro n
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop n] with m hm
    have eq := (cut_iff _ _ n).mp ((e_stable _ _ hm).trans (e_limit n).symm) n le_rfl
    simp only [term,eq]
  have et : Tendsto (fun m => ∑' n, term q (E Q m) n) atTop
      (𝓝 (∏' i : ℕ, (1-q^(i+1)))) := by
    apply (ModularForm.multipliable_one_sub_pow hq).tendsto_prod_tprod_nat.congr'
    refine .of_forall fun m => ?_
    change (∏ i ∈ range m, (1-q^(i+1))) = ∑' n, term q (E Q m) n
    rw [(term_finite q m).tsum_eq]
    induction m with
    | zero => simp [E]
    | succ m ih => rw [prod_range_succ,E,ih]
  exact (hs.of_norm_bounded (rate_bound hp hlim)).hasSum_iff.mpr (tendsto_nhds_unique ht et)

#print axioms euler_hasSum

private def BoxBound (r M : ℝ) (f : LP) : Prop :=
  ∀ z : ℤ, BoundedCoeff r M (f.coeff z)

private lemma box_one (r : ℝ) : BoxBound r 1 1 := by
  intro z
  by_cases hz : (0:ℤ) = z
  · rw [← hz,one_def,coeff_single,Finsupp.single_apply,if_pos rfl]
    exact one_bound r
  · intro n
    rw [one_def,coeff_single,Finsupp.single_apply,if_neg hz,map_zero]
    simp

private lemma box_factor {r M : ℝ} {f : LP} (hr : 0 ≤ r) (hf : BoxBound r M f)
    (m : ℕ) (u : ℤ) : BoxBound r ((1+r^m)*M) (factor Q m u * f) := by
  intro z n
  rw [factor, add_mul, one_mul, coeff_add, Finsupp.add_apply,coeff_single_mul_apply,
    map_add, Int.cast_add]
  apply le_trans (mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity : 0 ≤ r^n))
  rw [add_mul]
  apply le_trans (add_le_add (shift_bound hr (hf _) m n) (hf z n))
  exact le_of_eq (by ring)

private lemma box_factor_pow {r M : ℝ} {f : LP} (hr : 0 ≤ r) (hf : BoxBound r M f)
    (m : ℕ) (u : ℤ) (k : ℕ) : BoxBound r ((1+r^m)^k*M) (factor Q m u ^ k * f) := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    rw [pow_succ',pow_succ',mul_assoc,mul_assoc]
    exact box_factor hr ih m u

private lemma rect_bound {r : ℝ} (hr : 0 ≤ r) (k m : ℕ) :
    BoxBound r ((2 * major r m ^ 2)^k) ((rect Q (m+1) m)^k) := by
  induction m with
  | zero =>
    have h : rect Q 1 0 = factor Q 0 1 := by simp [rect]
    rw [h]
    simpa [major, one_add_one_eq_two] using box_factor_pow hr (box_one r) 0 1 k
  | succ m ih =>
    rw [pos_step,neg_step,mul_pow (factor Q (m+1) 1),mul_pow (factor Q (m+1) (-1))]
    have h := box_factor_pow hr (box_factor_pow hr ih (m+1) (-1) k) (m+1) 1 k
    convert h using 1
    simp only [major,prod_range_succ,← mul_pow]
    congr 1
    ring

/-- Absolute convergence of the original coefficients at every point in the disk. -/
theorem cp_summable {q : ℂ} (hq : ‖q‖ < 1) (k j : ℕ) :
    Summable fun n : ℕ => (cp k j n : ℂ) * q^n := by
  obtain ⟨r,hr,hlt⟩ := exists_between hq
  have hp := (norm_nonneg q).trans_lt hr
  have b : BoundedCoeff r ((2 * limitMajor r ^ 2)^k) (charges k j) := by
    intro n
    rw [← product_layer k n n _ le_rfl]
    apply le_trans (rect_bound hp.le k n j n)
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (major_pos hp.le n) (major_le hp.le hlt n) 2) (by positivity)) k
  have hs := (summable_geometric_of_lt_one (by positivity : 0 ≤ ‖q‖/r)
    ((div_lt_one hp).mpr hr)).mul_left ((2 * limitMajor r ^ 2)^k)
  exact hs.of_norm_bounded fun i => by
    simpa only [term,charges_cp,Int.cast_natCast] using rate_bound (q := q) hp b i

#print axioms cp_summable

/-- The generating series from the coefficient recurrence. -/
def value (k j : ℕ) (q : ℂ) : ℂ := ∑' n : ℕ, (cp k j n : ℂ)*q^n

private lemma at_charges {q : ℂ} (hq : ‖q‖ < 1) (k j : ℕ) :
    HasSum (term q (charges k j)) (value k j q) := by
  refine (cp_summable hq k j).hasSum.congr_fun ?_
  intro n
  simp only [term, charges_cp, Int.cast_natCast]

private lemma shell_hasSum {q : ℂ} (hq : ‖q‖ < 1) (k j : ℕ) :
    HasSum (fun n : ℕ => ((shell k j n).card : ℂ)*q^n)
      ((∏' i : ℕ, (1-q^(i+1)))^k * value k j q) := by
  have he : HasSum (term q euler) (∏' i : ℕ, (1-q^(i+1))) := euler_hasSum hq
  refine (term_mul (term_power he k) (at_charges hq k j)).congr_fun ?_
  intro n
  simp only [term,lattice_coeff,Int.cast_natCast]

/-- Coordinates of the shifted root lattice before orthogonal projection. -/
abbrev Plane (k : ℕ) (j : ℤ) := {v : Fin k → ℤ // ∑ i, v i = j}

private abbrev Graded (k : ℕ) (j : ℤ) := Σ n : ℕ, ↥(shell k j n)

private def forgetDegree (k : ℕ) (j : ℤ) : Graded k j ≃ Plane k j where
  toFun w := ⟨w.2.val, ((mem_shell _).mp w.2.property).1⟩
  invFun v := ⟨∑ i, cost (v.val i), ⟨v.val, (mem_shell _).mpr ⟨v.property,rfl⟩⟩⟩
  left_inv := by
    rintro ⟨n,⟨v,hv⟩⟩
    have h := ((mem_shell _).mp hv).2
    subst n
    rfl
  right_inv := by intro v; rfl

private lemma count_sum {q x : ℂ} (k : ℕ) (j : ℤ)
    (h : HasSum (fun n : ℕ => ((shell k j n).card : ℂ)*q^n) x) :
    HasSum (fun w : Graded k j => q^w.1) x := by
  refine h.sigma_of_hasSum ?_ ?_
  · intro n
    simpa only [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul] using
      hasSum_fintype (fun _ : ↥(shell k j n) => q^n)
  · apply Summable.of_norm
    rw [summable_sigma_of_nonneg (fun _ => norm_nonneg _)]
    refine ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
    simpa only [tsum_fintype,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,
      norm_mul,Complex.norm_natCast] using h.summable.norm

/-- Ungrouped, absolutely convergent sum over all signed k-tuples of a given charge. -/
theorem theta_hasSum {q : ℂ} (hq : ‖q‖ < 1) (k j : ℕ) :
    HasSum (fun v : Plane k j => q^(∑ i, cost (v.val i)))
      ((∏' i : ℕ, (1-q^(i+1)))^k * value k j q) := by
  apply (forgetDegree k j).hasSum_iff.mp
  refine (count_sum k j (shell_hasSum hq k j)).congr_fun ?_
  intro w
  change q^(∑ i, cost (w.2.val i)) = q^w.1
  rw [((mem_shell _).mp w.2.property).2]

#print axioms theta_hasSum

open UpperHalfPlane
local notation "qp" => Function.Periodic.qParam

/-- The integral-width parameter Q, equal to exp(2πi τ/(24k)). -/
def param (k : ℕ) (τ : ℍ) := qp (24*(k:ℝ)) τ

/-- The initial Q exponent, which can be negative. -/
def start (k j : ℕ) : ℤ := -(k:ℤ)^2 + 12*j*((k:ℤ)-j)

/-- Chen's f, indexed by j = k/2 - β. -/
def normalized (k j : ℕ) (τ : ℍ) : ℂ :=
  param k τ ^ start k j * value k j (qp 1 τ)

private lemma param_root {k : ℕ} (hk : 0 < k) (τ : ℍ) : param k τ ^ k = qp 24 τ := by
  have hn : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  unfold param Function.Periodic.qParam
  rw [← Complex.exp_nat_mul]
  push_cast
  congr 1
  field_simp

private lemma param_pow {k : ℕ} (hk : 0 < k) (τ : ℍ) :
    param k τ ^ (24*k) = qp 1 τ := by
  rw [Nat.mul_comm, pow_mul, param_root hk]
  unfold Function.Periodic.qParam
  rw [← Complex.exp_nat_mul]
  push_cast
  congr 1
  ring

/-- The unshifted integral coefficients give the complete Laurent expansion. -/
theorem normalized_hasSum {k : ℕ} (hk : 0 < k) (j : ℕ) (τ : ℍ) :
    HasSum (fun n : ℕ => (cp k j n : ℂ) * param k τ ^ (start k j + 24*k*(n:ℤ)))
      (normalized k j τ) := by
  have hq : ‖qp 1 τ‖ < 1 := by simpa using norm_qParam_lt_one 1 τ
  refine ((cp_summable hq k j).hasSum.mul_left (param k τ ^ start k j)).congr_fun ?_
  intro n
  have hu : param k τ ≠ 0 := Function.Periodic.qParam_ne_zero _
  rw [zpow_add₀ hu, show 24*(k:ℤ)*n = ↑(24*k*n : ℕ) by push_cast; rfl,
    zpow_natCast,pow_mul,param_pow hk]
  ring

#print axioms normalized_hasSum

/-- The cleared quadratic form of the projected lattice, in units of 1/(24k). -/
def index {k : ℕ} (j : ℕ) (v : Fin k → ℤ) : ℤ :=
  12*((k:ℤ)*(∑ i, v i^2)-(j:ℤ)^2)

private lemma index_split {k j : ℕ} (v : Plane k j) :
    index j v.val = 12*j*((k:ℤ)-j) + ↑(24*k*(∑ i, cost (v.val i)) : ℕ) := by
  have h := shell_norm (v := v.val) (z := (j:ℤ)) (n := ∑ i, cost (v.val i))
    ((mem_shell _).mpr ⟨v.property,rfl⟩)
  rw [index,h]
  push_cast
  ring

/-- Analytic realization of η(τ)^k f_j(τ) as the full affine root-lattice sum.
No modular transformation or coefficient identity is supplied as a premise. -/
theorem eta_theta {k : ℕ} (hk : 0 < k) (j : ℕ) (τ : ℍ) :
    HasSum (fun v : Plane k j => param k τ ^ index j v.val)
      (ModularForm.eta τ ^ k * normalized k j τ) := by
  have hq : ‖qp 1 τ‖ < 1 := by simpa using norm_qParam_lt_one 1 τ
  have hu : param k τ ≠ 0 := Function.Periodic.qParam_ne_zero _
  have h := (theta_hasSum hq k j).mul_left (param k τ ^ (12*j*((k:ℤ)-j)))
  have hη : ModularForm.eta τ ^ k * normalized k j τ =
      param k τ ^ (12*j*((k:ℤ)-j)) *
        ((∏' i : ℕ, (1-qp 1 τ^(i+1)))^k * value k j (qp 1 τ)) := by
    rw [ModularForm.eta,mul_pow,← param_root hk,← pow_mul,normalized]
    have hm : (param k τ)^(k*k) * (param k τ)^start k j = param k τ^(12*j*((k:ℤ)-j)) := by
      rw [← zpow_natCast, ← zpow_add₀ hu]
      congr 1
      rw [start]
      push_cast
      ring
    rw [← hm]
    unfold ModularForm.eta_q
    ring
  rw [hη]
  apply h.congr_fun
  intro v
  rw [index_split, zpow_add₀ hu, zpow_natCast, pow_mul, param_pow hk]

#print axioms eta_theta

/-! One-dimensional Fourier extraction and the inversion law. -/

open scoped Real
open MeasureTheory
local notation "ι₀" => Complex.I
local notation "P" => ((Real.pi : ℂ) * Complex.I)
local notation "ex" => Complex.exp

private def wave (n : ℤ) (x : ℂ) : ℂ := ex ((n:ℂ)*(2*π*ι₀)*x)

private lemma wave_real (n : ℤ) (x : ℝ) : ‖wave n x‖ = 1 := by
  rw [wave,Complex.norm_exp]
  simp

private lemma wave_sub (n j : ℤ) (x : ℂ) : wave (n-j) x = wave n x * wave (-j) x := by
  rw [wave,wave,wave,← Complex.exp_add]
  push_cast
  ring_nf

private lemma wave_integral (n : ℤ) :
    (∫ x in Set.Ioc (0:ℝ) 1, wave n x) = if n = 0 then 1 else 0 := by
  rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  by_cases hn : n = 0
  · simp [wave,hn]
  have h : (n:ℂ)*(2*π*ι₀) ≠ 0 := by
    exact mul_ne_zero (Int.cast_ne_zero.mpr hn) (mul_ne_zero
      (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
  simp only [wave,integral_exp_mul_complex h,Complex.ofReal_one,Complex.ofReal_zero,
    mul_one,mul_zero,Complex.exp_int_mul_two_pi_mul_I,Complex.exp_zero,sub_self,zero_div,if_neg hn]

private lemma coefficient {a : ℤ → ℂ} {f : ℂ → ℂ}
    (h : ∀ y : ℂ, HasSum (fun n : ℤ => a n * wave n y) (f y)) (j : ℤ) :
    (∫ x in Set.Ioc (0:ℝ) 1, f x * wave (-j) x) = a j := by
  let F := fun (n : ℤ) (x : ℝ) => a n * wave (n-j) x
  have hs : Summable a := by
    simpa [wave] using (h 0).summable
  have hi : ∀ n, IntegrableOn (F n) (Set.Ioc (0:ℝ) 1) := by
    intro n
    apply Continuous.integrableOn_Ioc
    unfold F wave
    fun_prop
  have hn : Summable fun n => ∫ x in Set.Ioc (0:ℝ) 1, ‖F n x‖ := by
    have e (n : ℤ) : (∫ x in Set.Ioc (0:ℝ) 1, ‖F n x‖) = ‖a n‖ := by
      rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
      simp [F,wave_real]
    simpa only [e] using hs.norm
  have t := hasSum_integral_of_summable_integral_norm (F := F) hi hn
  have e (x : ℝ) : (∑' n, F n x) = f x * wave (-j) x := by
    simp only [F,wave_sub,← mul_assoc,tsum_mul_right,(h x).tsum_eq]
  have e' (n : ℤ) : (∫ x in Set.Ioc (0:ℝ) 1, F n x) = if n = j then a j else 0 := by
    simp only [F,integral_const_mul,wave_integral,sub_eq_zero]
    split <;> simp_all only [mul_one,mul_zero]
  have hc : HasSum (fun n : ℤ => if n = j then a j else 0)
      (∫ x in Set.Ioc (0:ℝ) 1, f x * wave (-j) x) := by
    simp only [e,e'] at t
    exact t
  exact hc.unique (hasSum_ite_eq j _)

/-- A pure power of the one-variable theta sum, indexed by ordered vectors. -/
private lemma product_sum {f : ℤ → ℂ} {s : ℂ} (h : HasSum f s) (k : ℕ) :
    HasSum (fun v : Fin k → ℤ => ∏ i, f (v i)) (s^k) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    apply (Fin.consEquiv (fun _ : Fin (k+1) => ℤ)).hasSum_iff.mp
    rw [pow_succ']
    have hs := summable_mul_of_summable_norm (f := f)
      (g := fun v : Fin k → ℤ => ∏ i, f (v i)) h.summable.norm ih.summable.norm
    have hm := h.mul ih hs
    apply hm.congr_fun
    intro t
    simp [Fin.prod_univ_succ,Fin.consEquiv]

private def normSqZ {k : ℕ} (v : Fin k → ℤ) : ℤ := ∑ i, v i ^ 2

/-- Affine theta in Gaussian normalization, extended to every integer charge. -/
def gauss (k : ℕ) (j : ℤ) (τ : ℂ) : ℂ :=
  ∑' v : Plane k j, ex (P * τ * ((normSqZ v.val : ℂ) - (j:ℂ)^2/k))

private lemma charge_product (k : ℕ) (j : ℤ) (w τ : ℂ) (v : Plane k j) :
    (∏ i, jacobiTheta₂_term (v.val i) w τ) =
      ex (P * τ * ((normSqZ v.val : ℂ) - (j:ℂ)^2/k)) *
        ex (P * (j:ℂ)^2 * τ/k) * wave j w := by
  unfold jacobiTheta₂_term wave normSqZ
  rw [← Complex.exp_sum, ← Complex.exp_add, ← Complex.exp_add]
  simp only [sum_add_distrib,← sum_mul,← mul_sum,← Int.cast_sum,← Int.cast_pow,v.property]
  congr 1
  ring

private lemma jacobi_power (k : ℕ) (w : ℂ) {τ : ℂ} (ht : 0 < τ.im) :
    HasSum (fun n : ℤ => gauss k n τ * ex (P * (n:ℂ)^2 * τ/k) * wave n w)
      (jacobiTheta₂ w τ ^ k) := by
  have h := (product_sum (hasSum_jacobiTheta₂_term w ht) k).tsum_fiberwise
    (fun v : Fin k → ℤ => ∑ i, v i)
  apply h.congr_fun
  intro j
  change _ = ∑' v : Plane k j, ∏ i, jacobiTheta₂_term (v.val i) w τ
  simp only [charge_product,tsum_mul_right,gauss]

private def addDiagonal (k : ℕ) (j m : ℤ) : Plane k j ≃ Plane k (m*k+j) where
  toFun v := ⟨fun i => m+v.val i, by
    rw [sum_add_distrib, sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,v.property,mul_comm]⟩
  invFun v := ⟨fun i => v.val i-m, by
    rw [sum_sub_distrib, sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,v.property]
    ring⟩
  left_inv v := by ext i; dsimp; ring
  right_inv v := by ext i; dsimp; ring

private lemma diag_norm (k : ℕ) (j m : ℤ) (v : Plane k j) :
    normSqZ ((addDiagonal k j m v).val) = (k:ℤ)*m^2 + 2*m*j + normSqZ v.val := by
  change ∑ i, (m + v.val i)^2 = _
  simp only [add_sq, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_sum, v.property,normSqZ]

/-- Diagonal translation changes the charge by a multiple of k without changing the projection. -/
theorem gauss_period {k : ℕ} (hk : 0 < k) (j m : ℤ) (τ : ℂ) :
    gauss k (m*k+j) τ = gauss k j τ := by
  have h : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  unfold gauss
  rw [← (addDiagonal k j m).tsum_eq]
  apply tsum_congr
  intro v
  rw [diag_norm]
  push_cast
  congr 1
  field_simp
  ring

#print axioms gauss_period

theorem gauss_eta {k : ℕ} (hk : 0 < k) (j : ℕ) (τ : ℍ) :
    gauss k j τ = ModularForm.eta τ ^ k * normalized k j τ := by
  have h : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [← (eta_theta hk j τ).tsum_eq,gauss]
  apply tsum_congr
  intro v
  unfold param Function.Periodic.qParam index normSqZ
  rw [← Complex.exp_int_mul]
  push_cast
  congr 1
  field_simp
  ring

#print axioms gauss_eta

private def rho (τ : ℂ) := (-ι₀*τ) ^ (1/2:ℂ)

private lemma rho_ne {τ : ℂ} (h : τ ≠ 0) : rho τ ≠ 0 :=
  Complex.cpow_ne_zero_iff.mpr (.inl (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) h))

private lemma root_poisson (k : ℕ) (y : ℂ) {τ : ℂ} (ht : τ ≠ 0) :
    jacobiTheta₂ y (-1/τ)^k =
      rho τ^k * (ex (P * k * τ * y^2) * jacobiTheta₂ (τ*y) τ^k) := by
  have h : jacobiTheta₂ y (-1/τ) = rho τ * ex (P * τ * y^2) * jacobiTheta₂ (τ*y) τ := by
    rw [jacobiTheta₂_functional_equation (τ*y) τ, mul_div_cancel_left₀ _ ht,
      show - (↑Real.pi:ℂ) * ι₀ * (τ*y)^2 / τ = -(P*τ*y^2) by field_simp,
      Complex.exp_neg]
    change _ = rho τ * _ * (1/rho τ * _ * _)
    field_simp [rho_ne ht, Complex.exp_ne_zero]
  rw [h,mul_pow,mul_pow,← Complex.exp_nat_mul,show (k:ℂ)*(P*τ*y^2)=P*k*τ*y^2 by ring,mul_assoc]

private lemma shifted_poisson (a : ℂ) {w : ℂ} (hw : 0 < w.im) :
    HasSum (fun m : ℤ => ex (P*w*((m:ℂ)+a)^2))
      ((rho w)⁻¹ * jacobiTheta₂ a (-1/w)) := by
  have hw' : w ≠ 0 := by intro h; simp [h] at hw
  have h : ex (P*w*a^2) * jacobiTheta₂ (w*a) w = (rho w)⁻¹ * jacobiTheta₂ a (-1/w) := by
    rw [jacobiTheta₂_functional_equation (w*a) w, mul_div_cancel_left₀ _ hw',
      show - (Real.pi : ℂ)*ι₀*(w*a)^2/w = -(P*w*a^2) by field_simp,
      Complex.exp_neg,one_div]
    unfold rho
    rw [← mul_assoc, mul_left_comm, mul_inv_cancel₀ (Complex.exp_ne_zero _), mul_one]
  rw [← h]
  refine ((hasSum_jacobiTheta₂_term (w*a) hw).mul_left _).congr_fun ?_
  intro m
  rw [jacobiTheta₂_term,← Complex.exp_add]
  congr 1
  ring

private lemma im_scale {k : ℕ} (hk : 0 < k) {τ : ℂ} (ht : 0 < τ.im) :
    0 < ((k:ℂ)*τ).im := by
  simpa using mul_pos (show 0 < (k:ℝ) by exact_mod_cast hk) ht

private lemma im_inv {τ : ℂ} (ht : 0 < τ.im) : 0 < (-1/τ).im := by
  have h : τ ≠ 0 := by intro he; simp [he] at ht
  rw [neg_div,one_div,Complex.neg_im,Complex.inv_im,← neg_div,neg_neg]
  exact div_pos ht (Complex.normSq_pos.mpr h)

private lemma residue_sum {k : ℕ} (hk : 0 < k) (j : Fin k) (y : ℂ) {τ : ℂ}
    (ht : 0 < τ.im) :
    HasSum (fun m : ℤ =>
      let n : ℤ := m*k + j.val
      ex (P*k*τ*y^2) * (gauss k n τ * ex (P * (n:ℂ)^2 * τ/k) * wave n (τ*y)))
      (gauss k j.val τ * ((rho (k*τ))⁻¹ * jacobiTheta₂ (j.val/(k:ℂ)+y) (-1/(k*τ)))) := by
  have hn : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  refine ((shifted_poisson _ (im_scale hk ht)).mul_left _).congr_fun ?_
  intro m
  dsimp only
  rw [gauss_period hk, wave, mul_assoc (gauss _ _ _),mul_left_comm _ (gauss _ _ _),
    ← Complex.exp_add, ← Complex.exp_add]
  push_cast
  congr 2
  field_simp
  ring

private lemma invert_grouped {k : ℕ} (hk : 0 < k) (y : ℂ) {τ : ℂ} (ht : 0 < τ.im) :
    jacobiTheta₂ y (-1/τ)^k =
      rho τ^k * ∑ j : Fin k, gauss k j.val τ *
        ((rho (k*τ))⁻¹ * jacobiTheta₂ (j.val/(k:ℂ)+y) (-1/(k*τ))) := by
  have hτ : τ ≠ 0 := by intro h; simp [h] at ht
  let : NeZero k := ⟨hk.ne'⟩
  let e : Fin k × ℤ ≃ ℤ := (Equiv.prodComm _ _).trans (Int.divModEquiv k).symm
  have h := e.hasSum_iff.mpr ((jacobi_power k (τ*y) ht).mul_left (ex (P*k*τ*y^2)))
  have ht' := h.prod_fiberwise (g := fun j : Fin k =>
    gauss k j.val τ * ((rho (k*τ))⁻¹ * jacobiTheta₂ (j.val/(k:ℂ)+y) (-1/(k*τ))))
    (fun j => residue_sum hk j y ht)
  rw [root_poisson k y hτ, ← ht'.tsum_eq,tsum_fintype]

/-- The additive character in the unfolded transformation matrix. -/
def phase (k : ℕ) (n : ℤ) (j : ℕ) : ℂ := wave n (j/(k:ℂ))

private def transformed (k : ℕ) (n : ℤ) (τ : ℂ) : ℂ :=
  rho τ^k * (rho (k*τ))⁻¹ * ∑ j : Fin k, gauss k j.val τ * phase k n j.val

private lemma inverted_expansion {k : ℕ} (hk : 0 < k) (y : ℂ) {τ : ℂ} (ht : 0 < τ.im) :
    HasSum (fun n : ℤ => transformed k n τ * ex (P * (n:ℂ)^2 * (-1/τ)/k) * wave n y)
      (jacobiTheta₂ y (-1/τ)^k) := by
  rw [invert_grouped hk y ht]
  let u := -1 / ((k:ℂ)*τ)
  let z := fun j : Fin k => j.val/(k:ℂ) + y
  have hu : 0 < u.im := im_inv (im_scale hk ht)
  have hs := hasSum_sum (s := (univ : Finset (Fin k)))
    (f := fun j (n : ℤ) => gauss k j.val τ * ((rho (k*τ))⁻¹ * jacobiTheta₂_term n (z j) u))
    (a := fun j : Fin k => gauss k j.val τ * ((rho (k*τ))⁻¹ * jacobiTheta₂ (z j) u))
    (fun j _ => ((hasSum_jacobiTheta₂_term (z j) hu).mul_left _).mul_left _)
  apply (hs.mul_left (rho τ^k)).congr_fun
  intro n
  simp only [transformed,mul_sum,sum_mul]
  apply sum_congr rfl
  intro j _
  have h : jacobiTheta₂_term n (z j) u =
      phase k n j.val * ex (P * (n:ℂ)^2 * (-1/τ)/k) * wave n y := by
    unfold jacobiTheta₂_term z u phase wave
    rw [← Complex.exp_add,← Complex.exp_add]
    congr 1
    ring
  rw [h]
  ring

/-- One-dimensional Poisson summation gives the finite Fourier transformation
of the affine theta functions. The scalar is written with principal powers. -/
theorem gauss_inversion {k : ℕ} (hk : 0 < k) (n : ℤ) {τ : ℂ} (ht : 0 < τ.im) :
    gauss k n (-1/τ) =
      ((-ι₀*τ)^(1/2:ℂ))^k * ((-ι₀*((k:ℂ)*τ))^(1/2:ℂ))⁻¹ *
        ∑ j : Fin k, gauss k j.val τ * phase k n j.val := by
  have a := coefficient (a := fun n : ℤ => gauss k n (-1/τ) * ex (P*(n:ℂ)^2*(-1/τ)/k))
    (f := fun y => jacobiTheta₂ y (-1/τ)^k) (fun y => jacobi_power k y (im_inv ht)) n
  have b := coefficient (a := fun n : ℤ => transformed k n τ * ex (P*(n:ℂ)^2*(-1/τ)/k))
    (f := fun y => jacobiTheta₂ y (-1/τ)^k) (fun y => inverted_expansion hk y ht) n
  exact mul_right_cancel₀ (Complex.exp_ne_zero _) (a.symm.trans b)

#print axioms gauss_inversion

private lemma rho_scale {k : ℕ} (hk : 0 < k) {τ : ℂ} (ht : τ ≠ 0) :
    rho (k*τ) = Complex.sqrt k * rho τ := by
  have h : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have h' := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) ht
  have eq : Complex.log ((k:ℂ)*(-ι₀*τ)) = Complex.log k + Complex.log (-ι₀*τ) := by
    simpa using Complex.log_ofReal_mul (show 0 < (k:ℝ) by exact_mod_cast hk) h'
  unfold rho Complex.sqrt
  rw [mul_left_comm,Complex.cpow_def_of_ne_zero (mul_ne_zero h h'), eq, add_mul,
    Complex.exp_add, Complex.cpow_def_of_ne_zero h, Complex.cpow_def_of_ne_zero h', one_div]

private lemma rho_eq (τ : ℍ) :
    rho τ = (Complex.sqrt ι₀)⁻¹ * Complex.sqrt τ := by
  have hn := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) τ.ne_zero
  have hl : Complex.log (-ι₀*τ) = Complex.log (-ι₀) + Complex.log τ := by
    apply (Complex.log_mul_eq_add_log_iff (neg_ne_zero.mpr Complex.I_ne_zero) τ.ne_zero).mpr
    rw [Set.mem_Ioc, Complex.arg_neg_I]
    have h := Complex.arg_nonneg_iff.mpr τ.im_pos.le
    have h' := Complex.arg_le_pi τ
    constructor <;> linarith [Real.pi_pos]
  unfold rho Complex.sqrt
  rw [Complex.cpow_def_of_ne_zero hn,hl,Complex.log_neg_I,
    Complex.cpow_def_of_ne_zero Complex.I_ne_zero,Complex.log_I,
    Complex.cpow_def_of_ne_zero τ.ne_zero,← Complex.exp_neg,← Complex.exp_add]
  congr 1
  ring

private lemma eta_inversion (τ : ℍ) :
    ModularForm.eta (ModularGroup.S • τ : ℍ) = rho τ * ModularForm.eta τ := by
  have h := ModularForm.eta_comp_eq_csqrt_I_inv τ.2
  rw [modular_S_smul,rho_eq,mul_assoc]
  simpa [neg_div] using h

/-- Inversion law for the exact partition generating functions, for every k > 0.
The square root on the left is the principal lift of the weight −1/2 slash. -/
theorem normalized_S {k : ℕ} (hk : 0 < k) (j : ℕ) (τ : ℍ) :
    Complex.sqrt τ * normalized k j (ModularGroup.S • τ) =
      Complex.sqrt ι₀ * (Complex.sqrt k)⁻¹ *
        ∑ i : Fin k, normalized k i.val τ * phase k j i.val := by
  have hs : ((ModularGroup.S • τ : ℍ) : ℂ) = -1/(τ:ℂ) := by
    rw [modular_S_smul]
    simp [neg_div]
  have h : gauss k j (ModularGroup.S • τ : ℍ) =
      (rho τ)^k * (rho (k*(τ:ℂ)))⁻¹ *
        ∑ i : Fin k, gauss k i.val τ * phase k j i.val := by
    rw [hs]
    exact gauss_inversion hk _ τ.im_pos
  rw [gauss_eta hk,eta_inversion,rho_scale hk τ.ne_zero] at h
  have hsum : (∑ i : Fin k, gauss k i.val τ * phase k j i.val) =
      ModularForm.eta τ ^ k * ∑ i : Fin k, normalized k i.val τ * phase k j i.val := by
    simp only [gauss_eta hk,mul_assoc,mul_sum]
  rw [hsum,mul_pow] at h
  have hn := ModularForm.eta_ne_zero τ.2
  have hr := rho_ne τ.ne_zero
  have hi : Complex.sqrt ι₀ ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (.inl Complex.I_ne_zero)
  have hq : Complex.sqrt k ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (.inl (by exact_mod_cast hk.ne'))
  have hh : rho τ * normalized k j (ModularGroup.S • τ) =
      (Complex.sqrt k)⁻¹ * ∑ i : Fin k, normalized k i.val τ * phase k j i.val := by
    field_simp at h ⊢
    exact h
  calc
    _ = Complex.sqrt ι₀ * (rho τ * normalized k j (ModularGroup.S • τ)) := by
      rw [rho_eq,← mul_assoc,← mul_assoc,mul_inv_cancel₀ hi,one_mul]
    _ = _ := by rw [hh,mul_assoc]

#print axioms normalized_S

/-- The translation generator acts diagonally with the exact Laurent shift. -/
theorem normalized_T (k j : ℕ) (τ : ℍ) :
    normalized k j (ModularGroup.T • τ) =
      qp (24*(k:ℝ)) 1 ^ start k j * normalized k j τ := by
  have hT : ((ModularGroup.T • τ : ℍ) : ℂ) = 1 + (τ:ℂ) := by
    rw [modular_T_smul]
    simp [add_comm]
  have add (h : ℝ) : qp h (1+(τ:ℂ)) = qp h 1 * qp h τ := by
    unfold Function.Periodic.qParam
    rw [← Complex.exp_add]
    congr 1
    ring
  have h1 : qp 1 1 = 1 := by
    simp [Function.Periodic.qParam,Complex.exp_two_pi_mul_I]
  rw [normalized,normalized,param,param,hT,add,add,h1,one_mul,mul_zpow,mul_assoc]

#print axioms normalized_T

private def negPlane (k : ℕ) (j : ℤ) : Plane k j ≃ Plane k (-j) where
  toFun v := ⟨fun i => -v.val i, by rw [sum_neg_distrib,v.property]⟩
  invFun v := ⟨fun i => -v.val i, by rw [sum_neg_distrib,v.property,neg_neg]⟩
  left_inv v := by ext i; exact neg_neg _
  right_inv v := by ext i; exact neg_neg _

private lemma gauss_neg (k : ℕ) (j : ℤ) (τ : ℂ) : gauss k (-j) τ = gauss k j τ := by
  unfold gauss
  rw [← (negPlane k j).tsum_eq]
  apply tsum_congr
  intro v
  simp [normSqZ,negPlane]

theorem normalized_reflect {k j : ℕ} (hk : 0 < k) (hj : j ≤ k) (τ : ℍ) :
    normalized k (k-j) τ = normalized k j τ := by
  apply mul_left_cancel₀ (pow_ne_zero k (ModularForm.eta_ne_zero τ.2))
  rw [← gauss_eta hk,← gauss_eta hk,Int.natCast_sub hj,
    show (k:ℤ)-j = 1*k + - (j:ℤ) by ring, gauss_period hk,gauss_neg]

#print axioms normalized_reflect

/-- Fold residues b and k − b into the original range 0 ≤ 2i ≤ k.
A fixed point of the reflection occurs just once. -/
def folded (k j i : ℕ) : ℂ :=
  ∑ b : Fin k, if min b.val (k-b.val) = i then phase k j b.val else 0

theorem folded_first {k : ℕ} (hk : 0 < k) (j : ℕ) : folded k j 0 = 1 := by
  rw [folded, sum_eq_single (⟨0,hk⟩ : Fin k)]
  · simp [phase,wave]
  · intro b _ hb
    have h : b.val ≠ 0 := fun e => hb (Fin.ext e)
    rw [if_neg (by omega)]
  · simp

#print axioms folded_first

/-- Inversion in precisely the rows used by the transformed coefficient obstruction. -/
theorem folded_S {k : ℕ} (hk : 0 < k) (j : ℕ) (τ : ℍ) :
    Complex.sqrt τ * normalized k j (ModularGroup.S • τ) =
      Complex.sqrt ι₀ * (Complex.sqrt k)⁻¹ *
        ∑ i ∈ range (k/2+1), folded k j i * normalized k i τ := by
  rw [normalized_S hk]
  congr 1
  simp only [folded,sum_mul]
  rw [sum_comm (s := range _) (t := univ)]
  refine sum_congr rfl ?_
  intro b _
  have h : min b.val (k-b.val) ∈ range (k/2+1) := mem_range.mpr (by omega)
  rw [sum_eq_single_of_mem _ h]
  · rw [if_pos rfl,mul_comm]
    rcases min_choice b.val (k-b.val) with e|e
    · rw [e]
    · rw [e,normalized_reflect hk b.isLt.le]
  · intro i _ hi
    rw [if_neg (Ne.symm hi),zero_mul]

#print axioms folded_S

end Theta
end

/-! The next block is the parent's finite arithmetic from Reduction.lean.
It is copied to keep this check self-contained in the prebuilt environment.
The new application below identifies its row with an actual cusp expansion. -/

def step (p d : ℕ) : ℕ :=
  if p = 11 ∧ d = 5 then 3
  else if (p = 5 ∧ d = 2) ∨ (p = 7 ∧ d = 4) then 2 else 1

private theorem cp_zero (k i : ℕ) : cp k i 0 = k.choose i := by
  simp [cp, layer]

private theorem cp_one (k : ℕ) : cp k 0 1 = k^2 := by
  norm_num [cp, layer, sum_range_succ, show (2 : ℤ).toNat = 2 from rfl,
    show (3 : ℤ).toNat = 3 from rfl]
  ring

private theorem cp_two (k : ℕ) : cp k 0 2 = 2*k^2 + k.choose 2 ^ 2 := by
  norm_num [cp, layer, sum_range_succ, show (2 : ℤ).toNat = 2 from rfl,
    show (3 : ℤ).toNat = 3 from rfl]
  ring

set_option maxHeartbeats 1500000 in
private theorem cp_three (k : ℕ) :
    cp k 0 3 = 3*k^2 + 2*k^2*k.choose 2 + k.choose 3 ^ 2 := by
  norm_num [cp, layer, sum_range_succ, show (2 : ℤ).toNat = 2 from rfl,
    show (3 : ℤ).toNat = 3 from rfl]
  ring


private theorem lucas_small {p k t : ℕ} [Fact p.Prime] (ht : t < p) :
    k.choose t ≡ (k % p).choose t [MOD p] := by
  simpa only [Nat.mod_eq_of_lt ht, Nat.div_eq_of_lt ht, Nat.choose_zero_right, mul_one]
    using (Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := k) (k := t) (p := p))

private theorem cp_reduce {p k t : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (ht : t ≤ 3) :
    cp k 0 t ≡ cp (k%p) 0 t [MOD p] := by
  have h := (Nat.mod_modEq k p).symm
  have h₂ := lucas_small (k := k) (p := p) (t := 2) (by omega)
  have h₃ := lucas_small (k := k) (p := p) (t := 3) (by omega)
  interval_cases t
  · rw [cp_zero, cp_zero, Nat.choose_zero_right, Nat.choose_zero_right]
  · rw [cp_one, cp_one]
    exact h.pow 2
  · rw [cp_two, cp_two]
    exact ((h.pow 2).mul_left 2).add (h₂.pow 2)
  · rw [cp_three, cp_three]
    exact (((h.pow 2).mul_left 3).add (((h.pow 2).mul_left 2).mul h₂)).add (h₃.pow 2)


private theorem min_p {p k : ℕ} (e : Eligible p k) : 5 ≤ p := by
  unfold Eligible at e
  omega

private theorem eligible_prime {p k : ℕ} (e : Eligible p k) : p.Prime := by
  rcases e with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide

private theorem step_le (p d : ℕ) : step p d ≤ 3 := by
  unfold step
  split_ifs <;> decide

private theorem cp_edge_nonzero {p k t : ℕ} (e : Eligible p k)
    (ht : t = 0 ∨ t = step p (k%p)) : ¬ p ∣ cp k 0 t := by
  have : Fact p.Prime := ⟨eligible_prime e⟩
  have bound : t ≤ 3 := ht.elim (by rintro rfl; decide) (by rintro rfl; exact step_le _ _)
  rw [(cp_reduce (k := k) (min_p e) bound).dvd_iff (dvd_refl p)]
  rcases ht with rfl | rfl
  · rw [cp_zero, Nat.choose_zero_right]
    exact (eligible_prime e).not_dvd_one
  rcases e with ⟨rfl,h|h⟩ | ⟨rfl,h|h|h⟩ | ⟨rfl,h|h|h⟩ <;>
    rw [h] <;> norm_num [step, cp_one, cp_two, cp_three, Nat.choose]

/-- Original exponent after multiplying by Q^(k^2), where Q = q^(1/(24k)). -/
def pos (k i n : ℕ) := 12*i*(k-i)+24*k*n

/-- Remove the common shift in characteristic p. -/
def residue (p k r : ℕ) := (r + (p-1)*k^2)%p

private theorem cover {p k : ℕ} (e : Eligible p k) (a : ℕ) (ha : a < p) (hna : a ≠ 0) :
    ∃ t u : ℕ, (t = 0 ∨ t = step p (k%p)) ∧ u < p ∧ u ≠ 0 ∧
      residue p k (24*k*t) = (a*u^2)%p := by
  have tab : ∀ b : Fin p, b.val ≠ 0 →
      ∃ v : Fin p, v.val ≠ 0 ∧
       (residue p (k%p) 0 = (b.val*v.val^2)%p ∨
        residue p (k%p) (24*(k%p)*step p (k%p)) = (b.val*v.val^2)%p) := by
    rcases e with ⟨rfl,h|h⟩ | ⟨rfl,h|h|h⟩ | ⟨rfl,h|h|h⟩ <;> rw [h] <;> decide
  have red : ∀ t, residue p k (24*k*t) = residue p (k%p) (24*(k%p)*t) := by
    intro t
    have h := (Nat.mod_modEq k p).symm
    exact ((h.mul_left 24).mul_right t).add ((h.pow 2).mul_left (p-1))
  obtain ⟨v,hv,hv'⟩ := tab ⟨a,ha⟩ hna
  rcases hv' with h|h
  · exact ⟨0,v.val,Or.inl rfl,v.isLt,hv,by rw [red, mul_zero]; exact h⟩
  · exact ⟨step p (k%p),v.val,Or.inr rfl,v.isLt,hv,by rw [red]; exact h⟩

set_option maxHeartbeats 600000 in
private theorem possible {k i h : ℕ} (hk : 0 < k) (hi : 0 < i) (hi' : 2*i ≤ k)
    (hh : h ≤ 3) (he : i*(k-i) = 2*k*h) :
    (k=9 ∧ i=3 ∧ h=1) ∨ (k=8 ∧ i=4 ∧ h=1) ∨
    (k=25 ∧ i=5 ∧ h=2) ∨ (k=18 ∧ i=6 ∧ h=2) ∨ (k=16 ∧ i=8 ∧ h=2) ∨
    (k=49 ∧ i=7 ∧ h=3) ∨ (k=32 ∧ i=8 ∧ h=3) ∨ (k=27 ∧ i=9 ∧ h=3) ∨
    (k=25 ∧ i=10 ∧ h=3) ∨ (k=24 ∧ i=12 ∧ h=3) := by
  have eq : i*k = i*i + 2*k*h := by
    rw [Nat.mul_sub, Nat.sub_eq_iff_eq_add (Nat.mul_le_mul_left i (by omega))] at he
    omega
  have hl : 2*h < i := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le k)
    nlinarith
  have hu : i ≤ 4*h := by
    apply le_of_mul_le_mul_right _ hk
    nlinarith [Nat.mul_le_mul_left i hi']
  have hp : 1 ≤ h := by omega
  interval_cases h <;> interval_cases i <;> norm_num at eq ⊢ <;> omega


set_option maxHeartbeats 900000 in
private theorem collision {p k i n t : ℕ} (e : Eligible p k) (hk : 0 < k)
    (hi : 0 < i) (hi' : 2*i ≤ k) (ht : t = 0 ∨ t = step p (k%p))
    (hit : pos k i n = 24*k*t) : p ∣ cp k i n := by
  have hnt : n ≤ t := by
    apply le_of_mul_le_mul_left _ (show 0 < 24*k by omega)
    unfold pos at hit
    omega
  have ht3 : t ≤ 3 := ht.elim (by rintro rfl; decide) (by rintro rfl; exact step_le _ _)
  have hz : i*(k-i) = 2*k*(t-n) := by
    unfold pos at hit
    rw [Nat.mul_sub (2*k) t n, Nat.eq_sub_of_add_eq (show i*(k-i)+2*k*n=2*k*t by nlinarith)]
  have opts := possible hk hi hi' (show t-n ≤ 3 by omega) hz
  have alt : (n=0 ∧ k % p < i ∧ i < p) ∨ (p=11 ∧ k=16 ∧ i=8 ∧ n=1) := by
    rcases e with ⟨rfl,hd⟩ | ⟨rfl,hd⟩ | ⟨rfl,hd⟩ <;>
      simp [step] at ht <;> split_ifs at ht <;> omega
  rcases alt with ⟨rfl,lo,up⟩|⟨rfl,rfl,rfl,rfl⟩
  · have : Fact p.Prime := ⟨eligible_prime e⟩
    rw [cp_zero, (lucas_small (k := k) up).dvd_iff (dvd_refl p), Nat.choose_eq_zero_of_lt lo]
    exact dvd_zero p
  · norm_num [cp, layer, sum_range_succ, show (7 : ℤ).toNat = 7 from rfl,
      show (9 : ℤ).toNat = 9 from rfl, Nat.choose_eq_factorial_div_factorial (show 7 ≤ 16 by decide),
      Nat.choose_eq_factorial_div_factorial (show 9 ≤ 16 by decide), Nat.factorial]


section Series

variable (F : Type*) [Field F]

/-- The Q-expansion Q^(k^2) f_i, with its pole removed. -/
noncomputable def component (k i : ℕ) : PowerSeries F :=
  PowerSeries.mk fun r =>
    if 12*i*(k-i) ≤ r ∧ 24*k ∣ r - 12*i*(k-i)
    then (cp k i ((r-12*i*(k-i))/(24*k)) : F)
    else 0

variable {F}

noncomputable def row (k : ℕ) (s : ℕ → F) : PowerSeries F :=
  ∑ i ∈ range (k/2+1), s i • component F k i

private theorem support {p k i r : ℕ} [CharP F p]
    (h : PowerSeries.coeff r (component F k i) ≠ 0) :
    ∃ n, pos k i n = r ∧ ¬p ∣ cp k i n := by
  rw [component, PowerSeries.coeff_mk] at h
  split at h
  next h' =>
    refine ⟨(r-12*i*(k-i))/(24*k), ?_, ?_⟩
    · unfold pos
      rw [Nat.mul_div_cancel' h'.2, Nat.add_sub_of_le h'.1]
    · exact mt (CharP.cast_eq_zero_iff F p _).mpr h
  next => exact (h rfl).elim

private theorem edge_coefficient {p k t : ℕ} [CharP F p] (e : Eligible p k)
    (hk : 0 < k) (s : ℕ → F) (ht : t = 0 ∨ t = step p (k%p)) :
    PowerSeries.coeff (24*k*t) (row k s) = s 0 * (cp k 0 t : F) := by
  rw [row, map_sum, sum_eq_single 0]
  · rw [PowerSeries.coeff_smul, smul_eq_mul, component, PowerSeries.coeff_mk]
    simp [Nat.mul_div_cancel_left t (show 0 < 24*k by omega)]
  · intro i hi hpos
    rw [mem_range] at hi
    rw [PowerSeries.coeff_smul]
    suffices PowerSeries.coeff (24*k*t) (component F k i) = 0 by rw [this, smul_zero]
    by_contra h
    obtain ⟨n,hit,hn⟩ := support (p := p) h
    exact hn (collision e hk (by omega) (by omega) ht hit)
  · simp

/-- Every weighted sum whose first scalar survives reduction has support in both
nonzero square classes. The field and the other weights are unrestricted. -/
theorem cusp_square_support {p k : ℕ} [CharP F p] (e : Eligible p k) (hk : 0 < k)
    (s : ℕ → F) (hs : s 0 ≠ 0) {a : ℕ} (ha : a < p) (hna : a ≠ 0) :
    ∃ t u : ℕ, t ≤ 3 ∧ u < p ∧ u ≠ 0 ∧ residue p k (24*k*t) = (a*u^2)%p ∧
      PowerSeries.coeff (24*k*t) (row k s) ≠ 0 := by
  obtain ⟨t,u,ht,hu,hnu,h⟩ := cover e a ha hna
  have bound : t ≤ 3 := ht.elim (by rintro rfl; decide) (by rintro rfl; exact step_le _ _)
  refine ⟨t,u,bound,hu,hnu,h,?_⟩
  rw [edge_coefficient e hk s ht]
  exact mul_ne_zero hs (mt (CharP.cast_eq_zero_iff F p _).mp (cp_edge_nonzero e ht))

#print axioms cusp_square_support

end Series

noncomputable section
namespace Theta
open UpperHalfPlane
local notation "qp" => Function.Periodic.qParam

/-- Algebraic integers embedded in the complex numbers. -/
abbrev Integers := integralClosure ℤ ℂ

theorem phase_order {k : ℕ} (hk : 0 < k) (n : ℤ) (i : ℕ) :
    phase k n i ^ k = 1 := by
  have h : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  unfold phase wave
  rw [← Complex.exp_nat_mul,← Complex.exp_int_mul_two_pi_mul_I (n*i)]
  congr 1
  push_cast
  field_simp

#print axioms phase_order

private lemma weight_integral {k : ℕ} (hk : 0 < k) (j i : ℕ) :
    IsIntegral ℤ (folded k j i) := by
  apply IsIntegral.sum
  intro b _
  split
  · apply IsIntegral.of_pow hk
    rw [phase_order hk]
    exact isIntegral_one
  · exact isIntegral_zero

/-- Clearing the common S scalar leaves these integral weights. -/
def weight {k : ℕ} (hk : 0 < k) (j i : ℕ) : Integers :=
  ⟨folded k j i, weight_integral hk j i⟩

/-- Coefficient of a shifted row with its common pole removed. -/
def atIndex (k i r : ℕ) : ℕ :=
  if 12*i*(k-i) ≤ r ∧ 24*k ∣ r - 12*i*(k-i)
  then cp k i ((r-12*i*(k-i))/(24*k)) else 0

/-- Integral coefficients of the scaled S transform. -/
def cuspCoeff {k : ℕ} (hk : 0 < k) (j r : ℕ) : Integers :=
  ∑ i ∈ range (k/2+1), weight hk j i * (atIndex k i r : Integers)

private lemma coeff_under {k : ℕ} (hk : 0 < k) (j r : ℕ)
    {F : Type*} [Field F] (red : Integers →+* F) :
    red (cuspCoeff hk j r) = PowerSeries.coeff r (row k (fun i => red (weight hk j i))) := by
  rw [cuspCoeff,row,map_sum,map_sum]
  refine sum_congr rfl ?_
  intro i _
  rw [map_mul,map_natCast,PowerSeries.coeff_smul,smul_eq_mul,component,
    PowerSeries.coeff_mk,atIndex]
  split <;> simp

/-- Every rational prime has a residue field for the displayed integral coefficients. -/
theorem reduction_exists {p : ℕ} (hp : p.Prime) :
    ∃ M : Ideal Integers, M.IsMaximal ∧ CharP (Integers ⧸ M) p := by
  have hp' := Nat.prime_iff_prime_int.mp hp
  have hI : (Ideal.span {(p:ℤ)}).IsMaximal :=
    (Ideal.irreducible_iff_isMaximal_span_singleton hp'.ne_zero).mp hp'.irreducible
  obtain ⟨M,hm,he⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral
    (S := Integers) (Ideal.span {(p:ℤ)}) (by
      rw [(RingHom.injective_iff_ker_eq_bot _).mp
        (show Function.Injective (algebraMap ℤ Integers) from FaithfulSMul.algebraMap_injective _ _)]
      exact bot_le)
  refine ⟨M,hm,(CharP.charP_iff_prime_eq_zero hp).mpr ?_⟩
  rw [← map_natCast (Ideal.Quotient.mk M), Ideal.Quotient.eq_zero_iff_mem,
    ← map_natCast (algebraMap ℤ Integers)]
  change (p:ℤ) ∈ M.comap (algebraMap ℤ Integers)
  rw [he]
  exact Ideal.subset_span (Set.mem_singleton _)

#print axioms reduction_exists

/-- The obstruction in every residue field, for every eligible pair and row. -/
theorem actual_support {p k : ℕ} (e : Eligible p k) (hk : 0 < k) (j : ℕ)
    {F : Type*} [Field F] [CharP F p] (red : Integers →+* F)
    {a : ℕ} (ha : a < p) (hna : a ≠ 0) :
    ∃ t u : ℕ, t ≤ 3 ∧ u < p ∧ u ≠ 0 ∧ residue p k (24*k*t) = (a*u^2)%p ∧
      red (cuspCoeff hk j (24*k*t)) ≠ 0 := by
  have h : weight hk j 0 = 1 := Subtype.ext (folded_first hk j)
  simp only [coeff_under]
  exact cusp_square_support e hk (fun i => red (weight hk j i)) (by rw [h,map_one]; exact one_ne_zero)
    ha hna

#print axioms actual_support

private lemma atIndex_sum {k i : ℕ} (hk : 0 < k) (hi : i ≤ k) (τ : ℍ) :
    HasSum (fun r : ℕ => (atIndex k i r : ℂ) * param k τ^r)
      (param k τ^(k^2) * normalized k i τ) := by
  have hp : 0 < 24*k := by omega
  have hin : Function.Injective (pos k i) := by
    intro a b hab
    exact Nat.eq_of_mul_eq_mul_left hp (Nat.add_left_cancel hab)
  rw [← hin.hasSum_iff]
  · refine ((normalized_hasSum hk i τ).mul_left _).congr_fun ?_
    intro n
    have h : atIndex k i (pos k i n) = cp k i n := by
      simp [pos,atIndex,Nat.mul_div_cancel_left n hp]
    have he : ((pos k i n):ℤ) = ↑(k^2:ℕ) + (start k i + 24*k*(n:ℤ)) := by
      unfold start pos
      push_cast [Nat.cast_sub hi]
      ring
    have hu : param k τ ≠ 0 := Function.Periodic.qParam_ne_zero _
    rw [Function.comp_apply,h,← zpow_natCast,he,zpow_add₀ hu,zpow_natCast]
    ring
  · intro r hr
    rw [atIndex]
    split
    · next h =>
      exact False.elim (hr ⟨(r-12*i*(k-i))/(24*k), by
        rw [pos,Nat.mul_div_cancel' h.2,Nat.add_sub_of_le h.1]⟩)
    · rw [Nat.cast_zero,zero_mul]

/-- The actual S translate after removing the common pole and common scalar. -/
def scaledS (k j : ℕ) (τ : ℍ) : ℂ :=
  param k τ^(k^2) * (Complex.sqrt k * (Complex.sqrt Complex.I)⁻¹) *
    (Complex.sqrt τ * normalized k j (ModularGroup.S • τ))

/-- The algebraic integer coefficients and complex transformation are connected
by this convergent expansion on the whole upper half-plane. -/
theorem cusp_hasSum {k : ℕ} (hk : 0 < k) (j : ℕ) (τ : ℍ) :
    HasSum (fun r : ℕ => (cuspCoeff hk j r : ℂ)*param k τ^r) (scaledS k j τ) := by
  have hq : Complex.sqrt k ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (.inl (by exact_mod_cast hk.ne'))
  have hi : Complex.sqrt Complex.I ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (.inl Complex.I_ne_zero)
  have e : scaledS k j τ = ∑ i ∈ range (k/2+1),
      folded k j i * (param k τ^(k^2)*normalized k i τ) := by
    rw [scaledS,folded_S hk]
    have c : Complex.sqrt k * (Complex.sqrt Complex.I)⁻¹ *
        (Complex.sqrt Complex.I * (Complex.sqrt k)⁻¹) = 1 := by field_simp
    rw [mul_assoc,← mul_assoc _ (Complex.sqrt Complex.I * _),c,one_mul,mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  rw [e]
  have hs := hasSum_sum (s := range (k/2+1))
    (f := fun i r => folded k j i * ((atIndex k i r : ℂ)*param k τ^r))
    (a := fun i => folded k j i * (param k τ^(k^2)*normalized k i τ))
    (fun i h => (atIndex_sum hk (show i ≤ k by rw [mem_range] at h; omega) τ).mul_left _)
  apply hs.congr_fun
  intro r
  let emb : Integers →+* ℂ := (integralClosure ℤ ℂ).val.toRingHom
  change emb (cuspCoeff hk j r) * _ = _
  rw [cuspCoeff,map_sum,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [map_mul,map_natCast,mul_assoc]
  rfl

#print axioms cusp_hasSum

/-- A single finite witness survives *every* reduction above p for the actual cusp series. -/
theorem survives {p k : ℕ} (e : Eligible p k) (hk : 0 < k) (j : ℕ)
    {a : ℕ} (ha : a < p) (hna : a ≠ 0) :
    ∃ t u : ℕ, t ≤ 3 ∧ u < p ∧ u ≠ 0 ∧ residue p k (24*k*t) = (a*u^2)%p ∧
      ∀ M : Ideal Integers, M.IsMaximal → CharP (Integers ⧸ M) p →
        cuspCoeff hk j (24*k*t) ∉ M := by
  obtain ⟨t,u,ht,hu,hnu,h⟩ := cover e a ha hna
  refine ⟨t,u,ht.elim (by rintro rfl; decide) (by rintro rfl; exact step_le _ _),hu,hnu,h,?_⟩
  intro M hm hc
  let : Field (Integers ⧸ M) := Ideal.Quotient.field M
  have hw : weight hk j 0 = 1 := Subtype.ext (folded_first hk j)
  rw [← Ideal.Quotient.eq_zero_iff_mem,coeff_under,edge_coefficient e hk _ ht,hw,map_one,one_mul]
  exact mt (CharP.cast_eq_zero_iff (Integers ⧸ M) p _).mp (cp_edge_nonzero e ht)

#print axioms survives

/-- The generating series is holomorphic throughout the open unit disk. -/
theorem value_differentiable {q : ℂ} (hq : ‖q‖ < 1) (k j : ℕ) :
    DifferentiableAt ℂ (value k j) q := by
  obtain ⟨r,hr,hlt⟩ := exists_between hq
  have hp := (norm_nonneg q).trans_lt hr
  have hrc : ‖(r:ℂ)‖ = r := by simp [abs_of_pos hp]
  have h := (cp_summable (q := (r:ℂ)) (by rwa [hrc]) k j).norm
  have hd : DifferentiableOn ℂ (value k j) (Metric.ball (0:ℂ) r) := by
    apply Complex.differentiableOn_tsum_of_summable_norm
      (F := fun n (w : ℂ) => (cp k j n : ℂ)*w^n) h (fun _ => by fun_prop) Metric.isOpen_ball
    intro i w hw
    simp only [norm_mul,norm_pow,hrc]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (le_of_lt (by simpa [Metric.mem_ball] using hw)) _) (norm_nonneg _)
  exact hd.differentiableAt (Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball] using hr))

#print axioms value_differentiable

open scoped Manifold in
/-- The normalized coefficient functions are holomorphic on the upper half-plane. -/
theorem normalized_holomorphic (k j : ℕ) : MDiff (normalized k j) := by
  intro τ
  have hq : ‖qp 1 τ‖ < 1 := by simpa using norm_qParam_lt_one 1 τ
  have e : DifferentiableAt ℂ
      (fun z : ℂ => qp (24*(k:ℝ)) z ^ start k j * value k j (qp 1 z)) (τ:ℂ) := by
    refine DifferentiableAt.mul ?_ ((value_differentiable hq k j).comp (τ:ℂ) (by fun_prop))
    exact DifferentiableAt.zpow (by fun_prop) (Or.inl (Function.Periodic.qParam_ne_zero _))
  exact e.mdifferentiableAt.comp τ (UpperHalfPlane.mdifferentiable_coe τ)

#print axioms normalized_holomorphic

/- Original residue arithmetic of Reduction.lean, used here only to name the target class. -/
private theorem canonical_iff {p k j δ : ℕ} (hp : 0 < p) (hj : 2*j ≤ k) :
    Canonical p k j δ ↔ residue p k (pos k j δ) = 0 := by
  have he : 12*j*(k-j) + 3*(k-2*j)^2 = 3*k^2 := by
    have hj' : j ≤ k := by omega
    zify [hj,hj']
    ring
  have hm : pos k j δ + (p-1)*k^2 + 3*(k-2*j)^2 ≡ 24*k*δ + 2*k^2 [MOD p] := by
    have hm' : pos k j δ + (p-1)*k^2 + 3*(k-2*j)^2 =
        24*k*δ + 2*k^2 + p*k^2 := by
      unfold pos
      have h1 := Nat.sub_add_cancel (show 1 ≤ p by omega)
      nlinarith [congrArg (fun a : ℕ => a*k^2) h1]
    rw [hm']
    exact Nat.add_mul_mod_self_left (24*k*δ+2*k^2) p (k^2)
  unfold Canonical residue
  constructor
  · intro h
    have hh := hm.trans h
    have hzero := Nat.ModEq.add_right_cancel' (3*(k-2*j)^2)
      (show pos k j δ + (p-1)*k^2 + 3*(k-2*j)^2 ≡ 0 + 3*(k-2*j)^2 [MOD p] by
        rw [zero_add]; exact hh)
    exact Eq.trans hzero (Nat.zero_mod p)
  · intro h
    have h0 : pos k j δ + (p-1)*k^2 ≡ 0 [MOD p] := by
      unfold Nat.ModEq
      rw [h, Nat.zero_mod]
    exact hm.symm.trans (by simpa using h0.add_right (3*(k-2*j)^2))


/-- For each noncanonical δ, a member of its square orbit occurs in the actual
scaled S expansion, with the same witness at every prime above p.
This statement concerns the other cusp. -/
theorem noncanonical_cusp_witness {p k j : ℕ} (e : Eligible p k) (hk : 0 < k)
    (hj : 2*j ≤ k) (δ : Fin p) (hn : ¬ Canonical p k j δ.val) :
    ∃ t u : ℕ, t ≤ 3 ∧ u < p ∧ u ≠ 0 ∧
      residue p k (24*k*t) = (residue p k (pos k j δ.val)*u^2)%p ∧
      (∃ M : Ideal Integers, M.IsMaximal ∧ CharP (Integers ⧸ M) p) ∧
      (∀ M : Ideal Integers, M.IsMaximal → CharP (Integers ⧸ M) p →
        cuspCoeff hk j (24*k*t) ∉ M) ∧
      ∀ τ : ℍ, HasSum (fun r : ℕ => (cuspCoeff hk j r : ℂ)*param k τ^r) (scaledS k j τ) := by
  have hp := (eligible_prime e).pos
  obtain ⟨t,u,ht,hu,hu',he,hM⟩ := survives e hk j
    (a := residue p k (pos k j δ.val)) (Nat.mod_lt _ hp) (mt (canonical_iff hp hj).mpr hn)
  exact ⟨t,u,ht,hu,hu',he,reduction_exists (eligible_prime e),hM,cusp_hasSum hk j⟩

#print axioms noncanonical_cusp_witness

end Theta
end
end Chen43

/-! The level component starts here. The preceding realization is verbatim. -/

/-! The two finite matrices and their exponents. -/

open Finset UpperHalfPlane
open scoped MatrixGroups ModularGroup
open ModularGroup
noncomputable section
namespace Chen43.Theta.Level
variable {k : ℕ} [NeZero k]

abbrev Rows (k : ℕ) := Matrix (ZMod k) (ZMod k) ℂ

def root (k : ℕ) := Complex.exp (2 * Real.pi * Complex.I / (↑(24*k : ℕ) : ℂ))
def E (k : ℕ) (n : ℤ) := root k ^ n

private lemma primitive : IsPrimitiveRoot (root k) (24*k) :=
  Complex.isPrimitiveRoot_exp _ (NeZero.ne _)

private lemma neE (k : ℕ) (z : ℤ) : E k z ≠ 0 :=
  zpow_ne_zero z (Complex.exp_ne_zero _)

private lemma addE (k : ℕ) (a b : ℤ) : E k (a+b) = E k a * E k b :=
  zpow_add₀ (Complex.exp_ne_zero _) _ _

private lemma powE (k : ℕ) [NeZero k] (n : ℤ) : E k n ^ (24*k) = 1 := by
  unfold E
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, primitive.zpow_eq_one, one_zpow]

private lemma eqE {u v : ℤ} (t : ℤ) (ht : u = v + 24*(k:ℤ)*t) :
    E k u = E k v := by
  rw [ht, addE, show E k (24*(k:ℤ)*t) = 1 from
    (primitive.zpow_eq_one_iff_dvd _).mpr ⟨t, by push_cast; rfl⟩, mul_one]

def chi (x : ZMod k) : ℂ := E k (24*x.val)

private lemma chi_int (n : ℤ) : chi (n : ZMod k) = E k (24*n) := by
  have h : (n : ZMod k) = (((n : ZMod k).val : ℤ) : ZMod k) := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  obtain ⟨u,hu⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub ..).mp h
  unfold chi
  apply eqE u
  linear_combination 24 * hu

private lemma chi_add (u v : ZMod k) : chi (u+v) = chi u * chi v := by
  obtain ⟨x,rfl⟩ := ZMod.intCast_surjective u
  obtain ⟨y,rfl⟩ := ZMod.intCast_surjective v
  rw [← Int.cast_add, chi_int, chi_int, chi_int, mul_add, addE]

private lemma chi_one (x : ZMod k) : chi x = 1 ↔ x = 0 := by
  obtain ⟨n,rfl⟩ := ZMod.intCast_surjective x
  rw [chi_int, E, primitive.zpow_eq_one_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  exact mul_dvd_mul_iff_left (by norm_num : (24:ℤ) ≠ 0)

private lemma sep {x y : ZMod k} (h : chi x = chi y) : x = y := by
  have h' := chi_add (x-y) y
  rw [sub_add_cancel,h] at h'
  exact sub_eq_zero.mp ((chi_one _).mp (mul_right_cancel₀ (neE k (24*y.val))
    (show chi (x-y)*chi y = 1*chi y by rw [one_mul,h'.symm])))

private lemma orthogonal (x : ZMod k) :
    (∑ b : ZMod k, chi (x*b)) = if x = 0 then (k:ℂ) else 0 := by
  by_cases h : x = 0
  · simp [h, (chi_one (0 : ZMod k)).mpr rfl, ZMod.card]
  rw [if_neg h]
  have hs := Equiv.sum_comp (Equiv.addRight (1 : ZMod k)) (fun b => chi (x*b))
  simp only [Equiv.coe_addRight, mul_add, mul_one, chi_add, ← sum_mul] at hs
  exact (mul_eq_zero.mp (by rw [mul_sub,mul_one,hs,sub_self] :
    (∑ b : ZMod k, chi (x*b)) * (chi x - 1) = 0)).resolve_right
      (sub_ne_zero.mpr (mt (chi_one _).mp h))

def diagonalFactor (j : ZMod k) := E k (start k j.val)

private lemma diag_int (n : ℤ) :
    diagonalFactor (n : ZMod k) = E k (-(k:ℤ)^2 + 12*n*((k:ℤ)-n)) := by
  have h : (n : ZMod k) = (((n : ZMod k).val : ℤ) : ZMod k) := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  obtain ⟨t,ht⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub ..).mp h
  obtain ⟨s,hs⟩ := Int.even_mul_pred_self t
  unfold diagonalFactor start
  apply eqE (-n*t - k*s)
  rw [show ((n : ZMod k).val : ℤ) = n+k*t by omega]
  linear_combination -12 * (k:ℤ)^2 * hs

def scaleS (k : ℕ) := Complex.sqrt Complex.I * (Complex.sqrt k)⁻¹
def fourier (k : ℕ) [NeZero k] : Rows k := Matrix.of fun i j => scaleS k * chi (i*j)
def translation (k : ℕ) [NeZero k] : Rows k := Matrix.diagonal diagonalFactor

private lemma sqrt_sq (z : ℂ) : Complex.sqrt z ^ 2 = z := by
  by_cases h : z = 0
  · simp [h]
  rw [sqrt_eq_exp h, sq, ← Complex.exp_add, add_halves, Complex.exp_log h]

private lemma scale_sq : scaleS k ^ 2 * (k:ℂ) = Complex.I := by
  have hn : (k:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne k
  rw [scaleS, mul_pow, inv_pow, sqrt_sq, sqrt_sq, mul_assoc, inv_mul_cancel₀ hn, mul_one]

private lemma fourier_sq (i j : ZMod k) :
    (fourier k ^ 2) i j = if -i = j then Complex.I else 0 := by
  rw [sq, Matrix.mul_apply]
  have hh : ∀ b : ZMod k, fourier k i b * fourier k b j =
      scaleS k ^ 2 * chi ((i+j)*b) := by
    intro b
    simp only [fourier,Matrix.of_apply,add_mul,chi_add,mul_comm j b]
    ring
  rw [sum_congr rfl (fun b _ => hh b), ← mul_sum, orthogonal]
  by_cases h : -i = j
  · rw [if_pos (by rw [← h, add_neg_cancel]), if_pos h, scale_sq]
  · rw [if_neg (by exact mt neg_eq_of_add_eq_zero_right h), if_neg h, mul_zero]

theorem fourier_eighth : fourier k ^ 8 = 1 := by
  have h : fourier k ^ 4 = -(1 : Rows k) := by
    rw [show 4 = 2+2 by rfl, pow_add]
    ext i j
    rw [Matrix.mul_apply]
    simp only [fourier_sq,ite_mul,zero_mul,sum_ite_eq,mem_univ,↓reduceIte,
      neg_neg,Matrix.neg_apply,Matrix.one_apply]
    split <;> simp [Complex.I_mul_I]
  rw [show 8 = 4+4 by rfl, pow_add, h, neg_mul_neg, one_mul]
#print axioms fourier_eighth

theorem translation_period : translation k ^ (24*k) = 1 := by
  rw [translation, Matrix.diagonal_pow]
  have h : (diagonalFactor : ZMod k → ℂ) ^ (24*k) = 1 := by
    funext j
    exact powE k (start k j.val)
  rw [h]
  exact Matrix.diagonal_one
#print axioms translation_period

end Chen43.Theta.Level
end

/-! Weyl covariance and scalarity. -/

open Finset UpperHalfPlane
open scoped MatrixGroups ModularGroup
open ModularGroup
noncomputable section
namespace Chen43.Theta.Level
variable {k : ℕ} [NeZero k]

/-- Coefficient of the shifted unit vector in W(a,b)e_j. -/
def twist (k : ℕ) (l : ℤ × ℤ) (j : ℤ) : ℂ :=
  E k (12*((k:ℤ)*(l.1+l.2)+l.1*l.2+2*l.2*j))

/-- Inverse transpose action on integer labels. -/
def labels (g : SL(2, ℤ)) (l : ℤ × ℤ) : ℤ × ℤ :=
  (g 1 1 * l.1 - g 1 0 * l.2, g 0 0 * l.2 - g 0 1 * l.1)

/-- Entrywise A W(l) = W(g^{-t}l) A, using arbitrary integer representatives. -/
def Cov (g : SL(2, ℤ)) (A : Rows k) : Prop :=
  ∀ (l : ℤ × ℤ) (i j : ℤ), A ↑(i+(labels g l).1) ↑(j+l.1) * twist k l j =
    twist k (labels g l) i * A ↑i ↑j

private lemma labels_mul (g h : SL(2, ℤ)) (l : ℤ × ℤ) :
    labels (g*h) l = labels g (labels h l) := by
  simp only [labels, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  exact Prod.ext (by dsimp; ring) (by dsimp; ring)

private lemma twist_eq {i j : ℤ} (l : ℤ × ℤ) (h : (i : ZMod k) = (j : ZMod k)) :
    twist k l i = twist k l j := by
  obtain ⟨u,hu⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub ..).mp h
  unfold twist
  apply eqE (-l.2*u)
  linear_combination -24 * l.2 * hu

private lemma twist_label {l m : ℤ × ℤ}
    (h₁ : (l.1 : ZMod (2*k)) = (m.1 : ZMod (2*k)))
    (h₂ : (l.2 : ZMod (2*k)) = (m.2 : ZMod (2*k))) (i : ℤ) :
    twist k l i = twist k m i := by
  have h : ((↑k : ℤ)*(l.1+l.2)+l.1*l.2+2*l.2*i : ℤ) ≡
      ↑k*(m.1+m.2)+m.1*m.2+2*m.2*i [ZMOD ↑(2*k:ℕ)] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    push_cast
    rw [h₁,h₂]
  obtain ⟨u,hu⟩ := Int.modEq_iff_dvd.mp h
  push_cast at hu
  unfold twist
  apply eqE (-u)
  linear_combination -12 * hu

private lemma cov_one : Cov (1 : SL(2, ℤ)) (1 : Rows k) := by
  intro l i j
  have h : labels 1 l = l := by simp [labels]
  simp only [h, Matrix.one_apply, Int.cast_add, add_left_inj]
  split
  · next e => rw [one_mul,mul_one,twist_eq l e]
  · rw [zero_mul,mul_zero]

private lemma Cov.mul {g h : SL(2, ℤ)} {A B : Rows k} (ha : Cov g A) (hb : Cov h B) :
    Cov (g*h) (A*B) := by
  intro l i j
  rw [labels_mul, Matrix.mul_apply, Matrix.mul_apply,
    ← Equiv.sum_comp (Equiv.addRight ((labels h l).1 : ZMod k)), sum_mul, mul_sum]
  apply sum_congr rfl
  intro b _
  obtain ⟨n,rfl⟩ := ZMod.intCast_surjective b
  simp only [Equiv.coe_addRight, ← Int.cast_add]
  rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]

theorem cov_fourier : Cov S (fourier k) := by
  rintro ⟨a,b⟩ i j
  have h : labels S (a,b) = (-b,a) := by simp [labels,S]
  rw [h]
  simp only [fourier, Matrix.of_apply, ← Int.cast_mul, chi_int, twist]
  rw [mul_assoc, mul_left_comm (E k _) (scaleS k), ← addE, ← addE]
  congr 1
  apply eqE b
  ring
#print axioms cov_fourier

theorem cov_translation : Cov T (translation k) := by
  rintro ⟨a,b⟩ i j
  have h : labels T (a,b) = (a,b-a) := by simp [labels,T]
  rw [h]
  simp only [translation, Matrix.diagonal_apply, Int.cast_add, add_left_inj]
  split
  · next hij =>
    rw [← twist_eq (a,b) hij, ← Int.cast_add, diag_int, diag_int]
    unfold twist
    rw [← addE, ← addE]
    apply eqE a
    ring
  · rw [zero_mul,mul_zero]
#print axioms cov_translation

private lemma Cov.central {g : SL(2, ℤ)} {A : Rows k} (ha : Cov g A)
    (hg : g ∈ CongruenceSubgroup.Gamma (2*k)) (l : ℤ × ℤ) (i j : ℤ) :
    A ↑(i+l.1) ↑(j+l.1) * twist k l j = twist k l i * A ↑i ↑j := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := CongruenceSubgroup.Gamma_mem.mp hg
  have h₄ : ((labels g l).1 : ZMod (2*k)) = (l.1 : ZMod (2*k)) := by
    simp [labels,h₂,h₃]
  have h₅ : ((labels g l).2 : ZMod (2*k)) = (l.2 : ZMod (2*k)) := by
    simp [labels,h₀,h₁]
  have h₆ : ((labels g l).1 : ZMod k) = (l.1 : ZMod k) := by
    simpa only [map_intCast] using congrArg (ZMod.castHom (dvd_mul_left k 2) (ZMod k)) h₄
  have e := ha l i j
  rw [twist_label h₄ h₅ i, Int.cast_add i, h₆, ← Int.cast_add] at e
  exact e

private lemma twist_V (j : ℤ) :
    twist k (0,1) j = E k (12*k) * chi (j : ZMod k) := by
  rw [twist, chi_int, ← addE]
  congr 1
  dsimp
  ring

/-- The cyclic shift and the distinct diagonal characters force scalarity. -/
theorem scalar_above_level {g : SL(2, ℤ)} {A : Rows k} (ha : Cov g A)
    (hg : g ∈ CongruenceSubgroup.Gamma (2*k)) :
    A = A 0 0 • (1 : Rows k) := by
  ext i j
  rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases h : i = j
  · subst j
    rw [if_pos rfl, mul_one]
    obtain ⟨n,rfl⟩ := ZMod.intCast_surjective i
    have e := ha.central hg (n,0) 0 0
    simp only [zero_add, Int.cast_zero] at e
    exact mul_right_cancel₀ (neE k _) (e.trans (mul_comm _ _))
  · rw [if_neg h,mul_zero]
    obtain ⟨m,rfl⟩ := ZMod.intCast_surjective i
    obtain ⟨n,rfl⟩ := ZMod.intCast_surjective j
    have e := ha.central hg (0,1) m n
    simp only [add_zero, twist_V] at e
    by_contra hn
    apply h
    apply sep
    apply mul_left_cancel₀ (neE k (12*k))
    apply mul_right_cancel₀ hn
    exact e.symm.trans (mul_comm _ _)
#print axioms scalar_above_level

end Chen43.Theta.Level
end

/-! A ring for reduction at the tame primes. -/

open Finset UpperHalfPlane
open scoped MatrixGroups ModularGroup
open ModularGroup
noncomputable section
namespace Chen43.Theta.Level
variable {k : ℕ} [NeZero k]

private lemma int_nat (n : ℕ) : ((n : Integers) : ℂ) = n := rfl

/-- Algebraic integers with k inverted, as a concrete subring of ℂ. -/
def tame (k : ℕ) : Subring ℂ where
  carrier := {z | ∃ n : ℕ, ∃ u : Integers, (u:ℂ) = (k:ℂ)^n*z}
  zero_mem' := ⟨0,0,by simp⟩
  one_mem' := ⟨0,1,by simp⟩
  neg_mem' := by
    rintro x ⟨n,u,e⟩
    exact ⟨n,-u,by simp [e]⟩
  add_mem' := by
    rintro x y ⟨n,u,e⟩ ⟨m,v,f⟩
    refine ⟨n+m, (k:Integers)^m*u + (k:Integers)^n*v, ?_⟩
    simp only [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_pow,
      int_nat,e,f,pow_add]
    ring
  mul_mem' := by
    rintro x y ⟨n,u,e⟩ ⟨m,v,f⟩
    refine ⟨n+m,u*v,?_⟩
    rw [Subalgebra.coe_mul,e,f,pow_add]
    ring

/-- Shared inclusion for the earlier algebraic-integer coefficients. -/
def inc (k : ℕ) : Integers →+* tame k where
  toFun u := ⟨(u:ℂ),0,u,by simp⟩
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

private lemma integral_tame (k : ℕ) {z : ℂ} (h : IsIntegral ℤ z) : z ∈ tame k :=
  (inc k ⟨z,h⟩).property

private lemma scale_mem : scaleS k ∈ tame k := by
  have hi : IsIntegral ℤ (Complex.sqrt Complex.I) := by
    apply IsIntegral.of_pow (by decide : 0 < 8)
    rw [show 8 = 2*4 by rfl,pow_mul,sqrt_sq,Complex.I_pow_four]
    exact isIntegral_one
  have hq : IsIntegral ℤ (Complex.sqrt k) := by
    apply IsIntegral.of_pow (by decide : 0 < 2)
    rw [sqrt_sq]
    exact (show (k:ℂ) ∈ integralClosure ℤ ℂ from (integralClosure ℤ ℂ).natCast_mem k)
  have hne : Complex.sqrt k ≠ 0 := by
    have hn : (k:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne k
    exact fun h => hn (by rw [← sqrt_sq (k:ℂ), h, zero_pow (by decide : 2 ≠ 0)])
  refine ⟨1,⟨_,hi.mul hq⟩,?_⟩
  change Complex.sqrt Complex.I * Complex.sqrt k = (k:ℂ)^1 * scaleS k
  rw [pow_one,scaleS,← mul_assoc, mul_comm (k:ℂ),mul_assoc]
  nth_rw 2 [← sqrt_sq (k:ℂ)]
  rw [sq,mul_assoc, mul_inv_cancel₀ hne, mul_one]

/-- The common Fourier coefficient is a unit at every prime under consideration. -/
theorem scale_unit : IsUnit (⟨scaleS k, scale_mem⟩ : tame k) := by
  let s : tame k := ⟨scaleS k,scale_mem⟩
  have h : s^8 * (k:tame k)^4 = 1 := by
    apply Subtype.ext
    change scaleS k ^ 8 * (k:ℂ)^4 = 1
    rw [show 8 = 2*4 by rfl,pow_mul, ← mul_pow,scale_sq, Complex.I_pow_four]
  apply IsUnit.of_mul_eq_one (s^7 * (k:tame k)^4)
  change s * (s^7 * (k:tame k)^4) = 1
  rwa [← mul_assoc, ← pow_succ']
#print axioms scale_unit

private lemma E_mem (n : ℤ) : E k n ∈ tame k := by
  apply integral_tame
  apply IsIntegral.of_pow (Nat.pos_of_ne_zero (NeZero.ne (24*k)))
  rw [powE]
  exact isIntegral_one

variable {F : Type*} [Field F]

def graph (k : ℕ) (r : Integers →+* F) (x : tame k) (y : F) : Prop :=
  ∃ n : ℕ, ∃ u : Integers, (u:ℂ) = (k:ℂ)^n * (x:ℂ) ∧ r u = (k:F)^n * y

omit [NeZero k] in
private lemma graph_unique {r : Integers →+* F} (hn : (k:F) ≠ 0) {x : tame k} {a b : F}
    (ha : graph k r x a) (hb : graph k r x b) : a = b := by
  obtain ⟨n,u,hu,eu⟩ := ha
  obtain ⟨m,v,hv,ev⟩ := hb
  have h : (k:Integers)^m * u = (k:Integers)^n * v := by
    apply Subtype.ext
    simp only [Subalgebra.coe_mul,Subalgebra.coe_pow,int_nat,hu,hv]
    ring
  have e := congrArg r h
  rw [map_mul,map_mul,map_pow,map_pow,map_natCast,eu,ev,← mul_assoc,← mul_assoc,
    mul_comm ((k:F)^m)] at e
  exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ hn) (pow_ne_zero _ hn)) e

omit [NeZero k] in
/-- Extend any selected reduction. The same field and the same map on integers work. -/
theorem extend_reduction (r : Integers →+* F) (hn : (k:F) ≠ 0) :
    ∃ R : tame k →+* F, ∀ u : Integers, R (inc k u) = r u := by
  have ex : ∀ x : tame k, ∃ y : F, graph k r x y := by
    intro x
    obtain ⟨n,u,e⟩ := x.property
    exact ⟨r u / (k:F)^n,n,u,e,(mul_div_cancel₀ _ (pow_ne_zero n hn)).symm⟩
  choose f hf using ex
  have h (u : Integers) : f (inc k u) = r u :=
    graph_unique hn (hf _) ⟨0,u,by simp [inc],by simp⟩
  refine ⟨{toFun := f, map_one' := ?_, map_zero' := ?_,
           map_add' := ?_, map_mul' := ?_}, h⟩
  · simpa using h 1
  · intro x y
    apply graph_unique hn (hf _)
    obtain ⟨n,u,hu,eu⟩ := hf x
    obtain ⟨m,v,hv,ev⟩ := hf y
    refine ⟨n+m,u*v,?_,?_⟩
    · rw [Subalgebra.coe_mul,Subring.coe_mul,hu,hv,pow_add]
      ring
    · rw [map_mul,eu,ev,pow_add]
      ring
  · simpa using h 0
  · intro x y
    apply graph_unique hn (hf _)
    obtain ⟨n,u,hu,eu⟩ := hf x
    obtain ⟨m,v,hv,ev⟩ := hf y
    refine ⟨n+m,(k:Integers)^m*u + (k:Integers)^n*v,?_,?_⟩
    · simp only [Subalgebra.coe_add,Subalgebra.coe_mul,Subalgebra.coe_pow,
        int_nat,Subring.coe_add,hu,hv,pow_add]
      ring
    · rw [map_add,map_mul,map_mul,map_pow,map_pow,map_natCast,eu,ev,pow_add]
      ring
#print axioms extend_reduction

omit [NeZero k] in
theorem tame_reduction {p : ℕ} (hp : p.Prime) (hn : ¬p ∣ k) :
    ∃ M : Ideal Integers, M.IsMaximal ∧ CharP (Integers ⧸ M) p ∧
       ∃ R : tame k →+* Integers ⧸ M, ∀ u, R (inc k u) = Ideal.Quotient.mk M u := by
  obtain ⟨M,hm,hp'⟩ := reduction_exists hp
  let : Field (Integers ⧸ M) := Ideal.Quotient.field M
  let : CharP (Integers ⧸ M) p := hp'
  exact ⟨M,hm,hp',extend_reduction (Ideal.Quotient.mk M)
    (mt (CharP.cast_eq_zero_iff (Integers ⧸ M) p k).mp hn)⟩
#print axioms tame_reduction

end Chen43.Theta.Level
end

/-! The double cover and both signs. -/

open Finset UpperHalfPlane
open scoped MatrixGroups ModularGroup
open ModularGroup
noncomputable section
namespace Chen43.Theta.Level
variable {k : ℕ} [NeZero k]

/-- The two continuous square-root choices over each integral matrix. -/
structure Lift where
  mat : SL(2, ℤ)
  fac : ℍ → ℂ
  cont : Continuous fac
  square : ∀ τ : ℍ, fac τ ^ 2 = denom mat τ

namespace Lift

private lemma ext_fac {a b : Lift} (h : a.mat = b.mat) (e : ∀ τ, a.fac τ = b.fac τ) : a = b := by
  cases a
  cases b
  simp only at h e
  congr 1
  exact funext e

private lemma fac_ne (a : Lift) (τ : ℍ) : a.fac τ ≠ 0 := by
  intro h
  apply denom_ne_zero a.mat τ
  rw [← a.square,h]
  norm_num

private lemma continuous_act (g : SL(2, ℤ)) : Continuous (fun τ : ℍ => g • τ) :=
  continuous_const_smul (g : GL (Fin 2) ℝ)

private lemma denom_product (g h : SL(2, ℤ)) (τ : ℍ) :
    denom (g*h : SL(2, ℤ)) τ = denom g (h • τ : ℍ) * denom h τ := by
  simp [denom_cocycle_σ, UpperHalfPlane.σ]

instance : One Lift where
  one := ⟨1,fun _ => 1, continuous_const, by intro τ; simp⟩

instance : Mul Lift where
  mul a b := ⟨a.mat*b.mat, fun τ => a.fac (b.mat • τ) * b.fac τ,
    (a.cont.comp (continuous_act b.mat)).mul b.cont, by
      intro τ
      rw [mul_pow, a.square, b.square, denom_product]⟩

instance : Inv Lift where
  inv a := ⟨a.mat⁻¹, fun τ => (a.fac (a.mat⁻¹ • τ))⁻¹,
    (a.cont.comp (continuous_act a.mat⁻¹)).inv₀ (fun τ => a.fac_ne _), by
      intro τ
      rw [inv_pow, a.square]
      have h := denom_product a.mat a.mat⁻¹ τ
      rw [mul_inv_cancel] at h
      have hh : denom (1 : SL(2, ℤ)) τ = 1 := by simp
      exact inv_eq_of_mul_eq_one_right (h.symm.trans hh)⟩

instance : Group Lift where
  one_mul a := ext_fac (one_mul _) (fun τ => one_mul _)
  mul_one a := ext_fac (mul_one _) (fun τ => by
    change a.fac ((1 : SL(2, ℤ)) • τ) * 1 = a.fac τ
    rw [one_smul,mul_one])
  mul_assoc a b c := ext_fac (mul_assoc _ _ _) (fun τ => by
    change a.fac (b.mat • c.mat • τ) * b.fac (c.mat • τ) * c.fac τ =
      a.fac ((b.mat*c.mat) • τ) * (b.fac (c.mat • τ) * c.fac τ)
    rw [mul_smul,mul_assoc])
  inv_mul_cancel a := ext_fac (inv_mul_cancel _) (fun τ => by
    change (a.fac (a.mat⁻¹ • a.mat • τ))⁻¹ * a.fac τ = 1
    rw [inv_smul_smul, inv_mul_cancel₀ (a.fac_ne τ)])

def principal (g : SL(2, ℤ)) : Lift where
  mat := g
  fac τ := Complex.sqrt (denom g τ)
  square τ := sqrt_sq _
  cont := by
    simp only [denom_apply]
    by_cases h : g 1 0 = 0
    · simp [h, continuous_const]
    apply continuous_iff_continuousAt.mpr
    intro τ
    refine (Complex.continuousAt_sqrt (Or.inr ?_)).comp
      (f := fun z : ℍ => (g 1 0 : ℂ) * z + g 1 1) (by fun_prop)
    simp [Complex.mul_im,h,τ.im_ne_zero]

/-- Two continuous lifts of one matrix differ by a single global sign. -/
theorem sign {a b : Lift} (h : a.mat = b.mat) :
    a.fac = b.fac ∨ a.fac = -b.fac := by
  let r : ℍ → ℂ := fun τ => a.fac τ / b.fac τ
  have hc : Continuous r := a.cont.div b.cont b.fac_ne
  have hr (τ : ℍ) : r τ = 1 ∨ r τ = -1 := by
    apply sq_eq_one_iff.mp
    unfold r
    rw [div_pow, a.square, b.square, h, div_self (denom_ne_zero b.mat τ)]
  have he (τ : ℍ) : r τ = r UpperHalfPlane.I :=
    isPreconnected_univ.constant_of_mapsTo
      (Set.toFinite ({1,-1} : Set ℂ)).isDiscrete hc.continuousOn
        (fun t _ => hr t) (Set.mem_univ τ) (Set.mem_univ _)
  rcases hr UpperHalfPlane.I with h₁ | h₁
  · left
    funext τ
    simpa using (div_eq_iff (b.fac_ne τ)).mp ((he τ).trans h₁)
  · right
    funext τ
    simpa using (div_eq_iff (b.fac_ne τ)).mp ((he τ).trans h₁)
#print axioms sign

end Lift

/-- Genuine right slash of weight −1/2 on the double cover. -/
def slash (f : ℍ → ℂ) (a : Lift) (τ : ℍ) := a.fac τ * f (a.mat • τ)

theorem slash_mul (f : ℍ → ℂ) (a b : Lift) :
    slash f (a*b) = slash (slash f a) b := by
  funext τ
  change a.fac (b.mat • τ) * b.fac τ * f ((a.mat*b.mat) • τ) =
    b.fac τ * (a.fac (b.mat • τ) * f (a.mat • b.mat • τ))
  rw [mul_smul]
  ring
#print axioms slash_mul

instance : SlashAction Unit Lift (ℍ → ℂ) where
  map _ a f := slash f a
  zero_slash _ a := by ext τ : 1; simp [slash]
  slash_one _ f := by
    funext τ
    change (1:ℂ)*f ((1 : SL(2, ℤ)) • τ) = f τ
    rw [one_smul,one_mul]
  slash_mul _ a b f := slash_mul f a b
  add_slash _ a f g := by ext τ : 1; simp [slash,mul_add]

end Chen43.Theta.Level
end

/-! Word induction on the actual coefficient functions. -/

open Finset UpperHalfPlane
open scoped MatrixGroups ModularGroup Matrix
open ModularGroup
noncomputable section
namespace Chen43.Theta.Level
variable {k : ℕ} [NeZero k]

/-- The actual partition functions in the unfolded order. -/
def column (k : ℕ) (τ : ℍ) (i : ZMod k) := normalized k i.val τ

/-- The Weyl action, determinant bound and a uniform choice of coefficient ring. -/
structure Compatible (g : SL(2, ℤ)) (A : Rows k) : Prop where
  cov : Cov g A
  period : A.det ^ (24*k) = 1
  entries : ∀ i j, A i j ∈ tame k

/-- A matrix on this very family of functions, for the specified lift. -/
structure Realizes (a : Lift) (A : Rows k) : Prop extends Compatible a.mat A where
  transform : ∀ τ, A *ᵥ column k τ = a.fac τ • column k (a.mat • τ)

private lemma Compatible.mul {g h : SL(2, ℤ)} {A B : Rows k}
    (ha : Compatible g A) (hb : Compatible h B) : Compatible (g*h) (A*B) where
  cov := ha.cov.mul hb.cov
  period := by rw [Matrix.det_mul,mul_pow,ha.period,hb.period,one_mul]
  entries i j := by
    rw [Matrix.mul_apply]
    exact (tame k).sum_mem (fun b _ => (tame k).mul_mem (ha.entries i b) (hb.entries b j))

private lemma Realizes.mul {a b : Lift} {A B : Rows k}
    (ha : Realizes a A) (hb : Realizes b B) : Realizes (a*b) (A*B) := by
  refine ⟨ha.toCompatible.mul hb.toCompatible, ?_⟩
  intro τ
  rw [← Matrix.mulVec_mulVec, hb.transform, Matrix.mulVec_smul, ha.transform]
  change b.fac τ • a.fac (b.mat • τ) • column k (a.mat • b.mat • τ) =
    (a.fac (b.mat • τ)*b.fac τ) • column k ((a.mat*b.mat) • τ)
  rw [smul_smul,mul_comm,mul_smul a.mat b.mat]

private lemma Compatible.neg {g : SL(2, ℤ)} {A : Rows k} (ha : Compatible g A) :
    Compatible g (-A) where
  cov := by
    intro l i j
    rw [Matrix.neg_apply,Matrix.neg_apply,neg_mul,mul_neg,ha.cov]
  period := by
    have h : (-1:ℂ)^(24*k) = 1 := by rw [pow_mul]; norm_num
    rw [Matrix.det_neg,mul_pow,ha.period,mul_one,← pow_mul,mul_comm,pow_mul,h,one_pow]
  entries i j := (tame k).neg_mem (ha.entries i j)

private lemma rephase {a b : Lift} {A : Rows k} (h : a.mat = b.mat) (ha : Realizes a A) :
    ∃ B : Rows k, Realizes b B := by
  rcases Lift.sign h.symm with e | e
  · refine ⟨A, by rw [← h]; exact ha.toCompatible, ?_⟩
    intro τ
    rw [ha.transform, e, h]
  · refine ⟨-A, by rw [← h]; exact ha.toCompatible.neg, ?_⟩
    intro τ
    rw [Matrix.neg_mulVec, ha.transform, e, Pi.neg_apply, _root_.neg_smul, h]

private lemma one_realizes : Realizes 1 (1 : Rows k) := by
  refine ⟨⟨cov_one,by rw [Matrix.det_one, one_pow], ?_⟩,?_⟩
  · intro i j
    rw [Matrix.one_apply]
    split
    · exact (tame k).one_mem
    · exact (tame k).zero_mem
  · intro τ
    change (1 : Rows k) *ᵥ column k τ = (1:ℂ) • column k ((1 : SL(2, ℤ)) • τ)
    rw [Matrix.one_mulVec, one_smul, one_smul]

private lemma phase_chi (i j : ZMod k) : chi (i*j) = phase k i.val j.val := by
  have h : i*j = (((i.val:ℤ)*(j.val:ℤ) : ℤ) : ZMod k) := by
    simp only [Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val]
  rw [h,chi_int,E,root,← Complex.exp_int_mul,phase,wave]
  push_cast
  congr 1
  have hn : (k:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne k
  field_simp

private lemma val_fin (i : Fin k) : ((ZMod.finEquiv k).toEquiv i).val = i.val := by
  cases k
  · exact Fin.elim0 i
  · rfl

private lemma det_from_power {A : Rows k} (h : A ^ (24*k) = 1) : A.det ^ (24*k) = 1 := by
  rw [← Matrix.det_pow,h,Matrix.det_one]

private lemma fourier_realizes : Realizes (Lift.principal S) (fourier k) := by
  refine ⟨⟨cov_fourier,det_from_power ?_, ?_⟩,?_⟩
  · rw [show 24*k = 8*(3*k) by omega,pow_mul,fourier_eighth,one_pow]
  · intro i j
    exact (tame k).mul_mem scale_mem (E_mem _)
  · intro τ
    funext i
    change (∑ j, fourier k i j * normalized k j.val τ) =
      Complex.sqrt (denom S τ) * normalized k i.val (S • τ)
    rw [denom_S, normalized_S (NeZero.pos k), ← Equiv.sum_comp (ZMod.finEquiv k).toEquiv,
      mul_sum]
    apply sum_congr rfl
    intro j _
    simp only [fourier,Matrix.of_apply,phase_chi,val_fin,scaleS]
    ring

private lemma translation_realizes : Realizes (Lift.principal T) (translation k) := by
  refine ⟨⟨cov_translation,det_from_power translation_period, ?_⟩,?_⟩
  · intro i j
    rw [translation, Matrix.diagonal_apply]
    split
    · exact E_mem _
    · exact (tame k).zero_mem
  · intro τ
    funext i
    rw [translation, Matrix.mulVec_diagonal]
    change diagonalFactor i * normalized k i.val τ =
      Complex.sqrt (denom T τ) * normalized k i.val (T • τ)
    have e : denom T τ = 1 := by rw [denom_apply]; simp [T]
    have h : root k = Function.Periodic.qParam (24*(k:ℝ)) 1 := by
      simp [root, Function.Periodic.qParam]
    rw [e,Complex.sqrt_one, one_mul, normalized_T, diagonalFactor,E,h]

private lemma positive_word (k : ℕ) [NeZero k] (g : SL(2, ℤ)) :
    ∃ a : Lift, a.mat = g ∧ ∃ A : Rows k, Realizes a A := by
  induction g using (FixedDetMatrices.induction_on one_ne_zero) with
  | h0 B h₁ h₂ _ h₃ =>
    rw [FixedDetMatrices.reps_one_id B h₁ h₂ h₃]
    exact ⟨1,rfl,1,one_realizes⟩
  | hS B ih =>
    obtain ⟨a,ha,A,hA⟩ := ih
    exact ⟨Lift.principal S*a,congrArg (S*·) ha, fourier k*A, fourier_realizes.mul hA⟩
  | hT B ih =>
    obtain ⟨a,ha,A,hA⟩ := ih
    exact ⟨Lift.principal T*a,congrArg (T*·) ha, translation k*A, translation_realizes.mul hA⟩

/-- Both signs of every lift are realized, with the indicated denominator control. -/
theorem realize (k : ℕ) [NeZero k] (a : Lift) : ∃ A : Rows k, Realizes a A := by
  obtain ⟨b,h,A,hA⟩ := positive_word k a.mat
  exact rephase h hA
#print axioms realize

end Chen43.Theta.Level
end

/-! Uniqueness and finite image. -/

open Finset UpperHalfPlane
open scoped MatrixGroups ModularGroup Matrix
open ModularGroup
noncomputable section
namespace Chen43.Theta.Level
variable {k : ℕ} [NeZero k]

/-- The common scalar and its order, before any reduction or projection. -/
theorem scalar_order {g : SL(2, ℤ)} {A : Rows k} (ha : Compatible g A)
    (hg : g ∈ CongruenceSubgroup.Gamma (2*k)) :
    ∃ z : ℂ, z ^ (24*k^2) = 1 ∧ A = z • (1 : Rows k) := by
  have e := scalar_above_level ha.cov hg
  refine ⟨A 0 0, ?_, e⟩
  have h := ha.period
  rw [e,Matrix.det_smul,Matrix.det_one,mul_one,ZMod.card,← pow_mul] at h
  rwa [show 24*k^2 = k*(24*k) by ring]
#print axioms scalar_order

private lemma column_ne (k : ℕ) [NeZero k] : column k UpperHalfPlane.I 0 ≠ 0 := by
  let r := Real.exp (-2*Real.pi)
  have hh : Function.Periodic.qParam 1 UpperHalfPlane.I = (r:ℂ) := by
    unfold r Function.Periodic.qParam
    rw [Complex.ofReal_exp]
    change Complex.exp (2 * Real.pi * Complex.I * Complex.I / (↑(1:ℝ) : ℂ)) = _
    rw [mul_assoc (2 * (Real.pi:ℂ)),Complex.I_mul_I]
    push_cast
    congr 1
    ring
  have hq : ‖(r:ℂ)‖ < 1 := by
    rw [← hh]
    simpa using norm_qParam_lt_one 1 UpperHalfPlane.I
  let f : ℕ → ℝ := fun n => (cp k 0 n:ℝ)*r^n
  have hf : Summable f := by
    apply Complex.summable_ofReal.mp
    simpa [f] using cp_summable hq k 0
  have h₀ : 0 < ∑' n, f n := by
    apply lt_of_lt_of_le _ (hf.le_tsum 0 (by intro i _; unfold f r; positivity))
    simp [f,cp,layer]
  have hv : value k 0 (r:ℂ) = ↑(∑' n, f n) := by
    simp [value,Complex.ofReal_tsum,f]
  rw [column, ZMod.val_zero, normalized,hh,hv]
  exact mul_ne_zero (zpow_ne_zero _ (Function.Periodic.qParam_ne_zero _))
    (Complex.ofReal_ne_zero.mpr h₀.ne')

private lemma identity_unique {A : Rows k} (h : Realizes 1 A) : A = 1 := by
  obtain ⟨z,_,hz⟩ := scalar_order h.toCompatible (Subgroup.one_mem _)
  have e := h.transform UpperHalfPlane.I
  change A *ᵥ column k UpperHalfPlane.I =
    (1:ℂ) • column k ((1 : SL(2, ℤ)) • UpperHalfPlane.I) at e
  rw [hz,Matrix.smul_mulVec,Matrix.one_mulVec,one_smul,one_smul] at e
  have hs : z = 1 := mul_right_cancel₀ (column_ne k) (by
    rw [one_mul]
    exact congrFun e 0)
  rw [hz,hs,one_smul]

/-- Even though folded rows coincide, covariance and the value in charge zero
at i uniquely fix the unfolded matrix of a lift. -/
theorem unique_matrix {a : Lift} {A B : Rows k} (ha : Realizes a A) (hb : Realizes a B) :
    A = B := by
  obtain ⟨C,hc⟩ := realize k a⁻¹
  have hx := ha.mul hc
  have hy := hc.mul hb
  rw [mul_inv_cancel] at hx
  rw [inv_mul_cancel] at hy
  have x := identity_unique hx
  have y := identity_unique hy
  exact (mul_one A).symm.trans (by rw [← y,← mul_assoc,x,one_mul])
#print axioms unique_matrix

/-- The half-weight action on the unfolded coefficient column. -/
def rho (k : ℕ) [NeZero k] : Lift →* Rows k where
  toFun a := (realize k a).choose
  map_one' := unique_matrix (realize k 1).choose_spec one_realizes
  map_mul' a b := unique_matrix (realize k (a*b)).choose_spec
    ((realize k a).choose_spec.mul (realize k b).choose_spec)

theorem rho_spec (a : Lift) : Realizes a (rho k a) := (realize k a).choose_spec
#print axioms rho_spec

theorem rho_sign {a b : Lift} (h : a.mat = b.mat) (e : b.fac = -a.fac) :
    rho k b = -(rho k a) := by
  apply unique_matrix (rho_spec b)
  refine ⟨by rw [← h]; exact (rho_spec a).toCompatible.neg, ?_⟩
  intro τ
  rw [Matrix.neg_mulVec,(rho_spec a).transform,e,Pi.neg_apply,_root_.neg_smul,h]
#print axioms rho_sign

theorem generators (k : ℕ) [NeZero k] :
    rho k (Lift.principal S) = fourier k ∧ rho k (Lift.principal T) = translation k :=
  ⟨unique_matrix (rho_spec _) fourier_realizes,unique_matrix (rho_spec _) translation_realizes⟩
#print axioms generators

def modLevel (k : ℕ) : SL(2, ℤ) →* SL(2, ZMod (2*k)) :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom _)

theorem congruent_lifts {a b : Lift} (h : modLevel k a.mat = modLevel k b.mat) :
    ∃ z : ℂ, z^(24*k^2) = 1 ∧ rho k a = z • rho k b := by
  have hG : (a*b⁻¹).mat ∈ CongruenceSubgroup.Gamma (2*k) := by
    rw [CongruenceSubgroup.Gamma_mem']
    change modLevel k (a.mat*b.mat⁻¹) = 1
    rw [map_mul,map_inv,h,mul_inv_cancel]
  obtain ⟨z,hz,e⟩ := scalar_order (rho_spec (k := k) _).toCompatible hG
  refine ⟨z,hz,?_⟩
  have he := congrArg (· * rho k b) e
  simpa only [← map_mul,inv_mul_cancel_right,smul_mul_assoc,one_mul] using he
#print axioms congruent_lifts

theorem finite_image (k : ℕ) [NeZero k] : (Set.range (rho k)).Finite := by
  let fiber (g : SL(2,ZMod (2*k))) := {A : Rows k | ∃ a : Lift,
    modLevel k a.mat = g ∧ rho k a = A}
  have hf : ∀ g, (fiber g).Finite := by
    intro g
    by_cases h : (fiber g).Nonempty
    · obtain ⟨_,b,hb,rfl⟩ := h
      let ζ := Complex.exp (2 * Real.pi * Complex.I / (↑(24*k^2 : ℕ) : ℂ))
      have hp : IsPrimitiveRoot ζ (24*k^2) := Complex.isPrimitiveRoot_exp _ (NeZero.ne _)
      apply (Set.finite_range (fun n : Fin (24*k^2) => ζ^n.val • rho k b)).subset
      rintro _ ⟨a,ha,rfl⟩
      obtain ⟨z,hz,he⟩ := congruent_lifts (ha.trans hb.symm)
      obtain ⟨n,hn,rfl⟩ := hp.eq_pow_of_pow_eq_one hz
      exact ⟨⟨n,hn⟩,he.symm⟩
    · rw [Set.not_nonempty_iff_eq_empty.mp h]
      exact Set.finite_empty
  apply (Set.finite_iUnion hf).subset
  rintro _ ⟨a,rfl⟩
  exact Set.mem_iUnion.mpr ⟨_,a,rfl,rfl⟩
#print axioms finite_image

theorem finite_orbit (i : ZMod k) :
    (Set.range (slash (normalized k i.val))).Finite := by
  apply ((finite_image k).image (fun A => fun τ => (A *ᵥ column k τ) i)).subset
  rintro _ ⟨a,rfl⟩
  refine ⟨rho k a,⟨a,rfl⟩,?_⟩
  funext τ
  exact congrFun ((rho_spec a).transform τ) i
#print axioms finite_orbit

end Chen43.Theta.Level
end

/-! The integral-weight auxiliary product. -/

open Finset UpperHalfPlane
open scoped MatrixGroups ModularGroup Matrix
open ModularGroup
noncomputable section
namespace Chen43.Theta.Level
variable {k : ℕ} [NeZero k]

open scoped ModularForm

/-- Weight used when adjoining m copies of the zero-charge function. -/
def wt (m : ℕ) : ℤ := -((↑((m+1)/2 : ℕ)) : ℤ)

def product (j : ZMod k) (m : ℕ) (τ : ℍ) :=
  normalized k j.val τ * normalized k 0 τ ^ m

/-- A choice of b giving the integral weight and killing every scalar,
including the possible change of metaplectic sign. -/
theorem choose_power {p : ℕ} (e : Eligible p k) :
    ∃ b : ℕ, 0 < b ∧ 24*k^2 ∣ p*b+1 := by
  have hp := eligible_prime e
  have h : ¬p ∣ k := by
    rw [Nat.dvd_iff_mod_eq_zero]
    unfold Eligible at e
    rcases e with ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩ <;> omega
  have h' : ¬p ∣ 24 := by
    rcases e with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide
  have hc := (hp.coprime_iff_not_dvd.mpr h').mul_right
    ((hp.coprime_iff_not_dvd.mpr h).pow_right 2)
  let L := 24*k^2
  let b := (-(p : ZMod L)⁻¹).val + L
  have hL : 0 < L := NeZero.pos _
  refine ⟨b,by unfold b; omega,?_⟩
  change L ∣ _
  rw [← ZMod.natCast_eq_zero_iff]
  simp only [b, Nat.cast_add,Nat.cast_one,Nat.cast_mul,ZMod.natCast_zmod_val,
    ZMod.natCast_self,add_zero,mul_neg,ZMod.coe_mul_inv_eq_one p hc,neg_add_cancel]
#print axioms choose_power

omit [NeZero k] in
private lemma degree_even {m : ℕ} (h : 24*k^2 ∣ m+1) : 2*((m+1)/2) = m+1 := by
  exact Nat.mul_div_cancel' (dvd_trans (dvd_mul_of_dvd_left (by decide : 2 ∣ 24) (k^2)) h)

omit [NeZero k] in
theorem slash_product (j : ZMod k) (m : ℕ) (h : 24*k^2 ∣ m+1)
    (a : Lift) (τ : ℍ) :
    (product j m ∣[wt m] a.mat) τ =
      slash (normalized k j.val) a τ * slash (normalized k 0) a τ ^ m := by
  rw [ModularForm.SL_slash_apply,wt,neg_neg,zpow_natCast,← a.square,← pow_mul,degree_even h,
    pow_succ,product,slash,slash,mul_pow]
  ring
#print axioms slash_product

private lemma transform_row (a : Lift) (j : ZMod k) (τ : ℍ) :
    slash (normalized k j.val) a τ = (rho k a *ᵥ column k τ) j :=
  (congrFun ((rho_spec a).transform τ) j).symm

/-- Two matrices congruent modulo 2k have identical integral-weight translates. -/
theorem product_congr (j : ZMod k) {m : ℕ} (hm : 24*k^2 ∣ m+1)
    {g h : SL(2, ℤ)} (e : modLevel k g = modLevel k h) :
    product j m ∣[wt m] g = product j m ∣[wt m] h := by
  let a := Lift.principal g
  let b := Lift.principal h
  obtain ⟨z,hz,he⟩ := congruent_lifts (a := a) (b := b) e
  have zpow : z^(m+1) = 1 := by
    obtain ⟨n,en⟩ := hm
    rw [en,pow_mul,hz,one_pow]
  have hx (i : ZMod k) (τ : ℍ) :
      slash (normalized k i.val) a τ = z * slash (normalized k i.val) b τ := by
    rw [transform_row,transform_row,he,Matrix.smul_mulVec]
    rfl
  funext τ
  change (product j m ∣[wt m] a.mat) τ = (product j m ∣[wt m] b.mat) τ
  have h0 := hx 0 τ
  rw [ZMod.val_zero] at h0
  rw [slash_product j m hm, slash_product j m hm, hx, h0, mul_pow, mul_mul_mul_comm,
    ← pow_succ',zpow,one_mul]
#print axioms product_congr

/-- The actual product is invariant on Γ(2k), in particular on Γ(24k). -/
theorem product_level (j : ZMod k) {m : ℕ} (hm : 24*k^2 ∣ m+1)
    {g : SL(2, ℤ)} (hg : g ∈ CongruenceSubgroup.Gamma (2*k)) :
    product j m ∣[wt m] g = product j m := by
  have h : modLevel k g = modLevel k 1 := by
    rw [map_one]
    exact CongruenceSubgroup.Gamma_mem'.mp hg
  rw [product_congr j hm h,SlashAction.slash_one]
#print axioms product_level

theorem finite_product_orbit (j : ZMod k) {m : ℕ} (hm : 24*k^2 ∣ m+1) :
    (Set.range (fun g : SL(2, ℤ) => product j m ∣[wt m] g)).Finite := by
  let r (g : SL(2, ℤ)) := product j m ∣[wt m] g
  have hx : ∀ z : Set.range (modLevel k), ∃ g, modLevel k g = z.val := fun z => z.property
  choose f hf using hx
  apply (Set.finite_range (fun z => r (f z))).subset
  rintro _ ⟨g,rfl⟩
  exact ⟨⟨modLevel k g,g,rfl⟩,product_congr j hm (hf _)⟩
#print axioms finite_product_orbit

end Chen43.Theta.Level
end

/-! All cusp expansions before projection. -/

open Finset UpperHalfPlane
open scoped MatrixGroups ModularGroup Matrix
open ModularGroup
noncomputable section
namespace Chen43.Theta.Level
variable {k : ℕ} [NeZero k]

open scoped ModularForm

/-- Fold the column number only, with multiplicity one for every original column. -/
def fold (i : ZMod k) := min i.val (k-i.val)

def entry (a : Lift) (i j : ZMod k) : tame k :=
  ⟨rho k a i j,(rho_spec a).entries i j⟩

def expansion (a : Lift) (i : ZMod k) : PowerSeries (tame k) :=
  PowerSeries.mk fun n => ∑ j : ZMod k, entry a i j * (atIndex k (fold j) n : tame k)

def termAt (q : ℂ) (s : PowerSeries (tame k)) (n : ℕ) : ℂ :=
  (PowerSeries.coeff (R := tame k) n s : ℂ) * q^n

private lemma expansion_coeff (a : Lift) (i : ZMod k) (n : ℕ) :
    (PowerSeries.coeff (R := tame k) n (expansion a i) : ℂ) =
      ∑ j : ZMod k, rho k a i j * (atIndex k (fold j) n : ℂ) := by
  change (tame k).subtype (PowerSeries.coeff (R := tame k) n (expansion a i)) = _
  rw [expansion,PowerSeries.coeff_mk,map_sum]
  apply sum_congr rfl
  intro j _
  rw [map_mul, map_natCast]
  rfl

/-- The complex slash and its actual integral expansion at every lift. -/
theorem expansion_hasSum (a : Lift) (i : ZMod k) (τ : ℍ) :
    HasSum (termAt (param k τ) (expansion a i))
      (param k τ^(k^2)*slash (normalized k i.val) a τ) := by
  have base (j : ZMod k) :
      HasSum (fun n : ℕ => (atIndex k (fold j) n : ℂ)*param k τ^n)
        (param k τ^(k^2)*normalized k j.val τ) := by
    have h := atIndex_sum (NeZero.pos k) ((min_le_left j.val (k-j.val)).trans j.val_le) τ
    have he : normalized k (fold j) τ = normalized k j.val τ := by
      unfold fold
      rcases min_choice j.val (k-j.val) with e | e
      · rw [e]
      · rw [e,normalized_reflect (NeZero.pos k) j.val_le]
    rw [← he]
    exact h
  have hs := hasSum_sum (s := univ)
    (f := fun j n => rho k a i j * ((atIndex k (fold j) n : ℂ)*param k τ^n))
    (a := fun j => rho k a i j * (param k τ^(k^2)*normalized k j.val τ))
    (fun j _ => (base j).mul_left _)
  have he : param k τ^(k^2)*slash (normalized k i.val) a τ =
      ∑ j : ZMod k, rho k a i j * (param k τ^(k^2)*normalized k j.val τ) := by
    rw [transform_row,Matrix.mulVec,dotProduct,mul_sum]
    apply sum_congr rfl
    intro j _
    unfold column
    ring
  rw [he]
  apply hs.congr_fun
  intro n
  rw [termAt,expansion_coeff,sum_mul]
  exact sum_congr rfl fun j _ => mul_assoc _ _ _
#print axioms expansion_hasSum

theorem infinity_coeff (i : ZMod k) (n : ℕ) :
    PowerSeries.coeff (R := tame k) n (expansion 1 i) = (atIndex k (fold i) n : tame k) := by
  apply Subtype.ext
  rw [expansion_coeff,map_one]
  simp [Matrix.one_apply]

#print axioms infinity_coeff

def sUnit (k : ℕ) [NeZero k] : tame k := ⟨scaleS k,scale_mem⟩

/-- Remove only the pole. This is the earlier S coefficient times its actual unit. -/
theorem inversion_coeff (i : ZMod k) (n : ℕ) :
    PowerSeries.coeff (R := tame k) n (expansion (Lift.principal S) i) =
      sUnit k * inc k (cuspCoeff (NeZero.pos k) i.val n) := by
  apply Subtype.ext
  rw [expansion_coeff,(generators k).1,Subring.coe_mul]
  let emb : Integers →+* ℂ := (integralClosure ℤ ℂ).val.toRingHom
  change _ = scaleS k * emb (cuspCoeff _ _ _)
  rw [cuspCoeff,map_sum]
  have he (a : ℕ) :
      emb (weight (NeZero.pos k) i.val a * (atIndex k a n : Integers)) =
        folded k i.val a * (atIndex k a n : ℂ) := by
    rw [map_mul,map_natCast]
    rfl
  simp only [he,folded,sum_mul]
  rw [sum_comm (s := range _) (t := univ), mul_sum,
    ← Equiv.sum_comp (ZMod.finEquiv k).toEquiv]
  apply sum_congr rfl
  intro b _
  have hb : min b.val (k-b.val) ∈ range (k/2+1) := mem_range.mpr (by omega)
  rw [sum_eq_single_of_mem _ hb]
  · simp only [fourier, Matrix.of_apply,phase_chi,fold,val_fin,ite_true,mul_assoc]
  · intro x _ h
    rw [if_neg (Ne.symm h), zero_mul]
#print axioms inversion_coeff

theorem constant_terms (i : ZMod k) :
    PowerSeries.coeff 0 (expansion (Lift.principal S) i) = sUnit k ∧
    PowerSeries.coeff 0 (expansion (1 : Lift) (0 : ZMod k)) = 1 := by
  have hh : atIndex k 0 0 = 1 := by simp [atIndex,cp,layer]
  rw [inversion_coeff, infinity_coeff]
  have hc : cuspCoeff (NeZero.pos k) i.val 0 = 1 := by
    rw [cuspCoeff, sum_eq_single 0]
    · rw [hh,Nat.cast_one,mul_one]
      exact Subtype.ext (folded_first (NeZero.pos k) i.val)
    · intro b hb h
      have ht := mem_range.mp hb
      have hp : 0 < 12*b*(k-b) := Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)
      simp [atIndex,not_le.mpr hp]
    · simp
  simp [hc,fold,hh]
#print axioms constant_terms

omit [NeZero k] in
private lemma termAt_mul {q x y : ℂ} {f g : PowerSeries (tame k)} (a : HasSum (termAt q f) x)
    (b : HasSum (termAt q g) y) : HasSum (termAt q (f*g)) (x*y) := by
  have h : termAt q (f*g) =
      fun n => ∑ t ∈ antidiagonal n, termAt q f t.1 * termAt q g t.2 := by
    funext n
    unfold termAt
    change (tame k).subtype (PowerSeries.coeff (R := tame k) n (f*g)) * q^n = _
    rw [PowerSeries.coeff_mul,map_sum,sum_mul]
    apply sum_congr rfl
    intro t ht
    rw [map_mul,← (mem_antidiagonal.mp ht : t.1+t.2=n),pow_add]
    simp only [Subring.coe_subtype]
    ring
  rw [h,← a.tsum_eq,← b.tsum_eq,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm a.summable.norm b.summable.norm]
  exact (summable_norm_sum_mul_antidiagonal_of_summable_norm
    a.summable.norm b.summable.norm).of_norm.hasSum

omit [NeZero k] in
private lemma termAt_pow {q x : ℂ} {f : PowerSeries (tame k)} (a : HasSum (termAt q f) x) (m : ℕ) :
    HasSum (termAt q (f^m)) (x^m) := by
  induction m with
  | zero =>
    rw [pow_zero, pow_zero]
    refine (hasSum_ite_eq (0:ℕ) (1:ℂ)).congr_fun ?_
    intro i
    by_cases hi : i = 0 <;> simp [termAt,hi]
  | succ m ih => rw [pow_succ,pow_succ]; exact termAt_mul ih a

def productExpansion (a : Lift) (i : ZMod k) (m : ℕ) : PowerSeries (tame k) :=
  expansion a i * expansion a (0 : ZMod k)^m

/-- Every slash of the integral-weight product has tame integral coefficients
after the single, uniform shift (m+1)k². -/
theorem product_hasSum (a : Lift) (i : ZMod k) (m : ℕ)
    (hm : 24*k^2 ∣ m+1) (τ : ℍ) :
    HasSum (termAt (param k τ) (productExpansion a i m))
      (param k τ^((m+1)*k^2) * (product i m ∣[wt m] a.mat) τ) := by
  have h := expansion_hasSum a (0 : ZMod k) τ
  rw [ZMod.val_zero] at h
  have h' := termAt_mul (expansion_hasSum a i τ) (termAt_pow h m)
  rw [productExpansion,slash_product i m hm,mul_comm (m+1),pow_mul,pow_succ]
  rw [mul_pow] at h'
  convert h' using 1
  ring
#print axioms product_hasSum

end Chen43.Theta.Level
end

/-! A common number field and bounded denominators. -/

open Finset UpperHalfPlane
open scoped MatrixGroups ModularGroup Matrix
open ModularGroup
noncomputable section
namespace Chen43.Theta.Level
variable {k : ℕ} [NeZero k]

/-- The entire finite set of matrix entries, including inverse maps. -/
def alphabet (k : ℕ) [NeZero k] : Set ℂ :=
  ⋃ i : ZMod k, ⋃ j : ZMod k, (Set.range (rho k)).image (fun A => A i j)

private lemma alphabet_finite (k : ℕ) [NeZero k] : (alphabet k).Finite :=
  Set.finite_iUnion fun _ => Set.finite_iUnion fun _ => (finite_image k).image _

private lemma alphabet_mem (a : Lift) (i j : ZMod k) : rho k a i j ∈ alphabet k :=
  Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j,rho k a,⟨a,rfl⟩,rfl⟩⟩

private lemma clear_alphabet {z : ℂ} (hz : z ∈ alphabet k) :
    ∃ d : ℕ, IsIntegral ℤ ((k:ℂ)^d*z) := by
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hz
  obtain ⟨j,A,⟨a,rfl⟩,rfl⟩ := Set.mem_iUnion.mp hi
  obtain ⟨d,u,e⟩ := (rho_spec (k := k) a).entries i j
  exact ⟨d,by rw [← e]; exact u.property⟩

private lemma algebraic_alphabet {z : ℂ} (hz : z ∈ alphabet k) : IsIntegral ℚ z := by
  obtain ⟨d,hd⟩ := clear_alphabet hz
  apply IsAlgebraic.isIntegral
  apply IsAlgebraic.of_smul_isIntegral (y := (k:ℚ)^d)
  · rw [isNilpotent_iff_eq_zero]
    exact pow_ne_zero _ (by exact_mod_cast NeZero.ne k)
  · rw [Algebra.smul_def,map_pow,map_natCast]
    exact hd.tower_top

/-- One field and one denominator for this entire coefficient sequence. -/
def BoundedAt (K : IntermediateField ℚ ℂ) (d : ℕ) (f : PowerSeries (tame k)) : Prop :=
  ∀ n, (PowerSeries.coeff (R := tame k) n f : ℂ) ∈ K ∧
    IsIntegral ℤ ((k:ℂ)^d * (PowerSeries.coeff (R := tame k) n f : ℂ))

omit [NeZero k] in
private lemma BoundedAt.mul {K : IntermediateField ℚ ℂ} {d e : ℕ} {f g : PowerSeries (tame k)}
    (hf : BoundedAt K d f) (hg : BoundedAt K e g) : BoundedAt K (d+e) (f*g) := by
  intro n
  have aux : (PowerSeries.coeff (R := tame k) n (f*g) : ℂ) =
      ∑ t ∈ antidiagonal n, (PowerSeries.coeff (R := tame k) t.1 f : ℂ) * (PowerSeries.coeff (R := tame k) t.2 g : ℂ) := by
    change (tame k).subtype (PowerSeries.coeff (R := tame k) n (f*g)) = _
    rw [PowerSeries.coeff_mul,map_sum]
    exact sum_congr rfl (fun t _ => map_mul (tame k).subtype _ _)
  rw [aux,mul_sum,pow_add]
  constructor
  · exact K.sum_mem (fun t _ => K.mul_mem (hf t.1).1 (hg t.2).1)
  · refine IsIntegral.sum _ (fun t _ => ?_)
    rw [mul_mul_mul_comm]
    exact (hf t.1).2.mul (hg t.2).2

omit [NeZero k] in
private lemma BoundedAt.pow {K : IntermediateField ℚ ℂ} {d : ℕ} {f : PowerSeries (tame k)}
    (hf : BoundedAt K d f) (m : ℕ) : BoundedAt K (d*m) (f^m) := by
  induction m with
  | zero =>
    intro n
    by_cases h : n = 0
    · simp [h,isIntegral_one]
    · simp [h,isIntegral_zero]
  | succ m ih =>
    rw [pow_succ,Nat.mul_succ]
    exact ih.mul hf

/-- A finite extension of ℚ and a power of k work for every word and every degree.
Products cost only the corresponding power of that same denominator. -/
theorem bounded_denominators (k : ℕ) [NeZero k] :
    ∃ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K ∧ ∃ d : ℕ,
      (∀ a : Lift, ∀ i j : ZMod k, rho k a i j ∈ K ∧ IsIntegral ℤ ((k:ℂ)^d * rho k a i j)) ∧
      (∀ a : Lift, ∀ i : ZMod k, BoundedAt K d (expansion a i)) ∧
      (∀ a : Lift, ∀ i : ZMod k, ∀ m : ℕ, BoundedAt K (d*(m+1)) (productExpansion a i m)) := by
  let K := IntermediateField.adjoin ℚ (alphabet k)
  have : Finite (alphabet k) := (alphabet_finite k).to_subtype
  have hK : FiniteDimensional ℚ K :=
    IntermediateField.finiteDimensional_adjoin (fun _ hx => algebraic_alphabet hx)
  choose f hf using fun z : alphabet k => clear_alphabet z.property
  obtain ⟨d,hd⟩ := (Set.finite_range f).bddAbove
  have hA (a : Lift) (i j : ZMod k) :
      rho k a i j ∈ K ∧ IsIntegral ℤ ((k:ℂ)^d * rho k a i j) := by
    let z : alphabet k := ⟨rho k a i j,alphabet_mem a i j⟩
    refine ⟨IntermediateField.subset_adjoin ℚ _ z.property,?_⟩
    obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le (hd (Set.mem_range_self z))
    rw [hs,add_comm,pow_add,mul_assoc]
    exact ((isIntegral_natCast (R := ℤ) (B := ℂ) k).pow s).mul (hf z)
  have hE (a : Lift) (i : ZMod k) : BoundedAt K d (expansion a i) := by
    intro n
    rw [expansion_coeff,mul_sum]
    constructor
    · exact K.sum_mem fun j _ => K.mul_mem (hA a i j).1 (K.natCast_mem _)
    · apply IsIntegral.sum
      intro j _
      rw [← mul_assoc]
      exact (hA a i j).2.mul (isIntegral_natCast _)
  refine ⟨K,hK,d,hA,hE,?_⟩
  intro a i m
  rw [Nat.mul_succ,add_comm]
  exact (hE a i).mul ((hE a 0).pow m)
#print axioms bounded_denominators

end Chen43.Theta.Level
end

/-! Matching the reduction at the two specified cusps. -/

open Finset UpperHalfPlane
open scoped MatrixGroups ModularGroup Matrix
open ModularGroup
noncomputable section
namespace Chen43.Theta.Level
variable {k : ℕ} [NeZero k]

variable {F : Type*} [Field F]

def reducedWeights (π : tame k →+* F) (i : ZMod k) (j : ℕ) : F :=
  π (sUnit k * inc k (weight (NeZero.pos k) i.val j))

theorem first_weight (π : tame k →+* F) (i : ZMod k) :
    reducedWeights π i 0 ≠ 0 := by
  have h : weight (NeZero.pos k) i.val 0 = 1 := Subtype.ext (folded_first (NeZero.pos k) i.val)
  rw [reducedWeights,h,map_one,mul_one]
  exact ((scale_unit (k := k)).map π).ne_zero
#print axioms first_weight

theorem infinity_row (π : tame k →+* F) (i : ZMod k) :
    PowerSeries.map π (expansion 1 i) = component F k (fold i) := by
  ext n
  rw [PowerSeries.coeff_map,infinity_coeff,map_natCast,component,PowerSeries.coeff_mk,atIndex]
  split <;> simp
#print axioms infinity_row

theorem inversion_row (π : tame k →+* F) (i : ZMod k) :
    PowerSeries.map π (expansion (Lift.principal S) i) = row k (reducedWeights π i) := by
  ext n
  rw [PowerSeries.coeff_map,inversion_coeff,cuspCoeff,map_sum,mul_sum,map_sum,row,map_sum]
  apply sum_congr rfl
  intro j _
  rw [PowerSeries.coeff_smul,smul_eq_mul,reducedWeights,component,PowerSeries.coeff_mk,
    map_mul (inc k),map_natCast,← mul_assoc,map_mul π,map_natCast,atIndex]
  split <;> simp
#print axioms inversion_row

/-- Both products are in exactly the original component and row convention.
The exponent m is used for the auxiliary zero-charge factor at both cusps. -/
theorem reduced_products (π : tame k →+* F) (i : ZMod k) (m : ℕ) :
    (PowerSeries.map π (productExpansion 1 i m) =
      component F k (fold i) * component F k 0 ^ m) ∧
    (PowerSeries.map π (productExpansion (Lift.principal S) i m) =
      row k (reducedWeights π i) * row k (reducedWeights π 0) ^ m) := by
  constructor
  · rw [productExpansion,map_mul,map_pow,infinity_row,infinity_row]
    simp [fold]
  · rw [productExpansion,map_mul,map_pow,inversion_row,inversion_row]
#print axioms reduced_products

/-- Subtracting the product pole (1+pb)k² gives the same residue as for one row. -/
theorem pole_residue (p k b n : ℕ) (hp : 0 < p) :
    (n:ZMod p) - ((p:ZMod p)*b+1)*(k:ZMod p)^2 = (residue p k n : ZMod p) := by
  rw [residue,ZMod.natCast_mod,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub hp,
    Nat.cast_one,ZMod.natCast_self]
  ring
#print axioms pole_residue

end Chen43.Theta.Level
end


end

/-! Projection algebra, from Reduction.lean. -/
namespace Chen43
open Finset
section Series
variable {F : Type*} [Field F]

noncomputable def project (p k a : ℕ) (g : PowerSeries F) : PowerSeries F :=
  PowerSeries.mk fun r => if residue p k r = a then PowerSeries.coeff r g else 0

private theorem project_coeff (p k a r : ℕ) (g : PowerSeries F) :
    PowerSeries.coeff r (project p k a g) =
      if residue p k r = a then PowerSeries.coeff r g else 0 :=
  PowerSeries.coeff_mk _ _

private theorem pth_power {p r : ℕ} [Fact p.Prime] [CharP F p] (g : PowerSeries F)
    (h : ¬p ∣ r) : PowerSeries.coeff r (g^p) = 0 := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have eq : PowerSeries.map (frobenius F p) (PowerSeries.expand p hp g) = g^p :=
    MvPowerSeries.map_frobenius_expand p hp (f := g)
  rw [← eq, PowerSeries.coeff_map, PowerSeries.coeff_expand_of_not_dvd p hp g h, map_zero]

private theorem project_mul {p : ℕ} [Fact p.Prime] [CharP F p] (k a : ℕ)
    (g h : PowerSeries F) :
    project p k a (g*h^p) = project p k a g * h^p := by
  ext r
  rw [project_coeff, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  rw [ite_sum_zero]
  refine sum_congr rfl ?_
  intro x hx
  rw [project_coeff]
  by_cases d : p ∣ x.2
  · have hx' := mem_antidiagonal.mp hx
    have eq : residue p k r = residue p k x.1 := by
      have H : x.2 ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr d
      rw [← hx']
      have h0 : x.1+x.2 ≡ x.1 [MOD p] := by simpa only [add_zero] using H.add_left x.1
      exact h0.add_right ((p-1)*k^2)
    rw [eq]
    split <;> simp
  · rw [pth_power h d]
    simp




private theorem coprime {p k : ℕ} (e : Eligible p k) : Nat.Coprime p (24*k) := by
  apply Nat.Coprime.mul_right
  · rcases e with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> decide
  · apply (eligible_prime e).coprime_iff_not_dvd.mpr
    rw [Nat.dvd_iff_mod_eq_zero]
    rcases e with ⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩ <;> omega

private theorem progression_zero {p k j δ : ℕ} [CharP F p]
    (e : Eligible p k) (hδ : δ < p) (cong : Congruence p k j δ) :
    project p k (residue p k (pos k j δ)) (component F k j) = 0 := by
  ext r
  rw [project_coeff, map_zero]
  split
  next hr =>
    by_contra nz
    obtain ⟨n,rfl,hn⟩ := support (p := p) nz
    have hr' : pos k j n + (p-1)*k^2 ≡ pos k j δ + (p-1)*k^2 [MOD p] := hr
    have hn' : n ≡ δ [MOD p] := by
      apply Nat.ModEq.cancel_left_of_coprime (coprime e)
      exact Nat.ModEq.add_left_cancel' (12*j*(k-j))
        (Nat.ModEq.add_right_cancel' ((p-1)*k^2) hr')
    have hn0 : n%p = δ := Eq.trans hn' (Nat.mod_eq_of_lt hδ)
    apply hn
    have eq : p*(n/p)+δ = n := by rw [← hn0, Nat.div_add_mod]
    exact eq ▸ cong (n/p)
  next => rfl





end Series
end Chen43

/-! Existing positive direction, analytic descent, and group lemmas. -/
namespace Chen43
open Finset

def Simultaneous (p k : ℕ) : Prop :=
  ∀ j δ : ℕ, 2*j ≤ k → δ < p → Canonical p k j δ → Congruence p k j δ

namespace Transfer

open AddMonoidAlgebra
private abbrev Series (p : ℕ) := AddMonoidAlgebra (ZMod p) (ℤ × ℤ)

variable {p : ℕ}

private noncomputable def bin (p : ℕ) (m z : ℤ) : Series p := single (m,z) 1 + 1

private noncomputable def truncP (p k : ℕ) : ℕ → Series p
  | 0 => bin p 0 1 ^ k
  | m+1 => bin p (m+1) 1 ^ k * (bin p (m+1) (-1) ^ k * truncP p k m)

private def NN (f : Series p) : Prop := ∀ n z : ℤ, n < 0 → f.coeff (n,z) = 0

private lemma bin_apply (f : Series p) (m t : ℤ) (k : ℕ) (n z : ℤ) :
    (bin p m t ^ k * f).coeff (n,z) =
      ∑ a ∈ range (k+1), (k.choose a : ZMod p) *
        f.coeff (n-(a:ℤ)*m, z-(a:ℤ)*t) := by
  rw [bin, add_pow, sum_mul, coeff_sum, Finsupp.finsetSum_apply]
  apply sum_congr rfl
  intro a _
  rw [one_pow, mul_one, single_pow, one_pow, mul_assoc, coeff_single_mul_apply,
    one_mul, ← nsmul_eq_mul, coeff_smul, Finsupp.smul_apply, nsmul_eq_mul]
  congr 2
  ext <;> simp [sub_eq_add_neg, add_comm]

private lemma nn_one : NN (1 : Series p) := by
  intro n z hn
  rw [one_def, coeff_single, Finsupp.single_apply, if_neg]
  intro he
  have := congrArg Prod.fst he
  simp at this
  omega

private lemma nn_bin {f : Series p} (hf : NN f) {m : ℤ} (hm : 0 ≤ m) (t : ℤ) (k : ℕ) :
    NN (bin p m t ^ k * f) := by
  intro n z hn
  rw [bin_apply]
  apply sum_eq_zero
  intro a _
  rw [hf _ _ (by nlinarith [mul_nonneg (Int.natCast_nonneg a) hm]), mul_zero]

private lemma nn_trunc (p k m : ℕ) : NN (truncP p k m) := by
  induction m with
  | zero =>
    rw [truncP, ← mul_one (bin p 0 1 ^ k)]
    exact nn_bin nn_one le_rfl _ _
  | succ m ih =>
    rw [truncP]
    exact nn_bin (nn_bin ih (by omega) _ _) (by omega) _ _

private lemma layer_step {f : Series p} (hf : NN f) (k n m : ℕ) (hm : 0 < m) (t z : ℤ) :
    (bin p m t ^ k * f).coeff (n,z) =
      ∑ a ∈ range (n/m+1), (k.choose a : ZMod p) *
        f.coeff (↑(n-a*m : ℕ), z-(a:ℤ)*t) := by
  rw [bin_apply]
  let g := fun a : ℕ => (k.choose a : ZMod p) * f.coeff ((n:ℤ)-(a:ℤ)*m,z-(a:ℤ)*t)
  trans ∑ a ∈ range (max k (n/m)+1), g a
  · apply sum_subset (range_mono (by omega))
    intro a _ ha
    rw [mem_range] at ha
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
  · symm
    apply sum_subset_zero_on_sdiff (range_mono (by omega))
    · intro a ha
      have h := (mem_sdiff.mp ha).2
      rw [mem_range] at h
      have h' : n < a*m := lt_of_not_ge (fun b => by
        have := (Nat.le_div_iff_mul_le hm).mpr b
        omega)
      dsimp only [g]
      rw [hf _ _ (by rw [← Int.natCast_mul]; omega), mul_zero]
    · intro a ha
      rw [mem_range] at ha
      dsimp only [g]
      rw [Int.natCast_sub ((Nat.le_div_iff_mul_le hm).mp (by omega)), Int.natCast_mul]

private lemma initial (p k n : ℕ) (z : ℤ) :
    (truncP p k 0).coeff (n,z) = (layer k 0 n z : ZMod p) := by
  rw [truncP, ← mul_one (bin p 0 1 ^ k), bin_apply, layer]
  simp only [mul_zero, sub_zero, mul_one, one_def, coeff_single,
    Finsupp.single_apply, show (0 : ℤ × ℤ) = (0,0) from rfl, Prod.mk.injEq]
  by_cases h : n = 0 ∧ 0 ≤ z
  · rw [if_pos h, sum_eq_single z.toNat]
    · simp [h.1, Int.toNat_of_nonneg h.2]
    · intro b _ hb
      rw [if_neg (by intro he; omega), mul_zero]
    · intro hz
      rw [mem_range] at hz
      rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
  · rw [if_neg h, Nat.cast_zero]
    apply sum_eq_zero
    intro a _
    rw [if_neg (by intro he; omega), mul_zero]

private lemma exact_coeff (p k m n : ℕ) (z : ℤ) :
    (truncP p k m).coeff (n,z) = (layer k m n z : ZMod p) := by
  induction m generalizing n z with
  | zero => exact initial p k n z
  | succ m ih =>
    rw [truncP, ← Int.natCast_succ, layer_step
      (nn_bin (nn_trunc p k m) (by omega) _ _) _ _ _ (by omega), layer, Nat.cast_sum]
    apply sum_congr rfl
    intro a _
    rw [layer_step (nn_trunc p k m) _ _ _ (by omega), mul_sum, Nat.cast_sum]
    apply sum_congr rfl
    intro b _
    simp only [mul_one, mul_neg_one, sub_neg_eq_add, Nat.sub_sub, ← add_mul,
      ih, Nat.cast_mul, mul_assoc]

private lemma ignore_top {f : Series p} (hf : NN f) (t : ℤ) (k n m : ℕ) (hn : n < m)
    (z : ℤ) : (bin p m t ^ k * f).coeff (n,z) = f.coeff (n,z) := by
  rw [layer_step hf k n m (by omega) t z, Nat.div_eq_of_lt hn]
  simp

private lemma stable_coeff (p k m n : ℕ) (hm : n ≤ m) (z : ℤ) :
    (truncP p k m).coeff (n,z) = (truncP p k n).coeff (n,z) := by
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m h ih =>
    rw [truncP, ← Int.natCast_succ, ignore_top
      (nn_bin (nn_trunc p k m) (by omega) _ _) _ _ _ _ (by omega),
      ignore_top (nn_trunc p k m) _ _ _ _ (by omega), ih]

private noncomputable def atQ (p k : ℕ) (n z : ℤ) : ZMod p :=
  (truncP p k n.toNat).coeff (n,z)

private lemma read_atQ (p k m : ℕ) (n z : ℤ) (hm : n ≤ m) :
    (truncP p k m).coeff (n,z) = atQ p k n z := by
  unfold atQ
  by_cases hn : 0 ≤ n
  · lift n to ℕ using hn
    exact stable_coeff _ _ _ _ (by omega) _
  · rw [nn_trunc _ _ _ _ _ (by omega), nn_trunc _ _ _ _ _ (by omega)]

private lemma canonical_coeff (p k n j : ℕ) :
    atQ p k n j = (cp k j n : ZMod p) := by
  simpa only [atQ, cp, Int.toNat_natCast] using exact_coeff p k n n j

private def reflectZ : (ℤ × ℤ) ≃+ (ℤ × ℤ) where
  toFun a := (a.1,-a.2)
  invFun a := (a.1,-a.2)
  left_inv a := by simp
  right_inv a := by simp
  map_add' a b := by ext <;> simp [add_comm]

private def shiftZ : (ℤ × ℤ) ≃+ (ℤ × ℤ) where
  toFun a := (a.1+a.2,-a.2)
  invFun a := (a.1+a.2,-a.2)
  left_inv a := by simp
  right_inv a := by simp
  map_add' a b := by ext <;> simp <;> ring

private lemma reflect_trunc (p k m : ℕ) :
    mapDomainRingEquiv (ZMod p) reflectZ (truncP p k m) =
      single (0,-(k:ℤ)) 1 * truncP p k m := by
  induction m with
  | zero =>
    rw [truncP, map_pow]
    have e : mapDomainRingEquiv (ZMod p) reflectZ (bin p 0 1) =
        single (0,-1) 1 * bin p 0 1 := by
      simp [bin, reflectZ, mul_add, single_mul_single, one_def, add_comm]
    rw [e, mul_pow, single_pow]
    simp
  | succ m ih =>
    rw [truncP, map_mul, map_mul, map_pow, map_pow, ih]
    have e (a b : ℤ) : mapDomainRingEquiv (ZMod p) reflectZ (bin p a b) = bin p a (-b) := by
      simp [bin,reflectZ]
    rw [e,e,neg_neg]
    ring

private lemma reflection (p k : ℕ) (n z : ℤ) :
    atQ p k n z = atQ p k n ((k:ℤ)-z) := by
  have h := congrArg (fun f : Series p => f.coeff (n,-z)) (reflect_trunc p k n.toNat)
  simp only [coeff_mapDomainRingEquiv, Finsupp.equivMapDomain_apply, coeff_single_mul_apply,
    one_mul] at h
  change (truncP p k n.toNat).coeff (n,- -z) =
    (truncP p k n.toNat).coeff (-(0,-(k:ℤ))+(n,-z)) at h
  rw [neg_neg, show -(0,-(k:ℤ))+(n,-z) = (n,(k:ℤ)-z) by ext <;> simp [sub_eq_add_neg]] at h
  exact h

private lemma shift_trunc (p k m : ℕ) :
    mapDomainRingEquiv (ZMod p) shiftZ (bin p (m+1) (-1) ^ k * truncP p k m) =
      bin p (m+1) (-1) ^ k * truncP p k m := by
  have e (a b : ℤ) : mapDomainRingEquiv (ZMod p) shiftZ (bin p a b) = bin p (a+b) (-b) := by
    simp [bin,shiftZ]
  induction m with
  | zero =>
    rw [truncP, map_mul, map_pow, map_pow, e,e]
    norm_num [mul_comm]
  | succ m ih =>
    rw [truncP, map_mul, map_mul, ih, map_pow, map_pow, e, e]
    rw [show ((↑(m+1 : ℕ) : ℤ)+1)+ -1 = (m:ℤ)+1 by omega,
      show (m:ℤ)+1+1 = (↑(m+1 : ℕ) : ℤ)+1 by omega, neg_neg]
    ring

private lemma translation (p k : ℕ) (n z : ℤ) :
    atQ p k n z = atQ p k (n+z) (-z) := by
  let m := n.toNat+(n+z).toNat
  have hd (a b : ℤ) (ha : a ≤ m) :
      (bin p (m+1) (-1) ^ k * truncP p k m).coeff (a,b) = atQ p k a b := by
    rw [← read_atQ p k m a b ha]
    by_cases h : 0 ≤ a
    · lift a to ℕ using h
      rw [← Int.natCast_succ, ignore_top (nn_trunc _ _ _) _ _ _ _ (by omega)]
    · rw [nn_bin (nn_trunc _ _ _) (by omega) _ _ _ _ (by omega),
        nn_trunc _ _ _ _ _ (by omega)]
  have h := congrArg (fun f : Series p => f.coeff (n,z)) (shift_trunc p k m)
  rw [coeff_mapDomainRingEquiv, Finsupp.equivMapDomain_apply] at h
  change (bin p (m+1) (-1) ^ k * truncP p k m).coeff (n+z,-z) =
    (bin p (m+1) (-1) ^ k * truncP p k m).coeff (n,z) at h
  rw [hd _ _ (by omega), hd _ _ (by omega)] at h
  exact h.symm

/-- The normalized discriminant, valid also for signed temporary charges. -/
private def disc (p k : ℕ) (n z : ℤ) : ZMod p :=
  24*(k:ZMod p)*n + 2*(k:ZMod p)^2 - 3*((k:ZMod p)-2*z)^2

private lemma disc_reflect (p k : ℕ) (n z : ℤ) :
    disc p k n ((k:ℤ)-z) = disc p k n z := by
  unfold disc
  push_cast
  ring

private lemma disc_shift (p k : ℕ) (n z : ℤ) :
    disc p k (n+z) (-z) = disc p k n z := by
  unfold disc
  push_cast
  ring

private lemma disc_nat (p k j n : ℕ) (hj : 2*j ≤ k) :
    disc p k n j = 0 ↔ Canonical p k j n := by
  rw [Canonical, ← ZMod.natCast_eq_natCast_iff, disc, sub_eq_zero]
  push_cast [Nat.cast_sub hj]
  rfl

private lemma all_charges (k : ℕ) (hp : 0 < p) :
    Simultaneous p k ↔ ∀ n z : ℤ, disc p k n z = 0 → atQ p k n z = 0 := by
  constructor
  · intro H
    suffices h : ∀ d : ℕ, ∀ n z : ℤ, n ≤ d → disc p k n z = 0 → atQ p k n z = 0 by
      intro n z hd
      exact h n.toNat n z (by omega) hd
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      have small (n z : ℤ) (hn : n ≤ d) (hz : 2*z ≤ k) (he : disc p k n z = 0) :
          atQ p k n z = 0 := by
        by_cases hn' : 0 ≤ n
        · by_cases hz' : 0 ≤ z
          · lift n to ℕ using hn'
            lift z to ℕ using hz'
            have hj : 2*z ≤ k := by omega
            have hcanon : Canonical p k z (n%p) := by
              rw [← disc_nat p k z _ hj]
              simpa [disc] using he
            have hc := H z (n%p) hj (Nat.mod_lt n hp) hcanon (n/p)
            rw [Nat.div_add_mod] at hc
            rw [canonical_coeff, ZMod.natCast_eq_zero_iff]
            exact hc
          · rw [translation]
            by_cases hneg : n+z < 0
            · exact nn_trunc _ _ _ _ _ hneg
            exact ih (n+z).toNat (by omega) (n+z) (-z) (by omega)
              (by rw [disc_shift]; exact he)
        · exact nn_trunc _ _ _ _ _ (by omega)
      intro n z hn he
      by_cases hz : 2*z ≤ k
      · exact small n z hn hz he
      rw [reflection]
      exact small _ _ hn (by omega) (by rw [disc_reflect]; exact he)
  · intro H j δ hj _ hc n
    rw [← ZMod.natCast_eq_zero_iff, ← canonical_coeff]
    apply H
    rw [← disc_nat _ _ _ _ hj] at hc
    simpa [disc] using hc

private def Vanishes (k m : ℕ) (f : Series p) : Prop :=
  ∀ n z : ℤ, n ≤ m → disc p k n z = 0 → f.coeff (n,z) = 0

private lemma all_trunc (k : ℕ) (hp : 0 < p) :
    Simultaneous p k ↔ ∀ m : ℕ, Vanishes k m (truncP p k m) := by
  rw [all_charges _ hp]
  constructor
  · intro h m n z hn he
    rw [read_atQ p k m n z hn, h n z he]
  · intro h n z he
    exact h n.toNat n z (by omega) he

private lemma move_disc (p k : ℕ) (n z a b : ℤ) :
    disc p k (-(p:ℤ)*a+n) (-(p:ℤ)*b+z) = disc p k n z := by
  simp [disc]

private lemma frob_bin [Fact p.Prime] (a b : ℤ) :
    bin p a b ^ p = bin p (p*a) (p*b) := by
  let : CharP (Series p) p := by
    apply (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
    rw [natCast_def, ZMod.natCast_self, single_zero]
  rw [bin, add_pow_char, one_pow, single_pow, one_pow]
  simp [bin]

private lemma bin_iff [Fact p.Prime] (k m : ℕ) (f : Series p) (a b : ℤ)
    (ha : 0 ≤ a) (hb : 0 < 2*a+b) :
    Vanishes k m (bin p a b ^ p * f) ↔ Vanishes k m f := by
  classical
  have pp : 0 < (p:ℤ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have eq (n z : ℤ) :
      (bin p a b ^ p * f).coeff (n,z) =
        f.coeff (-(p:ℤ)*a+n,-(p:ℤ)*b+z) + f.coeff (n,z) := by
    rw [frob_bin, bin, add_mul, one_mul, coeff_add, Finsupp.add_apply,
      coeff_single_mul_apply, one_mul]
    simp [neg_mul]
  constructor
  · intro H n z hn he
    by_contra hnz
    let s := f.coeff.support.filter (fun t => t.1 ≤ (m:ℤ) ∧ disc p k t.1 t.2 = 0)
    have hmem : (n,z) ∈ s := mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hnz,hn,he⟩
    obtain ⟨⟨i,j⟩,hij,hmin⟩ := s.exists_min_image (fun t => 2*t.1+t.2) ⟨_,hmem⟩
    obtain ⟨hc,h₁,h₂⟩ := mem_filter.mp hij
    have h₃ := Finsupp.mem_support_iff.mp hc
    have h₄ := H i j h₁ h₂
    rw [eq] at h₄
    have h₅ : f.coeff (-(p:ℤ)*a+i,-(p:ℤ)*b+j) ≠ 0 := by
      intro hz
      rw [hz, zero_add] at h₄
      exact h₃ h₄
    change i ≤ (m:ℤ) at h₁
    have h₆ : (-(p:ℤ)*a+i,-(p:ℤ)*b+j) ∈ s :=
      mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr h₅,
        show -(p:ℤ)*a+i ≤ m by nlinarith,
        (move_disc _ _ _ _ _ _).trans h₂⟩
    have hm := hmin _ h₆
    dsimp only at hm
    nlinarith [mul_pos pp hb]
  · intro h n z hn he
    rw [eq, h n z hn he, add_zero, h _ _ (by nlinarith) ((move_disc _ _ _ _ _ _).trans he)]

private lemma color_mul (p k l m : ℕ) :
    truncP p (k+l) m = truncP p k m * truncP p l m := by
  induction m with
  | zero => rw [truncP, truncP, truncP, pow_add]
  | succ m ih => rw [truncP, truncP, truncP, pow_add, pow_add, ih]; ring

private lemma remove_color [Fact p.Prime] (k m l : ℕ) (f : Series p) :
    Vanishes k m (truncP p p l * f) ↔ Vanishes k m f := by
  induction l with
  | zero =>
    rw [truncP]
    exact bin_iff k m f 0 1 le_rfl (by decide)
  | succ l ih =>
    rw [truncP, mul_assoc, mul_assoc,
      bin_iff k m _ _ _ (by omega) (by omega), bin_iff k m _ _ _ (by omega) (by omega), ih]

end Transfer

open Transfer

/-- Chen's transfer in both directions, including all temporary signed charges. -/
theorem simultaneous_add_prime (p k : ℕ) [Fact p.Prime] :
    Simultaneous p (k+p) ↔ Simultaneous p k := by
  have hp := (Fact.out : p.Prime).pos
  rw [all_trunc _ hp, all_trunc _ hp]
  apply forall_congr'
  intro m
  have eq : disc p (k+p) = disc p k := by funext n z; simp [disc]
  rw [color_mul, mul_comm, ← remove_color k m m (truncP p k m)]
  unfold Vanishes
  rw [eq]

#print axioms simultaneous_add_prime

/-- Simultaneous congruences depend only on the color residue. -/
theorem simultaneous_remainder (p k : ℕ) [Fact p.Prime] :
    Simultaneous p k ↔ Simultaneous p (k%p) := by
  have h (i : ℕ) : Simultaneous p (p*i+k%p) ↔ Simultaneous p (k%p) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.mul_succ, Nat.add_right_comm, simultaneous_add_prime, ih]
  simpa only [Nat.div_add_mod] using h (k/p)

/-- Eight base assertions, with no fixed upper bound on the degree or on n. -/
def Seeds : Prop :=
  (Simultaneous 5 1 ∧ Simultaneous 5 2) ∧
  (Simultaneous 7 1 ∧ Simultaneous 7 4 ∧ Simultaneous 7 5) ∧
  (Simultaneous 11 1 ∧ Simultaneous 11 5 ∧ Simultaneous 11 7)

/-- Exact reduction of the sufficiency direction. The small base assertions still
quantify over every term of their arithmetic progressions. -/
theorem canonical_iff_seeds :
    (∀ p k : ℕ, Eligible p k → Simultaneous p k) ↔ Seeds := by
  constructor
  · intro h
    unfold Seeds
    repeat' first | constructor | exact h _ _ (by unfold Eligible; decide)
  · rintro ⟨⟨s₁,s₂⟩,⟨t₁,t₄,t₅⟩,⟨u₁,u₅,u₇⟩⟩ p k e
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    have : Fact (Nat.Prime 11) := ⟨by decide⟩
    rcases e with ⟨rfl,h|h⟩ | ⟨rfl,h|h|h⟩ | ⟨rfl,h|h|h⟩ <;>
      rw [simultaneous_remainder, h] <;> assumption

#print axioms simultaneous_remainder
#print axioms canonical_iff_seeds

set_option maxHeartbeats 900000 in
/-- The first term test for each base assertion, computed in the kernel. -/
theorem seed_first {p k j δ : ℕ} (e : Eligible p k) (hk : k < p)
    (hj : 2*j ≤ k) (hd : δ < p) (hc : Canonical p k j δ) :
    p ∣ cp k j δ := by
  have h : (p=5 ∧ (k=1 ∨ k=2)) ∨ (p=7 ∧ (k=1 ∨ k=4 ∨ k=5)) ∨
      (p=11 ∧ (k=1 ∨ k=5 ∨ k=7)) := by
    unfold Eligible at e
    omega
  have f : ∀ i : Fin (k/2+1), ∀ d : Fin p,
      (24*k*d.val + 2*k^2)%p = (3*(k-2*i.val)^2)%p → p ∣ cp k i.val d.val := by
    rcases h with ⟨rfl,rfl|rfl⟩ | ⟨rfl,rfl|rfl|rfl⟩ | ⟨rfl,rfl|rfl|rfl⟩ <;> decide +kernel
  exact f ⟨j,by omega⟩ ⟨δ,hd⟩ hc

#print axioms seed_first

/-- The numerical inequality in the derivative argument for every seed. -/
theorem seed_weight_bound {p k : ℕ} (e : Eligible p k) (hk : k < p) :
    2*(p^2-1+(p-1)/2) < 24*p + (p-k) := by
  rcases e with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> omega

#print axioms seed_weight_bound
end Chen43
/-! A formal power series version of the symmetric polynomial argument.
The degree is the number of surviving factors, so no division by it is needed. -/
namespace Chen43
namespace Orbit
open Finset PowerSeries

variable {F ι : Type*} [Field F] [Fintype ι]

/-- Sum of all products of a fixed number of distinct indexed factors. -/
noncomputable def elementary (f : ι → PowerSeries F) (s : ℕ) : PowerSeries F :=
  ∑ t ∈ univ.powersetCard s, ∏ i ∈ t, f i

private lemma last_nonzero (f : ι → PowerSeries F)
    (S : Finset ι) (hs : ∀ i, i ∈ S ↔ f i ≠ 0) :
    elementary f S.card = ∏ i ∈ S, f i := by
  classical
  rw [elementary, sum_eq_single S]
  · intro t ht hne
    obtain ⟨-,hc⟩ := mem_powersetCard.mp ht
    by_contra nz
    apply hne
    apply eq_of_subset_of_card_le _ hc.ge
    intro i hi
    rw [hs]
    intro hz
    exact nz (prod_eq_zero hi hz)
  · exact fun h => (h (mem_powersetCard.mpr ⟨subset_univ _, rfl⟩)).elim

/-- For level one take D = Delta and J = E4 cubed in the parameter Q, with q = Q^N.
The polynomial has homogeneous degree L in the two weight-12 forms. -/
def Triangle (D J v : PowerSeries F) (L : ℕ) : Prop :=
  ∃ c : ℕ → F, v = ∑ r ∈ range (L+1), c r • (D^r * J^(L-r))

private lemma initial_order {N L : ℕ} {D J v : PowerSeries F}
    (hN : 0 < N) (hD : D.order = N) (hJ : J.order = 0)
    (h : Triangle D J v L) (hv : v ≠ 0) :
    v.order ≤ ↑(N*L) := by
  classical
  obtain ⟨c,rfl⟩ := h
  let s := (range (L+1)).filter fun r => c r ≠ 0
  have hn : s.Nonempty := by
    by_contra he
    apply hv
    apply sum_eq_zero
    intro r hr
    have hz : c r = 0 := by
      by_contra nz
      exact he ⟨r,mem_filter.mpr ⟨hr,nz⟩⟩
    rw [hz, zero_smul]
  obtain ⟨r,hr,hmin⟩ := s.exists_min_image id hn
  obtain ⟨hrng,hnz⟩ := mem_filter.mp hr
  have bound : r ≤ L := Nat.le_of_lt_succ (mem_range.mp hrng)
  have ord (a : ℕ) : (D^a * J^(L-a)).order = ↑(N*a) := by
    rw [order_mul, order_pow, order_pow, hD, hJ, smul_zero, add_zero,
      nsmul_eq_mul, Nat.cast_mul, mul_comm]
  refine le_trans (order_le (N*r) ?_) (by exact_mod_cast Nat.mul_le_mul_left N bound)
  rw [map_sum, sum_eq_single r]
  · rw [coeff_smul, smul_eq_mul]
    exact mul_ne_zero hnz (order_eq_nat.mp (ord r)).1
  · intro a ha hne
    by_cases hz : c a = 0
    · rw [hz, zero_smul, map_zero]
    have hle : r ≤ a := hmin a (mem_filter.mpr ⟨ha,hz⟩)
    have hlt := Nat.mul_lt_mul_of_pos_left (lt_of_le_of_ne hle (Ne.symm hne)) hN
    rw [coeff_smul, coeff_of_lt_order _ (by rw [ord]; exact_mod_cast hlt), smul_zero]
  · exact fun h => (h hrng).elim

/-- The characteristic-p symmetric polynomial criterion. The weight bound uses the
nonzero factors only, even when an orbit has zero factors after reduction. -/
theorem symmetric_vanishing {N w t : ℕ} (hN : 0 < N) (hlt : N*w < 12*t)
    (f : ι → PowerSeries F) (D J : PowerSeries F)
    (hD : D.order = N) (hJ : J.order = 0)
    (h : ∀ s, 0 < s → s ≤ Fintype.card ι → Triangle D J ((elementary f s)^12) (w*s))
    (hord : ∀ i, ↑t ≤ (f i).order) : ∀ i, f i = 0 := by
  classical
  intro i
  by_contra hi
  let S := univ.filter fun j => f j ≠ 0
  have hs (j : ι) : j ∈ S ↔ f j ≠ 0 := by simp [S]
  have hp : 0 < S.card := card_pos.mpr ⟨i,(hs i).mpr hi⟩
  have hf : (∏ j ∈ S, f j) ≠ 0 := prod_ne_zero_iff.mpr (fun j hj => (hs j).mp hj)
  have htri := h S.card hp (card_le_univ S)
  rw [last_nonzero f S hs] at htri
  have hb := initial_order hN hD hJ htri (pow_ne_zero _ hf)
  have hlow : ↑(t*S.card) ≤ (∏ j ∈ S, f j).order := by
    rw [order_prod]
    have hl := sum_le_sum (s := S) (fun j _ => hord j)
    simpa only [sum_const, nsmul_eq_mul, Nat.cast_mul, mul_comm] using hl
  have hineq : 12*(t*S.card) ≤ N*(w*S.card) := by
    rw [order_pow, nsmul_eq_mul] at hb
    have haux := le_trans (mul_le_mul_right hlow (12 : ℕ∞)) hb
    exact_mod_cast haux
  rw [← mul_assoc, ← mul_assoc N] at hineq
  exact (not_le.mpr (Nat.mul_lt_mul_of_pos_right hlt hp)) hineq

#print axioms symmetric_vanishing

/-- Terms of the original series on the discriminant-zero class. -/
noncomputable def selected (F : Type*) [Field F] (p k j : ℕ) : PowerSeries F :=
  PowerSeries.mk fun n =>
    if (24*k*n + 2*k^2)%p = (3*(k-2*j)^2)%p then (cp k j n : F) else 0

private lemma selected_early {p k N : ℕ} [CharP F p] (hN : 0 < N)
    (e : Eligible p k) (hk : k < p) {j : ℕ} (hj : 2*j ≤ k) :
    ↑(N*p) ≤ (expand N hN.ne' (selected F p k j)).order := by
  apply nat_le_order
  intro n hn
  by_cases hd : N ∣ n
  · obtain ⟨r,rfl⟩ := hd
    rw [coeff_expand_mul, selected, coeff_mk]
    split
    next he =>
      exact (CharP.cast_eq_zero_iff F p _).mpr
        (seed_first e hk hj (Nat.lt_of_mul_lt_mul_left hn) he)
    next => rfl
  · exact coeff_expand_of_not_dvd _ _ _ hd

private lemma selected_zero {p k j N : ℕ} [CharP F p] (hN : 0 < N)
    (h : expand N hN.ne' (selected F p k j) = 0) {δ : ℕ}
    (hc : Canonical p k j δ) : Congruence p k j δ := by
  intro n
  have eq := congrArg (coeff (N*(p*n+δ))) h
  rw [coeff_expand_mul, selected, coeff_mk, map_zero] at eq
  have hm : 24*k*(p*n+δ)+2*k^2 ≡ 3*(k-2*j)^2 [MOD p] := by
    apply Nat.ModEq.trans _ hc
    exact (((Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right p n)).add_right δ).mul_left
      (24*k)).add_right (2*k^2) |>.trans (by rw [zero_add])
  unfold Nat.ModEq at hm
  rw [if_pos hm] at eq
  exact (CharP.cast_eq_zero_iff F p _).mp eq

/-- A purely algebraic test for the two-sided color reduction's base cases.
The row and triangular identities are the remaining analytic input. -/
theorem seed_of_symmetric_identities {p k j N : ℕ} [CharP F p]
    (hN : 0 < N) (e : Eligible p k) (hk : k < p)
    (f : ι → PowerSeries F) (D J : PowerSeries F)
    (hD : D.order = N) (hJ : J.order = 0)
    (rows : ∀ i, ∃ b : ℕ → PowerSeries F,
      f i = ∑ l ∈ range (k/2+1), b l * expand N hN.ne' (selected F p k l))
    (base : ∃ i, ∃ b : PowerSeries F, b ≠ 0 ∧
      f i = b * expand N hN.ne' (selected F p k j))
    (tri : ∀ s, 0 < s → s ≤ Fintype.card ι →
      Triangle D J ((elementary f s)^12) ((p^2-1+(p-1)/2)*s))
    {δ : ℕ} (hc : Canonical p k j δ) : Congruence p k j δ := by
  have hw : p^2-1+(p-1)/2 < 12*p := by
    rcases e with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide
  have hlt : N*(p^2-1+(p-1)/2) < 12*(N*p) := by
    simpa only [mul_left_comm] using Nat.mul_lt_mul_of_pos_left hw hN
  have high (i : ι) : ↑(N*p) ≤ (f i).order := by
    obtain ⟨b,hb⟩ := rows i
    rw [hb]
    apply nat_le_order
    intro n hn
    rw [map_sum]
    apply sum_eq_zero
    intro l hl
    rw [mem_range] at hl
    apply coeff_of_lt_order
    rw [order_mul]
    have ht := selected_early (F := F) hN e hk (j := l) (by omega)
    exact lt_of_lt_of_le (by exact_mod_cast hn : (n : ℕ∞) < ↑(N*p)) (ht.trans le_add_self)
  obtain ⟨i,b,hb,hf⟩ := base
  have zero := symmetric_vanishing hN hlt f D J hD hJ tri high i
  rw [hf] at zero
  exact selected_zero hN ((mul_eq_zero.mp zero).resolve_left hb) hc

#print axioms seed_of_symmetric_identities

end Orbit
end Chen43


namespace Chen43.Cusps

open Matrix Finset
open scoped MatrixGroups

section Local

variable {R : Type*} [CommRing R]

/-- Upper translations. -/
def upper (t : R) : SL(2,R) := ⟨!![1,t;0,1], by simp⟩

private def lower (t : R) : SL(2,R) := ⟨!![1,0;t,1], by simp⟩
private def turn (u : Rˣ) : SL(2,R) := ⟨!![0,-(↑u⁻¹ : R);u,0], by simp⟩

private lemma entries (g h : SL(2,R)) (i j : Fin 2) :
    (g*h) i j = g i 0 * h 0 j + g i 1 * h 1 j := by
  change (g.1 * h.1) i j = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]

private lemma entries3 (g h l : SL(2,R)) (i j : Fin 2) :
    (g*h*l) i j = (g i 0*h 0 0 + g i 1*h 1 0)*l 0 j +
      (g i 0*h 0 1 + g i 1*h 1 1)*l 1 j := by
  rw [entries (g*h) l, entries g h, entries g h]

private lemma turn_eq (u : Rˣ) :
    turn u = lower (u:R) * upper (-(↑u⁻¹ : R)) * lower (u:R) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [entries] <;> simp [turn,lower,upper]

private lemma conj_turn (u : Rˣ) (x : R) :
    turn u * upper (-(↑u⁻¹ : R)^2*x) * (turn u)⁻¹ = lower x := by
  apply mul_inv_eq_iff_eq_mul.mpr
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [entries] <;> simp [turn,lower,upper,pow_two,mul_assoc]
  ring

private lemma normalize (A : SL(2,R)) {u : Rˣ} (hu : (u:R) = A 1 0) :
    upper (-A 0 0 * (↑u⁻¹:R)) * A * upper (-A 1 1 * (↑u⁻¹:R)) = turn u := by
  have hdet : A 0 0 * A 1 1 - A 0 1 * (u:R) = 1 := by
    rw [hu, ← Matrix.det_fin_two]
    exact A.2
  have h : A 0 0*A 1 1*(↑u⁻¹:R) - A 0 1 = (↑u⁻¹:R) := by
    have he := congrArg (fun x : R => x*(↑u⁻¹:R)) hdet
    simpa [sub_mul, mul_assoc] using he
  ext i j
  rw [entries3]
  fin_cases i <;> fin_cases j <;> simp [turn,upper,← hu,mul_assoc]
  all_goals
    first
    | ring1
    | linear_combination -h
    | linear_combination h
    | linear_combination -(A 1 1) * u.val_inv

private lemma pivot [IsLocalRing R] (A : SL(2,R)) :
    IsUnit (A 0 0) ∨ IsUnit (A 1 0) := by
  obtain ⟨x,y,he⟩ := Matrix.SpecialLinearGroup.isCoprime_col A 0
  exact (IsLocalRing.isUnit_or_isUnit_of_add_one he).imp
    (fun h => (IsUnit.mul_iff.mp h).2) (fun h => (IsUnit.mul_iff.mp h).2)

private lemma all_of_upper_lower [IsLocalRing R] (L : Subgroup (SL(2,R)))
    (hu : ∀ t, upper t ∈ L) (hl : ∀ t, lower t ∈ L) (A : SL(2,R)) : A ∈ L := by
  have ht (u : Rˣ) : turn u ∈ L := by
    rw [turn_eq]
    exact L.mul_mem (L.mul_mem (hl _) (hu _)) (hl _)
  have step (g : SL(2,R)) (hg : IsUnit (g 1 0)) : g ∈ L := by
    obtain ⟨u,h⟩ := hg
    have hm := ht u
    rw [← normalize g h] at hm
    exact (L.mul_mem_cancel_left (hu _)).mp ((L.mul_mem_cancel_right (hu _)).mp hm)
  rcases pivot A with ha|hc
  · apply (L.mul_mem_cancel_left (ht 1)).mp
    apply step
    rw [entries]
    simpa [turn] using ha
  · exact step A hc

end Local

/-- Right stabilizer of the set of vanishing cusp expansions. -/
def zeroStab {G : Type*} [Group G] (Z : Set G) : Subgroup G where
  carrier := {g | ∀ x, x*g ∈ Z ↔ x ∈ Z}
  one_mem' := by intro x; rw [mul_one]
  mul_mem' := by
    intro a b ha hb x
    rw [← mul_assoc]
    exact (hb (x*a)).trans (ha x)
  inv_mem' := by
    intro a ha x
    exact (ha (x*a⁻¹)).symm.trans (by rw [inv_mul_cancel_right])

/-- The shifted vanishing test gives a subgroup because right multiplication
is a bijection on the ambient finite group. -/
theorem zeroStab_iff {G : Type*} [Group G] [Finite G] (Z : Set G) (g : G) :
    g ∈ zeroStab Z ↔ ∀ x ∈ Z, x*g ∈ Z := by
  constructor
  · intro h x hx
    exact ((show ∀ y, y*g ∈ Z ↔ y ∈ Z from h) x).mpr hx
  · intro h
    let f : Z → Z := fun x => ⟨x.val*g,h x.val x.property⟩
    have hi : Function.Injective f := by
      intro x y he
      exact Subtype.ext (mul_right_cancel (congrArg Subtype.val he))
    have hs := Finite.surjective_of_injective hi
    intro x
    refine ⟨fun hx => ?_,h x⟩
    obtain ⟨y,hy⟩ := hs ⟨x*g,hx⟩
    have eq : y.val = x := mul_right_cancel (congrArg Subtype.val hy)
    exact eq ▸ y.property

#print axioms zeroStab_iff

section Transport
variable {G I : Type*} [Group G] {p : ℕ}
variable {R : I → Type*} [∀ i, CommRing (R i)] [∀ i, IsLocalRing (R i)]
variable (K : Subgroup G) (χ : G →* (ZMod p)ˣ) (ρ : ∀ i, G →* SL(2,R i))

/-- The image attainable at one tame factor without moving the other factors
or the upper-left entry at p. -/
private def localImage (i : I) : Subgroup (SL(2,R i)) where
  carrier := {A | ∃ g ∈ K, χ g = 1 ∧ (∀ j, j ≠ i → ρ j g = 1) ∧ ρ i g = A}
  one_mem' := ⟨1, K.one_mem, map_one _, fun _ _ => map_one _, map_one _⟩
  mul_mem' := by
    rintro _ _ ⟨g,hg,hg₁,hg₂,rfl⟩ ⟨h,hh,hh₁,hh₂,rfl⟩
    refine ⟨g*h, K.mul_mem hg hh, by rw [map_mul,hg₁,hh₁,one_mul], ?_, map_mul _ _ _⟩
    intro j hj
    rw [map_mul,hg₂ j hj, hh₂ j hj, one_mul]
  inv_mem' := by
    rintro _ ⟨g,hg,hg₁,hg₂,rfl⟩
    refine ⟨g⁻¹, K.inv_mem hg, by rw [map_inv,hg₁,inv_one], ?_, map_inv _ _⟩
    intro j hj
    rw [map_inv,hg₂ j hj,inv_one]

omit [∀ i, IsLocalRing (R i)] in
private lemma local_conj (i : I) (g : G) (hg : g ∈ K)
    {A : SL(2,R i)} (ha : A ∈ localImage K χ ρ i) :
    ρ i g * A * (ρ i g)⁻¹ ∈ localImage K χ ρ i := by
  obtain ⟨h,hh,hχ,hρ,rfl⟩ := ha
  refine ⟨g*h*g⁻¹,K.mul_mem (K.mul_mem hg hh) (K.inv_mem hg), ?_, ?_, ?_⟩
  · simp [hχ]
  · intro j hj
    simp [hρ j hj]
  · simp

private lemma full_local (i : I)
    (translations : ∀ t, upper t ∈ localImage K χ ρ i)
    (witness : ∃ g ∈ K, IsUnit (ρ i g 1 0))
    (A : SL(2,R i)) : A ∈ localImage K χ ρ i := by
  obtain ⟨g,hg,u,hu⟩ := witness
  obtain ⟨g₁,hg₁,_,_,eq₁⟩ := translations (-(ρ i g) 0 0 * (↑u⁻¹:R i))
  obtain ⟨g₂,hg₂,_,_,eq₂⟩ := translations (-(ρ i g) 1 1 * (↑u⁻¹:R i))
  have h : ρ i (g₁*g*g₂) = turn u := by
    rw [map_mul,map_mul,eq₁,eq₂,normalize _ hu]
  apply all_of_upper_lower _ translations
  intro t
  rw [← conj_turn u t, ← h]
  exact local_conj K χ ρ i _ (K.mul_mem (K.mul_mem hg₁ hg) hg₂) (translations _)


end Transport
end Chen43.Cusps


namespace Chen43.LevelOne
open UpperHalfPlane ModularForm ModularFormClass MatrixGroups EisensteinSeries Finset
open PowerSeries

variable {R : Type*} [CommRing R]
local notation "Δ" => ModularForm.discriminant
local notation "J₀" => (qExpansion 1 E₄)^3

private lemma constantCoeff_map (ι : R →+* ℂ) (f : PowerSeries R) :
    constantCoeff (PowerSeries.map ι f) = ι (constantCoeff f) := by
  rw [← coeff_zero_eq_constantCoeff, coeff_map, coeff_zero_eq_constantCoeff]

private lemma divide_delta {D v : PowerSeries R}
    (hd0 : constantCoeff D = 0) (hd1 : coeff 1 D = 1) (hv : constantCoeff v = 0) :
    ∃ g : PowerSeries R, v = D*g := by
  obtain ⟨u,hu⟩ := X_dvd_iff.mpr hd0
  have hunit : IsUnit u := by
    apply isUnit_iff_constantCoeff.mpr
    rw [hu] at hd1
    change coeff (0+1) (X*u) = 1 at hd1
    rw [coeff_succ_X_mul, coeff_zero_eq_constantCoeff] at hd1
    rw [hd1]
    exact isUnit_one
  obtain ⟨w,hw⟩ := X_dvd_iff.mpr hv
  obtain ⟨g,hg⟩ := (hunit.dvd : u ∣ w)
  exact ⟨g,by rw [hu, hw, hg, mul_assoc]⟩

private noncomputable def block (L : ℕ) : ModularForm 𝒮ℒ ((L:ℤ)*12) :=
  ModularForm.mcast (by ring) ((E₄.pow 3).pow L)

private lemma block_q (L : ℕ) : qExpansion 1 (block L) = J₀^L := by
  rw [block, ModularForm.qExpansion_mcast,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]

private lemma const_J : constantCoeff J₀ = 1 := by
  rw [map_pow, ← coeff_zero_eq_constantCoeff]
  have h : coeff 0 (qExpansion 1 E₄) = 1 :=
    E_qExpansion_coeff_zero (k := 4) (by decide) ⟨2,rfl⟩
  rw [h,one_pow]

private lemma const_delta : constantCoeff (qExpansion 1 Δ) = 0 := by
  rw [← coeff_zero_eq_constantCoeff]
  exact PowerSeries.coeff_of_lt_order _ (by rw [discriminant_qExpansion_order]; simp)

private lemma smul_C (x : ℂ) (v : PowerSeries ℂ) : x • v = C x * v := by
  ext n
  rw [coeff_smul, coeff_C_mul, smul_eq_mul]

/-- Integral triangular expansion of a genuine holomorphic modular form of level one.
It suffices to take a common ring of definition for v, Delta and E4 cubed. -/
theorem integral_coordinates (ι : R →+* ℂ) (hi : Function.Injective ι)
    (D J : PowerSeries R) (hD : PowerSeries.map ι D = qExpansion 1 Δ)
    (hJ : PowerSeries.map ι J = J₀)
    (L : ℕ) (f : ModularForm 𝒮ℒ ((L:ℤ)*12)) (v : PowerSeries R)
    (hv : PowerSeries.map ι v = qExpansion 1 f) :
    ∃ c : ℕ → R, v = ∑ a ∈ range (L+1), C (c a) * (D^a * J^(L-a)) := by
  have h₀ : constantCoeff D = 0 := by
    apply hi
    rw [← constantCoeff_map, hD, const_delta, map_zero]
  have h₁ : coeff 1 D = 1 := by
    apply hi
    rw [← coeff_map, hD, discriminant_qExpansion_coeff_one, map_one]
  have hJ₀ : constantCoeff J = 1 := by
    apply hi
    rw [← constantCoeff_map, hJ, const_J, map_one]
  induction L generalizing v with
  | zero =>
    let b := constantCoeff v
    let F := f - (ι b) • block 0
    have eq : qExpansion 1 F = PowerSeries.map ι (v - C b) := by
      unfold F
      rw [FunLike.coe_sub, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL f
        ((ι b) • block 0), FunLike.coe_smul,
        ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL _ (block 0), block_q,
        pow_zero, smul_C, mul_one, map_sub, map_C, hv]
    have hz : F = 0 := by
      apply ModularForm.sturm_bound_levelOne
      rw [eq]
      have hle : 1 ≤ (PowerSeries.map ι (v-C b)).order := by
        rw [one_le_order_iff_constCoeff_eq_zero]
        rw [constantCoeff_map, map_sub, constantCoeff_C, show constantCoeff v = b from rfl,
          sub_self, map_zero]
      exact lt_of_lt_of_le (by norm_num) hle
    have hv0 : v-C b = 0 := by
      apply PowerSeries.map_injective ι hi
      rw [← eq, hz, map_zero]
      exact (ModularForm.qExpansion_eq_zero_iff one_pos one_mem_strictPeriods_SL _).mpr rfl
    exact ⟨fun _ => b, by simpa using sub_eq_zero.mp hv0⟩
  | succ L ih =>
    let b := constantCoeff v
    let F := f - (ι b) • block (L+1)
    let w := v - C b * J^(L+1)
    have eq : qExpansion 1 F = PowerSeries.map ι w := by
      unfold F w
      rw [FunLike.coe_sub, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL f
        ((ι b) • block (L+1)), FunLike.coe_smul,
        ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL _ (block (L+1)), block_q,
        smul_C, map_sub, map_mul, map_C, map_pow, hJ, hv]
    have hw : constantCoeff w = 0 := by
      simp [w,b,hJ₀]
    have hz : coeff 0 (qExpansion 1 F) = 0 := by
      rw [eq, coeff_zero_eq_constantCoeff, constantCoeff_map, hw, map_zero]
    obtain ⟨g,hg⟩ := divide_delta h₀ h₁ hw
    let G : ModularForm 𝒮ℒ ((L:ℤ)*12) := ModularForm.mcast (by push_cast; ring)
      (CuspForm.discriminantEquiv (ModularForm.toCuspForm F hz))
    have hgq : PowerSeries.map ι g = qExpansion 1 G := by
      have hn : qExpansion 1 Δ ≠ 0 :=
        PowerSeries.order_finite_iff_ne_zero.mp (by rw [discriminant_qExpansion_order]; simp)
      apply mul_left_cancel₀ hn
      rw [hg, map_mul, hD] at eq
      exact eq.symm.trans (qExpansion_eq_qExpansion_discriminant_mul F hz)
    obtain ⟨c,hc⟩ := ih G g hgq
    refine ⟨fun n => Nat.casesOn n b c, ?_⟩
    rw [sum_range_succ']
    change v = (∑ a ∈ range (L+1), C (c a) * (D^(a+1) * J^(L+1-(a+1)))) +
      C b * (D^0 * J^(L+1-0))
    rw [pow_zero, one_mul, Nat.sub_zero, ← sub_eq_iff_eq_add]
    change w = _
    rw [hg, hc, Finset.mul_sum]
    apply sum_congr rfl
    intro a _
    rw [Nat.add_sub_add_right, pow_succ]
    ring

#print axioms integral_coordinates


open scoped ArithmeticFunction.sigma

private lemma e4_lift (ι : R →+* ℂ) :
    ∃ v : PowerSeries R, PowerSeries.map ι v = qExpansion 1 E₄ := by
  refine ⟨PowerSeries.mk (fun n => if n = 0 then 1 else 240 * (σ 3 n : R)), ?_⟩
  ext n
  rw [coeff_map, coeff_mk, E_qExpansion_coeff _ ⟨2,rfl⟩]
  split
  · simp
  · norm_num [show bernoulli 4 = -1/30 by decide +kernel]
    exact Or.inl (map_ofNat ι 240)

private lemma e6_lift (ι : R →+* ℂ) :
    ∃ v : PowerSeries R, PowerSeries.map ι v = qExpansion 1 E₆ := by
  refine ⟨PowerSeries.mk (fun n => if n = 0 then 1 else -504 * (σ 5 n : R)), ?_⟩
  ext n
  rw [coeff_map, coeff_mk, E_qExpansion_coeff _ ⟨3,rfl⟩]
  split
  · simp
  · norm_num [show bernoulli 6 = 1/42 by decide +kernel]
    exact Or.inl (map_ofNat ι 504)

private lemma q_delta :
    qExpansion 1 Δ = C (1/1728 : ℂ) * (J₀ - (qExpansion 1 E₆)^2) := by
  let h₄ : ModularForm 𝒮ℒ 12 := ModularForm.mcast (by decide) (E₄.pow 3)
  let h₆ : ModularForm 𝒮ℒ 12 := ModularForm.mcast (by decide) (E₆.pow 2)
  have eq : Δ = (1/1728 : ℂ) • (h₄ - h₆) := by
    ext z
    change Δ z = 1 / 1728 * (E₄ z ^ 3 - E₆ z ^ 2)
    rw [discriminant_eq_E₄_cube_sub_E₆_sq]
    ring
  have eq' := ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL
    (1/1728 : ℂ) (h₄-h₆)
  rw [FunLike.coe_sub] at eq'
  rw [eq, eq', smul_eq_C_mul,
      ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL h₄ h₆]
  simp only [h₄,h₆,ModularForm.qExpansion_mcast,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]

/-- Existence of the two integral series over a ring in which 1728 is invertible. -/
theorem level_one_generators (ι : R →+* ℂ) (h : IsUnit (1728 : R)) :
    ∃ D J : PowerSeries R, PowerSeries.map ι D = qExpansion 1 Δ ∧
      PowerSeries.map ι J = J₀ := by
  obtain ⟨a,ha⟩ := e4_lift ι
  obtain ⟨b,hb⟩ := e6_lift ι
  obtain ⟨u,hu⟩ := h
  have hinv : ι (↑u⁻¹:R) = (1/1728:ℂ) := by
    apply (eq_div_iff (by norm_num : (1728:ℂ) ≠ 0)).mpr
    have hmul := congrArg ι u.inv_val
    rw [map_mul,hu,map_one] at hmul
    rw [map_ofNat] at hmul
    exact hmul
  refine ⟨C (↑u⁻¹:R) * (a^3-b^2), a^3, ?_, by rw [map_pow,ha]⟩
  rw [map_mul,map_C,hinv,map_sub,map_pow,map_pow,ha,hb,q_delta]

#print axioms level_one_generators

/-- Pass the integral basis identity to a residue field and a chosen cusp width. -/
theorem reduced_coordinates {F : Type*} [Field F] (ι : R →+* ℂ) (hi : Function.Injective ι)
    (π : R →+* F) (N : ℕ) (hn : N ≠ 0)
    (D J : PowerSeries R) (hD : PowerSeries.map ι D = qExpansion 1 Δ)
    (hJ : PowerSeries.map ι J = J₀)
    (L : ℕ) (f : ModularForm 𝒮ℒ ((L:ℤ)*12)) (v : PowerSeries R)
    (hv : PowerSeries.map ι v = qExpansion 1 f) :
    ∃ c : ℕ → F, expand N hn (PowerSeries.map π v) =
      ∑ a ∈ range (L+1), c a • ((expand N hn (PowerSeries.map π D))^a *
        (expand N hn (PowerSeries.map π J))^(L-a)) := by
  obtain ⟨c,hc⟩ := integral_coordinates ι hi D J hD hJ L f v hv
  refine ⟨fun i => π (c i), ?_⟩
  rw [hc]
  simp only [map_sum, map_mul, map_C, map_pow, expand_C, smul_eq_C_mul]

#print axioms reduced_coordinates

/-- Both basis generators retain their initial terms at every residue place. -/
theorem reduced_orders {F : Type*} [Field F] (ι : R →+* ℂ) (hi : Function.Injective ι)
    (π : R →+* F) (N : ℕ) (hn : N ≠ 0)
    (D J : PowerSeries R) (hD : PowerSeries.map ι D = qExpansion 1 Δ)
    (hJ : PowerSeries.map ι J = J₀) :
    (expand N hn (PowerSeries.map π D)).order = N ∧
    (expand N hn (PowerSeries.map π J)).order = 0 := by
  have h₀ : constantCoeff D = 0 := by
    apply hi
    rw [← constantCoeff_map, hD, const_delta, map_zero]
  have h₁ : coeff 1 D = 1 := by
    apply hi
    rw [← coeff_map, hD, discriminant_qExpansion_coeff_one, map_one]
  have hJ₀ : constantCoeff J = 1 := by
    apply hi
    rw [← constantCoeff_map, hJ, const_J, map_one]
  constructor
  · apply order_eq_nat.mpr
    constructor
    · rw [coeff_expand]
      simp [Nat.div_self (Nat.pos_of_ne_zero hn), h₁]
    · intro i hi'
      rw [coeff_expand]
      split
      · rw [Nat.div_eq_of_lt hi',coeff_map,coeff_zero_eq_constantCoeff,h₀,map_zero]
      · rfl
  · change (expand N hn (PowerSeries.map π J)).order = ↑(0:ℕ)
    apply order_eq_nat.mpr
    refine ⟨?_,fun i h => by omega⟩
    rw [coeff_zero_eq_constantCoeff, constantCoeff_expand, ← coeff_zero_eq_constantCoeff,
      coeff_map, coeff_zero_eq_constantCoeff,hJ₀,map_one]
    exact one_ne_zero

#print axioms reduced_orders

end Chen43.LevelOne

/-! Symmetric polynomial descent and change of Fourier parameter for an actual
finite slash family. The widths and coefficients are kept explicit. -/
namespace Chen43.Analytic

open UpperHalfPlane ModularForm ModularFormClass MatrixGroups Finset
open PowerSeries
open scoped ModularForm Manifold
local notation "qq" => Function.Periodic.qParam

private lemma param_pow (N : ℕ) (hp : 0 < N) (z : ℍ) :
    (qq (N:ℝ) z)^N = qq 1 z := by
  have hn : (N:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  unfold Function.Periodic.qParam
  rw [← Complex.exp_nat_mul, Complex.ofReal_natCast, Complex.ofReal_one, div_one]
  congr 1
  field_simp

/-- At level one the Laurent parameter q^(1/N) has the expected stride. -/
theorem width {k : ℤ} (N : ℕ) (hp : 0 < N) (f : ModularForm 𝒮ℒ k) :
    qExpansion (N:ℝ) f = expand N hp.ne' (qExpansion 1 f) := by
  have h : (N:ℝ) ∈ (𝒮ℒ).strictPeriods := by
    simpa using (𝒮ℒ).strictPeriods.nsmul_mem one_mem_strictPeriods_SL N
  have hi : Function.Injective (fun m : ℕ => N*m) := fun _ _ he => Nat.eq_of_mul_eq_mul_left hp he
  symm
  ext n
  refine ModularFormClass.qExpansion_coeff_unique (f := f)
    (c := fun m => coeff m (expand N hp.ne' (qExpansion 1 f)))
    (by exact_mod_cast hp) h ?_ n
  intro z
  rw [← hi.hasSum_iff]
  · simpa only [Function.comp_def, coeff_expand_mul, smul_eq_mul, pow_mul, param_pow N hp] using
      ModularForm.hasSum_qExpansion f one_pos one_mem_strictPeriods_SL z
  · intro m hm
    have hnd : ¬ N ∣ m := fun ⟨q,hq⟩ => hm ⟨q,hq.symm⟩
    rw [coeff_expand_of_not_dvd _ _ _ hnd, zero_smul]

variable {I : Type*} {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetPlusMinusOne]
variable {k : ℤ} {h : ℝ}

private lemma prod_form (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods)
    (f : I → ModularForm Γ k) (s : Finset I) :
    ∃ g : ModularForm Γ (k*s.card), (g : ℍ → ℂ) = ∏ i ∈ s, ⇑(f i) ∧
      qExpansion h g = ∏ i ∈ s, qExpansion h (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨ModularForm.mcast (by simp) (1 : ModularForm Γ 0), ?_, ?_⟩
    · rw [prod_empty]; rfl
    · simp only [ModularForm.qExpansion_mcast, ModularForm.qExpansion_one, prod_empty]
  | @insert i s hi ih =>
    obtain ⟨g,hg,hq⟩ := ih
    refine ⟨ModularForm.mcast (by rw [card_insert_of_notMem hi]; push_cast; ring)
      ((f i).mul g), ?_, ?_⟩
    · rw [coe_mcast, ModularForm.coe_mul, hg, prod_insert hi]
    · rw [ModularForm.qExpansion_mcast, ModularForm.qExpansion_mul hh hΓ, hq, prod_insert hi]

private lemma sum_form (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods)
    (f : I → ModularForm Γ k) (s : ℕ) (t : Finset (Finset I)) (ht : ∀ u ∈ t, u.card = s) :
    ∃ g : ModularForm Γ (k*s), (g : ℍ → ℂ) = ∑ u ∈ t, ∏ i ∈ u, ⇑(f i) ∧
      qExpansion h g = ∑ u ∈ t, ∏ i ∈ u, qExpansion h (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨0,?_,?_⟩
    · simp
    · simp [qExpansion_zero]
  | @insert a t ha ih =>
    obtain ⟨g,hg,hq⟩ := ih (fun u hu => ht _ (mem_insert_of_mem hu))
    have he := prod_form hh hΓ f a
    rw [ht _ (mem_insert_self _ _)] at he
    obtain ⟨g',hg',hq'⟩ := he
    refine ⟨g'+g,?_,?_⟩
    · rw [FunLike.coe_add, hg', hg, sum_insert ha]
    · rw [FunLike.coe_add, ModularForm.qExpansion_add hh hΓ g' g, hq', hq, sum_insert ha]

private lemma reindex [Fintype I] (e : Equiv.Perm I) (f : I → ℍ → ℂ) (s : ℕ) :
    (∑ t ∈ univ.powersetCard s, ∏ i ∈ t, f (e i)) =
      ∑ t ∈ univ.powersetCard s, ∏ i ∈ t, f i := by
  have he := powersetCard_map e.toEmbedding s univ
  rw [map_univ_of_surjective e.surjective] at he
  symm
  conv_lhs => rw [he, sum_map]
  apply sum_congr rfl
  intro t _
  exact prod_map t e.toEmbedding f

/-- A family stable under the level-one slash action yields actual level-one
forms whose expansions are its elementary symmetric functions. -/
theorem descend [Γ.IsArithmetic] [Fintype I] (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods)
    (f : I → ModularForm Γ k)
    (stable : ∀ γ : GL (Fin 2) ℝ, γ ∈ 𝒮ℒ →
      ∃ e : Equiv.Perm I, ∀ i, (⇑(f i)) ∣[k] γ = ⇑(f (e i))) (s : ℕ) :
    ∃ g : ModularForm 𝒮ℒ (k*s),
      qExpansion h g = ∑ t ∈ univ.powersetCard s, ∏ i ∈ t, qExpansion h (f i) := by
  obtain ⟨g,hg,hq⟩ := sum_form hh hΓ f s (univ.powersetCard s)
    (fun _ ht => (mem_powersetCard.mp ht).2)
  have hsl : ∀ γ : GL (Fin 2) ℝ, γ ∈ 𝒮ℒ → (⇑g) ∣[k*s] γ = ⇑g := by
    intro γ hγ
    obtain ⟨e,he⟩ := stable γ hγ
    rw [hg, SlashAction.sum_slash]
    refine Eq.trans ?_ (reindex e (fun i => ⇑(f i)) s)
    apply sum_congr rfl
    intro t ht
    have hcard := (mem_powersetCard.mp ht).2
    have hdet := Subgroup.HasDetPlusMinusOne.abs_det hγ
    rw [← hcard, ModularForm.prod_slash, hdet, one_zpow, one_smul]
    exact prod_congr rfl (fun i _ => he i)
  let G : ModularForm 𝒮ℒ (k*s) :=
    { toFun := g
      slash_action_eq' := hsl
      holo' := g.holo'
      bdd_at_cusps' := fun {_} hc => g.bdd_at_cusps'
        ((Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z Γ).mpr hc) }
  exact ⟨G,hq⟩

#print axioms width
#print axioms descend
end Chen43.Analytic

/-! Interface between the complex descent and the formal characteristic-p arguments. -/
namespace Chen43.Analytic

open UpperHalfPlane ModularForm ModularFormClass MatrixGroups Finset PowerSeries Orbit LevelOne EisensteinSeries
open scoped ModularForm
variable {R F I : Type*} [CommRing R] [Field F] [Fintype I]
variable {N : ℕ}

/-- The reduced series arise from a holomorphic family on an arithmetic subgroup.
The level-one action permutes the family in characteristic zero. -/
def Realized (ι : R →+* ℂ) (π : R →+* F) (N w : ℕ) (v : I → PowerSeries F) : Prop :=
  ∃ (Γ : Subgroup (GL (Fin 2) ℝ)), Γ.HasDetPlusMinusOne ∧ Γ.IsArithmetic ∧
    (N:ℝ) ∈ Γ.strictPeriods ∧
    ∃ (f : I → ModularForm Γ (w:ℤ)) (r : I → PowerSeries R),
      (∀ γ : GL (Fin 2) ℝ, γ ∈ 𝒮ℒ →
        ∃ e : Equiv.Perm I, ∀ i, (⇑(f i)) ∣[(w:ℤ)] γ = ⇑(f (e i))) ∧
      (∀ i, PowerSeries.map ι (r i) = qExpansion (N:ℝ) (f i)) ∧
      ∀ i, PowerSeries.map π (r i) = v i

private lemma pullback (ι : R →+* ℂ) (hin : Function.Injective ι) (hn : 0 < N)
    {k : ℤ} (g : ModularForm 𝒮ℒ k) (v : PowerSeries R)
    (hv : PowerSeries.map ι v = qExpansion (N:ℝ) g) :
    ∃ r : PowerSeries R, PowerSeries.map ι r = qExpansion 1 g ∧ expand N hn.ne' r = v := by
  rw [width N hn] at hv
  let r := PowerSeries.mk (fun i => coeff (N*i) v)
  have hq : PowerSeries.map ι r = qExpansion 1 g := by
    ext i
    rw [coeff_map]
    simp only [r,coeff_mk]
    rw [← coeff_map,hv,coeff_expand_mul]
  refine ⟨r,hq,?_⟩
  apply PowerSeries.map_injective ι hin
  rw [map_expand, hq, hv]

private lemma symmetric_map (ι : R →+* ℂ) (r : I → PowerSeries R) (s : ℕ) :
    PowerSeries.map ι (∑ t ∈ univ.powersetCard s, ∏ i ∈ t, r i) =
      ∑ t ∈ univ.powersetCard s, ∏ i ∈ t, PowerSeries.map ι (r i) := by
  simp only [map_sum,map_prod]

set_option maxHeartbeats 700000 in
private lemma realized_triangle (ι : R →+* ℂ) (hin : Function.Injective ι)
    (π : R →+* F) (hn : 0 < N)
    (D J : PowerSeries R) (hD : PowerSeries.map ι D = qExpansion 1 ModularForm.discriminant)
    (hJ : PowerSeries.map ι J = (qExpansion 1 E₄)^3)
    {w : ℕ} {v : I → PowerSeries F} (hr : Realized ι π N w v)
    (s m L : ℕ) (hm : m*(w*s) = L*12) :
    Triangle (expand N hn.ne' (PowerSeries.map π D))
      (expand N hn.ne' (PowerSeries.map π J)) ((elementary v s)^m) L := by
  obtain ⟨Γ,hdet,hari,hΓ,f,r,hf,hc,hred⟩ := hr
  obtain ⟨g,hg⟩ := descend (by exact_mod_cast hn) hΓ f hf s
  let H : ModularForm 𝒮ℒ ((L:ℤ)*12) :=
    ModularForm.mcast (by exact_mod_cast hm) (g.pow m)
  let u := (∑ t ∈ univ.powersetCard s, ∏ i ∈ t, r i)^m
  have hu : PowerSeries.map ι u = qExpansion (N:ℝ) H := by
    have hper : (N:ℝ) ∈ (𝒮ℒ).strictPeriods := by
      simpa using (𝒮ℒ).strictPeriods.nsmul_mem one_mem_strictPeriods_SL N
    unfold H
    rw [ModularForm.qExpansion_mcast,
      ModularForm.qExpansion_pow (by exact_mod_cast hn) hper, hg]
    dsimp only [u]
    rw [map_pow,symmetric_map]
    simp only [hc]
  obtain ⟨q,hq,hqu⟩ := pullback ι hin hn H u hu
  obtain ⟨c,eq⟩ := reduced_coordinates ι hin π N hn.ne' D J hD hJ L H q hq
  refine ⟨c,?_⟩
  rw [← eq, ← map_expand, hqu]
  simp only [elementary,u,map_pow,map_sum,map_prod,hred]

set_option maxHeartbeats 550000 in
/-- A sufficient analytic input for one seed. Neither the canonical congruence
nor an order comparison at the other cusps is assumed. -/
theorem seed_of_holomorphic_orbit {p k j : ℕ} [CharP F p] (e : Eligible p k) (hk : k < p)
    (ι : R →+* ℂ) (hin : Function.Injective ι) (hunit : IsUnit (1728:R))
    (π : R →+* F) (hn : 0 < N) (v : I → PowerSeries F)
    (hr : Realized ι π N (p^2-1+(p-1)/2) v)
    (rows : ∀ i, ∃ b : ℕ → PowerSeries F, v i =
      ∑ l ∈ range (k/2+1), b l * expand N hn.ne' (selected F p k l))
    (base : ∃ i, ∃ b : PowerSeries F, b ≠ 0 ∧
      v i = b * expand N hn.ne' (selected F p k j))
    {δ : ℕ} (hc : Canonical p k j δ) : Congruence p k j δ := by
  obtain ⟨D,J,hD,hJ⟩ := level_one_generators ι hunit
  obtain ⟨h₁,h₀⟩ := reduced_orders ι hin π N hn.ne' D J hD hJ
  refine seed_of_symmetric_identities hn e hk v _ _ h₁ h₀ rows base ?_ hc
  intro s _ _
  exact realized_triangle ι hin π hn D J hD hJ hr s 12 _ (by ring)

#print axioms seed_of_holomorphic_orbit
end Chen43.Analytic


/-! The integral model of the corrected derivative, at width 24k. -/
noncomputable section
namespace Chen43.Canon
open Finset PowerSeries
open scoped ArithmeticFunction.sigma
variable {R S F : Type*} [CommRing R] [CommRing S] [Field F] {p k j : ℕ}

def primeList (p : ℕ) : Prop := p = 5 ∨ p = 7 ∨ p = 11

private lemma prime_of_list (hp : primeList p) : p.Prime := by
  rcases hp with rfl|rfl|rfl <;> decide

private lemma list_of_eligible (e : Eligible p k) : primeList p := by
  unfold primeList
  unfold Eligible at e
  omega

private lemma positive_k (e : Eligible p k) : 0 < k := by
  unfold Eligible at e
  omega

private lemma width_pos (hk : 0 < k) : 0 < 24*k := by omega

def offset (p k j : ℕ) := k*(p-k) + 12*j*(k-j)

def weight (p t : ℕ) := (p-1)/2 + t*(p+1)

/-- The factors 691 and 24k clear all denominators simultaneously. -/
def scale (k : ℕ) := 691 * (24*k)

def aCoeff (p : ℕ) : ℤ := if p = 5 then 240 else if p = 7 then -504 else -264

def bCoeff (p : ℕ) : ℤ :=
  if p = 5 then 691*(-504) else if p = 7 then 691*480 else 65520

def aSeries (p : ℕ) : PowerSeries R :=
  PowerSeries.mk fun n => if n = 0 then 1 else (aCoeff p : R) * (σ (p-2) n : R)

def bSeries (p : ℕ) : PowerSeries R :=
  PowerSeries.mk fun n => if n = 0 then 691 else (bCoeff p : R) * (σ p n : R)

def eTwo : PowerSeries R :=
  PowerSeries.mk fun n => if n = 0 then 1 else -24 * (σ 1 n : R)

def thetaQ (f : PowerSeries R) := X * derivative R f

private lemma theta_coeff (f : PowerSeries R) (n : ℕ) :
    coeff n (thetaQ f) = (n:R) * coeff n f := by
  cases n with
  | zero => simp [thetaQ]
  | succ n =>
    rw [thetaQ, ← pow_one (X : PowerSeries R), coeff_X_pow_mul, coeff_derivative,
      Nat.cast_succ, mul_comm]

private lemma map_theta (π : R →+* S) (f : PowerSeries R) :
    PowerSeries.map π (thetaQ f) = thetaQ (PowerSeries.map π f) := by
  ext n
  rw [coeff_map,theta_coeff,theta_coeff,coeff_map,map_mul,map_natCast]

def widen (hk : 0 < k) (f : PowerSeries R) := expand (24*k) (width_pos hk).ne' f

def stepQ (p : ℕ) (hk : 0 < k) (b : ℕ) (f : PowerSeries R) :=
  C 691 * widen hk (aSeries p) * thetaQ f +
    C (2*(k:R)*b) * (widen hk (bSeries p) - C 691 * widen hk (aSeries p) * widen hk eTwo) * f

def iterQ (p : ℕ) (hk : 0 < k) (f : PowerSeries R) : ℕ → PowerSeries R
  | 0 => f
  | t+1 => stepQ p hk (weight p t) (iterQ p hk f t)

def correctedQ (p : ℕ) (hk : 0 < k) (f : PowerSeries R) :=
  C ((scale k : R)^(p-1)) * widen hk (aSeries p)^(p+1) * f - iterQ p hk f (p-1)

def project (p : ℕ) (f : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun n => if p ∣ n then coeff n f else 0

private lemma frob_nat (p : ℕ) [Fact p.Prime] [CharP F p] (n : ℕ) :
    (n:F)^p = n := by
  exact map_natCast (frobenius F p) n

private lemma sigma_reduce (p : ℕ) [Fact p.Prime] [CharP F p] (n : ℕ) :
    (σ p n : F) = (σ 1 n : F) := by
  simp only [ArithmeticFunction.sigma_apply, Nat.cast_sum, Nat.cast_pow, frob_nat p, pow_one]

private lemma a_reduce (π : R →+* F) [CharP F p] (hp : primeList p) :
    PowerSeries.map π (aSeries p) = 1 := by
  have h : (aCoeff p : F) = 0 := by
    rw [CharP.intCast_eq_zero_iff F p]
    rcases hp with rfl|rfl|rfl <;> decide
  ext n
  by_cases hn : n = 0 <;> simp [coeff_map,aSeries,hn,h,coeff_one]

private lemma b_reduce (π : R →+* F) [CharP F p] (hp : primeList p) :
    PowerSeries.map π (bSeries p) = C 691 * PowerSeries.map π eTwo := by
  have : Fact p.Prime := ⟨prime_of_list hp⟩
  have h : (bCoeff p : F) = 691 * (-24) := by
    have z : ((bCoeff p - 691*(-24) : ℤ) : F) = 0 := by
      rw [CharP.intCast_eq_zero_iff F p]
      rcases hp with rfl|rfl|rfl <;> decide
    apply sub_eq_zero.mp
    norm_num at z ⊢
    exact z
  ext n
  rw [coeff_C_mul,coeff_map,coeff_map,bSeries,eTwo,coeff_mk,coeff_mk]
  by_cases hn : n = 0 <;> simp [hn,h,sigma_reduce p,mul_assoc,map_ofNat]

/-- Each step of the scaled lift reduces to 691 times the width-parameter Euler operator. -/
theorem step_reduction (π : R →+* F) [CharP F p] (hp : primeList p)
    (hk : 0 < k) (b : ℕ) (f : PowerSeries R) :
    PowerSeries.map π (stepQ p hk b f) = C 691 * thetaQ (PowerSeries.map π f) := by
  simp only [stepQ,widen,map_add,map_mul,map_sub,map_expand,map_theta,map_C,
    a_reduce π hp,b_reduce π hp,map_one,map_ofNat,mul_one,sub_self,zero_mul,
    mul_zero,add_zero]

#print axioms step_reduction

private lemma iter_reduction (π : R →+* F) [CharP F p] (hp : primeList p)
    (hk : 0 < k) (f : PowerSeries R) (n t : ℕ) :
    coeff n (PowerSeries.map π (iterQ p hk f t)) =
      (691 * (n : F))^t * coeff n (PowerSeries.map π f) := by
  induction t with
  | zero => simp [iterQ]
  | succ t ih =>
    rw [iterQ,step_reduction π hp,coeff_C_mul,theta_coeff,ih,pow_succ']
    ring

private lemma fermat (hp : primeList p) [CharP F p] (n : ℕ) (hn : ¬p ∣ n) :
    (n:F)^(p-1) = 1 := by
  have : Fact p.Prime := ⟨prime_of_list hp⟩
  have hne : (n:F) ≠ 0 := mt (CharP.cast_eq_zero_iff F p n).mp hn
  apply mul_right_cancel₀ hne
  rw [← pow_succ, Nat.sub_add_cancel (prime_of_list hp).one_le, frob_nat p, one_mul]

private lemma scale_unit (e : Eligible p k) : ¬p ∣ scale k := by
  unfold scale
  rw [(prime_of_list (list_of_eligible e)).dvd_mul,
    (prime_of_list (list_of_eligible e)).dvd_mul]
  rcases e with ⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩ <;> simp only [Nat.dvd_iff_mod_eq_zero] <;> omega

/-- The corrected difference acts as the full zero-index filter after reduction. -/
theorem corrected_reduction (π : R →+* F) [CharP F p] (e : Eligible p k)
    (hk : 0 < k) (f : PowerSeries R) :
    PowerSeries.map π (correctedQ p hk f) = project p (PowerSeries.map π f) := by
  have hp := list_of_eligible e
  have h691 : ¬ p ∣ 691 := by rcases hp with rfl|rfl|rfl <;> decide
  have h : 0 < p-1 := by rcases hp with rfl|rfl|rfl <;> decide
  rw [correctedQ,map_sub,map_mul,map_mul,map_C,map_pow,map_natCast,
    fermat hp (scale k) (scale_unit e),map_one,one_mul,map_pow,widen,map_expand,
    a_reduce π hp,map_one,one_pow,one_mul]
  ext n
  rw [map_sub,iter_reduction π hp,project,coeff_mk]
  by_cases hn : p ∣ n
  · rw [if_pos hn,(CharP.cast_eq_zero_iff F p n).mpr hn,mul_zero,zero_pow h.ne',zero_mul,sub_zero]
  · have hn' : ¬p ∣ 691*n := by rw [(prime_of_list hp).dvd_mul]; exact not_or.mpr ⟨h691,hn⟩
    have hm := fermat (F := F) hp (691*n) hn'
    push_cast at hm
    rw [if_neg hn,hm,one_mul,sub_self]

#print axioms corrected_reduction

private lemma pth_support [CharP F p] (g : PowerSeries F) (n : ℕ) (hn : ¬p ∣ n) :
    coeff n (g ^ p) = 0 := by
  have z : (p : PowerSeries F) = 0 := by
    simpa only [map_natCast,map_zero] using congrArg (C (R := F)) (CharP.cast_eq_zero F p)
  have h : thetaQ (g^p) = 0 := by
    rw [thetaQ,derivative_pow,z,zero_mul,zero_mul,mul_zero]
  have he := congrArg (coeff n) h
  rw [theta_coeff,map_zero] at he
  exact (mul_eq_zero.mp he).resolve_left (mt (CharP.cast_eq_zero_iff F p n).mp hn)

private lemma project_pth [CharP F p] (g f : PowerSeries F) :
    project p (g^p * f) = g^p * project p f := by
  ext n
  rw [project,coeff_mk,coeff_mul,coeff_mul,ite_sum_zero]
  refine sum_congr rfl ?_
  rintro ⟨a,b⟩ hab
  have h : a+b=n := mem_antidiagonal.mp hab
  subst n
  simp only [project,coeff_mk]
  by_cases ha : p ∣ a
  · simp only [Nat.dvd_add_right ha,mul_ite,mul_zero]
  · rw [pth_support g a ha,zero_mul,zero_mul,ite_self]

private lemma index_iff (hkp : k < p) (hj : 2*j ≤ k) (n : ℕ) :
    p ∣ 24*k*n + offset p k j ↔ Canonical p k j n := by
  have he : 24*k*n + offset p k j + 3*(k-2*j)^2 = 24*k*n + 2*k^2 + p*k := by
    have hj' : j ≤ k := by omega
    unfold offset
    zify [hj,hj',hkp.le]
    ring
  have t : 24*k*n + offset p k j + 3*(k-2*j)^2 ≡ 24*k*n + 2*k^2 [MOD p] := by
    rw [he]
    exact Nat.add_mul_mod_self_left _ _ _
  rw [← Nat.modEq_zero_iff_dvd,Canonical]
  constructor
  · intro h
    exact t.symm.trans (by simpa using h.add_right (3*(k-2*j)^2))
  · intro h
    apply Nat.ModEq.add_right_cancel' (3*(k-2*j)^2)
    rw [zero_add]
    exact t.trans h

def liftZ (R : Type*) [CommRing R] := PowerSeries.map (Int.castRingHom R)

def bareQ (R : Type*) [CommRing R] (p : ℕ) (hk : 0 < k) (j : ℕ) : PowerSeries R :=
  X ^ offset p k j * widen hk (liftZ R (Theta.charges k j))

def unitQ (R : Type*) [CommRing R] (hk : 0 < k) : PowerSeries R :=
  widen hk (liftZ R Theta.euler)

def seedQ (R : Type*) [CommRing R] (p : ℕ) (hk : 0 < k) (j : ℕ) : PowerSeries R :=
  (unitQ R hk)^p * bareQ R p hk j

def multiplier (F : Type*) [Field F] (p : ℕ) (hk : 0 < k) (j : ℕ) : PowerSeries F :=
  (unitQ F hk)^p * X ^ offset p k j

private lemma liftZ_map (π : R →+* S) (f : PowerSeries ℤ) :
    PowerSeries.map π (liftZ R f) = liftZ S f := by
  ext n
  simp [liftZ,coeff_map]

private lemma seed_map (π : R →+* S) (p : ℕ) (hk : 0 < k) (j : ℕ) :
    PowerSeries.map π (seedQ R p hk j) = seedQ S p hk j := by
  simp only [seedQ,unitQ,bareQ,widen,map_mul,map_pow,map_X,map_expand,liftZ_map]

private lemma project_bare (F : Type*) [Field F] (hk : 0 < k) (hkp : k < p) (hj : 2*j ≤ k) :
    project p (bareQ F p hk j) = X^offset p k j * widen hk (Orbit.selected F p k j) := by
  ext n
  rw [project,coeff_mk,bareQ,coeff_X_pow_mul',coeff_X_pow_mul']
  by_cases ho : offset p k j ≤ n
  · rw [if_pos ho,if_pos ho,widen,widen]
    by_cases hd : 24*k ∣ n - offset p k j
    · obtain ⟨m,hm⟩ := hd
      have he : n = 24*k*m + offset p k j := by omega
      rw [hm,coeff_expand_mul,coeff_expand_mul,liftZ,coeff_map,Theta.charges_cp,
        Orbit.selected,coeff_mk,he]
      have hiff := index_iff hkp hj m
      unfold Canonical Nat.ModEq at hiff
      simp only [hiff,Int.coe_castRingHom,Int.cast_natCast]
    · rw [coeff_expand_of_not_dvd _ _ _ hd,coeff_expand_of_not_dvd _ _ _ hd,ite_self]
  · simp [ho]

/-- No division by an eta product is needed in the reduction. -/
theorem multiplier_ne (F : Type*) [Field F] (p : ℕ) (hk : 0 < k) (j : ℕ) :
    multiplier F p hk j ≠ 0 := by
  have h : constantCoeff (unitQ F hk) = 1 := by
    rw [unitQ,widen,constantCoeff_expand,← coeff_zero_eq_constantCoeff_apply,
      liftZ,coeff_map,Theta.euler,coeff_mk,Theta.E]
    simp
  have hne : unitQ F hk ≠ 0 := by
    intro he
    rw [he,map_zero] at h
    exact zero_ne_one h
  exact mul_ne_zero (pow_ne_zero _ hne) (pow_ne_zero _ X_ne_zero)

#print axioms multiplier_ne

/-- The actual first factor of the projected seed, for every permitted charge. -/
theorem seed_reduction (π : R →+* F) [CharP F p] (e : Eligible p k)
    (hk : 0 < k) (hkp : k < p) (hj : 2*j ≤ k) :
    PowerSeries.map π (correctedQ p hk (seedQ R p hk j)) =
      multiplier F p hk j * widen hk (Orbit.selected F p k j) := by
  rw [corrected_reduction π e,seed_map,seedQ,project_pth,project_bare F hk hkp hj,
    multiplier,mul_assoc]

#print axioms seed_reduction

def rowQ (p : ℕ) (hk : 0 < k) (a : ℕ → R) :=
  ∑ j ∈ range (k/2+1), C (a j) * seedQ R p hk j

private lemma project_sum (p : ℕ) (s : Finset ℕ) (f : ℕ → PowerSeries F) :
    project p (∑ i ∈ s, f i) = ∑ i ∈ s, project p (f i) := by
  ext n
  by_cases hn : p ∣ n <;> simp [project,map_sum,hn]

private lemma project_C (p : ℕ) (c : F) (f : PowerSeries F) :
    project p (C c * f) = C c * project p f := by
  ext n
  by_cases hn : p ∣ n <;> simp [project,coeff_C_mul,hn]

/-- Arbitrary linear combinations survive all the changes of coefficient ring. -/
theorem row_reduction (π : R →+* F) [CharP F p] (e : Eligible p k)
    (hk : 0 < k) (hkp : k < p) (a : ℕ → R) :
    PowerSeries.map π (correctedQ p hk (rowQ p hk a)) =
      ∑ j ∈ range (k/2+1), (C (π (a j)) * multiplier F p hk j) *
        widen hk (Orbit.selected F p k j) := by
  rw [corrected_reduction π e,rowQ,map_sum,project_sum]
  refine sum_congr rfl ?_
  intro j hj
  have h : 2*j ≤ k := by rw [mem_range] at hj; omega
  rw [map_mul,map_C,project_C,← corrected_reduction π e hk,seed_reduction π e hk hkp h,
    mul_assoc]

#print axioms row_reduction

end Chen43.Canon
end


/-! Width-parameter expansions and differentiating on a smaller half-plane. -/
noncomputable section
namespace Chen43.Canon
open UpperHalfPlane ModularForm MatrixGroups Finset PowerSeries Filter
open scoped Topology ModularForm Manifold Real ArithmeticFunction.sigma
local notation "qp" => Function.Periodic.qParam
local notation "DI" => Derivative.normalizedDerivOfComplex
variable {R : Type*} [CommRing R] {ι : R →+* ℂ} {N p k j : ℕ}
variable {s t : PowerSeries R} {f g : ℍ → ℂ}

def Expands (ι : R →+* ℂ) (N : ℕ) (s : PowerSeries R) (f : ℍ → ℂ) : Prop :=
  ∀ τ : ℍ, HasSum (fun n : ℕ => ι (coeff n s) * qp (N:ℝ) τ ^ n) (f τ)

private lemma Expands.add (a : Expands ι N s f) (b : Expands ι N t g) :
    Expands ι N (s+t) (f+g) := by
  intro τ
  simpa only [map_add,add_mul,Pi.add_apply] using (a τ).add (b τ)

private lemma Expands.sub (a : Expands ι N s f) (b : Expands ι N t g) :
    Expands ι N (s-t) (f-g) := by
  intro τ
  simpa only [map_sub,sub_mul,Pi.sub_apply] using (a τ).sub (b τ)

private lemma Expands.smul (a : Expands ι N s f) (c : R) :
    Expands ι N (C c * s) (ι c • f) := by
  intro τ
  simpa only [coeff_C_mul,map_mul,mul_assoc,Pi.smul_apply,smul_eq_mul] using (a τ).mul_left (ι c)

private lemma Expands.mul (a : Expands ι N s f) (b : Expands ι N t g) :
    Expands ι N (s*t) (f*g) := by
  intro τ
  let u := fun n : ℕ => ι (coeff n s) * qp (N:ℝ) τ ^ n
  let v := fun n : ℕ => ι (coeff n t) * qp (N:ℝ) τ ^ n
  have hu : HasSum u (f τ) := a τ
  have hv : HasSum v (g τ) := b τ
  have h : (fun n : ℕ => ι (coeff n (s*t)) * qp (N:ℝ) τ ^ n) =
      fun n => ∑ x ∈ antidiagonal n, u x.1 * v x.2 := by
    funext n
    rw [coeff_mul,map_sum,sum_mul]
    refine sum_congr rfl ?_
    intro x hx
    have he : x.1+x.2=n := mem_antidiagonal.mp hx
    rw [map_mul,← he,pow_add]
    dsimp [u,v]
    ring
  rw [h,Pi.mul_apply,← hu.tsum_eq,← hv.tsum_eq,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hu.summable.norm hv.summable.norm]
  exact (summable_norm_sum_mul_antidiagonal_of_summable_norm
    hu.summable.norm hv.summable.norm).of_norm.hasSum

private lemma expands_xpow (ι : R →+* ℂ) (N m : ℕ) :
    Expands ι N (X^m) (fun τ => qp (N:ℝ) τ ^ m) := by
  intro τ
  refine (hasSum_ite_eq m (qp (N:ℝ) τ ^ m)).congr_fun ?_
  intro n
  by_cases hn : n=m <;> simp [coeff_X_pow,hn]

private lemma expands_one (ι : R →+* ℂ) (N : ℕ) : Expands ι N 1 1 := by
  simpa only [pow_zero,Pi.one_def] using expands_xpow ι N 0

private lemma Expands.pow (a : Expands ι N s f) (m : ℕ) :
    Expands ι N (s^m) (f^m) := by
  induction m with
  | zero => simpa using expands_one ι N
  | succ m ih => rw [pow_succ,pow_succ]; exact ih.mul a

private lemma expands_sum {α : Type*} (u : Finset α)
    (a : α → PowerSeries R) (b : α → ℍ → ℂ) (h : ∀ i ∈ u, Expands ι N (a i) (b i)) :
    Expands ι N (∑ i ∈ u, a i) (∑ i ∈ u, b i) := by
  classical
  induction u using Finset.induction_on with
  | empty => intro τ; simp
  | @insert i u hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h _ (mem_insert_self _ _)).add (ih fun j hj => h _ (mem_insert_of_mem hj))

private lemma Expands.wide (a : Expands ι 1 s f) (hk : 0 < k) :
    Expands ι (24*k) (widen hk s) f := by
  have hp := width_pos hk
  have h : Function.Injective (fun m : ℕ => 24*k*m) :=
    fun _ _ he => Nat.eq_of_mul_eq_mul_left hp he
  intro τ
  have hq : qp ((24*k:ℕ):ℝ) τ ^ (24*k) = qp 1 τ := by
    have hn : ((24*k:ℕ):ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    unfold Function.Periodic.qParam
    rw [← Complex.exp_nat_mul,Complex.ofReal_natCast,Complex.ofReal_one,div_one]
    congr 1
    field_simp
  rw [← h.hasSum_iff]
  · simpa only [Function.comp_def,widen,coeff_expand_mul,pow_mul,hq,Nat.cast_one] using a τ
  · intro m hm
    have hn : ¬24*k ∣ m := fun ⟨q,hq⟩ => hm ⟨q,hq.symm⟩
    rw [widen,coeff_expand_of_not_dvd _ _ _ hn,map_zero,zero_mul]

private lemma Expands.bounded (a : Expands ι N s f) (hN : 0 < N) :
    IsBoundedAtImInfty f :=
  isBoundedAtImInfty_of_hasSum_qExpansion (c := fun n => ι (coeff n s))
    (by exact_mod_cast hN : 0 < (N:ℝ)) (fun τ => a τ)

private def wave (N n : ℕ) (c : ℂ) (z : ℂ) := c * qp (N:ℝ) z ^ n

private lemma wave_deriv (hN : 0 < N) (n : ℕ) (c z : ℂ) :
    (N:ℂ) * (2*π*Complex.I)⁻¹ * deriv (wave N n c) z =
      (n:ℂ) * c * qp (N:ℝ) z ^ n := by
  let d := 2*π*Complex.I
  have hd : d ≠ 0 := Complex.two_pi_I_ne_zero
  have hn : (N:ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have eq : wave N n c = fun w => c * Complex.exp ((n:ℂ) * (d * w / N)) := by
    funext w
    rw [wave, Function.Periodic.qParam,← Complex.exp_nat_mul,Complex.ofReal_natCast]
  have h := (((((hasDerivAt_id' z).const_mul d).div_const (N:ℂ)).const_mul (n:ℂ)).cexp).const_mul c
  rw [eq,h.deriv,Function.Periodic.qParam,← Complex.exp_nat_mul,Complex.ofReal_natCast]
  change (N:ℂ) * d⁻¹ * _ = _ * Complex.exp ((n:ℂ) * (d * z / N))
  field_simp

/-- A convergent nonnegative expansion gives both holomorphy and the exact
normalized derivative, including the factor forced by the width. -/
theorem expansion_derivative (a : Expands ι N s f) (hN : 0 < N) :
    MDiff f ∧ Expands ι N (thetaQ s) ((N:ℂ) • DI f) := by
  have h : ∀ τ : ℍ, DifferentiableAt ℂ (f ∘ ofComplex) (τ:ℂ) ∧
      HasSum (fun n : ℕ => ι (coeff n (thetaQ s)) * qp (N:ℝ) τ ^ n)
        (((N:ℂ) • DI f) τ) := by
    intro τ
    let w : ℍ := ⟨(τ:ℂ)/2,by simp; exact τ.im_pos⟩
    let U : Set ℂ := {z | (w:ℂ).im < z.im}
    let v := fun n => wave N n (ι (coeff n s))
    have hw : (τ:ℂ) ∈ U := by
      change ((τ:ℂ)/2).im < (τ:ℂ).im
      simp
      exact τ.im_pos
    have ho : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
    have hd (n : ℕ) : DifferentiableOn ℂ (v n) U := by unfold v wave; fun_prop
    have hu : Summable (fun n => ‖v n w‖) := (a w).summable.norm
    have hb (n : ℕ) (z : ℂ) (hz : z ∈ U) : ‖v n z‖ ≤ ‖v n w‖ := by
      simp only [v,wave,norm_mul,norm_pow]
      have hq : ‖qp (N:ℝ) z‖ < ‖qp (N:ℝ) w‖ := by
        rw [Function.Periodic.norm_qParam _ w]
        exact (Function.Periodic.norm_qParam_lt_iff (by exact_mod_cast hN) _ _).mpr hz
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hq.le n) (norm_nonneg _)
    have he : (f ∘ ofComplex) =ᶠ[𝓝 (τ:ℂ)] (fun z => ∑' n, v n z) := by
      filter_upwards [ho.mem_nhds hw] with z hz
      have hz' : 0 < z.im := w.im_pos.trans hz
      rw [Function.comp_apply, ofComplex_apply_of_im_pos hz']
      exact (a ⟨z,hz'⟩).tsum_eq.symm
    refine ⟨((Complex.differentiableOn_tsum_of_summable_norm hu hd ho hb) _
      hw |>.differentiableAt (ho.mem_nhds hw)).congr_of_eventuallyEq he,?_⟩
    have hy := (Complex.hasSum_deriv_of_summable_norm hu hd ho hb hw).mul_left
      ((N:ℂ) * (2*π*Complex.I)⁻¹)
    rw [Pi.smul_apply,smul_eq_mul,Derivative.normalizedDerivOfComplex,he.deriv_eq,← mul_assoc]
    refine hy.congr_fun ?_
    intro n
    rw [theta_coeff,map_mul,map_natCast]
    exact (wave_deriv hN n (ι (coeff n s)) τ).symm
  exact ⟨fun τ => UpperHalfPlane.mdifferentiableAt_iff.mpr (h τ).1, fun τ => (h τ).2⟩

#print axioms expansion_derivative

private lemma low_weight (hp : primeList p) : 3 ≤ p-1 := by
  rcases hp with rfl|rfl|rfl <;> decide

private lemma high_weight (hp : primeList p) : 3 ≤ p+1 := by
  rcases hp with rfl|rfl|rfl <;> decide

def A (hp : primeList p) : ModularForm 𝒮ℒ (p-1:ℕ) := ModularForm.E (low_weight hp)
def B (hp : primeList p) : ModularForm 𝒮ℒ (p+1:ℕ) := ModularForm.E (high_weight hp)

private lemma a_constants (hp : primeList p) :
    (aCoeff p : ℂ) = -(2 * ((p-1:ℕ):ℂ) / bernoulli (p-1)) := by
  have b₄ : bernoulli 4 = -1 / 30 := by decide +kernel
  have b₆ : bernoulli 6 = 1 / 42 := by decide +kernel
  have b₁₀ : bernoulli 10 = 5 / 66 := by decide +kernel
  rcases hp with rfl|rfl|rfl <;> norm_num [aCoeff,b₄,b₆,b₁₀]

set_option maxHeartbeats 500000 in
private lemma b_constants (hp : primeList p) :
    (bCoeff p : ℂ) = 691 * -(2 * ((p+1:ℕ):ℂ) / bernoulli (p+1)) := by
  have b₆ : bernoulli 6 = 1 / 42 := by decide +kernel
  have b₈ : bernoulli 8 = -1 / 30 := by decide +kernel
  have b₁₂ : bernoulli 12 = -691 / 2730 := by decide +kernel
  rcases hp with rfl|rfl|rfl <;> norm_num [bCoeff,b₆,b₈,b₁₂]

private lemma a_expands (ι : R →+* ℂ) (hp : primeList p) :
    Expands ι 1 (aSeries p) (A hp) := by
  have he : Even (p-1) := by
    rcases hp with rfl|rfl|rfl
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
    · exact ⟨5,rfl⟩
  intro τ
  refine (ModularForm.hasSum_qExpansion (A hp) one_pos one_mem_strictPeriods_SL τ).congr_fun ?_
  intro n
  rw [A,EisensteinSeries.E_qExpansion_coeff _ he,aSeries,coeff_mk,Nat.cast_one]
  split <;> simp [a_constants hp, Nat.sub_sub]

private lemma b_expands (ι : R →+* ℂ) (hp : primeList p) :
    Expands ι 1 (bSeries p) ((691:ℂ) • ⇑(B hp)) := by
  have he : Even (p+1) := by
    rcases hp with rfl|rfl|rfl
    · exact ⟨3,rfl⟩
    · exact ⟨4,rfl⟩
    · exact ⟨6,rfl⟩
  intro τ
  refine ((ModularForm.hasSum_qExpansion (B hp) one_pos one_mem_strictPeriods_SL τ).mul_left
    691).congr_fun ?_
  intro n
  rw [B,EisensteinSeries.E_qExpansion_coeff _ he,bSeries,coeff_mk,Nat.cast_one]
  split <;> simp [b_constants hp,mul_assoc,map_ofNat]

private lemma eTwo_expands (ι : R →+* ℂ) :
    Expands ι 1 eTwo EisensteinSeries.E2 := by
  intro τ
  refine (EisensteinSeries.hasSum_qExpansion_E2 (z := τ)).congr_fun ?_
  intro n
  rw [eTwo,coeff_mk]
  split <;> simp [Function.Periodic.qParam,map_ofNat]

/-- Exactly the corrected Serre derivative of weight b, before clearing denominators. -/
def stepFun (hp : primeList p) (b : ℕ) (f : ℍ → ℂ) : ℍ → ℂ :=
  ⇑(A hp) * Derivative.serreDerivative (b:ℂ) f +
    ((b:ℂ) * 12⁻¹) • (⇑(B hp) * f)

def iterFun (hp : primeList p) (f : ℍ → ℂ) : ℕ → ℍ → ℂ
  | 0 => f
  | t+1 => stepFun hp (weight p t) (iterFun hp f t)

def correctedFun (hp : primeList p) (f : ℍ → ℂ) :=
  (⇑(A hp))^(p+1) * f - iterFun hp f (p-1)

private lemma step_smul (hp : primeList p) (b : ℕ) (c : ℂ) (hf : MDiff f) :
    stepFun hp b (c • f) = c • stepFun hp b f := by
  unfold stepFun
  rw [Derivative.serreDerivative_smul _ _ _ hf]
  ext τ
  simp only [Pi.add_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul]
  ring

private lemma step_expands (hp : primeList p) (hk : 0 < k) (b : ℕ)
    (a : Expands ι (24*k) s f) :
    Expands ι (24*k) (stepQ p hk b s) ((scale k : ℂ) • stepFun hp b f) := by
  have ha := (a_expands ι hp).wide hk
  have hb := (b_expands ι hp).wide hk
  have he := (eTwo_expands ι).wide hk
  have ht := (expansion_derivative a (width_pos hk)).2
  have hs := ((ha.smul 691).mul ht).add
    (((hb.sub ((ha.smul 691).mul he)).smul (2*(k:R)*b)).mul a)
  unfold stepQ
  convert hs using 1
  ext τ
  simp only [stepFun,Derivative.serreDerivative_apply,scale,Pi.smul_apply,Pi.add_apply,
    Pi.mul_apply,Pi.sub_apply,smul_eq_mul,map_ofNat,map_mul,map_natCast,Nat.cast_mul,Nat.cast_ofNat]
  ring

private lemma step_holo (hp : primeList p) (b : ℕ) (hf : MDiff f) :
    MDiff (stepFun hp b f) := by
  have ha : MDiff ⇑(A hp) := (A hp).holo'
  have hb : MDiff ⇑(B hp) := (B hp).holo'
  have hd := Derivative.serreDerivative_mdifferentiable (b:ℂ) hf
  unfold stepFun
  exact (ha.mul hd).add ((hb.mul hf).const_smul _)

private lemma iter_holo (hp : primeList p) (hf : MDiff f) (t : ℕ) :
    MDiff (iterFun hp f t) := by
  induction t with
  | zero => exact hf
  | succ t ih => exact step_holo hp _ ih

private lemma iter_expands (hp : primeList p) (hk : 0 < k)
    (a : Expands ι (24*k) s f) (t : ℕ) :
    Expands ι (24*k) (iterQ p hk s t) (((scale k : ℂ)^t) • iterFun hp f t) := by
  induction t with
  | zero => simpa only [iterQ,iterFun,pow_zero,one_smul] using a
  | succ t ih =>
    rw [iterQ,iterFun,pow_succ',mul_smul,← step_smul hp _ _
      (iter_holo hp (expansion_derivative a (width_pos hk)).1 t)]
    exact step_expands hp hk _ ih

/-- Integral expansion of the precise corrected expression times the fixed
denominator to the power p−1. This statement applies to any convergent input. -/
theorem corrected_expansion (hp : primeList p) (hk : 0 < k)
    (a : Expands ι (24*k) s f) :
    Expands ι (24*k) (correctedQ p hk s)
      (((scale k : ℂ)^(p-1)) • correctedFun hp f) := by
  have ha := ((a_expands ι hp).wide hk).pow (p+1)
  have hs := ((ha.smul ((scale k:R)^(p-1))).mul a).sub (iter_expands hp hk a (p-1))
  rw [correctedQ,correctedFun,smul_sub,← smul_mul_assoc]
  simpa only [map_pow,map_natCast] using hs

#print axioms corrected_expansion
end Chen43.Canon
end


/-! Slash equivariance of the corrected lift and construction of the arithmetic stabilizer. -/
noncomputable section
namespace Chen43.Canon
open UpperHalfPlane ModularForm MatrixGroups Finset PowerSeries
open scoped ModularForm Manifold
variable {R F I : Type*} [CommRing R] [Field F] {ι : R →+* ℂ} {N p k : ℕ}
variable {f : ℍ → ℂ}

private lemma inv_level {w : ℤ} (a : ModularForm 𝒮ℒ w) (γ : SL(2,ℤ)) :
    (⇑a) ∣[w] γ = ⇑a :=
  a.slash_action_eq' _ ⟨γ,rfl⟩

private lemma step_slash (hp : primeList p) (b : ℕ) (hf : MDiff f) (γ : SL(2,ℤ)) :
    (stepFun hp b f) ∣[(b:ℤ) + ↑(p+1:ℕ)] γ = stepFun hp b (f ∣[(b:ℤ)] γ) := by
  have h : 3 ≤ p-1 := low_weight hp
  have eq : (b:ℤ) + ↑(p+1:ℕ) = ↑(p-1:ℕ) + ((b:ℤ)+2) := by omega
  have ha : (⇑(A hp) * Derivative.serreDerivative (b:ℂ) f) ∣[(b:ℤ)+↑(p+1:ℕ)] γ =
      ⇑(A hp) * Derivative.serreDerivative (b:ℂ) (f ∣[(b:ℤ)] γ) := by
    have hd := Derivative.serreDerivative_slash_equivariant (k := (b:ℤ)) (γ := γ) hf
    rw [Int.cast_natCast] at hd
    rw [eq,mul_slash_SL2,inv_level,hd]
  have hb : (⇑(B hp) * f) ∣[(b:ℤ)+↑(p+1:ℕ)] γ = ⇑(B hp) * (f ∣[(b:ℤ)] γ) := by
    rw [add_comm (b:ℤ),mul_slash_SL2,inv_level]
  rw [stepFun,stepFun,SlashAction.add_slash,SL_smul_slash,ha,hb]

private lemma iter_slash (hp : primeList p) (hf : MDiff f) (γ : SL(2,ℤ)) (t : ℕ) :
    (iterFun hp f t) ∣[(weight p t:ℤ)] γ =
      iterFun hp (f ∣[(↑((p-1)/2:ℕ):ℤ)] γ) t := by
  induction t with
  | zero => simp [weight,iterFun]
  | succ t ih =>
    have e : (weight p (t+1):ℤ) = (weight p t:ℤ) + ↑(p+1:ℕ) := by
      unfold weight
      rw [Nat.succ_mul]
      omega
    rw [iterFun,iterFun,e,step_slash hp _ (iter_holo hp hf t),ih]

/-- The derivative correction raises the weight by p+1 on every iterate. -/
theorem corrected_slash (hp : primeList p) (hf : MDiff f) (γ : SL(2,ℤ)) :
    (correctedFun hp f) ∣[(↑(p^2-1+(p-1)/2:ℕ):ℤ)] γ =
      correctedFun hp (f ∣[(↑((p-1)/2:ℕ):ℤ)] γ) := by
  have e : (↑(p^2-1+(p-1)/2:ℕ):ℤ) = (weight p (p-1):ℤ) := by
    rcases hp with rfl|rfl|rfl <;> decide
  have ht := iter_slash hp hf γ (p-1)
  rw [← e] at ht
  have hm : (↑(p^2-1+(p-1)/2:ℕ):ℤ) =
      (↑(p+1:ℕ):ℤ) * ↑(p-1:ℕ) + ↑((p-1)/2:ℕ) := by
    rcases hp with rfl|rfl|rfl <;> decide
  have ha : ((⇑(A hp))^(p+1) * f) ∣[(↑(p^2-1+(p-1)/2:ℕ):ℤ)] γ =
      (⇑(A hp))^(p+1) * (f ∣[(↑((p-1)/2:ℕ):ℤ)] γ) := by
    rw [hm,mul_slash_SL2]
    have u := inv_level ((A hp).pow (p+1)) γ
    rw [ModularForm.coe_pow] at u
    exact congrArg (· * (f ∣[(↑((p-1)/2:ℕ):ℤ)] γ)) u
  rw [correctedFun,correctedFun,sub_eq_add_neg,SlashAction.add_slash,SlashAction.neg_slash,
    ht,ha,sub_eq_add_neg]

#print axioms corrected_slash

/-- An unordered finite family, with repetitions allowed. -/
def Stable (w : ℕ) (f : I → ℍ → ℂ) : Prop :=
  ∀ γ : SL(2,ℤ), ∃ e : Equiv.Perm I, ∀ i, f i ∣[(w:ℤ)] γ = f (e i)

private def fixed (w : ℕ) (f : I → ℍ → ℂ) : Subgroup SL(2,ℤ) where
  carrier := {γ | ∀ i, f i ∣[(w:ℤ)] γ = f i}
  one_mem' := by intro i; rw [SlashAction.slash_one]
  mul_mem' := by
    intro a b ha hb i
    rw [SlashAction.slash_mul,ha i,hb i]
  inv_mem' := by
    intro a ha i
    have e := congrArg (fun h : ℍ → ℂ => h ∣[(w:ℤ)] a⁻¹) (ha i)
    simpa only [← SlashAction.slash_mul,mul_inv_cancel,SlashAction.slash_one] using e.symm

private lemma fixed_index [Fintype I] {w : ℕ} {g : I → ℍ → ℂ} (a : Stable w g) :
    (fixed w g).FiniteIndex := by
  classical
  let K := fixed w g
  choose e he using a
  rw [Subgroup.finiteIndex_iff_finite_quotient]
  refine Finite.of_injective (fun q : SL(2,ℤ) ⧸ K => e (q.out)⁻¹) ?_
  intro x y hxy
  change e (x.out⁻¹) = e (y.out⁻¹) at hxy
  have h : x.out⁻¹ * y.out ∈ K := by
    intro i
    rw [SlashAction.slash_mul,he,hxy,← he,← SlashAction.slash_mul,inv_mul_cancel,
      SlashAction.slash_one]
  have heq : (x.out : SL(2,ℤ) ⧸ K) = (y.out : SL(2,ℤ) ⧸ K) := QuotientGroup.eq.mpr h
  simpa only [Quotient.out_eq] using heq

private lemma translation (n : ℤ) :
    Matrix.SpecialLinearGroup.mapGL ℝ (ModularGroup.T ^ n) =
      Matrix.GeneralLinearGroup.upperRightHom (n:ℝ) := by
  simp only [Units.ext_iff,Matrix.SpecialLinearGroup.mapGL_coe_matrix,
    Matrix.SpecialLinearGroup.map_apply_coe]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ModularGroup.coe_T_zpow]

private lemma period (hN : 0 < N) {s : PowerSeries R} (a : Expands ι N s f) (w : ℤ) :
    f ∣[w] (ModularGroup.T ^ (N:ℤ)) = f := by
  funext τ
  rw [SL_slash_apply,UpperHalfPlane.modular_T_zpow_smul,Int.cast_natCast]
  have hd : denom (Matrix.SpecialLinearGroup.mapGL ℝ (ModularGroup.T ^ (N:ℤ))) τ = 1 := by
    rw [translation]
    simp [denom]
  change f ((N:ℝ) +ᵥ τ) * denom (Matrix.SpecialLinearGroup.mapGL ℝ
    (ModularGroup.T ^ (N:ℤ))) τ ^ (-w) = f τ
  rw [hd,one_zpow,mul_one]
  have he : Function.Periodic.qParam N ↑((N:ℝ) +ᵥ τ) = Function.Periodic.qParam N τ := by
    have hn : (N:ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    rw [Function.Periodic.qParam,Function.Periodic.qParam,coe_vadd]
    push_cast
    rw [show 2*↑Real.pi*Complex.I*((N:ℂ)+τ)/N =
        2*↑Real.pi*Complex.I*τ/N + 2*↑Real.pi*Complex.I by field_simp; ring,
      Complex.exp_periodic]
  exact (a ((N:ℝ) +ᵥ τ)).unique (by rw [he]; exact a τ)


private lemma stable_realized [Fintype I] (π : R →+* F) {w : ℕ}
    (hN : 0 < N) (v : I → PowerSeries R) (g : I → ℍ → ℂ)
    (ex : ∀ i, Expands ι N (v i) (g i)) (st : Stable w g) :
    Analytic.Realized ι π N w (fun i => PowerSeries.map π (v i)) := by
  let K := fixed w g
  have : K.FiniteIndex := fixed_index st
  let Γ : Subgroup (GL (Fin 2) ℝ) := K
  have ha : Γ.IsArithmetic := Subgroup.isArithmetic_iff_finiteIndex.mpr this
  have hΓ : (N:ℝ) ∈ Γ.strictPeriods := by
    rw [Subgroup.mem_strictPeriods_iff]
    refine ⟨ModularGroup.T ^ (N:ℤ),fun i => period hN (ex i) _,?_⟩
    simpa only [Int.cast_natCast] using translation (N:ℤ)
  let fam : I → ModularForm Γ (w:ℤ) := fun i =>
    { toFun := g i
      slash_action_eq' := by
        rintro _ ⟨γ,hγ,rfl⟩
        exact hγ i
      holo' := (expansion_derivative (ex i) hN).1
      bdd_at_cusps' := by
        intro c hc
        rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
        rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
        intro γ _
        obtain ⟨e,he⟩ := st γ
        rw [he]
        exact (ex (e i)).bounded hN }
  refine ⟨Γ,inferInstance,ha,hΓ,fam,v,?_,?_,fun _ => rfl⟩
  · rintro _ ⟨γ,rfl⟩
    exact st γ
  · intro i
    ext n
    rw [coeff_map]
    exact ModularFormClass.qExpansion_coeff_unique (f := fam i)
      (c := fun n => ι (coeff n (v i))) (by exact_mod_cast hN) hΓ (ex i) n

/-- A stable finite family before correction gives the parent's complete
holomorphic orbit after correction. No subgroup or order estimate is an input. -/
theorem realize_corrected [Fintype I] (π : R →+* F) (e : Eligible p k) (hk : 0 < k)
    (v : I → PowerSeries R) (g : I → ℍ → ℂ)
    (ex : ∀ i, Expands ι (24*k) (v i) (g i)) (st : Stable ((p-1)/2) g) :
    Analytic.Realized ι π (24*k) (p^2-1+(p-1)/2)
      (fun i => PowerSeries.map π (correctedQ p hk (v i))) := by
  have hp := list_of_eligible e
  refine stable_realized π (width_pos hk) (fun i => correctedQ p hk (v i))
    (fun i => ((scale k : ℂ)^(p-1)) • correctedFun hp (g i))
    (fun i => corrected_expansion hp hk (ex i)) ?_
  intro γ
  obtain ⟨u,hu⟩ := st γ
  refine ⟨u,fun i => ?_⟩
  rw [SL_smul_slash,corrected_slash hp (expansion_derivative (ex i) (width_pos hk)).1,hu]

#print axioms realize_corrected

end Chen43.Canon
end


/-! Application to the partition functions in Realization.lean. -/
noncomputable section
namespace Chen43.Canon
open UpperHalfPlane ModularForm MatrixGroups Finset PowerSeries
open scoped ModularForm Manifold
local notation "qp" => Function.Periodic.qParam
variable {R F I : Type*} [CommRing R] [Field F] {p k j : ℕ}

def seedFun (p k j : ℕ) (τ : ℍ) : ℂ := (eta τ)^p * Theta.normalized k j τ

def rowFun (ι : R →+* ℂ) (p k : ℕ) (a : ℕ → R) : ℍ → ℂ :=
  ∑ l ∈ range (k/2+1), ι (a l) • seedFun p k l

private def productFun (τ : ℍ) := ∏' n : ℕ, (1-qp 1 τ^(n+1))

private lemma product_expands (ι : R →+* ℂ) :
    Expands ι 1 (liftZ R Theta.euler) productFun := by
  intro τ
  have hq : ‖qp 1 τ‖ < 1 := by simpa using norm_qParam_lt_one 1 τ
  refine (Theta.euler_hasSum hq).congr_fun ?_
  intro n
  simp [liftZ,coeff_map]

private lemma charge_expands (ι : R →+* ℂ) (k j : ℕ) :
    Expands ι 1 (liftZ R (Theta.charges k j)) (fun τ => Theta.value k j (qp 1 τ)) := by
  intro τ
  have hq : ‖qp 1 τ‖ < 1 := by simpa using norm_qParam_lt_one 1 τ
  refine (Theta.cp_summable hq k j).hasSum.congr_fun ?_
  intro n
  simp [liftZ,coeff_map,Theta.charges_cp]

/-- Clearing by eta^p puts every charge in the nonnegative part of the
width-24k series, with the exact integral offset. -/
theorem seed_expansion (ι : R →+* ℂ) (hk : 0 < k) (hkp : k < p) (hj : 2*j ≤ k) :
    Expands ι (24*k) (seedQ R p hk j) (seedFun p k j) := by
  have hp := ((product_expands ι).wide hk).pow p
  have hc := (charge_expands ι k j).wide hk
  have he := hp.mul ((expands_xpow ι (24*k) (offset p k j)).mul hc)
  unfold seedQ unitQ bareQ
  convert he using 1
  funext τ
  have hz : Theta.param k τ ≠ 0 := Function.Periodic.qParam_ne_zero _
  have heq : (offset p k j : ℤ) = ↑(k*p:ℕ) + Theta.start k j := by
    have hj' : j ≤ k := by omega
    unfold offset Theta.start
    push_cast [Nat.cast_sub hj',Nat.cast_sub hkp.le]
    ring
  have hq : qp ((24*k:ℕ):ℝ) τ = Theta.param k τ := by simp [Theta.param]
  rw [seedFun,Theta.normalized,eta,mul_pow,← Theta.param_root hk,← pow_mul,
    Pi.mul_apply,Pi.mul_apply,Pi.pow_apply,hq,← zpow_natCast (Theta.param k τ) (offset p k j),
    heq,zpow_add₀ hz,zpow_natCast]
  unfold productFun eta_q
  ring

#print axioms seed_expansion

private lemma row_expansion (ι : R →+* ℂ) (hk : 0 < k) (hkp : k < p) (a : ℕ → R) :
    Expands ι (24*k) (rowQ p hk a) (rowFun ι p k a) := by
  refine expands_sum _ _ _ ?_
  intro l hl
  rw [mem_range] at hl
  exact (seed_expansion ι hk hkp (by omega : 2*l ≤ k)).smul (a l)

/-- The analytic corrected expression and all its reduced coefficients for
any combination of the admissible charges, including the identity row. -/
theorem corrected_row (ι : R →+* ℂ) (π : R →+* F) [CharP F p]
    (e : Eligible p k) (hk : 0 < k) (hkp : k < p) (a : ℕ → R) :
    let s := correctedQ p hk (rowQ p hk a)
    Expands ι (24*k) s (((scale k : ℂ)^(p-1)) •
      correctedFun (list_of_eligible e) (rowFun ι p k a)) ∧
    PowerSeries.map π s = ∑ l ∈ range (k/2+1), C (π (a l)) * multiplier F p hk l *
      widen hk (Orbit.selected F p k l) := by
  exact ⟨corrected_expansion _ hk (row_expansion ι hk hkp a),row_reduction π e hk hkp a⟩

#print axioms corrected_row

/-- The Euler product also supplies the integral level-one discriminant
without assuming 1728 is invertible in the coefficient ring. -/
theorem integral_delta (ι : R →+* ℂ) :
    PowerSeries.map ι (X * (liftZ R Theta.euler)^24) = qExpansion 1 ModularForm.discriminant := by
  have e : Expands ι 1 (X * (liftZ R Theta.euler)^24) ModularForm.discriminant := by
    have h := (expands_xpow ι 1 1).mul ((product_expands ι).pow 24)
    rw [pow_one] at h
    convert h using 1
    funext τ
    rw [ModularForm.discriminant,eta,mul_pow,Pi.mul_apply,Pi.pow_apply,pow_one,Nat.cast_one]
    have ht : qp 24 τ ^ 24 = qp 1 τ := by
      unfold Function.Periodic.qParam
      rw [← Complex.exp_nat_mul]
      push_cast
      congr 1
      ring
    rw [ht]
    rfl
  ext n
  rw [coeff_map]
  have u := ModularFormClass.qExpansion_coeff_unique (f := CuspForm.discriminant)
    (c := fun n => ι (coeff n (X * (liftZ R Theta.euler)^24))) one_pos one_mem_strictPeriods_SL
    (fun τ => by simpa only [Nat.cast_one,smul_eq_mul,CuspForm.coe_discriminant] using e τ) n
  exact u

#print axioms integral_delta


/-- The orbit interface contains only the uncorrected eta-twisted functions.
The identity row is part of the indexing convention. -/
def RawOrbit (ι : R →+* ℂ) (p k j : ℕ) (a : I → ℕ → R) : Prop :=
  Stable ((p-1)/2) (fun i => rowFun ι p k (a i)) ∧
    ∃ i, ∀ l, a i l = if l = j then 1 else 0

/-- Direct specialization of the finite-orbit criterion to arbitrary
coefficient rings. The only analytic input is the raw orbit. -/
theorem of_raw_orbit [Fintype I] (ι : R →+* ℂ) (hi : Function.Injective ι)
    (π : R →+* F) [CharP F p] (e : Eligible p k) (hk : k < p)
    (hj : 2*j ≤ k) (a : I → ℕ → R) (h : RawOrbit ι p k j a)
    {δ : ℕ} (hc : Canonical p k j δ) : Congruence p k j δ := by
  have h0 := positive_k e
  have hn := width_pos h0
  let v := fun i => PowerSeries.map π (correctedQ p h0 (rowQ p h0 (a i)))
  have hr : Analytic.Realized ι π (24*k) (p^2-1+(p-1)/2) v :=
    realize_corrected π e h0 (fun i => rowQ p h0 (a i)) _
      (fun i => row_expansion ι h0 hk (a i)) h.1
  obtain ⟨u,hu⟩ := LevelOne.e4_lift ι
  have hJ : PowerSeries.map ι (u^3) = (qExpansion 1 E₄)^3 := by rw [map_pow,hu]
  have hD := integral_delta ι
  obtain ⟨h₁,h₀⟩ := LevelOne.reduced_orders ι hi π _ hn.ne' _ _ hD hJ
  refine Orbit.seed_of_symmetric_identities hn e hk v _ _ h₁ h₀ ?_ ?_ ?_ hc
  · exact fun i => ⟨fun l => C (π (a i l)) * multiplier F p h0 l, row_reduction π e h0 hk _⟩
  · obtain ⟨i,he⟩ := h.2
    refine ⟨i,multiplier F p h0 j,multiplier_ne _ _ _ _,?_⟩
    have hx : rowQ p h0 (a i) = seedQ R p h0 j := by
      rw [rowQ,sum_eq_single_of_mem j (mem_range.mpr (by omega))]
      · simp [he]
      · intro l _ hl
        simp [he,hl]
    dsimp only [v]
    rw [hx]
    exact seed_reduction π e h0 hk hj
  · intro s _ _
    exact Analytic.realized_triangle ι hi π hn _ _ hD hJ hr s 12 _ (by ring)

#print axioms of_raw_orbit
end Chen43.Canon
end


/-! Construct the uncorrected orbit from the verified half-weight action. -/
noncomputable section
namespace Chen43.Canon
open UpperHalfPlane ModularForm MatrixGroups Finset
open scoped ModularForm Matrix
open Chen43.Theta.Level
variable {p k j : ℕ}

private lemma roots_finite : {z : ℂ | z^24 = 1}.Finite := by
  let ζ := Complex.exp (2*Real.pi*Complex.I / 24)
  have hp : IsPrimitiveRoot ζ 24 := by
    simpa only [Nat.cast_ofNat] using Complex.isPrimitiveRoot_exp 24 (by decide)
  apply (Set.finite_range (fun n : Fin 24 => ζ^n.val)).subset
  intro z hz
  obtain ⟨n,hn,rfl⟩ := hp.eq_pow_of_pow_eq_one hz
  exact ⟨⟨n,hn⟩,rfl⟩

/-- For the chosen continuous lift, eta contributes a single 24th root
of unity throughout the upper half-plane. -/
theorem eta_multiplier (a : Lift) :
    ∃ z : ℂ, z^24 = 1 ∧ ∀ τ : ℍ, eta (a.mat • τ : ℍ) = z * (a.fac τ * eta τ) := by
  let u : ℍ → ℂ := fun τ => eta (a.mat • τ : ℍ) / (a.fac τ * eta τ)
  have he : Continuous (fun τ : ℍ => eta τ) := by
    apply continuous_iff_continuousAt.mpr
    intro τ
    exact (differentiableAt_eta_of_mem_upperHalfPlaneSet τ.2).continuousAt.comp
      (UpperHalfPlane.continuous_coe.continuousAt)
  have hne (τ : ℍ) := mul_ne_zero (a.fac_ne τ) (eta_ne_zero τ.2)
  have hc : Continuous u :=
    (he.comp (Lift.continuous_act a.mat)).div (a.cont.mul he) hne
  have hu (τ : ℍ) : u τ ^ 24 = 1 := by
    have h : (ModularForm.discriminant ∣[(12:ℤ)] a.mat) τ = ModularForm.discriminant τ :=
      congrFun (CuspForm.discriminant.slash_action_eq' _ ⟨a.mat,rfl⟩) τ
    rw [SL_slash_apply,zpow_neg,zpow_ofNat,ModularForm.discriminant,
      ModularForm.discriminant,← a.square,← pow_mul] at h
    rw [show 2*12 = 24 by rfl] at h
    unfold u
    rw [div_pow,div_eq_one_iff_eq (pow_ne_zero _ (hne τ)),mul_pow]
    exact (mul_inv_eq_iff_eq_mul₀ (pow_ne_zero 24 (a.fac_ne τ))).mp h |>.trans (mul_comm _ _)
  have heq (τ : ℍ) : u τ = u UpperHalfPlane.I :=
    isPreconnected_univ.constant_of_mapsTo roots_finite.isDiscrete hc.continuousOn
      (fun t _ => hu t) (Set.mem_univ τ) (Set.mem_univ _)
  exact ⟨_,hu UpperHalfPlane.I,fun τ => (div_eq_iff (hne τ)).mp (heq τ)⟩

#print axioms eta_multiplier

private def twistEta (p : ℕ) (z : ℂ) (g : ℍ → ℂ) (τ : ℍ) := z^p * eta τ ^ p * g τ

private lemma seed_slash (hp : primeList p) (k j : ℕ) (a : Lift) :
    ∃ z : ℂ, z^24 = 1 ∧
      seedFun p k j ∣[(↑((p-1)/2:ℕ):ℤ)] a.mat =
        twistEta p z (slash (Theta.normalized k j) a) := by
  obtain ⟨z,hz,he⟩ := eta_multiplier a
  refine ⟨z,hz,?_⟩
  have hd : p = 2*((p-1)/2)+1 := by rcases hp with rfl|rfl|rfl <;> decide
  funext τ
  rw [SL_slash_apply,zpow_neg,zpow_natCast,← a.square,← pow_mul,seedFun,he,mul_pow,
    mul_pow,twistEta,slash]
  have hf : a.fac τ ^ p = a.fac τ ^ (2*((p-1)/2)) * a.fac τ := by
    rw [← pow_succ,← hd]
  rw [hf]
  have hne := a.fac_ne τ
  field_simp

def translates (p k j : ℕ) :=
  Set.range fun γ : SL(2,ℤ) => seedFun p k j ∣[(↑((p-1)/2:ℕ):ℤ)] γ

private lemma seed_finite [NeZero k] (hp : primeList p) (hj : j < k) :
    (translates p k j).Finite := by
  have h := finite_orbit (j:ZMod k)
  rw [ZMod.val_natCast_of_lt hj] at h
  apply ((roots_finite.prod h).image
    (fun t => twistEta p t.1 t.2)).subset
  rintro _ ⟨γ,rfl⟩
  let a := Lift.principal γ
  obtain ⟨z,hz,he⟩ := seed_slash hp k j a
  exact ⟨(z,slash (Theta.normalized k j) a),⟨hz,a,rfl⟩,he.symm⟩

private def foldRow [NeZero k] (v : ZMod k → tame k) (l : ℕ) :=
  ∑ i : ZMod k, if min i.val (k-i.val) = l then v i else 0

private lemma foldRow_sum [NeZero k] (p : ℕ) (v : ZMod k → tame k) (τ : ℍ) :
    rowFun (tame k).subtype p k (foldRow v) τ =
      ∑ i : ZMod k, (v i : ℂ) * (eta τ ^ p * Theta.normalized k i.val τ) := by
  simp only [rowFun,foldRow,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,seedFun,map_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  have hi := ZMod.val_lt i
  have h : min i.val (k-i.val) ∈ range (k/2+1) := mem_range.mpr (by omega)
  rw [sum_eq_single_of_mem _ h]
  · rw [if_pos rfl]
    rcases min_choice i.val (k-i.val) with hm|hm
    · rw [hm]; rfl
    · rw [hm,Theta.normalized_reflect (NeZero.pos _) hi.le]; rfl
  · intro l _ hl
    rw [if_neg (Ne.symm hl),map_zero,zero_mul]

private lemma translate_row [NeZero k] (hp : primeList p) (hj : j < k)
    (γ : SL(2,ℤ)) :
    ∃ v : ℕ → tame k, rowFun (tame k).subtype p k v =
      seedFun p k j ∣[(↑((p-1)/2:ℕ):ℤ)] γ := by
  let a := Lift.principal γ
  obtain ⟨z,hz,he⟩ := seed_slash hp k j a
  have hzi : z ∈ tame k := by
    apply integral_tame
    apply IsIntegral.of_pow (by decide : 0 < 24)
    rw [hz]
    exact isIntegral_one
  let v : ZMod k → tame k := fun i =>
    ⟨z^p * rho k a j i,(tame k).mul_mem ((tame k).pow_mem hzi p)
      ((rho_spec a).entries j i)⟩
  refine ⟨foldRow v,?_⟩
  change _ = _ ∣[_] a.mat
  rw [he]
  funext τ
  have hm := congrFun ((rho_spec (k := k) a).transform τ) (j:ZMod k)
  simp only [Matrix.mulVec,dotProduct,Pi.smul_apply,smul_eq_mul,column,
    ZMod.val_natCast_of_lt hj] at hm
  rw [foldRow_sum,twistEta,slash,← hm,mul_sum]
  refine sum_congr rfl ?_
  intro i _
  change z^p * rho k a j i * _ = _
  ring

private lemma translates_stable (p k j : ℕ) :
    Stable ((p-1)/2) (fun i : translates p k j => (i.val : ℍ → ℂ)) := by
  let b : ℤ := ↑((p-1)/2:ℕ)
  let go (γ : SL(2,ℤ)) (i : translates p k j) : translates p k j :=
    ⟨i.val ∣[b] γ,by
      obtain ⟨δ,hδ⟩ := i.property
      change seedFun p k j ∣[b] δ = i.val at hδ
      refine ⟨δ*γ,?_⟩
      change seedFun p k j ∣[b] (δ*γ) = _
      rw [SlashAction.slash_mul,hδ]⟩
  have cancel (γ : SL(2,ℤ)) (i : translates p k j) : go γ⁻¹ (go γ i) = i := by
    apply Subtype.ext
    change (i.val ∣[b] γ) ∣[b] γ⁻¹ = i.val
    rw [← SlashAction.slash_mul,mul_inv_cancel,SlashAction.slash_one]
  intro γ
  refine ⟨⟨go γ,go γ⁻¹,cancel γ,?_⟩,fun _ => rfl⟩
  intro i
  simpa only [inv_inv] using cancel γ⁻¹ i

/-- Finite indexing with the identity row normalized exactly, including
k=1 and any self-reflecting charge. -/
theorem seed_orbit [NeZero k] (hp : primeList p) (hj : 2*j ≤ k) :
    (translates p k j).Finite ∧
      ∃ a : translates p k j → ℕ → tame k, RawOrbit (tame k).subtype p k j a := by
  classical
  have hk := NeZero.pos k
  have hjk : j < k := by omega
  refine ⟨seed_finite hp hjk,?_⟩
  let base : translates p k j := ⟨seedFun p k j,1,SlashAction.slash_one _ _⟩
  have h (i : translates p k j) : ∃ v : ℕ → tame k, rowFun (tame k).subtype p k v = i.val ∧
      (i = base → ∀ l, v l = if l=j then 1 else 0) := by
    by_cases hb : i = base
    · subst i
      refine ⟨fun l => if l=j then 1 else 0,?_,fun _ _ => rfl⟩
      change _ = seedFun p k j
      rw [rowFun,sum_eq_single_of_mem j (mem_range.mpr (by omega))]
      · simp
      · intro l _ hl
        simp [hl]
    · obtain ⟨γ,hγ⟩ := i.property
      obtain ⟨v,hv⟩ := translate_row hp hjk γ
      exact ⟨v,hv.trans hγ,fun he => False.elim (hb he)⟩
  choose a ha using h
  refine ⟨a,?_,base,(ha base).2 rfl⟩
  have hu : (fun i => rowFun (tame k).subtype p k (a i)) =
      (fun i : translates p k j => (i.val : ℍ → ℂ)) := funext fun i => (ha i).1
  rw [hu]
  exact translates_stable p k j

#print axioms seed_orbit
end Chen43.Canon
end


/-! Unconditional sufficiency. -/
namespace Chen43.Canon
open Chen43.Theta.Level
variable {p k : ℕ}

/-- Every one of the eight seeds holds in all degrees. -/
theorem base_family (e : Eligible p k) (hk : k < p) : Simultaneous p k := by
  classical
  have h0 := positive_k e
  let : NeZero k := ⟨h0.ne'⟩
  have hp := list_of_eligible e
  have hn : ¬p ∣ k := Nat.not_dvd_of_pos_of_lt h0 hk
  obtain ⟨M,hm,hchar,π,_⟩ := tame_reduction (prime_of_list hp) hn
  let : M.IsMaximal := hm
  let : Field (Theta.Integers ⧸ M) := Ideal.Quotient.field M
  let : CharP (Theta.Integers ⧸ M) p := hchar
  intro j δ hj _ hc
  obtain ⟨hf,a,ha⟩ := seed_orbit hp hj
  let : Fintype (translates p k j) := hf.fintype
  exact of_raw_orbit (tame k).subtype Subtype.val_injective π e hk hj a ha hc

#print axioms base_family

/-- All admissible charges and every eligible number of colors. -/
theorem canonical_sufficiency : ∀ p k : ℕ, Eligible p k → Simultaneous p k := by
  apply canonical_iff_seeds.mpr
  unfold Seeds
  repeat' first | constructor | exact base_family (by unfold Eligible; decide) (by decide)

#print axioms canonical_sufficiency

/-- The forward construction stated with the original five definitions. -/
theorem canonical_progression {p k j δ : ℕ} (e : Eligible p k) (hj : 2*j ≤ k)
    (hd : δ < p) (hc : Canonical p k j δ) : Congruence p k j δ :=
  canonical_sufficiency p k e j δ hj hd hc

#print axioms canonical_progression
end Chen43.Canon



/-! New material starts here. Mixed weight transport at the original tame level. -/


/-!
Weight polynomials keep every derivative at its own weight until reduction.
The rows are indexed by a finite right slash action at tame level.
-/
noncomputable section
namespace Chen43.Transport
open Finset PowerSeries UpperHalfPlane ModularForm ModularFormClass MatrixGroups
open scoped ModularForm
variable {R F G : Type*} [CommRing R] [Field F] [Group G]

/-- Common period, coefficient maps, and the permutation index of the
right slash action. No assertion about preservation of reduction occurs here. -/
structure Frame (R F G : Type*) [CommRing R] [Field F] [Group G] where
  Γ : Subgroup (GL (Fin 2) ℝ)
  det : Γ.HasDetOne
  ari : Γ.IsArithmetic
  N : ℕ
  pos : 0 < N
  per : (N:ℝ) ∈ Γ.strictPeriods
  emb : R →+* ℂ
  inj : Function.Injective emb
  red : R →+* F
  unit : IsUnit (1728:R)
  act : GL (Fin 2) ℝ → G

attribute [local instance] Frame.det Frame.ari

variable (d : Frame R F G)
abbrev Family (R G : Type*) [CommRing R] := G → PowerSeries R
abbrev WeightPoly (R G : Type*) [CommRing R] := G → Polynomial (PowerSeries R)

def Form (w : ℕ) (v : Family R G) : Prop :=
  ∃ f : G → ModularForm d.Γ (w:ℤ),
    (∀ γ : GL (Fin 2) ℝ, γ ∈ 𝒮ℒ → ∀ i, (⇑(f i)) ∣[(w:ℤ)] γ = ⇑(f (i * d.act γ))) ∧
    ∀ i, PowerSeries.map d.emb (v i) = qExpansion d.N (f i)

/-- Even weights suffice for the charge series multiplied by a suitable
Frobenius power. The coefficients are genuine integral expansions. -/
def Graded (P : WeightPoly R G) : Prop :=
  ∀ w : ℕ, Form d w (fun g => (P g).coeff w) ∧
          (¬ Even w → ∀ g, (P g).coeff w = 0)

private lemma real_pos : 0 < (d.N:ℝ) := by exact_mod_cast d.pos

private theorem form_zero (w : ℕ) : Form d w 0 := by
  refine ⟨fun _ => 0, ?_, ?_⟩
  · intro γ _ i
    simp
  · intro i
    simp [qExpansion_zero]

private theorem form_one : Form d 0 1 := by
  refine ⟨fun _ => ModularForm.mcast (by simp) (1 : ModularForm d.Γ 0), ?_, ?_⟩
  · intro γ h i
    simp only [ModularForm.coe_mcast, Nat.cast_zero]
    obtain ⟨A,rfl⟩ := h
    exact ModularForm.is_invariant_one A
  · intro i
    simp only [Pi.one_apply,map_one,ModularForm.qExpansion_mcast,ModularForm.qExpansion_one]

variable {d} {w z : ℕ} {v v' : Family R G}
private theorem form_add (a : Form d w v) (b : Form d w v') : Form d w (v+v') := by
  obtain ⟨f,hf,ef⟩ := a
  obtain ⟨g,hg,eg⟩ := b
  refine ⟨f+g, ?_, ?_⟩
  · intro γ h i
    simp only [Pi.add_apply, FunLike.coe_add, SlashAction.add_slash, hf γ h, hg γ h]
  · intro i
    rw [Pi.add_apply, Pi.add_apply, map_add, ef, eg, FunLike.coe_add,
        ModularForm.qExpansion_add (real_pos d) d.per (f i) (g i)]

private theorem form_mul (a : Form d w v) (b : Form d z v') : Form d (w+z) (v*v') := by
  obtain ⟨f,hf,ef⟩ := a
  obtain ⟨g,hg,eg⟩ := b
  refine ⟨fun i => ModularForm.mcast (by simp) ((f i).mul (g i)), ?_, ?_⟩
  · intro γ h i
    have hdet := Subgroup.HasDetPlusMinusOne.abs_det h
    simp only [ModularForm.coe_mcast, Nat.cast_add, ModularForm.coe_mul, ModularForm.mul_slash,
      hdet, one_smul, hf γ h, hg γ h]
  · intro i
    rw [Pi.mul_apply, map_mul, ef, eg, ModularForm.qExpansion_mcast,
        ModularForm.qExpansion_mul (real_pos d) d.per]

private theorem form_const_mul (a : Form d w v) (r : R) :
    Form d w (fun i => C r * v i) := by
  obtain ⟨f,hf,ef⟩ := a
  refine ⟨fun i => (d.emb r) • f i, ?_, ?_⟩
  · intro γ h i
    have hs := hf γ h i
    obtain ⟨A,rfl⟩ := h
    rw [FunLike.coe_smul, FunLike.coe_smul]
    exact (ModularForm.SL_smul_slash (w:ℤ) A (⇑(f i)) (d.emb r)).trans
      (congrArg (fun x : ℍ → ℂ => d.emb r • x) hs)
  · intro i
    rw [map_mul,map_C,ef,FunLike.coe_smul,ModularForm.qExpansion_smul (real_pos d) d.per,
        smul_eq_C_mul]

private theorem form_left (a : Form d w v) (s : G) : Form d w (fun i => v (s*i)) := by
  obtain ⟨f,hf,ef⟩ := a
  refine ⟨fun i => f (s*i), ?_, fun i => ef _⟩
  intro γ h i
  rw [hf γ h,mul_assoc]

private theorem form_sum {ι : Type*} (s : Finset ι) (f : ι → Family R G)
    (a : ∀ i ∈ s, Form d w (f i)) : Form d w (fun g => ∑ i ∈ s, f i g) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact form_zero d w
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact form_add (a i (mem_insert_self _ _)) (ih fun j hj => a j (mem_insert_of_mem hj))

private theorem form_pow (a : Form d w v) (n : ℕ) : Form d (w*n) (v^n) := by
  induction n with
  | zero => simpa using form_one d
  | succ n ih =>
    rw [Nat.mul_succ,pow_succ]
    exact form_mul ih a

variable {P P' : WeightPoly R G}
private theorem graded_one (d : Frame R F G) : Graded d 1 := by
  intro w
  by_cases hw : w = 0
  · subst w
    simp only [Pi.one_apply, Polynomial.coeff_one, if_true]
    exact ⟨form_one d, fun h => (h (by simp)).elim⟩
  · simp only [Pi.one_apply, Polynomial.coeff_one, if_neg hw]
    exact ⟨form_zero d w, fun _ _ => trivial⟩

private theorem graded_mul (a : Graded d P) (b : Graded d P') : Graded d (P*P') := by
  intro w
  simp only [Pi.mul_apply, Polynomial.coeff_mul]
  constructor
  · apply form_sum (antidiagonal w) (fun x g => (P g).coeff x.1 * (P' g).coeff x.2)
    intro x hx
    rw [← mem_antidiagonal.mp hx]
    exact form_mul (a _).1 (b _).1
  · intro h g
    apply sum_eq_zero
    intro x hx
    by_cases he : Even x.1
    · have h₂ : ¬ Even x.2 := fun e => h ((mem_antidiagonal.mp hx) ▸ he.add e)
      rw [(b _).2 h₂,mul_zero]
    · rw [(a _).2 he, zero_mul]

private theorem graded_prod {ι : Type*} (s : Finset ι) (f : ι → WeightPoly R G)
    (h : ∀ i ∈ s, Graded d (f i)) : Graded d (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [prod_empty]; exact graded_one d
  | @insert i s hi ih =>
    rw [prod_insert hi]
    exact graded_mul (h i (mem_insert_self _ _)) (ih fun j hj => h j (mem_insert_of_mem hj))

end Chen43.Transport
end



noncomputable section
namespace Chen43.Transport
open Finset PowerSeries
variable {R F G : Type*} [CommRing R] [Field F] [Group G]
variable {d : Frame R F G} {p : ℕ} [Fact p.Prime] [CharP F p]

/-- Evaluation after reduction, with a weight variable in the prime field. -/
def scale (F : Type*) [Field F] {p : ℕ} [CharP F p] (x : ZMod p) : PowerSeries F :=
  C ((ZMod.castHom (dvd_refl p) F) x)

def value (d : Frame R F G) (u : (ZMod p)ˣ) :
    Polynomial (PowerSeries R) →+* PowerSeries F :=
  Polynomial.eval₂RingHom (PowerSeries.map d.red) (scale F u.val)

private lemma scale_mul (x y : ZMod p) :
    scale F (x*y) = scale F x * scale F y := by simp [scale]

private lemma scale_one : scale F (1 : ZMod p) = 1 := by simp [scale]

private lemma scale_pow (x : ZMod p) (n : ℕ) :
    scale F (x^n) = scale F x ^ n := by simp [scale]

private lemma scale_ne (u : (ZMod p)ˣ) : scale F u.val ≠ 0 := by
  have h : scale F u.val * scale F (↑u⁻¹ : ZMod p) = 1 := by
    rw [← scale_mul,← Units.val_mul,mul_inv_cancel,Units.val_one,scale_one]
  exact left_ne_zero_of_mul_eq_one h

private lemma at_value (P : Polynomial (PowerSeries R)) (u : (ZMod p)ˣ)
    {n : ℕ} (hn : P.natDegree < n) :
    value d u P = ∑ w ∈ range n, PowerSeries.map d.red (P.coeff w) * scale F u.val ^ w :=
  Polynomial.eval₂_eq_sum_range' _ hn _

private lemma sum_char (m : ℕ) :
    ∑ u : (ZMod p)ˣ, scale F u.val ^ m =
    if (p-1) ∣ m then -1 else 0 := by
  let χ : ZMod p →+* PowerSeries F := C.comp (ZMod.castHom (dvd_refl p) F)
  have ht := congrArg χ (FiniteField.sum_pow_units (ZMod p) m)
  simp only [ZMod.card,map_sum,map_pow] at ht
  rw [show (∑ u : (ZMod p)ˣ, scale F u.val ^ m) = _ from ht]
  split <;> simp

private lemma extract (P : Polynomial (PowerSeries R)) {n : ℕ} (hn : P.natDegree < n) (a : ℕ) :
    (∑ u : (ZMod p)ˣ, value d u P * scale F u.val ^ a) =
      -(∑ w ∈ range n, if (p-1) ∣ w+a then PowerSeries.map d.red (P.coeff w) else 0) := by
  simp_rw [at_value P _ hn, Finset.sum_mul, mul_assoc, ← pow_add]
  rw [sum_comm, ← Finset.sum_neg_distrib]
  apply sum_congr rfl
  intro w _
  rw [← Finset.mul_sum, sum_char]
  split <;> simp

private lemma from_one (P : Polynomial (PowerSeries R))
    (hne : value d (1 : (ZMod p)ˣ) P ≠ 0) :
    ∃ a ∈ range (p-1), (∑ u : (ZMod p)ˣ, value d u P * scale F u.val ^ a) ≠ 0 := by
  classical
  by_contra! h
  apply hne
  have sum := sum_eq_zero h
  rw [sum_comm, sum_eq_single 1] at sum
  · have hpz : (p : PowerSeries F) = 0 := by
      simpa only [map_natCast,map_zero] using congrArg (PowerSeries.C : F →+* PowerSeries F) (CharP.cast_eq_zero F p)
    simpa only [Units.val_one, scale_one, one_pow, mul_one, sum_const, card_range, nsmul_eq_mul,
      Nat.cast_sub (Nat.Prime.one_lt (Fact.out : p.Prime)).le, hpz,
      Nat.cast_one, zero_sub, neg_mul, one_mul, neg_eq_zero] using sum
  · intro u _ hu
    rw [← Finset.mul_sum]
    have he : scale F u.val ≠ 1 := by
      intro he
      apply hu
      apply Units.ext
      apply (ZMod.castHom (dvd_refl p) F).injective
      apply PowerSeries.C_injective
      simpa only [scale,Units.val_one,map_one] using he
    have hs : scale F u.val ^ (p-1) = 1 := by
      rw [← scale_pow,ZMod.pow_card_sub_one_eq_one u.ne_zero,scale_one]
    have hh := geom_sum_mul (scale F u.val) (p-1)
    rw [hs, sub_self] at hh
    rw [(mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr he),mul_zero]
  · simp

private def translate (P : WeightPoly R G) (s : G × (ZMod p)ˣ) : WeightPoly R G :=
  fun g => ∑ w ∈ range ((P (s.1*g)).natDegree+1),
    Polynomial.monomial w (C ((s.2.val.val:R)^w) * (P (s.1*g)).coeff w)

private lemma translate_coeff (P : WeightPoly R G) (s : G × (ZMod p)ˣ) (g : G) (w : ℕ) :
    (translate P s g).coeff w = C ((s.2.val.val:R)^w) * (P (s.1*g)).coeff w := by
  rw [translate,Polynomial.finsetSum_coeff,sum_eq_single w,Polynomial.coeff_monomial,if_pos rfl]
  · intro b _ hb
    rw [Polynomial.coeff_monomial,if_neg hb]
  · intro h
    rw [mem_range] at h
    rw [Polynomial.coeff_monomial,if_pos rfl,Polynomial.coeff_eq_zero_of_natDegree_lt
      (show (P (s.1*g)).natDegree < w by omega),mul_zero]

omit [CharP F p] in
private lemma graded_translate {P : WeightPoly R G} (h : Graded d P) (s : G × (ZMod p)ˣ) :
    Graded d (translate P s) := by
  intro w
  simp only [translate_coeff]
  exact ⟨form_const_mul (form_left (h w).1 s.1) _, fun ho g => by rw [(h w).2 ho, mul_zero]⟩

private lemma value_translate (P : WeightPoly R G) (s : G × (ZMod p)ˣ) (g : G) (u : (ZMod p)ˣ) :
    value d u (translate P s g) = value d (s.2*u) (P (s.1*g)) := by
  rw [translate, map_sum, at_value _ _ (Nat.lt_succ_self _)]
  apply sum_congr rfl
  intro i _
  have he : C (((s.2.val.val:ℕ):F)^i) = scale F s.2.val^i := by
    simp only [scale, ← map_pow]
    have ha := congrArg (ZMod.castHom (dvd_refl p) F) (ZMod.natCast_zmod_val s.2.val)
    rw [map_natCast] at ha
    simp only [ha,map_pow]
  change Polynomial.eval₂ _ _ (Polynomial.monomial i _) = _
  rw [Polynomial.eval₂_monomial, map_mul, map_C, map_pow,map_natCast, he, Units.val_mul,
    scale_mul, mul_pow]
  ring

end Chen43.Transport
end



noncomputable section
namespace Chen43.Transport
open Finset PowerSeries MatrixGroups
open scoped ModularForm
attribute [local instance] Frame.det Frame.ari
variable {R F G : Type*} [CommRing R] [Field F] [Group G]
variable {d : Frame R F G} {p : ℕ} [Fact p.Prime] [CharP F p] {P : WeightPoly R G}

/-- A lift of the Hasse invariant with its Fourier expansion at all rows. -/
def Hasse (d : Frame R F G) (p : ℕ) : Prop :=
  ∃ A : Family R G, Form d (p-1) A ∧ ∀ g, PowerSeries.map d.red (A g) = 1

omit [Fact p.Prime] [CharP F p] in
private lemma raise_weight {w M : ℕ} (ha : Hasse d p) (v : Family R G)
    (hv : Form d w v) (hw : w ≤ M) (h : (p-1) ∣ M-w) :
    ∃ f : Family R G, Form d M f ∧ ∀ g, PowerSeries.map d.red (f g) =
      PowerSeries.map d.red (v g) := by
  obtain ⟨A,hA,he⟩ := ha
  obtain ⟨a,ha⟩ := h
  refine ⟨v * A^a, ?_, ?_⟩
  · have hmul := form_mul hv (form_pow hA a)
    rwa [← ha, Nat.add_sub_of_le hw] at hmul
  · intro g
    simp [he]

private theorem lift_slice (hp : Graded d P) (ha : Hasse d p) (n a : ℕ)
    (hn : ∀ i, (P i).natDegree < n) :
    ∃ (M : ℕ) (v : Family R G), Form d M v ∧
      ∀ g, PowerSeries.map d.red (v g) =
        -(∑ u : (ZMod p)ˣ, value d u (P g) * scale F u.val ^ a) := by
  classical
  let M := (p-1)*(n+a) - a
  have hlarge : n+a ≤ (p-1)*(n+a) :=
    Nat.le_mul_of_pos_left _ (by have := (Fact.out : p.Prime).one_lt; omega)
  have aux (w : ℕ) : ∃ v : Family R G, Form d M v ∧
      ∀ g, PowerSeries.map d.red (v g) =
        (if (p-1) ∣ w+a then PowerSeries.map d.red ((P g).coeff w) else 0) ∨ n ≤ w := by
    by_cases hw : w < n ∧ (p-1) ∣ w+a
    · have hd : (p-1) ∣ M-w := by
        rw [show M-w = (p-1)*(n+a) - (w+a) by unfold M; omega]
        exact Nat.dvd_sub (dvd_mul_right _ _) hw.2
      obtain ⟨v,hv,he⟩ := raise_weight ha _ (hp w).1 (M := M) (by unfold M; omega) hd
      exact ⟨v,hv,fun g => Or.inl (by rw [if_pos hw.2,he])⟩
    · refine ⟨0, form_zero d M, fun g => ?_⟩
      by_cases he : n ≤ w
      · exact .inr he
      · have hd : ¬ (p-1) ∣ w+a := fun h => hw ⟨by omega,h⟩
        exact .inl (by rw [if_neg hd, Pi.zero_apply, map_zero])
  choose v hv he using aux
  refine ⟨M,_, form_sum (range n) v (fun i _ => hv i), ?_⟩
  intro g
  rw [extract _ (hn g), neg_neg, map_sum]
  exact sum_congr rfl fun w hw => (he w g).resolve_right (not_le.mpr (mem_range.mp hw))

variable [Fintype G]

private theorem orbit_bound {v : Family R G} {w t : ℕ} (hv : Form d w v)
    (hlt : d.N*w < 12*t) (hord : ∀ g, (t:ℕ∞) ≤ (PowerSeries.map d.red (v g)).order) :
    ∀ g, PowerSeries.map d.red (v g) = 0 := by
  let y := fun g => PowerSeries.map d.red (v g)
  have hr : Analytic.Realized d.emb d.red d.N w y := by
    obtain ⟨f, hf, hq⟩ := hv
    refine ⟨d.Γ, inferInstance, d.ari, d.per, f, v, ?_, hq, fun _ => rfl⟩
    intro γ h
    exact ⟨Equiv.mulRight (d.act γ), hf γ h⟩
  obtain ⟨D,J,hD,hJ⟩ := LevelOne.level_one_generators d.emb d.unit
  obtain ⟨hd,hj⟩ := LevelOne.reduced_orders d.emb d.inj d.red d.N d.pos.ne' D J hD hJ
  refine Orbit.symmetric_vanishing d.pos hlt y _ _ hd hj ?_ hord
  intro s _ _
  exact Analytic.realized_triangle d.emb d.inj d.red d.pos D J hD hJ hr s 12 _ (by ring)

/-- A single positive-weight twist. In the application it is the orbit
of the discriminant at lτ. Only expansions with l dividing c are used. -/
def Test (d : Frame R F G) (bad : G → Prop) : Prop :=
  ∃ D : Family R G, Form d 12 D ∧ PowerSeries.map d.red (D 1) ≠ 0 ∧
    ∀ g, bad g → ((2*d.N : ℕ):ℕ∞) ≤ (PowerSeries.map d.red (D g)).order

private theorem escape {bad : G → Prop} (test : Test d bad) {v : Family R G} {w : ℕ}
    (hv : Form d w v) (hne : PowerSeries.map d.red (v 1) ≠ 0) :
    ∃ g, PowerSeries.map d.red (v g) ≠ 0 ∧ ¬ bad g := by
  obtain ⟨D, hD, hd, ho⟩ := test
  by_contra! h
  let m := w+1
  have hlt : d.N*(w+12*m) < 12*(m*(2*d.N)) := by
    unfold m
    nlinarith [d.pos]
  have hz := orbit_bound (form_mul hv (form_pow hD m)) hlt
  have hlow (g : G) :
      ((m*(2*d.N) : ℕ):ℕ∞) ≤ (PowerSeries.map d.red ((v * D ^ m) g)).order := by
    rw [Pi.mul_apply,Pi.pow_apply,map_mul,map_pow]
    by_cases he : PowerSeries.map d.red (v g) = 0
    · simp [he]
    rw [order_mul,order_pow,nsmul_eq_mul,Nat.cast_mul]
    exact le_trans (mul_le_mul_right (ho g (h g he)) _) (le_add_self)
  have ht := hz hlow 1
  rw [Pi.mul_apply,Pi.pow_apply,map_mul,map_pow] at ht
  exact mul_ne_zero hne (pow_ne_zero m hd) ht

/-- Nonvanishing at the identity forces a surviving orientation beyond
every tame divisibility locus with the displayed discriminant twist. -/
theorem escape_mixed {bad : G → Prop} (test : Test d bad)
    (hp : Graded d P) (ha : Hasse d p) (hne : value d (1 : (ZMod p)ˣ) (P 1) ≠ 0) :
    ∃ g, ¬ bad g ∧ ∃ u : (ZMod p)ˣ, value d u (P g) ≠ 0 := by
  classical
  let n := (univ.sup fun g => (P g).natDegree)+1
  have hn (i : G) : (P i).natDegree < n :=
    Nat.lt_succ_of_le (Finset.le_sup (f := fun g => (P g).natDegree) (mem_univ i))
  obtain ⟨a,_,he⟩ := from_one (P 1) hne
  obtain ⟨M,v,hv,hh⟩ := lift_slice hp ha n a hn
  obtain ⟨g,hg,hb⟩ := escape test hv (by rw [hh,neg_ne_zero]; exact he)
  refine ⟨g,hb,?_⟩
  by_contra! h
  exact hg (by simp [hh,h])

#print axioms escape_mixed

end Chen43.Transport
end



noncomputable section
namespace Chen43.Transport
open Finset PowerSeries
variable {F : Type*} [Field F]
private def atSeries (x : PowerSeries F) : Polynomial F →+* PowerSeries F :=
  Polynomial.eval₂RingHom C x

private theorem transcend {x : PowerSeries F} (hx : x ≠ C (constantCoeff x))
    (P : Polynomial F) (he : atSeries x P = 0) : P = 0 := by
  classical
  induction hn : P.natDegree using Nat.strong_induction_on generalizing P with
  | h n ih =>
    by_contra hP
    have hv : Polynomial.IsRoot P (constantCoeff x) := by
      change Polynomial.eval _ P = 0
      have h := congrArg constantCoeff he
      change constantCoeff (Polynomial.eval₂ C x P) = _ at h
      rw [Polynomial.eval₂_eq_sum_range,map_sum,map_zero] at h
      simpa only [Polynomial.eval_eq_sum_range,map_mul,constantCoeff_C,map_pow] using h
    obtain ⟨Q,hQ⟩ := Polynomial.dvd_iff_isRoot.mpr hv
    have hq : Q ≠ 0 := by rintro rfl; simp [hQ] at hP
    rw [hQ,Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) hq,
      Polynomial.natDegree_X_sub_C] at hn
    rw [hQ,map_mul,map_sub] at he
    have hz : atSeries x Polynomial.X - atSeries x (Polynomial.C (constantCoeff x)) ≠ 0 := by
      simpa [atSeries, sub_ne_zero] using hx
    exact hq (ih Q.natDegree (by omega) Q ((mul_eq_zero.mp he).resolve_left hz) rfl)

/-- Graph of simultaneous substitution in one rational function.
Denominators are required to survive both substitutions. -/
private def Linked (x y a b : PowerSeries F) : Prop :=
  ∃ P Q : Polynomial F, atSeries x Q ≠ 0 ∧ atSeries y Q ≠ 0 ∧
      atSeries x P = a * atSeries x Q ∧ atSeries y P = b * atSeries y Q

variable {x y a b c e : PowerSeries F}
private theorem linked_const (x y : PowerSeries F) (r : F) : Linked x y (C r) (C r) := by
  exact ⟨Polynomial.C r,1,by simp,by simp,by simp [atSeries],by simp [atSeries]⟩

private theorem linked_zero : Linked x y 0 0 := by simpa using linked_const x y 0
private theorem linked_one : Linked x y 1 1 := by simpa using linked_const x y 1

private theorem linked_var : Linked x y x y := by
  exact ⟨Polynomial.X,1,by simp,by simp,by simp [atSeries],by simp [atSeries]⟩

private theorem Linked.mul (h : Linked x y a b) (j : Linked x y c e) : Linked x y (a*c) (b*e) := by
  obtain ⟨P,Q,hq,hq',hp,hp'⟩ := h
  obtain ⟨S,T,ht,ht',hs,hs'⟩ := j
  refine ⟨P*S,Q*T,by rw [map_mul];exact mul_ne_zero hq ht,
    by rw [map_mul]; exact mul_ne_zero hq' ht',?_,?_⟩
  · rw [map_mul,hp,hs,map_mul]; ring
  · rw [map_mul,hp',hs',map_mul]; ring

private theorem Linked.add (h : Linked x y a b) (j : Linked x y c e) : Linked x y (a+c) (b+e) := by
  obtain ⟨P,Q,hq,hq',hp,hp'⟩ := h
  obtain ⟨S,T,ht,ht',hs,hs'⟩ := j
  refine ⟨P*T+S*Q,Q*T,by rw [map_mul];exact mul_ne_zero hq ht,
    by rw [map_mul]; exact mul_ne_zero hq' ht',?_,?_⟩
  · rw [map_add,map_mul,map_mul,hp,hs,map_mul]; ring
  · rw [map_add,map_mul,map_mul,hp',hs',map_mul]; ring

private theorem Linked.sub (h : Linked x y a b) (j : Linked x y c e) : Linked x y (a-c) (b-e) := by
  simpa [sub_eq_add_neg] using h.add ((linked_const x y (-1)).mul j)

private theorem Linked.pow (h : Linked x y a b) (n : ℕ) : Linked x y (a^n) (b^n) := by
  induction n with
  | zero => simp only [pow_zero]; exact linked_one
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul h

private theorem Linked.cancel (h : Linked x y (a*c) (b*e))
    (j : Linked x y c e) (hc : c ≠ 0) (he : e ≠ 0) : Linked x y a b := by
  obtain ⟨P,Q,hq,hq',hp,hp'⟩ := h
  obtain ⟨S,T,ht,ht',hs,hs'⟩ := j
  refine ⟨P*T,Q*S,by rw [map_mul,hs];exact mul_ne_zero hq (mul_ne_zero hc ht),
    by rw [map_mul,hs']; exact mul_ne_zero hq' (mul_ne_zero he ht'),?_,?_⟩
  · rw [map_mul,hp,map_mul,hs]; ring
  · rw [map_mul,hp',map_mul,hs']; ring

private theorem Linked.sum {ι : Type*} (s : Finset ι) (f g : ι → PowerSeries F)
    (h : ∀ i ∈ s, Linked x y (f i) (g i)) : Linked x y (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty]; exact linked_zero
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

private theorem Linked.ne (h : Linked x y a b) (hn : y ≠ C (constantCoeff y)) (ha : a ≠ 0) :
    b ≠ 0 := by
  obtain ⟨P,Q,hq,_,hp,hp'⟩ := h
  intro hb
  rw [hb,zero_mul] at hp'
  rw [transcend hn P hp',map_zero] at hp
  exact mul_ne_zero ha hq hp.symm

end Chen43.Transport
end



noncomputable section
namespace Chen43.Transport
open Finset PowerSeries UpperHalfPlane ModularForm ModularFormClass MatrixGroups EisensteinSeries
open scoped ModularForm ArithmeticFunction.sigma
attribute [local instance] Frame.det Frame.ari
variable {R F G : Type*} [CommRing R] [Field F] [Group G]
variable (d : Frame R F G)

private def OneForm (w : ℕ) (v : PowerSeries R) : Prop :=
  ∃ f : ModularForm 𝒮ℒ (w:ℤ), PowerSeries.map d.emb v = qExpansion d.N f

private def redW (v : PowerSeries R) := expand d.N d.pos.ne' (PowerSeries.map d.red v)

private lemma one_of_uniform {v : PowerSeries R} {w : ℕ} (h : Form d w (fun _ => v)) :
    OneForm d w v := by
  obtain ⟨f,hs,hq⟩ := h
  have he (g : G) : f g = f 1 := by
    apply sub_eq_zero.mp
    apply (ModularForm.qExpansion_eq_zero_iff (real_pos d) d.per _).mp
    rw [FunLike.coe_sub,ModularForm.qExpansion_sub (real_pos d) d.per (f g) (f 1),
      ← hq,← hq,sub_self]
  exact ⟨{ toFun := f 1
           slash_action_eq' := fun γ hγ => (hs γ hγ 1).trans (congrArg (fun v : ModularForm d.Γ (w:ℤ) => ⇑v) (he _))
           holo' := (f 1).holo'
           bdd_at_cusps' := fun {_} hc => (f 1).bdd_at_cusps'
             ((Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z d.Γ).mpr hc) }, hq 1⟩

private lemma level_to_form {w : ℕ} {v : PowerSeries R} (hle : d.Γ ≤ 𝒮ℒ)
    (hv : OneForm d w v) : Form d w (fun _ => v) := by
  obtain ⟨f,hq⟩ := hv
  let h : ModularForm d.Γ (w:ℤ) :=
    { toFun := f
      slash_action_eq' := fun γ hγ => f.slash_action_eq' γ (hle hγ)
      holo' := f.holo'
      bdd_at_cusps' := fun {_} hc => f.bdd_at_cusps'
        ((Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z d.Γ).mp hc) }
  exact ⟨fun _ => h,fun γ hγ _ => f.slash_action_eq' γ hγ,fun _ => hq⟩

private lemma per_one : (d.N:ℝ) ∈ (𝒮ℒ).strictPeriods := by
  simpa using (𝒮ℒ).strictPeriods.nsmul_mem one_mem_strictPeriods_SL d.N

private def four (R : Type*) [CommRing R] : PowerSeries R :=
  PowerSeries.mk (fun n => if n = 0 then 1 else 240 * (σ 3 n : R))
private def six (R : Type*) [CommRing R] : PowerSeries R :=
  PowerSeries.mk (fun n => if n = 0 then 1 else -504 * (σ 5 n : R))
private def ten (R : Type*) [CommRing R] : PowerSeries R :=
  PowerSeries.mk (fun n => if n = 0 then 1 else -264 * (σ 9 n : R))

private lemma four_q : PowerSeries.map d.emb (four R) = qExpansion 1 E₄ := by
  ext n
  rw [four,coeff_map, coeff_mk, E_qExpansion_coeff _ ⟨2,rfl⟩]
  split
  · simp
  · norm_num [show bernoulli 4 = -1/30 by decide +kernel]
    exact Or.inl (map_ofNat d.emb 240)

private lemma six_q : PowerSeries.map d.emb (six R) = qExpansion 1 E₆ := by
  ext n
  rw [six,coeff_map, coeff_mk, E_qExpansion_coeff _ ⟨3,rfl⟩]
  split
  · simp
  · norm_num [show bernoulli 6 = 1/42 by decide +kernel]
    exact Or.inl (map_ofNat d.emb 504)

private lemma ten_q :
    PowerSeries.map d.emb (ten R) = qExpansion 1 (E (k:=10) (by decide)) := by
  ext n
  rw [ten,coeff_map, coeff_mk, E_qExpansion_coeff _ ⟨5,rfl⟩]
  split
  · simp
  · norm_num [show bernoulli 10 = 5/66 by decide +kernel]
    exact Or.inl (map_ofNat d.emb 264)

include d in
private lemma ten_eq : four R * six R = ten R := by
  apply PowerSeries.map_injective d.emb d.inj
  rw [map_mul,four_q d,six_q d,ten_q d,
      ← ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL]
  let a : ModularForm 𝒮ℒ 10 := E₄.mul E₆
  let b : ModularForm 𝒮ℒ 10 := E (k:=10) (by decide)
  have e : a - b = 0 := by
    apply ModularForm.sturm_bound_levelOne
    have lo : 1 ≤ (qExpansion 1 (a-b)).order := by
      rw [one_le_order_iff_constCoeff_eq_zero,
          ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL a b]
      change constantCoeff (qExpansion 1 (E₄.mul E₆) -
          qExpansion 1 (E (k:=10) (by decide))) = 0
      rw [ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL,
        ← four_q d,← six_q d,← ten_q d]
      rw [map_sub,map_mul]
      simp [← coeff_zero_eq_constantCoeff, four, six, ten]
    exact lt_of_lt_of_le (by norm_num) lo
  exact congrArg (fun f : ModularForm 𝒮ℒ 10 => qExpansion 1 f) (sub_eq_zero.mp e)

private lemma four_one [CharP F 5] : PowerSeries.map d.red (four R) = 1 := by
  have h : (240:F) = 0 := by
    exact (CharP.cast_eq_zero_iff F 5 240).2 (by decide)
  ext n
  by_cases hn : n = 0 <;> simp [four,hn,h,coeff_one,map_ofNat d.red 240]

private lemma six_one [CharP F 7] : PowerSeries.map d.red (six R) = 1 := by
  have h : (504:F) = 0 := by
    exact (CharP.cast_eq_zero_iff F 7 504).2 (by decide)
  ext n
  by_cases hn : n = 0 <;> simp [six,hn,h,coeff_one,map_ofNat d.red 504]

private lemma ten_one [CharP F 11] : PowerSeries.map d.red (ten R) = 1 := by
  have h : (264:F) = 0 := by
    exact (CharP.cast_eq_zero_iff F 11 264).2 (by decide)
  ext n
  by_cases hn : n = 0 <;> simp [ten,hn,h,coeff_one,map_ofNat d.red 264]

private lemma hasse_small {p : ℕ} [CharP F p] (hp : p = 5 ∨ p = 7 ∨ p = 11)
    (hle : d.Γ ≤ 𝒮ℒ) : Hasse d p := by
  rcases hp with rfl|rfl|rfl
  · refine ⟨fun _ => expand d.N d.pos.ne' (four R), level_to_form d hle ⟨E₄,?_⟩, ?_⟩
    · rw [map_expand,four_q,Analytic.width d.N d.pos]
    · intro; rw [map_expand, four_one, map_one]
  · refine ⟨fun _ => expand d.N d.pos.ne' (six R), level_to_form d hle ⟨E₆,?_⟩, ?_⟩
    · rw [map_expand,six_q,Analytic.width d.N d.pos]
    · intro; rw [map_expand, six_one, map_one]
  · refine ⟨fun _ => expand d.N d.pos.ne' (ten R),
      level_to_form d hle ⟨E (k:=10) (by decide),?_⟩, ?_⟩
    · rw [map_expand,ten_q,Analytic.width d.N d.pos]
    · intro; rw [map_expand, ten_one, map_one]

end Chen43.Transport
end



noncomputable section
namespace Chen43.Transport
open Finset PowerSeries UpperHalfPlane ModularForm ModularFormClass MatrixGroups EisensteinSeries
open scoped ModularForm ArithmeticFunction.sigma
attribute [local instance] Frame.det Frame.ari
variable {R F G : Type*} [CommRing R] [Field F] [Group G] (d : Frame R F G)
local notation "A" => redW d (four R)
local notation "B" => redW d (six R)
local notation "Δ₁" => ModularForm.discriminant

private lemma red_ne : A ≠ 0 ∧ B ≠ 0 := by
  constructor
  · intro h
    have hh := congrArg constantCoeff h
    simp only [redW,constantCoeff_expand, ← coeff_zero_eq_constantCoeff,
      coeff_map,four,coeff_mk,if_true,map_one,map_zero] at hh
    exact one_ne_zero hh
  · intro h
    have hh := congrArg constantCoeff h
    simp only [redW,constantCoeff_expand, ← coeff_zero_eq_constantCoeff,
      coeff_map,six,coeff_mk,if_true,map_one,map_zero] at hh
    exact one_ne_zero hh

private lemma nc_mul {g : PowerSeries F} {c : F} {m : ℕ} (hc : C c ^ m ≠ 0) (hn : coeff d.N g ≠ 0) :
    g * C c ^ m ≠ C (constantCoeff (g * C c ^ m)) := by
  rw [← map_pow] at hc ⊢
  intro he
  have hh := congrArg (coeff d.N) he
  rw [coeff_mul_C,coeff_C, if_neg d.pos.ne'] at hh
  exact mul_ne_zero hn (fun h => hc (by rw [h,map_zero])) hh

private lemma a_nc {p : ℕ} [CharP F p] (hp : p = 7 ∨ p = 11) : coeff d.N A ≠ 0 := by
  rw [redW, coeff_expand, if_pos (dvd_refl _),Nat.div_self d.pos,
    coeff_map,four,coeff_mk,if_neg one_ne_zero]
  have h : (240:F) ≠ 0 := by
    change ((240:ℕ):F) ≠ 0
    rw [Ne,CharP.cast_eq_zero_iff F p]
    rcases hp with rfl|rfl <;> decide
  simpa [map_ofNat d.red 240] using h

private lemma b_nc [CharP F 5] : coeff d.N B ≠ 0 := by
  rw [redW, coeff_expand, if_pos (dvd_refl _),Nat.div_self d.pos,
    coeff_map,six,coeff_mk,if_neg one_ne_zero]
  have h : (504:F) ≠ 0 := by
    change ((504:ℕ):F) ≠ 0
    rw [Ne,CharP.cast_eq_zero_iff F 5]
    decide
  simpa [map_ofNat d.red 504] using h

variable {p : ℕ} [Fact p.Prime] [CharP F p]

private lemma links (hp : p = 5 ∨ p = 7 ∨ p = 11) (u : (ZMod p)ˣ) :
    ∃ x y : PowerSeries F, y ≠ C (constantCoeff y) ∧
      Linked x y A (A * scale F u.val ^ 4) ∧ Linked x y B (B * scale F u.val ^ 6) := by
  have hz := scale_ne (F:=F) u
  have hs : scale F u.val ^ (p-1) = 1 := by
    rw [← scale_pow, ZMod.pow_card_sub_one_eq_one u.ne_zero,scale_one]
  rcases hp with rfl|rfl|rfl
  · change scale F u.val ^ 4 = 1 at hs
    have hA : A = 1 := by rw [redW,four_one,map_one]
    refine ⟨B,B * scale F u.val ^ 6,?_,?_,linked_var⟩
    · apply nc_mul d (show scale F u.val ^ 6 ≠ 0 from pow_ne_zero _ hz) (b_nc d)
    · rw [hA,hs,mul_one]
      exact linked_one
  · change scale F u.val ^ 6 = 1 at hs
    have hB : B = 1 := by rw [redW,six_one,map_one]
    refine ⟨A,A * scale F u.val ^ 4,?_,linked_var,?_⟩
    · apply nc_mul d (show scale F u.val ^ 4 ≠ 0 from pow_ne_zero _ hz) (a_nc d (p:=7) (.inl rfl))
    · rw [hB,hs,mul_one]
      exact linked_one
  · change scale F u.val ^ 10 = 1 at hs
    have hAB : B * A = 1 := by
      rw [mul_comm,redW,redW,← map_mul,← map_mul,ten_eq d,ten_one,map_one]
    refine ⟨A,A * scale F u.val ^ 4,?_,linked_var,?_⟩
    · apply nc_mul d (show scale F u.val ^ 4 ≠ 0 from pow_ne_zero _ hz) (a_nc d (p:=11) (.inr rfl))
    · refine Linked.cancel (c := A) (e := A * scale F u.val ^ 4) ?_ linked_var
        (red_ne d).1 (mul_ne_zero (red_ne d).1 (pow_ne_zero _ hz))
      rw [mul_mul_mul_comm B,show scale F u.val ^ 6 * scale F u.val ^ 4 = 1 by
        rw [← pow_add]; exact hs, hAB,mul_one]
      exact linked_one

private lemma delta_pair {x y : PowerSeries F} (u : (ZMod p)ˣ)
    (hA : Linked x y A (A * scale F u.val ^ 4)) (hB : Linked x y B (B * scale F u.val ^ 6)) :
    ∃ D J : PowerSeries R, PowerSeries.map d.emb D = qExpansion 1 Δ₁ ∧
      PowerSeries.map d.emb J = (qExpansion 1 E₄)^3 ∧
      Linked x y (redW d D) (redW d D * scale F u.val ^ 12) ∧
      Linked x y (redW d J) (redW d J * scale F u.val ^ 12) := by
  obtain ⟨z,hz⟩ := d.unit
  let c := (↑z⁻¹:R)
  have hc : d.emb c = (1/1728:ℂ) := by
    apply (eq_div_iff (by norm_num : (1728:ℂ) ≠ 0)).mpr
    have hh := congrArg d.emb z.inv_val
    rw [map_mul,hz,map_one,map_ofNat] at hh
    exact hh
  refine ⟨C c * ((four R)^3-(six R)^2),(four R)^3,?_,?_,?_,?_⟩
  · rw [map_mul,map_C,hc,map_sub,map_pow,map_pow,four_q d,six_q d,LevelOne.q_delta]
  · rw [map_pow,four_q d]
  · simp only [redW,map_mul,map_C,expand_C,map_sub,map_pow]
    have h := (linked_const x y (d.red c)).mul ((hA.pow 3).sub (hB.pow 2))
    rw [mul_pow,mul_pow,← pow_mul,← pow_mul,show 4*3=12 by decide,
        ← sub_mul,← mul_assoc (C (d.red c)) (A^3-B^2)] at h
    exact h
  · simp only [redW,map_pow]
    simpa only [redW,mul_pow,← pow_mul, show 4*3=12 by decide] using hA.pow 3

private lemma multiple_link {x y : PowerSeries F} (u : (ZMod p)ˣ)
    (hA : Linked x y A (A * scale F u.val ^ 4)) (hB : Linked x y B (B * scale F u.val ^ 6))
    {v : PowerSeries R} (L : ℕ) (f : ModularForm 𝒮ℒ ((L:ℤ)*12))
    (hv : PowerSeries.map d.emb v = qExpansion d.N f) :
    Linked x y (PowerSeries.map d.red v) (PowerSeries.map d.red v * scale F u.val ^ (L*12)) := by
  obtain ⟨D,J,hD,hJ,ld,lj⟩ := delta_pair d u hA hB
  obtain ⟨q,hq,hqu⟩ := Analytic.pullback d.emb d.inj d.pos f v hv
  obtain ⟨c,hc⟩ := LevelOne.reduced_coordinates d.emb d.inj d.red d.N d.pos.ne' D J hD hJ L f q hq
  rw [← map_expand,hqu] at hc
  rw [hc,Finset.sum_mul]
  apply Linked.sum
  intro i hi
  have he : 12*i + 12*(L-i) = L*12 := by rw [mem_range] at hi; omega
  have h := (linked_const x y (c i)).mul ((ld.pow i).mul (lj.pow (L-i)))
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul,mul_mul_mul_comm (redW d D ^ i),
      ← pow_add,he,← mul_assoc (C (c i)) (redW d D ^ i * redW d J ^ (L-i))] at h
  rw [smul_eq_C_mul]
  exact h

private lemma coeff_link {x y : PowerSeries F} (u : (ZMod p)ˣ)
    (hA : Linked x y A (A * scale F u.val ^ 4)) (hB : Linked x y B (B * scale F u.val ^ 6))
    {v : PowerSeries R} (w : ℕ) (hw : Even w) (hf : OneForm d w v) :
    Linked x y (PowerSeries.map d.red v) (PowerSeries.map d.red v * scale F u.val ^ w) := by
  obtain ⟨f,hf⟩ := hf
  let a := 2*w
  let b := w/2
  have he : w + (4*a + 6*b) = w*12 := by unfold a b; obtain ⟨t,ht⟩ := hw; omega
  let h : ModularForm 𝒮ℒ ((w:ℤ)*12) :=
    ModularForm.mcast (by unfold a b; obtain ⟨t,ht⟩ := hw; omega)
      (f.mul ((E₄.pow a).mul (E₆.pow b)))
  let s := expand d.N d.pos.ne' (four R ^ a * six R ^ b)
  have hv : PowerSeries.map d.emb (v*s) = qExpansion d.N h := by
    unfold s
    rw [map_mul,hf,map_expand,map_mul,map_pow,map_pow,four_q d,six_q d]
    simp only [h,ModularForm.qExpansion_mcast,ModularForm.qExpansion_mul (real_pos d) (per_one d),
      ModularForm.qExpansion_pow (real_pos d) (per_one d),map_mul,map_pow]
    rw [Analytic.width d.N d.pos E₄,Analytic.width d.N d.pos E₆]
  have hm := multiple_link d u hA hB w h hv
  have hs : PowerSeries.map d.red s = A^a * B^b := by
    simp only [s,redW,map_expand,map_pow,map_mul]
  have hc := (hA.pow a).mul (hB.pow b)
  rw [map_mul,hs,← he,pow_add _ w,pow_add _ (4*a),pow_mul _ 4 a,pow_mul _ 6 b] at hm
  have ex : (PowerSeries.map d.red v * (A^a * B^b)) *
      (scale F u.val ^ w * ((scale F u.val^4)^a * (scale F u.val^6)^b)) =
      (PowerSeries.map d.red v * scale F u.val ^ w) * ((A * scale F u.val^4)^a *
      (B * scale F u.val^6)^b) := by rw [mul_pow, mul_pow]; ring
  rw [ex] at hm
  exact hm.cancel hc (mul_ne_zero (pow_ne_zero _ (red_ne d).1) (pow_ne_zero _ (red_ne d).2))
    (mul_ne_zero (pow_ne_zero _ (mul_ne_zero (red_ne d).1 (pow_ne_zero _ (scale_ne u))))
        (pow_ne_zero _ (mul_ne_zero (red_ne d).2 (pow_ne_zero _ (scale_ne u)))))

end Chen43.Transport
end



noncomputable section
namespace Chen43.Transport
open Finset PowerSeries MatrixGroups Cusps
open scoped MatrixGroups
variable {R F G : Type*} [CommRing R] [Field F] [Group G]
variable {d : Frame R F G} {p : ℕ} [Fact p.Prime] [CharP F p] {P : WeightPoly R G}

private lemma uniform_scale (hp : p = 5 ∨ p = 7 ∨ p = 11)
    (Q : Polynomial (PowerSeries R)) (hQ : Graded d (fun _ => Q))
    (hne : value d (1 : (ZMod p)ˣ) Q ≠ 0) (u : (ZMod p)ˣ) : value d u Q ≠ 0 := by
  obtain ⟨x,y,hy,hA,hB⟩ := links d hp u
  refine Linked.ne (x:=x) (y:=y) ?_ hy hne
  rw [at_value Q _ (Nat.lt_succ_self _),at_value Q _ (Nat.lt_succ_self _)]
  apply Linked.sum
  intro i _
  rw [Units.val_one, scale_one, one_pow, mul_one]
  by_cases h : Even i
  · exact coeff_link d u hA hB i h (one_of_uniform d (hQ i).1)
  · have he : Q.coeff i = 0 := (hQ i).2 h 1
    rw [he,map_zero,zero_mul]
    exact linked_zero

variable [Fintype G]

/-- If every tame cusp survives at orientation one, the mixed norm is a
nonzero reduced polynomial in the remaining Eisenstein generator. -/
theorem all_scales (hp : p = 5 ∨ p = 7 ∨ p = 11) (hP : Graded d P)
    (hne : ∀ g, value d (1 : (ZMod p)ˣ) (P g) ≠ 0) :
    ∀ (g : G) (u : (ZMod p)ˣ), value d u (P g) ≠ 0 := by
  classical
  let Q := ∏ g, P g
  have hq : Graded d (fun _ => Q) := by
    have hleft (s : G) : Graded d (fun g => P (s*g)) := by
      intro w
      exact ⟨form_left (hP w).1 s, fun ho g => (hP w).2 ho (s*g)⟩
    have h := graded_prod univ (fun s g => P (s*g)) (fun s _ => hleft s)
    have he : (∏ s : G, (fun g => P (s*g))) = fun _ => Q := by
      funext g
      rw [prod_apply]
      exact Equiv.prod_comp (Equiv.mulRight g) P
    rwa [he] at h
  have hq1 : value d (1 : (ZMod p)ˣ) Q ≠ 0 := by
    rw [show Q = ∏ g, P g from rfl,map_prod]
    exact prod_ne_zero_iff.mpr (fun i _ => hne i)
  intro g u
  have h := uniform_scale hp Q hq hq1 u
  unfold Q at h
  rw [map_prod] at h
  exact prod_ne_zero_iff.mp h _ (mem_univ g)

#print axioms all_scales

def live (d : Frame R F G) (P : WeightPoly R G) (p : ℕ)
    [Fact p.Prime] [CharP F p] : Set (G × (ZMod p)ˣ) :=
  {s | value d s.2 (P s.1) ≠ 0}

/-- An empty product is allowed. Multiplying over all the surviving
left translates cuts out the stabilizer with no choice of disjoint orders. -/
theorem isolate (hP : Graded d P) (p : ℕ) [Fact p.Prime] [CharP F p] :
    ∃ Q : WeightPoly R G, Graded d Q ∧
      ∀ (g : G) (u : (ZMod p)ˣ), value d u (Q g) ≠ 0 ↔ (g,u) ∈ zeroStab (live d P p) := by
  classical
  let S := univ.filter fun i => i ∈ live d P p
  refine ⟨∏ i ∈ S, translate P i, graded_prod S _ (fun i _ => graded_translate hP i),?_⟩
  intro g u
  rw [prod_apply,map_prod,prod_ne_zero_iff,zeroStab_iff]
  simp only [S,mem_filter,mem_univ, true_and,value_translate]
  rfl

#print axioms isolate

variable {I : Type*} [Fintype I] {L : I → Type*}
    [∀ i, CommRing (L i)] [∀ i, IsLocalRing (L i)]

/-- The arithmetic inputs at the tame level. The translations prescribe one
local coordinate at a time and act on expansion coefficients by unit phases.
The tests are ordinary weight-twelve families. -/
structure Tame (d : Frame R F G) (ρ : ∀ i, G →* SL(2,L i)) : Prop where
  sub : d.Γ ≤ 𝒮ℒ
  inj : ∀ g h, (∀ i, ρ i g = ρ i h) → g = h
  tests : ∀ i, Test d (fun g => ¬ IsUnit (ρ i g 1 0))
  shifts : ∀ i (t : L i), ∃ g, (∀ j, j ≠ i → ρ j g = 1) ∧ ρ i g = upper t ∧
    ∃ c : Rˣ, ∀ (w : ℕ) (v : Family R G), Form d w v → ∀ x n,
      coeff n (v (x*g)) = (c:R)^n * coeff n (v x)

variable {ρ : ∀ i, G →* SL(2,L i)}

omit [Fintype G] in
private lemma shift_live (hP : Graded d P) (g : G) (c : Rˣ)
    (hc : ∀ (w : ℕ) (v : Family R G), Form d w v → ∀ x n,
      coeff n (v (x*g)) = (c:R)^n * coeff n (v x)) :
    (g,(1 : (ZMod p)ˣ)) ∈ zeroStab (live d P p) := by
  intro z
  obtain ⟨x,u⟩ := z
  change (value d (u*1) (P (x*g)) ≠ 0) ↔ (value d u (P x) ≠ 0)
  rw [mul_one]
  have eq (n : ℕ) : coeff n (value d u (P (x*g))) =
      (d.red c.val)^n * coeff n (value d u (P x)) := by
    let l := (P (x*g)).natDegree + (P x).natDegree + 1
    rw [at_value _ _ (show (P (x*g)).natDegree < l by unfold l; omega),
        at_value _ _ (show (P x).natDegree < l by unfold l; omega), map_sum,map_sum,mul_sum]
    refine sum_congr rfl ?_
    intro i _
    have h := hc i _ (hP i).1 x n
    simp only [scale, ← map_pow, coeff_mul_C, coeff_map]
    rw [h,map_mul,map_pow,mul_assoc]
  apply not_congr
  constructor
  · intro h
    ext n
    specialize eq n
    rw [h,map_zero] at eq
    rw [map_zero]
    exact (mul_eq_zero.mp eq.symm).resolve_left (pow_ne_zero _
      ((c.isUnit.map d.red).ne_zero))
  · intro h
    ext n
    rw [eq,h,map_zero,mul_zero]

private lemma tame_kernel (hp : p = 5 ∨ p = 7 ∨ p = 11) (hP : Graded d P)
    (ht : Tame d ρ) {Q : WeightPoly R G} (hq : Graded d Q)
    (hs : ∀ (g : G) (u : (ZMod p)ˣ), value d u (Q g) ≠ 0 ↔ (g,u) ∈ zeroStab (live d P p)) :
    ∀ g, value d (1 : (ZMod p)ˣ) (Q g) ≠ 0 := by
  classical
  let K := zeroStab (live d P p)
  let χ : G × (ZMod p)ˣ →* (ZMod p)ˣ := MonoidHom.snd _ _
  let r : ∀ i, G × (ZMod p)ˣ →* SL(2,L i) := fun i => (ρ i).comp (MonoidHom.fst _ _)
  have hn : value d (1 : (ZMod p)ˣ) (Q 1) ≠ 0 := (hs 1 1).mpr K.one_mem
  have tr (i : I) (t : L i) : upper t ∈ Cusps.localImage K χ r i := by
    obtain ⟨g,o,a,c,he⟩ := ht.shifts i t
    exact ⟨(g,1),shift_live hP g c he,rfl,o,a⟩
  have ex (i : I) : ∃ z ∈ K, IsUnit (r i z 1 0) := by
    obtain ⟨g,hg,u,hu⟩ := escape_mixed (ht.tests i) hq (hasse_small d hp ht.sub) hn
    exact ⟨(g,u),(hs g u).mp hu,not_not.mp hg⟩
  intro g
  have aux (s : Finset I) : ∃ z ∈ K, χ z = 1 ∧ ∀ i ∈ s, r i z = ρ i g := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,K.one_mem,map_one _,by simp⟩
    | @insert i s hi ih =>
      obtain ⟨z,hz,hχ,he⟩ := ih
      obtain ⟨a,ha,hχa,ho,he'⟩ :=
        Cusps.full_local K χ r i (tr i) (ex i) (ρ i g * (r i z)⁻¹)
      refine ⟨a*z,K.mul_mem ha hz,by rw [map_mul,hχa,hχ,one_mul],?_⟩
      intro j hj
      rw [map_mul]
      rcases mem_insert.mp hj with rfl|hj
      · rw [he',inv_mul_cancel_right]
      · rw [ho j (by rintro rfl; contradiction),one_mul,he j hj]
  obtain ⟨z,hz,hχ,he⟩ := aux univ
  have eq : z = (g,1) := Prod.ext (ht.inj _ _ (fun i => he i (mem_univ i))) hχ
  exact (hs g 1).mpr (eq ▸ hz)

/-- Tame-level transport for every mixed polynomial of even weights.
The Fourier-projection step is separate from this comparison theorem. -/
theorem weighted_transport (hp : p = 5 ∨ p = 7 ∨ p = 11)
    (ht : Tame d ρ) (hP : Graded d P) (h : value d (1 : (ZMod p)ˣ) (P 1) = 0)
    (g : G) (u : (ZMod p)ˣ) : value d u (P g) = 0 := by
  obtain ⟨Q,hq,hs⟩ := isolate hP p
  have hall := all_scales hp hq (tame_kernel hp hP ht hq hs)
  have hg := (hs g u).mp (hall g u)
  by_contra hn
  have he : (1 : G × (ZMod p)ˣ) ∈ live d P p :=
    (show ∀ y, y*(g,u) ∈ live d P p ↔ y ∈ live d P p from hg) 1 |>.mp
      (by rw [one_mul]; exact hn)
  exact he h

#print axioms weighted_transport

end Chen43.Transport
end



noncomputable section
namespace Chen43.Transport
open Finset PowerSeries
open scoped MatrixGroups
variable {R F G : Type*} [CommRing R] [Field F] [Group G]
variable {d : Frame R F G} {p : ℕ} [Fact p.Prime] [CharP F p]
variable {w : ℕ} {v : ℕ → Family R G}

private lemma graded_sum {ι : Type*} (s : Finset ι) (f : ι → WeightPoly R G)
    (h : ∀ i ∈ s, Graded d (f i)) : Graded d (∑ i ∈ s, f i) := by
  intro n
  simp only [Finset.sum_apply, Polynomial.finsetSum_coeff]
  exact ⟨form_sum s (fun i g => (f i g).coeff n) (fun i hi => (h i hi n).1),
    fun he g => sum_eq_zero (fun i hi => (h i hi n).2 he g)⟩

private lemma graded_term {a : ℕ} (he : Even a) (r : R) {f : Family R G} (hf : Form d a f) :
    Graded d (fun g => Polynomial.monomial a (C r * f g)) := by
  intro n
  by_cases han : a = n
  · subst n
    simp only [Polynomial.coeff_monomial,if_true]
    exact ⟨form_const_mul hf r,fun h => (h he).elim⟩
  · simp only [Polynomial.coeff_monomial,if_neg han]
    exact ⟨form_zero d n,fun _ _ => trivial⟩

/-- Raw, unprojected Euler derivatives. A scale c permits the common
integral multiple of the corrected Serre derivative. -/
def Moments (d : Frame R F G) (p w c : ℕ) (v : ℕ → Family R G) : Prop :=
  Even w ∧ ∀ i < p, Form d (w+(p+1)*i) (v i) ∧ ∀ g n,
    d.red (coeff n (v i g)) = ((c:F) * n)^i * d.red (coeff n (v 0 g))

private def selector (w : ℕ) (v : ℕ → Family R G) (a : ZMod p) : WeightPoly R G :=
  ∑ i ∈ range (p-1), fun g => Polynomial.monomial (w+(p+1)*(i+1))
      (C (((a⁻¹).val:R)^(i+1)) * v (i+1) g)

private theorem selector_graded {c : ℕ} (hh : Moments d p w c v)
    (hp : p = 5 ∨ p = 7 ∨ p = 11) (a : ZMod p) : Graded d (selector w v a) := by
  apply graded_sum
  intro i hi
  have he : Even (p+1) := by rcases hp with rfl|rfl|rfl <;> decide
  rw [mem_range] at hi
  exact graded_term (hh.1.add (he.mul_right _)) _ (hh.2 (i+1) (by omega)).1

private theorem character_sum (x : ZMod p) :
    ∑ i ∈ range (p-1), x^(i+1) = if x = 1 then -1 else 0 := by
  by_cases hx : x = 1
  · subst x
    simp only [one_pow,sum_const,card_range,nsmul_eq_mul,mul_one,if_true]
    rw [Nat.cast_sub (Fact.out : p.Prime).one_lt.le,CharP.cast_eq_zero, Nat.cast_one,zero_sub]
  rw [if_neg hx]
  by_cases h : x = 0
  · simp [h]
  simp_rw [pow_succ]
  have he := geom_sum_mul x (p-1)
  rw [ZMod.pow_card_sub_one_eq_one h,sub_self] at he
  rw [← sum_mul,(mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr hx),zero_mul]

private theorem select_coeff {c : ℕ} (hh : Moments d p w c v)
    (a : ZMod p) (g : G) (u : (ZMod p)ˣ) (n : ℕ) :
    coeff n (value d u (selector w v a g)) =
    ((ZMod.castHom (dvd_refl p) F) (u.val^w * (if a⁻¹ * (c:ZMod p) * n * u.val^2 = 1
      then -1 else 0))) * d.red (coeff n (v 0 g)) := by
  let ι := ZMod.castHom (dvd_refl p) F
  have hu : u.val^(p+1) = u.val^2 := by
    rw [show p+1 = (p-1)+2 by have := (Fact.out : p.Prime).pos;omega,pow_add,
      ZMod.pow_card_sub_one_eq_one u.ne_zero,one_mul]
  rw [selector, Finset.sum_apply,map_sum,map_sum, ← character_sum,Finset.mul_sum,map_sum,sum_mul]
  apply sum_congr rfl
  intro i hi
  have hi' : i+1 < p := by rw [mem_range] at hi; omega
  change coeff n (Polynomial.eval₂ _ _ (Polynomial.monomial _ _)) = _
  rw [Polynomial.eval₂_monomial,map_mul (PowerSeries.map d.red),map_C,scale,
    ← map_pow (PowerSeries.C : F →+* PowerSeries F),coeff_mul_C,coeff_C_mul,
    coeff_map,(hh.2 _ hi').2 g n,map_pow d.red,map_natCast]
  have hval : (((a⁻¹).val:ℕ):F) = ι a⁻¹ := by
    have e := congrArg ι (ZMod.natCast_zmod_val a⁻¹)
    rwa [map_natCast] at e
  have hu' : u.val^(w+(p+1)*(i+1)) = u.val^w * (u.val^2)^(i+1) := by
    rw [pow_add,pow_mul,hu]
  rw [hval, ← map_pow (ZMod.castHom _ F) u.val, hu']
  simp only [ι,map_mul,map_pow,map_natCast]
  ring

/-- Vanishing of a specified residue at the selected cusp in the unshifted
width-N coordinate. -/
def Missing (p : ℕ) (a : ZMod p) (f : PowerSeries F) : Prop :=
  ∀ n : ℕ, (n : ZMod p) = a → coeff n f = 0

variable [Fintype G] {I : Type*} [Fintype I] {L : I → Type*}
    [∀ i, CommRing (L i)] [∀ i, IsLocalRing (L i)] {ρ : ∀ i, G →* SL(2,L i)}

/-- Square transport uses only unprojected integral-weight derivatives at
the tame level. The orientation at which to evaluate is the inverse of u. -/
theorem projection_transport {c : ℕ} (hp : p = 5 ∨ p = 7 ∨ p = 11)
    (ht : Tame d ρ) (hh : Moments d p w c v) (hc : (c:ZMod p) ≠ 0)
    {a : ZMod p} (ha : a ≠ 0) (h : Missing p a (PowerSeries.map d.red (v 0 1)))
    (g : G) (u : (ZMod p)ˣ) :
    Missing p (a*u.val^2) (PowerSeries.map d.red (v 0 g)) := by
  let b := (c:ZMod p)*a
  have hb : b ≠ 0 := mul_ne_zero hc ha
  have hP := selector_graded hh hp b
  have hz : value d (1 : (ZMod p)ˣ) (selector w v b 1) = 0 := by
    ext n
    rw [select_coeff hh,map_zero]
    split
    next he =>
      have e : (n:ZMod p) = a := by
        rw [Units.val_one,one_pow,mul_one, mul_assoc, inv_mul_eq_one₀ hb] at he
        exact mul_left_cancel₀ hc he.symm
      have he' := h n e
      rw [coeff_map] at he'
      rw [he',mul_zero]
    next => rw [mul_zero,map_zero,zero_mul]
  have hh' := weighted_transport hp ht hP hz g (u⁻¹)
  intro n hn
  have he := congrArg (coeff n) hh'
  have eq : b⁻¹*(c:ZMod p)*n*(↑u⁻¹:ZMod p)^2 = 1 := by
    rw [hn, mul_assoc b⁻¹, ← mul_assoc (c:ZMod p), show (c:ZMod p)*a = b from rfl,
      inv_mul_cancel_left₀ hb,← mul_pow,← Units.val_mul,mul_inv_cancel,Units.val_one,one_pow]
  rw [select_coeff hh,if_pos eq,map_mul,map_neg,map_one,map_zero] at he
  rw [coeff_map]
  exact (mul_eq_zero.mp he).resolve_left
    (mul_ne_zero (map_ne_zero_iff _ (ZMod.castHom (dvd_refl p) F).injective |>.mpr
      (pow_ne_zero _ (Units.ne_zero _))) (neg_ne_zero.mpr one_ne_zero))

#print axioms projection_transport

end Chen43.Transport
end



noncomputable section
namespace Chen43.Transport
open Finset PowerSeries
open scoped MatrixGroups
variable {R F G : Type*} [CommRing R] [Field F] [Group G]
variable {d : Frame R F G} {p k j : ℕ} [Fact p.Prime] [CharP F p]
variable {w : ℕ} {v : ℕ → Family R G}

omit [CharP F p] in
private lemma missing_shift {a e : ℕ} (ha : a < p) (he : (e:ZMod p) + k^2 = 0)
    (g : PowerSeries F) :
    Missing p (a:ZMod p) (X^e * g) ↔ Chen43.project p k a g = 0 := by
  have cast (r : ℕ) : ((r+e:ℕ):ZMod p) = (a:ZMod p) ↔ residue p k r = a := by
    have h : ((r+e:ℕ):ZMod p) = (residue p k r:ZMod p) := by
      rw [residue,ZMod.natCast_mod,Nat.cast_add,Nat.cast_add,Nat.cast_mul,
        Nat.cast_sub (Fact.out : p.Prime).one_le,Nat.cast_one,Nat.cast_pow,ZMod.natCast_self]
      linear_combination he
    rw [h,ZMod.natCast_eq_natCast_iff,Nat.ModEq,Nat.mod_eq_of_lt ha,
      Nat.mod_eq_of_lt (show residue p k r < p from Nat.mod_lt _ (Fact.out : p.Prime).pos)]
  constructor
  · intro h
    ext r
    rw [project_coeff,map_zero]
    split
    next he' =>
      have ht := h (r+e) ((cast r).mpr he')
      simpa only [coeff_X_pow_mul,le_add_self, if_true,Nat.add_sub_cancel] using ht
    next => rfl
  · intro h n hn
    by_cases he' : e ≤ n
    · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le he'
      rw [add_comm] at hn ⊢
      have ht := congrArg (coeff r) h
      rw [project_coeff,if_pos ((cast r).mp hn),map_zero] at ht
      rw [coeff_X_pow_mul,ht]
    · rw [coeff_X_pow_mul', if_neg he']

variable [Fintype G] {I : Type*} [Fintype I] {L : I → Type*}
    [∀ i, CommRing (L i)] [∀ i, IsLocalRing (L i)] {ρ : ∀ i, G →* SL(2,L i)}

/-- The two unprojected expansions supplied by the pole-cleared product.
The common auxiliary factors need only be p-th powers, and at the far cusp
the auxiliary factor must survive. -/
def Endpoints (d : Frame R F G) (p k j : ℕ) (z : Family R G)
    (S : G) (s : ℕ → F) : Prop :=
  ∃ (e : ℕ) (a b : PowerSeries F), (e:ZMod p) + k^2 = 0 ∧ b ≠ 0 ∧
    PowerSeries.map d.red (z 1) = X^e * (component F k j * a^p) ∧
    PowerSeries.map d.red (z S) = X^e * (row k s * b^p)

theorem row_transport {c : ℕ} (hp : p = 5 ∨ p = 7 ∨ p = 11)
    (ht : Tame d ρ) (hh : Moments d p w c v) (hc : (c:ZMod p) ≠ 0)
    {S : G} {s : ℕ → F} (ends : Endpoints d p k j (v 0) S s)
    {a u : ℕ} (ha : a < p) (ha' : a ≠ 0) (hu : u < p) (hu' : u ≠ 0)
    (h : Chen43.project p k a (component F k j) = 0) :
    Chen43.project p k ((a*u^2)%p) (row k s) = 0 := by
  obtain ⟨e,f,b,he,hb,hi,hs⟩ := ends
  have au : (u:ZMod p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff,Nat.dvd_iff_mod_eq_zero,Nat.mod_eq_of_lt hu]
    exact hu'
  have aa : (a:ZMod p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff,Nat.dvd_iff_mod_eq_zero,Nat.mod_eq_of_lt ha]
    exact ha'
  have hz : Missing p (a:ZMod p) (PowerSeries.map d.red (v 0 1)) := by
    rw [hi,missing_shift ha he,project_mul,h,zero_mul]
  have hq := projection_transport hp ht hh hc aa hz S (Units.mk0 _ au)
  have hu2 : (((a*u^2)%p:ℕ):ZMod p) = (a:ZMod p)*(Units.mk0 (u:ZMod p) au).val^2 := by
    rw [ZMod.natCast_mod,Nat.cast_mul,Nat.cast_pow,Units.val_mk0]
  rw [hs,← hu2,missing_shift (Nat.mod_lt _ (Fact.out : p.Prime).pos) he,project_mul] at hq
  exact (mul_eq_zero.mp hq).resolve_right (pow_ne_zero p hb)

#print axioms row_transport

/-- Necessity for the exact parent definitions, given the unprojected
integral-weight family at the tame level and its corrected derivatives. -/
theorem necessity {c : ℕ} (el : Eligible p k) (hk : 0 < k) (hj : 2*j ≤ k)
    (ht : Tame d ρ) (hh : Moments d p w c v) (hc : (c:ZMod p) ≠ 0)
    {S : G} {s : ℕ → F} (ends : Endpoints d p k j (v 0) S s) (hs : s 0 ≠ 0)
    {δ : ℕ} (hd : δ < p) (h : Congruence p k j δ) : Canonical p k j δ := by
  by_contra hnc
  let a := residue p k (pos k j δ)
  have hp : p = 5 ∨ p = 7 ∨ p = 11 := by unfold Eligible at el; omega
  have ha : a < p := Nat.mod_lt _ (Fact.out : p.Prime).pos
  have ha' : a ≠ 0 := mt (Theta.canonical_iff (Fact.out : p.Prime).pos hj).mpr hnc
  obtain ⟨t,u,_,hu,hu',he,hne⟩ := cusp_square_support el hk s hs ha ha'
  have hz := row_transport hp ht hh hc ends ha ha' hu hu' (progression_zero el hd h)
  have hq := congrArg (coeff (24*k*t)) hz
  rw [project_coeff,if_pos he,map_zero] at hq
  exact hne hq

#print axioms necessity
end Chen43.Transport
end



noncomputable section
namespace Chen43.Transport
open Finset PowerSeries MatrixGroups ModularForm UpperHalfPlane ModularGroup
open scoped ModularForm MatrixGroups
attribute [local instance] Frame.det Frame.ari
variable {R F : Type*} [CommRing R] [Field F]
variable (N : ℕ)

def reduce : SL(2,ℤ) →* SL(2,ZMod N) := Matrix.SpecialLinearGroup.map (Int.castRingHom _)
abbrev Index := ↥(reduce N).range
def label : SL(2,ℤ) →* Index N := (reduce N).rangeRestrict
variable {N}
private lemma label_surj (g : Index N) : ∃ γ, label N γ = g := by
  obtain ⟨γ,h⟩ := g.property
  exact ⟨γ,Subtype.ext h⟩

private def matrixLabel (N : ℕ) (γ : GL (Fin 2) ℝ) : Index N := by
  classical
  exact if h : γ ∈ 𝒮ℒ then label N (Classical.choose h) else 1

private lemma matrixLabel_apply (N : ℕ) (γ : SL(2,ℤ)) :
    matrixLabel N (Matrix.SpecialLinearGroup.mapGL ℝ γ) = label N γ := by
  have h : Matrix.SpecialLinearGroup.mapGL ℝ γ ∈ 𝒮ℒ := ⟨γ,rfl⟩
  rw [matrixLabel,dif_pos h]
  exact congrArg (label N) (Matrix.SpecialLinearGroup.mapGL_injective (Classical.choose_spec h))

private lemma translation_matrix (n : ℤ) :
    Matrix.SpecialLinearGroup.mapGL ℝ (T ^ n) =
      Matrix.GeneralLinearGroup.upperRightHom (n:ℝ) := by
  simp only [Units.ext_iff,Matrix.SpecialLinearGroup.mapGL_coe_matrix,
    Matrix.SpecialLinearGroup.map_apply_coe]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ModularGroup.coe_T_zpow]

/-- The group is the actual image modulo N. No surjectivity theorem for
reduction of arbitrary determinant-one matrices is needed. -/
def frame (N : ℕ) [NeZero N] (ι : R →+* ℂ) (hi : Function.Injective ι)
    (hu : IsUnit (1728:R)) (π : R →+* F) : Frame R F (Index N) where
  Γ := CongruenceSubgroup.Gamma N
  det := inferInstance
  ari := inferInstance
  N := N
  pos := NeZero.pos _
  per := by
    rw [Subgroup.mem_strictPeriods_iff]
    refine ⟨T^(N:ℤ),?_,?_⟩
    · simpa using CongruenceSubgroup.ModularGroup_T_pow_mem_Gamma (N:ℤ) (N:ℤ) dvd_rfl
    · simpa only [Int.cast_natCast] using translation_matrix (N:ℤ)
  emb := ι
  inj := hi
  unit := hu
  red := π
  act := matrixLabel N

private abbrev Local (i : N.primeFactors) := ZMod (i.val ^ N.factorization i.val)

private lemma local_unit {l m : ℕ} (hl : l.Prime) (hm : 0 < m) (z : ZMod (l^m)) :
    IsUnit z ↔ ZMod.castHom (dvd_pow_self l hm.ne') (ZMod l) z ≠ 0 := by
  have : NeZero (l^m) := ⟨pow_ne_zero m hl.ne_zero⟩
  obtain ⟨a,rfl⟩ : ∃ a : ℕ, (a:ZMod (l^m)) = z := ⟨z.val,ZMod.natCast_zmod_val z⟩
  rw [ZMod.isUnit_natCast_iff_not_dvd_pow hl hm,map_natCast, ne_eq,ZMod.natCast_eq_zero_iff]

private lemma local_ring (i : N.primeFactors) : IsLocalRing (Local i) := by
  have hp := Nat.prime_of_mem_primeFactors i.property
  have hm := hp.factorization_pos_of_dvd (Nat.mem_primeFactors.mp i.property).2.2
    (Nat.dvd_of_mem_primeFactors i.property)
  have : Fact i.val.Prime := ⟨hp⟩
  let r := ZMod.castHom (dvd_pow_self i.val hm.ne') (ZMod i.val)
  have : Nontrivial (Local i) := ⟨0,1,fun h => zero_ne_one (show (0:ZMod i.val) = 1 by
    simpa only [map_zero,map_one] using congrArg r h)⟩
  constructor
  intro a b h
  rw [local_unit hp hm,local_unit hp hm]
  by_contra! he
  have hh := congrArg r h
  change r a = 0 ∧ r b = 0 at he
  rw [map_add,he.1,he.2,zero_add,map_one] at hh
  exact zero_ne_one hh

variable [NeZero N]
private def localMap (i : N.primeFactors) : ZMod N →+* Local i :=
  (Pi.evalRingHom _ i).comp (ZMod.equivPi N (NeZero.ne N)).toRingHom

private def coord (i : N.primeFactors) : Index N →* SL(2,Local i) :=
  (Matrix.SpecialLinearGroup.map (localMap i)).comp (reduce N).range.subtype

private lemma coord_at (i : N.primeFactors) (γ : SL(2,ℤ)) (a b : Fin 2) :
    coord i (label N γ) a b = (γ a b : Local i) := by
  change localMap i (γ a b : ZMod N) = _
  rw [map_intCast]

private lemma coord_inj (g h : Index N) (he : ∀ i, coord i g = coord i h) : g = h := by
  apply Subtype.ext
  ext a b
  apply (ZMod.equivPi N (NeZero.ne N)).injective
  funext i
  exact congrArg (fun x : SL(2,Local i) => x a b) (he i)

private lemma coord_upper (i : N.primeFactors) (t : Local i) :
    ∃ n : ℤ, (∀ j, j ≠ i → coord j (label N (T^n)) = 1) ∧
      coord i (label N (T^n)) = Cusps.upper t := by
  classical
  let y : (j : N.primeFactors) → Local j := Pi.single i t
  let x := (ZMod.equivPi N (NeZero.ne N)).symm y
  have hv (j : N.primeFactors) : (x.val : Local j) = y j := by
    rw [← map_natCast (localMap j),ZMod.natCast_zmod_val]
    exact congrFun ((ZMod.equivPi N (NeZero.ne N)).apply_symm_apply y) j
  refine ⟨x.val, ?_,?_⟩
  · intro j hj
    have hz : (x.val:Local j) = 0 := by rw [hv]; exact Pi.single_eq_of_ne hj _
    ext a b
    rw [coord_at]
    fin_cases a <;> fin_cases b <;> simp [ModularGroup.coe_T_zpow]
    simpa using hz
  · have hz : (x.val:Local i) = t := by rw [hv]; exact Pi.single_eq_same i t
    ext a b
    rw [coord_at]
    fin_cases a <;> fin_cases b <;> simp [ModularGroup.coe_T_zpow,Cusps.upper]
    simpa using hz

end Chen43.Transport
end



noncomputable section
namespace Chen43.Transport
open Finset PowerSeries UpperHalfPlane ModularForm ModularFormClass MatrixGroups
open scoped ModularForm Manifold
attribute [local instance] Frame.det Frame.ari
variable {R F G : Type*} [CommRing R] [Field F] [Group G]
variable {d : Frame R F G} {p k w : ℕ}

private def action (d : Frame R F G) (γ : SL(2,ℤ)) := d.act (Matrix.SpecialLinearGroup.mapGL ℝ γ)

/-- Compatibility of a level with its integer slash permutations. -/
private def Fixed (d : Frame R F G) : Prop :=
  ∀ γ ∈ d.Γ, ∃ a : SL(2,ℤ), Matrix.SpecialLinearGroup.mapGL ℝ a = γ ∧ action d a = 1

private lemma fixed_frame (N : ℕ) [NeZero N] (ι : R →+* ℂ)
    (hi : Function.Injective ι) (hu : IsUnit (1728:R)) (π : R →+* F) :
    Fixed (frame N ι hi hu π) := by
  rintro γ ⟨a,ha,rfl⟩
  refine ⟨a,rfl,?_⟩
  change matrixLabel N _ = _
  rw [matrixLabel_apply]
  exact Subtype.ext (CongruenceSubgroup.Gamma_mem'.mp ha)

private lemma from_rows (hf : Fixed d) {v : Family R G} (f : G → ℍ → ℂ)
    (ex : ∀ i, Canon.Expands d.emb d.N (v i) (f i))
    (hs : ∀ a : SL(2,ℤ), ∀ i, f i ∣[(w:ℤ)] a = f (i * action d a)) :
    Form d w v := by
  let g : G → ModularForm d.Γ (w:ℤ) := fun i =>
    { toFun := f i
      slash_action_eq' := by
        intro γ hγ
        obtain ⟨a,rfl,ha⟩ := hf γ hγ
        exact (hs a i).trans (by rw [ha,mul_one])
      holo' := (Canon.expansion_derivative (ex i) d.pos).1
      bdd_at_cusps' := by
        intro c hc
        rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
        rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
        intro a _
        rw [hs a i]
        exact (ex _).bounded d.pos }
  refine ⟨g,?_,?_⟩
  · rintro _ ⟨a,rfl⟩
    exact hs a
  · intro i
    ext n
    rw [coeff_map]
    exact ModularFormClass.qExpansion_coeff_unique (f := g i)
      (c := fun j => d.emb (coeff j (v i))) (real_pos d) d.per (ex i) n

private lemma to_rows {v : Family R G} (hv : Form d w v) :
    ∃ f : G → ℍ → ℂ, (∀ i, Canon.Expands d.emb d.N (v i) (f i)) ∧
      ∀ a : SL(2,ℤ), ∀ i, f i ∣[(w:ℤ)] a = f (i * action d a) := by
  obtain ⟨f,hs,hq⟩ := hv
  refine ⟨fun i => f i, ?_,fun a => hs _ ⟨a,rfl⟩⟩
  intro i τ
  have h := ModularForm.hasSum_qExpansion (f i) (real_pos d) d.per τ
  rw [← hq] at h
  simpa only [coeff_map,smul_eq_mul] using h

private lemma one_step (hp : Canon.primeList p) (hk : 0 < k) (hd : d.N = 24*k)
    (hf : Fixed d) {v : Family R G} (hv : Form d w v) :
    Form d (w+(p+1)) (fun g => Canon.stepQ p hk w (v g)) := by
  obtain ⟨f,he,hs⟩ := to_rows hv
  apply from_rows hf (fun g => (Canon.scale k:ℂ) • Canon.stepFun hp w (f g))
  · intro i
    rw [hd]
    apply Canon.step_expands
    rw [← hd]
    exact he i
  · intro a i
    rw [Nat.cast_add,ModularForm.SL_smul_slash,
      Canon.step_slash hp _ (Canon.expansion_derivative (he i) d.pos).1,hs]

private def iter (p : ℕ) (hk : 0 < k) (w : ℕ) (z : Family R G) :
    ℕ → Family R G
  | 0 => z
  | i+1 => fun g => Canon.stepQ p hk (w+(p+1)*i) (iter p hk w z i g)

private lemma mk_moments [CharP F p] (hp : Canon.primeList p) (hk : 0 < k)
    (hd : d.N = 24*k) (hf : Fixed d) {z : Family R G} (hw : Even w) (hz : Form d w z) :
    Moments d p w 691 (iter p hk w z) := by
  refine ⟨hw,?_⟩
  suffices ∀ i, Form d (w+(p+1)*i) (iter p hk w z i) ∧ ∀ g n,
      d.red (coeff n (iter p hk w z i g)) =
        ((691:ℕ) * (n:F))^i * d.red (coeff n (z g)) from fun i _ => this i
  intro i
  induction i with
  | zero => simp [iter,hz]
  | succ i ih =>
    constructor
    · rw [Nat.mul_succ,← add_assoc,iter]
      exact one_step hp hk hd hf ih.1
    · intro g n
      rw [iter,← coeff_map,Canon.step_reduction d.red hp,coeff_C_mul,Canon.theta_coeff,
        coeff_map,ih.2, Nat.cast_ofNat,pow_succ']
      ring

variable [Fintype G] {I : Type*} [Fintype I] {L : I → Type*}
    [∀ i, CommRing (L i)] [∀ i, IsLocalRing (L i)] {ρ : ∀ i, G →* SL(2,L i)}

/-- The corrected derivatives, all weight comparison and the progression
transport are constructed from the single unprojected holomorphic orbit. -/
theorem of_holomorphic_product {j : ℕ} [Fact p.Prime] [CharP F p] (el : Eligible p k)
    (hk : 0 < k) (hj : 2*j ≤ k) (hd : d.N = 24*k)
    (ht : Tame d ρ) (hf : ∀ γ ∈ d.Γ, ∃ a : SL(2,ℤ),
      Matrix.SpecialLinearGroup.mapGL ℝ a = γ ∧ d.act (Matrix.SpecialLinearGroup.mapGL ℝ a) = 1)
    {z : Family R G} (hw : Even w) (hz : Form d w z)
    {S : G} {s : ℕ → F} (ends : Endpoints d p k j z S s) (hs : s 0 ≠ 0)
    {δ : ℕ} (hd' : δ < p) (h : Congruence p k j δ) : Canonical p k j δ := by
  have hp := Canon.list_of_eligible el
  have hc : ((691:ℕ):ZMod p) ≠ 0 := by
    rw [ne_eq,ZMod.natCast_eq_zero_iff]
    rcases hp with rfl|rfl|rfl <;> decide
  exact necessity el hk hj ht (mk_moments hp hk hd hf hw hz) hc ends hs hd' h

#print axioms of_holomorphic_product
end Chen43.Transport
end



noncomputable section
namespace Chen43.Transport
open Finset PowerSeries UpperHalfPlane ModularForm ModularFormClass MatrixGroups ModularGroup
open scoped ModularForm MatrixGroups Manifold
attribute [local instance] Frame.det Frame.ari
variable {R F : Type*} [CommRing R] [Field F]
variable {N : ℕ} [NeZero N] {ι : R →+* ℂ} {hi : Function.Injective ι}
    {hu : IsUnit (1728:R)} {π : R →+* F}

local notation "qp" => Function.Periodic.qParam
local notation "frm" => frame N ι hi hu π

/-- Integral realizations of rational translation phases. -/
def Phases (ι : R →+* ℂ) : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ n : ℤ, ∃ c : Rˣ, ι (c:R) = qp m n

private lemma identity_action (a : SL(2,ℤ)) : action frm a = label N a :=
  matrixLabel_apply N a

private lemma congruent_rows {w : ℕ} {f : ℍ → ℂ}
    (invar : ∀ γ : SL(2,ℤ), label N γ = 1 → f ∣[(w:ℤ)] γ = f)
    (ex : ∀ γ : SL(2,ℤ), ∃ v : PowerSeries R, Canon.Expands ι N v (f ∣[(w:ℤ)] γ)) :
    ∃ v : Family R (Index N), Form frm w v ∧
      ∀ γ : SL(2,ℤ), ∀ y : PowerSeries R, Canon.Expands ι N y (f ∣[(w:ℤ)] γ) →
        v (label N γ) = y := by
  classical
  choose s hs using label_surj (N:=N)
  choose y hy using ex
  let v (g : Index N) := y (s g)
  let a (g : Index N) := f ∣[(w:ℤ)] (s g)
  have same {g h : SL(2,ℤ)} (eq : label N g = label N h) :
      f ∣[(w:ℤ)] g = f ∣[(w:ℤ)] h := by
    have he := invar (g*h⁻¹) (by rw [map_mul,map_inv,eq,mul_inv_cancel])
    simpa only [← SlashAction.slash_mul, inv_mul_cancel_right] using
      congrArg (fun z : ℍ → ℂ => z ∣[(w:ℤ)] h) he
  have perm (b : SL(2,ℤ)) (i : Index N) :
      a i ∣[(w:ℤ)] b = a (i * action frm b) := by
    rw [identity_action]
    unfold a
    rw [← SlashAction.slash_mul]
    exact same (by rw [map_mul, hs, hs])
  have hv : Form frm w v := from_rows (fixed_frame _ _ _ _ _) a (fun i => hy (s i)) perm
  refine ⟨v,hv,?_⟩
  intro γ z hz
  have h := hy (s (label N γ))
  rw [same (hs (label N γ))] at h
  obtain ⟨u,_,he⟩ := hv
  have hg : (⇑(u (label N γ))) = (f ∣[(w:ℤ)] γ) := by
    funext τ
    have hx := ModularForm.hasSum_qExpansion (u (label N γ)) (real_pos frm) (frm).per τ
    rw [← he] at hx
    simp only [coeff_map] at hx
    exact hx.unique (h τ)
  ext n
  apply hi
  have hz' := ModularFormClass.qExpansion_coeff_unique (f := u (label N γ))
      (c := fun j => ι (coeff j z)) (real_pos frm) (frm).per (by intro τ; rw [hg]; exact hz τ) n
  have hh := congrArg (coeff n) (he (label N γ))
  rw [coeff_map] at hh
  exact hh.trans hz'.symm

private lemma actual_shift (hc : Phases ι) (n : ℤ) :
    ∃ c : Rˣ, ∀ w (v : Family R (Index N)), Form frm w v → ∀ x r,
      coeff r (v (x * label N (T^n))) = (c:R)^r * coeff r (v x) := by
  obtain ⟨c,hc⟩ := hc N (NeZero.pos _) n
  refine ⟨c,?_⟩
  intro w v hv x r
  obtain ⟨f,hs,hq⟩ := hv
  let z := x * label N (T^n)
  have he : (⇑(f x)) ∣[(w:ℤ)] (T^n) = f z := by
    have h := hs _ ⟨T^n,rfl⟩ x
    change (⇑(f x)) ∣[(w:ℤ)] (T^n) = f (x * action frm (T^n)) at h
    rw [identity_action] at h
    exact h
  have hsum : Canon.Expands ι N (rescale (c:R) (v x)) (f z) := by
    intro τ
    have ht (y : ℍ) : f x ((n:ℝ) +ᵥ y) = f z y := by
      have h := congrFun he y
      rw [SL_slash_apply,modular_T_zpow_smul] at h
      have hd : denom (T^n : SL(2,ℤ)) y = 1 := by
        rw [denom_apply]; simp [ModularGroup.coe_T_zpow]
      rwa [hd,one_zpow,mul_one] at h
    rw [← ht]
    have hx := ModularForm.hasSum_qExpansion (f x) (real_pos frm) (frm).per ((n:ℝ) +ᵥ τ)
    rw [← hq] at hx
    have eq : qp N (↑((n:ℝ) +ᵥ τ) : ℂ) = qp N n * qp N τ := by
      rw [UpperHalfPlane.coe_vadd,Complex.ofReal_intCast]
      unfold Function.Periodic.qParam
      rw [← Complex.exp_add]; congr 1; ring
    apply hx.congr_fun
    intro i
    change _ = coeff i (PowerSeries.map ι (v x)) * qp N (↑((n:ℝ) +ᵥ τ) : ℂ) ^ i
    rw [coeff_map,eq,mul_pow,coeff_rescale,map_mul,map_pow,hc]
    ring
  have hh := ModularFormClass.qExpansion_coeff_unique (f := f z)
    (c := fun i => ι (coeff i (rescale (c:R) (v x)))) (real_pos frm) (frm).per (hsum) r
  rw [← hq,coeff_map,coeff_rescale] at hh
  exact hi hh.symm

end Chen43.Transport
end



noncomputable section
namespace Chen43.Transport
open Finset PowerSeries UpperHalfPlane ModularForm ModularFormClass MatrixGroups ModularGroup
open scoped ModularForm MatrixGroups Matrix
attribute [local instance] Frame.det Frame.ari
variable {R F : Type*} [CommRing R] [Field F]
variable {N l : ℕ} [NeZero N] {ι : R →+* ℂ} {hi : Function.Injective ι}
    {hu : IsUnit (1728:R)} {π : R →+* F}

local notation "qp" => Function.Periodic.qParam
local notation "frm" => frame N ι hi hu π
local notation "Δ" => ModularForm.discriminant

private def stretch (hl : 0 < l) (τ : ℍ) : ℍ :=
  ⟨(l:ℂ)*τ,by simp; exact mul_pos (by exact_mod_cast hl) τ.im_pos⟩

private def shrink (hl : 0 < l) (b : ℤ) (τ : ℍ) : ℍ :=
  ⟨((τ:ℂ)+b)/l,by
    rw [Complex.div_natCast_im]
    simp only [Complex.add_im,Complex.intCast_im,add_zero]
    exact div_pos τ.im_pos (by exact_mod_cast hl)⟩

private def discr (hl : 0 < l) (τ : ℍ) := (l:ℂ)^12 * Δ (stretch hl τ)

private lemma act_form (γ : SL(2,ℤ)) (τ : ℍ) :
    (↑(γ • τ) : ℂ) = ((γ 0 0:ℂ)*τ+γ 0 1) / denom γ τ := by
  rw [sl_moeb,coe_smul_of_det_pos (by simp)]
  rfl

private lemma delta_move (γ : SL(2,ℤ)) (τ : ℍ) :
    Δ (γ • τ : ℍ) = Δ τ * (denom γ τ)^12 := by
  have h : (Δ ∣[(12:ℤ)] γ) τ = Δ τ :=
    congrFun (CuspForm.discriminant.slash_action_eq' _ ⟨γ,rfl⟩) τ
  rw [SL_slash_apply,zpow_neg,zpow_ofNat] at h
  exact (mul_inv_eq_iff_eq_mul₀ (pow_ne_zero _ (denom_ne_zero γ τ))).mp h

private lemma at_multiple (hl : 0 < l) (γ : SL(2,ℤ)) (hc : (l:ℤ) ∣ γ 1 0) :
    (discr hl ∣[(12:ℤ)] γ) = discr hl := by
  obtain ⟨m,hm⟩ := hc
  let δ : SL(2,ℤ) := ⟨!![γ 0 0,(l:ℤ)*γ 0 1;m,γ 1 1], by
    have h := γ.2
    rw [Matrix.det_fin_two] at h
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hm] at h
    linear_combination h⟩
  funext τ
  have hd : denom δ (stretch hl τ) = denom γ τ := by
    rw [denom_apply,denom_apply,hm]
    change (m:ℂ)*((l:ℂ)*τ)+γ 1 1 = _
    push_cast
    ring
  have ht : stretch hl (γ • τ) = δ • stretch hl τ := by
    apply UpperHalfPlane.ext
    change (l:ℂ) * (↑(γ • τ) : ℂ) = _
    rw [act_form,act_form,hd]
    change _ = ((γ 0 0:ℂ)*((l:ℂ)*τ)+(((l:ℤ)*γ 0 1:ℤ):ℂ)) / _
    push_cast
    ring
  rw [SL_slash_apply,discr,ht,delta_move,hd,zpow_neg,zpow_ofNat,discr]
  have hn := denom_ne_zero γ τ
  field_simp

private lemma away_multiple (hl : l.Prime) (γ : SL(2,ℤ)) (hc : ¬(l:ℤ) ∣ γ 1 0) :
    ∃ t : ℤ, (discr hl.pos ∣[(12:ℤ)] γ) = fun τ => Δ (shrink hl.pos t τ) := by
  have : Fact l.Prime := ⟨hl⟩
  have hc' : (γ 1 0:ZMod l) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hc
  let t : ℤ := ((γ 1 1:ZMod l)/(γ 1 0:ZMod l)).val
  have hdv : (l:ℤ) ∣ γ 1 1 - γ 1 0*t := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_mul,
      show (t:ZMod l) = (γ 1 1:ZMod l) / γ 1 0 by simp [t],mul_div_cancel₀ _ hc',sub_self]
  obtain ⟨m,hm⟩ := hdv
  let δ : SL(2,ℤ) := ⟨!![(l:ℤ)*γ 0 0,γ 0 1-γ 0 0*t;γ 1 0,m], by
    have h := γ.2
    rw [Matrix.det_fin_two] at h
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination h - (γ 0 0)*hm⟩
  refine ⟨t,?_⟩
  funext τ
  have hn : (l:ℂ) ≠ 0 := by exact_mod_cast hl.ne_zero
  have hd : denom δ (shrink hl.pos t τ) = denom γ τ / (l:ℂ) := by
    rw [denom_apply,denom_apply]
    change (γ 1 0:ℂ)*(((τ:ℂ)+t)/l)+m = _
    have he := congrArg (fun z : ℤ => (z:ℂ)) hm
    push_cast at he
    field_simp
    linear_combination -he
  have ht : stretch hl.pos (γ • τ) = δ • shrink hl.pos t τ := by
    apply UpperHalfPlane.ext
    change (l:ℂ) * (↑(γ • τ) : ℂ) = _
    rw [act_form,act_form,hd]
    change _ = ((((l:ℤ)*γ 0 0:ℤ):ℂ)*(((τ:ℂ)+t)/l)+((γ 0 1-γ 0 0*t:ℤ):ℂ)) / _
    push_cast
    have hden := denom_ne_zero γ τ
    field_simp
    ring
  rw [SL_slash_apply,discr,ht,delta_move,hd,zpow_neg,zpow_ofNat]
  have hden := denom_ne_zero γ τ
  field_simp

omit [NeZero N] in
private lemma expand_substitute (ι : R →+* ℂ) {s : PowerSeries R}
    (hs : PowerSeries.map ι s = qExpansion 1 Δ)
    (b : ℍ → ℍ) (m : ℕ) (hm : 0 < m) (r : R)
    (hp : ∀ τ : ℍ, qp 1 (b τ) = ι r * qp N τ ^ m) :
    Canon.Expands ι N (expand m hm.ne' (rescale r s)) (fun τ => Δ (b τ)) := by
  have h : Function.Injective (fun j : ℕ => m*j) :=
    fun _ _ he => Nat.eq_of_mul_eq_mul_left hm he
  intro τ
  rw [← h.hasSum_iff]
  · have ht := ModularForm.hasSum_qExpansion CuspForm.discriminant one_pos one_mem_strictPeriods_SL (b τ)
    rw [CuspForm.coe_discriminant,← hs] at ht
    apply ht.congr_fun
    intro j
    rw [Function.comp_apply,coeff_expand_mul,coeff_rescale,map_mul,map_pow,coeff_map,
      hp,mul_pow,pow_mul]
    ring
  · intro k hk
    have hn : ¬m ∣ k := fun ⟨q,hq⟩ => hk ⟨q,hq.symm⟩
    rw [coeff_expand_of_not_dvd _ _ _ hn,map_zero,zero_mul]

private lemma discr_base (hl : 0 < l) {D : PowerSeries R}
    (hD : PowerSeries.map ι D = qExpansion 1 Δ) :
    Canon.Expands ι N (C ((l:R)^12) *
      expand (N*l) (Nat.mul_pos (NeZero.pos N) hl).ne' D) (discr hl) := by
  have ex := expand_substitute (N:=N) ι hD (stretch hl) (N*l) (Nat.mul_pos (NeZero.pos N) hl)
    1 (by
      intro τ
      rw [map_one,one_mul,Function.Periodic.qParam,Function.Periodic.qParam,
        ← Complex.exp_nat_mul]
      congr 1
      change _ * ((l:ℂ)*τ) / _ = _
      push_cast
      have hn : (N:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
      field_simp)
  have h := ex.smul ((l:R)^12)
  rw [rescale_one,RingHom.id_apply,map_pow ι,map_natCast ι] at h
  exact h

private lemma discr_other (hl : l.Prime) (hN : l ∣ N) (hc : Phases ι)
    {D : PowerSeries R} (hD : PowerSeries.map ι D = qExpansion 1 Δ)
    (t : ℤ) : ∃ v : PowerSeries R, Canon.Expands ι N v (fun τ => Δ (shrink hl.pos t τ)) := by
  obtain ⟨r,hr⟩ := hc l hl.pos t
  obtain ⟨m,hm⟩ := hN
  have hm' : 0 < m := by
    by_contra! h
    exact NeZero.ne N (by rw [hm,show m = 0 by omega,mul_zero])
  refine ⟨_,expand_substitute ι hD (shrink hl.pos t) m hm' (r:R) ?_⟩
  intro τ
  rw [hr,Function.Periodic.qParam,Function.Periodic.qParam,Function.Periodic.qParam,
    ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  change _ * (((τ:ℂ)+t)/l) / _ = _
  have hn : (l:ℂ) ≠ 0 := by exact_mod_cast hl.ne_zero
  have hn' : (m:ℂ) ≠ 0 := by exact_mod_cast hm'.ne'
  rw [hm]
  push_cast
  field_simp
  ring

end Chen43.Transport
end



noncomputable section
namespace Chen43.Transport
open Finset PowerSeries UpperHalfPlane ModularForm ModularFormClass MatrixGroups ModularGroup
open scoped ModularForm MatrixGroups Matrix
attribute [local instance] Frame.det Frame.ari
variable {R F : Type*} [CommRing R] [Field F]
variable {N : ℕ} [NeZero N] {ι : R →+* ℂ} {hi : Function.Injective ι}
    {hu : IsUnit (1728:R)} {π : R →+* F}
local notation "frm" => frame N ι hi hu π
local notation "Δ" => ModularForm.discriminant

omit [NeZero N] in
private lemma kernel_dvd {γ : SL(2,ℤ)} (he : label N γ = 1) (a b : Fin 2)
    (hne : a ≠ b) : (N:ℤ) ∣ γ a b := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  change (label N γ).val a b = 0
  rw [he]
  change (1 : Matrix (Fin 2) (Fin 2) (ZMod N)) a b = 0
  exact Matrix.one_apply_ne hne

private lemma coord_bad (i : N.primeFactors) (γ : SL(2,ℤ))
    (h : ¬ IsUnit (coord i (label N γ) 1 0)) : (i.val:ℤ) ∣ γ 1 0 := by
  have hp := Nat.prime_of_mem_primeFactors i.property
  have hm := hp.factorization_pos_of_dvd (NeZero.ne N) (Nat.dvd_of_mem_primeFactors i.property)
  rw [coord_at,local_unit hp hm,map_intCast,not_not] at h
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h

private lemma discr_test (hn : (N:F) ≠ 0) (hc : Phases ι) (i : N.primeFactors) :
    Test frm (fun g => ¬ IsUnit (coord i g 1 0)) := by
  have hp := Nat.prime_of_mem_primeFactors i.property
  have hd := Nat.dvd_of_mem_primeFactors i.property
  have hl : (i.val:F) ≠ 0 := by
    obtain ⟨m,hm⟩ := hd
    intro he
    apply hn
    rw [hm,Nat.cast_mul,he,zero_mul]
  obtain ⟨D,J,hD,hJ⟩ := LevelOne.level_one_generators ι hu
  have hm := Nat.mul_pos (NeZero.pos N) hp.pos
  let init := C ((i.val:R)^12) * expand (N*i.val) hm.ne' D
  have hbase : Canon.Expands ι N init (discr hp.pos) := discr_base _ hD
  have hmoves (γ : SL(2,ℤ)) (he : label N γ = 1) :
      (discr hp.pos ∣[((12:ℕ):ℤ)] γ) = discr hp.pos :=
    at_multiple hp.pos γ (dvd_trans (by exact_mod_cast hd) (kernel_dvd he 1 0 (by decide)))
  have hex (γ : SL(2,ℤ)) :
      ∃ v : PowerSeries R, Canon.Expands ι N v (discr hp.pos ∣[((12:ℕ):ℤ)] γ) := by
    change ∃ v : PowerSeries R, Canon.Expands ι N v (discr hp.pos ∣[(12:ℤ)] γ)
    by_cases h : (i.val:ℤ) ∣ γ 1 0
    · rw [at_multiple hp.pos _ h]
      exact ⟨init,hbase⟩
    obtain ⟨t,ht⟩ := away_multiple hp γ h
    rw [ht]
    exact discr_other hp hd hc hD t
  obtain ⟨v,hv,eq⟩ := congruent_rows (hi:=hi) (hu:=hu) (π:=π) hmoves hex
  have heq (γ : SL(2,ℤ)) (h : (i.val:ℤ) ∣ γ 1 0) : v (label N γ) = init :=
    eq γ init (by change Canon.Expands _ _ _ (discr _ ∣[(12:ℤ)] γ)
                  rw [at_multiple hp.pos γ h]
                  exact hbase)
  have he : v 1 = init := by simpa using heq 1 (by simp)
  have ho : (PowerSeries.map π init).order = ((N*i.val:ℕ) : ℕ∞) := by
    have hD' := (LevelOne.reduced_orders ι hi π _ hm.ne' D J hD hJ).1
    unfold init
    rw [map_mul,map_C,map_pow,map_natCast,map_expand,order_mul,hD']
    have hcz : (C ((i.val:F)^12)).order = 0 := by
      change _ = ((0:ℕ):ℕ∞)
      apply order_eq_nat.mpr
      exact ⟨by rw [coeff_zero_eq_constantCoeff,constantCoeff_C]; exact pow_ne_zero _ hl,
        fun j hj => by omega⟩
    rw [hcz,zero_add]
  refine ⟨v,hv,?_,?_⟩
  · change PowerSeries.map π (v 1) ≠ 0
    rw [he]
    exact order_finite_iff_ne_zero.mp (by rw [ho]; exact ENat.natCast_lt_top _)
  · intro g h
    obtain ⟨γ,rfl⟩ := label_surj g
    change ((2*N:ℕ):ℕ∞) ≤ (PowerSeries.map π (v _)).order
    rw [heq γ (coord_bad i γ h),ho]
    exact_mod_cast (show 2*N ≤ N*i.val from by rw [mul_comm 2]; exact Nat.mul_le_mul_left N hp.two_le)

private lemma tame_frame (hn : (N:F) ≠ 0) (hc : Phases ι) :
    Tame frm (coord (N:=N)) := by
  refine ⟨?_,coord_inj,discr_test hn hc,?_⟩
  · rintro _ ⟨γ,_,rfl⟩
    exact ⟨γ,rfl⟩
  · intro i t
    obtain ⟨n,ha,hb⟩ := coord_upper i t
    exact ⟨_,ha,hb,actual_shift hc n⟩

end Chen43.Transport
end



noncomputable section
namespace Chen43.Transport
open Finset PowerSeries UpperHalfPlane ModularForm MatrixGroups ModularGroup
open scoped ModularForm MatrixGroups
open Chen43.Theta Chen43.Theta.Level
attribute [local instance] Frame.det Frame.ari
variable {F : Type*} [Field F] {p k j N : ℕ}
local notation "qp" => Function.Periodic.qParam
local notation "Δ" => ModularForm.discriminant

private lemma contains_roots (k : ℕ) : Phases (tame k).subtype := by
  intro m hm n
  let q := qp m n
  have h : q^m = 1 := by
    unfold q Function.Periodic.qParam
    rw [← Complex.exp_nat_mul,← Complex.exp_int_mul_two_pi_mul_I n]
    congr 1
    have hn : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    push_cast
    field_simp
  have ht : q ∈ tame k := by
    apply integral_tame
    apply IsIntegral.of_pow hm
    rw [h]
    exact isIntegral_one
  let v : tame k := ⟨q,ht⟩
  have hv : v^m = 1 := Subtype.ext h
  have hu : IsUnit v := IsUnit.of_pow_eq_one hv hm.ne'
  exact ⟨hu.unit,rfl⟩

private lemma unit_width (hk : 0 < k) : IsUnit (1728 : tame (24*k)) := by
  let N := 24*k
  have hn : (N:ℂ) ≠ 0 := by exact_mod_cast (show 0 < N by unfold N; omega).ne'
  have e : (N:ℂ)⁻¹ ∈ tame N := ⟨1,1,by simp [hn]⟩
  have hu : IsUnit (N:tame N) := IsUnit.of_mul_eq_one (⟨(N:ℂ)⁻¹,e⟩ : tame N)
    (Subtype.ext (mul_inv_cancel₀ hn))
  change IsUnit (1728 : tame N)
  have h24 : IsUnit (24:tame N) := by
    rw [show (N:tame N) = 24*(k:tame N) by unfold N;push_cast;rfl] at hu
    exact (IsUnit.mul_iff.mp hu).1
  have h12 : IsUnit (12:tame N) := (IsUnit.mul_iff.mp
    (show IsUnit ((12:tame N)*2) by norm_num; exact h24)).1
  convert h12.pow 3 using 1
  norm_num

private def widenRing (k : ℕ) : tame k →+* tame (24*k) :=
  Subring.inclusion (by
    rintro z ⟨n,u,e⟩
    refine ⟨n,(24:Integers)^n*u,?_⟩
    rw [Subalgebra.coe_mul,Subalgebra.coe_pow,e]
    change (24:ℂ)^n * ((k:ℂ)^n * z) = _
    push_cast
    rw [mul_pow,mul_assoc])

/-- Choose a power divisible by p so the pole-clearing factor is
invisible to projection. The corrected weight is even. -/
private lemma clear_indices (hk : 0 < k) (hp : 0 < p) {m : ℕ} (hm : 24*k^2 ∣ m+1) :
    ∃ L e w : ℕ, Even w ∧ e+(m+1)*k^2 = (24*k)*(p*L) ∧
       (w:ℤ) = ↑(p*L:ℕ)*12 + wt m := by
  obtain ⟨q,hq⟩ := dvd_trans (dvd_mul_right 24 (k^2)) hm
  let t := (m+1)*k^2
  let L := t+q
  have h1 : L ≤ p*L := Nat.le_mul_of_pos_left _ hp
  have h2 : p*L ≤ (24*k)*(p*L) := Nat.le_mul_of_pos_left _ (by omega)
  have h3 : (m+1)/2 = 12*q := by omega
  refine ⟨L,(24*k)*(p*L)-t,12*(p*L-q),?_,?_,?_⟩
  · exact (show Even (12:ℕ) by decide).mul_right _
  · change _ - t + t = _
    exact Nat.sub_add_cancel (by unfold L at *;omega)
  · unfold wt
    rw [h3]
    have hu : q ≤ p*L := (Nat.le_add_left q t).trans h1
    push_cast [Nat.cast_sub hu]
    ring

private def ready (i : ZMod k) (m L : ℕ) : ℍ → ℂ := (Δ^L) * product i m

private lemma ready_slash (i : ZMod k) {m L w : ℕ}
    (hw : (w:ℤ) = (L:ℤ)*12 + wt m) (γ : SL(2,ℤ)) :
    ready i m L ∣[(w:ℤ)] γ = (Δ^L) * (product i m ∣[wt m] γ) := by
  have h : (Δ^L) ∣[(L:ℤ)*12] γ = Δ^L := by
    funext τ
    rw [SL_slash_apply,Pi.pow_apply,Pi.pow_apply,delta_move,mul_pow,← pow_mul,
      mul_comm 12 L,zpow_neg,show (L:ℤ)*12 = ↑(L*12:ℕ) by push_cast;rfl,zpow_natCast]
    have hn := denom_ne_zero γ τ
    field_simp
  rw [ready,hw,mul_slash_SL2,h]

private lemma ready_invar [NeZero k] (i : ZMod k) {m L w : ℕ}
    (hm : 24*k^2 ∣ m+1) (hw : (w:ℤ) = (L:ℤ)*12 + wt m)
    (γ : SL(2,ℤ)) (he : label (24*k) γ = 1) : ready i m L ∣[(w:ℤ)] γ = ready i m L := by
  have hh : γ ∈ CongruenceSubgroup.Gamma (2*k) := by
    let φ := ZMod.castHom (show 2*k ∣ 24*k from Nat.mul_dvd_mul_right (by decide : 2 ∣ 24) k) (ZMod (2*k))
    have hq : reduce (24*k) γ = 1 := congrArg Subtype.val he
    rw [CongruenceSubgroup.Gamma_mem']
    have hc := congrArg (Matrix.SpecialLinearGroup.map φ) hq
    rw [map_one] at hc
    refine Eq.trans ?_ hc
    ext i j
    change (γ i j : ZMod (2*k)) = φ (γ i j : ZMod (24*k))
    rw [map_intCast]
  rw [ready_slash i hw,product_level i hm hh,ready]

private def cleared [NeZero k] (hk : 0 < k) (a : Lift) (i : ZMod k) (m L e : ℕ) :
    PowerSeries (tame (24*k)) :=
  X^e * ((Canon.unitQ (tame (24*k)) hk)^24)^L * PowerSeries.map (widenRing k) (productExpansion a i m)

private lemma delta_factor (hk : 0 < k) (τ : ℍ) :
    Δ τ = param k τ^(24*k) * (Canon.productFun τ)^24 := by
  have h : param k τ^(24*k) = qp 24 τ ^ 24 := by
    rw [mul_comm 24 k,pow_mul,Theta.param_root hk]
  rw [ModularForm.discriminant,eta,mul_pow,h]
  rfl

private lemma ready_expansion [NeZero k] (hk : 0 < k) (a : Lift) (i : ZMod k)
    {m L e w : ℕ} (hm : 24*k^2 ∣ m+1) (he : e+(m+1)*k^2 = (24*k)*L)
    (hw : (w:ℤ) = (L:ℤ)*12 + wt m) :
    Canon.Expands (tame (24*k)).subtype (24*k) (cleared hk a i m L e)
        (ready i m L ∣[(w:ℤ)] a.mat) := by
  let ι := (tame (24*k)).subtype
  have hraw : Canon.Expands ι (24*k) (PowerSeries.map (widenRing k) (productExpansion a i m))
      (fun τ => param k τ^((m+1)*k^2) * (product i m ∣[wt m] a.mat) τ) := by
    intro τ
    have hq : qp ((24*k:ℕ):ℝ) τ = param k τ := by simp [param]
    refine (product_hasSum a i m hm τ).congr_fun ?_
    intro n
    rw [coeff_map,hq]
    rfl
  have hu := (((Canon.product_expands ι).wide hk).pow 24).pow L
  have hx := ((Canon.expands_xpow ι (24*k) e).mul hu).mul hraw
  rw [ready_slash i hw]
  have heq : (Δ^L) * (product i m ∣[wt m] a.mat) =
      (fun τ : ℍ => qp ((24*k:ℕ):ℝ) τ ^ e) * (Canon.productFun ^ 24) ^ L *
      (fun τ : ℍ => param k τ^((m+1)*k^2) * (product i m ∣[wt m] a.mat) τ) := by
    funext τ
    have hq : qp ((24*k:ℕ):ℝ) τ = param k τ := by simp [param]
    rw [Pi.mul_apply,Pi.pow_apply,delta_factor hk,mul_pow,← pow_mul,← he,pow_add]
    simp only [Pi.mul_apply,Pi.pow_apply,hq]
    ring
  rw [heq]
  exact hx

end Chen43.Transport
end



noncomputable section
namespace Chen43.Transport
open Finset PowerSeries UpperHalfPlane ModularForm MatrixGroups ModularGroup
open scoped ModularForm MatrixGroups
open Chen43.Theta Chen43.Theta.Level
variable {F : Type*} [Field F] {p k j : ℕ}

private lemma aux_nonzero [NeZero k] (π : tame k →+* F) :
    row k (reducedWeights π 0) ≠ 0 := by
  rw [← inversion_row]
  intro h
  have hh := congrArg (coeff 0) h
  rw [coeff_map,(constant_terms _).1,map_zero] at hh
  exact ((scale_unit (k:=k)).map π).ne_zero hh

private lemma unitQ_nonzero (hk : 0 < k) (π : tame (24*k) →+* F) :
    PowerSeries.map π (Canon.unitQ (tame (24*k)) hk) ≠ 0 := by
  have h : constantCoeff (PowerSeries.map π (Canon.unitQ (tame (24*k)) hk)) = 1 := by
    rw [← coeff_zero_eq_constantCoeff,coeff_map, coeff_zero_eq_constantCoeff,
      Canon.unitQ,Canon.widen,constantCoeff_expand,← coeff_zero_eq_constantCoeff_apply,
      Canon.liftZ,coeff_map,Theta.euler,coeff_mk,Theta.E]
    simp
  intro he
  rw [he,map_zero] at h
  exact zero_ne_one h

private lemma data_at_cusps [NeZero k] (hk : 0 < k) (hj : 2*j ≤ k)
    {e b L : ℕ} (he : e+(p*b+1)*k^2 = (24*k)*(p*L))
    (π : tame (24*k) →+* F) (z : Family (tame (24*k)) (Index (24*k)))
    (hz : ∀ a : Lift, z (label (24*k) a.mat) = cleared hk a (j:ZMod k) (p*b) (p*L) e) :
    Endpoints (frame (24*k) (tame (24*k)).subtype Subtype.val_injective (unit_width hk) π)
      p k j z (label (24*k) S) (reducedWeights (π.comp (widenRing k)) (j:ZMod k)) := by
  let i := (j:ZMod k)
  let r := π.comp (widenRing k)
  let U := PowerSeries.map π (Canon.unitQ (tame (24*k)) hk) ^ 24
  have hi : Level.fold i = j := by
    unfold Level.fold i
    rw [ZMod.val_natCast_of_lt (by omega : j < k),min_eq_left (by omega)]
  have hu : U ≠ 0 := pow_ne_zero _ (unitQ_nonzero hk π)
  refine ⟨e,U^L * component F k 0 ^ b,U^L * row k (reducedWeights r 0) ^ b,?_,
    mul_ne_zero (pow_ne_zero _ hu) (pow_ne_zero _ (aux_nonzero r)),?_,?_⟩
  · have hh := congrArg (fun n : ℕ => (n:ZMod p)) he
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_one,
      ZMod.natCast_self,zero_mul,mul_zero,zero_add,one_mul] using hh
  · have h₁ : z 1 = cleared hk 1 i (p*b) (p*L) e := by
      have h := hz 1
      change z (label (24*k) 1) = _ at h
      rwa [map_one] at h
    change PowerSeries.map π (z 1) = _
    rw [h₁,cleared,map_mul,map_mul,map_pow,map_X,map_pow,map_pow]
    change X^e * U^(p*L) * PowerSeries.map r (productExpansion 1 i (p*b)) = _
    rw [(reduced_products r i (p*b)).1,hi,mul_comm p L,mul_comm p b,
      pow_mul U L,pow_mul (component F k 0) b]
    ring
  · have hS : z (label (24*k) S) = cleared hk (Lift.principal S) i (p*b) (p*L) e :=
      hz (Lift.principal S)
    change PowerSeries.map π (z (label (24*k) S)) = _
    rw [hS,cleared,map_mul,map_mul,map_pow,map_X,map_pow,map_pow]
    change X^e * U^(p*L) * PowerSeries.map r (productExpansion (Lift.principal S) i (p*b)) =
       X^e * (row k (reducedWeights r i) * (U^L * row k (reducedWeights r 0)^b)^p)
    rw [(reduced_products r i (p*b)).2,mul_comm p L,mul_comm p b,
      pow_mul U L,pow_mul (row k (reducedWeights r 0)) b]
    ring

/-- The exact scaled-cusp coefficients of the normalized analytic functions.
All square-related residues vanish at S, at every reduction above p. -/
theorem actual_transfer [CharP F p] (e : Eligible p k) (hk : 0 < k) (hj : 2*j ≤ k)
    (red : Integers →+* F) {a u : ℕ} (ha : a < p) (ha' : a ≠ 0) (hu : u < p) (hu' : u ≠ 0)
    (h : Chen43.project p k a (component F k j) = 0)
    {n : ℕ} (hr : residue p k n = (a*u^2)%p) : red (cuspCoeff hk j n) = 0 := by
  classical
  let : NeZero k := ⟨hk.ne'⟩
  have hp := eligible_prime e
  let : Fact p.Prime := ⟨hp⟩
  have hn : ¬ p ∣ 24*k := hp.coprime_iff_not_dvd.mp (coprime e)
  have hN : ((24*k:ℕ):F) ≠ 0 := mt (CharP.cast_eq_zero_iff F p _).mp hn
  obtain ⟨π,hπ⟩ := extend_reduction red hN
  let ι := (tame (24*k)).subtype
  let d := frame (24*k) ι Subtype.val_injective (unit_width hk) π
  let : ∀ i : (24*k).primeFactors, IsLocalRing (Local i) := fun i => local_ring i
  let : Fintype (Index (24*k)) := Fintype.ofFinite _
  have ht : Tame d (coord (N:=24*k)) := tame_frame hN (contains_roots _)
  obtain ⟨b,_,hm⟩ := choose_power e
  obtain ⟨L,t,w,hw,hshift,hweight⟩ := clear_indices hk hp.pos hm
  let i := (j:ZMod k)
  have hex (γ : SL(2,ℤ)) : ∃ v, Canon.Expands ι (24*k) v
      (ready i (p*b) (p*L) ∣[(w:ℤ)] γ) :=
    ⟨_,ready_expansion hk (Lift.principal γ) i hm hshift hweight⟩
  obtain ⟨z,hz,heq⟩ := congruent_rows (hi:=Subtype.val_injective) (hu:=unit_width hk)
    (π:=π) (ready_invar i hm hweight) hex
  have hm' (a : Lift) : z (label (24*k) a.mat) = cleared hk a i (p*b) (p*L) t :=
    heq a.mat _ (ready_expansion hk a i hm hshift hweight)
  have ends := data_at_cusps hk hj hshift π z hm'
  have hp' := Canon.list_of_eligible e
  have hc : ((691:ℕ):ZMod p) ≠ 0 := by
    rw [ne_eq,ZMod.natCast_eq_zero_iff]
    rcases hp' with rfl|rfl|rfl <;> decide
  have hmom := mk_moments (d:=d) hp' hk rfl (fixed_frame _ _ _ _ _) hw hz
  have hv := row_transport hp' ht hmom hc ends ha ha' hu hu' h
  have he := congrArg (coeff n) hv
  let reduction := π.comp (widenRing k)
  rw [project_coeff,if_pos hr,map_zero,← inversion_row,coeff_map,inversion_coeff,map_mul] at he
  have hnz : reduction (sUnit k) ≠ 0 := ((scale_unit (k:=k)).map reduction).ne_zero
  have he' := (mul_eq_zero.mp he).resolve_left hnz
  rw [ZMod.val_natCast_of_lt (by omega : j < k)] at he'
  rw [← hπ]
  exact he'

#print axioms actual_transfer

/-- Necessity for all eligible p,k, including composite k, at every
fixed admissible charge. No cusp or level predicate remains. -/
theorem chen_necessity {p k j δ : ℕ} (e : Eligible p k) (hj : 2*j ≤ k)
    (hd : δ < p) (h : Congruence p k j δ) : Canonical p k j δ := by
  have hk := Canon.positive_k e
  have hp := eligible_prime e
  by_contra hnc
  obtain ⟨t,u,_,hu,hu',hr,⟨M,hM,hc⟩,hne,_⟩ :=
    noncanonical_cusp_witness e hk hj ⟨δ,hd⟩ hnc
  let : M.IsMaximal := hM
  let : Field (Integers ⧸ M) := Ideal.Quotient.field M
  let : CharP (Integers ⧸ M) p := hc
  have ha := Nat.mod_lt (pos k j δ + (p-1)*k^2) hp.pos
  have ha' := mt (Theta.canonical_iff hp.pos hj).mpr hnc
  apply hne M hM hc
  apply (Ideal.Quotient.eq_zero_iff_mem).mp
  exact actual_transfer e hk hj (Ideal.Quotient.mk M) ha ha' hu hu'
    (progression_zero e hd h) hr

#print axioms chen_necessity

/-- The exact equivalence of Chen's Conjecture 4.3. -/
theorem chen_43 {p k j δ : ℕ} (e : Eligible p k) (hj : 2*j ≤ k) (hd : δ < p) :
    Congruence p k j δ ↔ Canonical p k j δ :=
  ⟨chen_necessity e hj hd,Canon.canonical_progression e hj hd⟩

#print axioms chen_43
end Chen43.Transport
end

