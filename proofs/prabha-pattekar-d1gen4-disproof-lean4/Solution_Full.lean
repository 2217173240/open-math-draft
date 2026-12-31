import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# The unrestricted four-block directional inequality fails

This answers the question about D1^gen(4) immediately after Conjecture 5.1
of Prabha and Pattekar, arXiv:2612.27459v1. The three quadratic forms here
have a common sum of 100000 squares. The product-restricted conjecture is
a separate statement.
-/

noncomputable section
open MvPolynomial ComplexConjugate
namespace PrabhaPattekar

variable {ι : Type} [Fintype ι]
local notation "P" => MvPolynomial ι ℂ

/-- The multi-index factorial in the Fischer pairing. -/
def weight (m : ι →₀ ℕ) : ℂ := ∏ i, (Nat.factorial (m i) : ℂ)

/-- Conjugate-linear in the second argument, with unnormalised monomial weights. -/
def fischer (p q : P) : ℂ :=
  (AddMonoidAlgebra.coeff p).sum fun m a => a * weight m * conj (coeff m q)

/-- The linear form associated to a coefficient vector. -/
def ell (e : ι → ℂ) : P := ∑ i, C (e i) * X i

/-- The Gram matrix for a finite ordered family of polynomials. -/
def gram {n : ℕ} (v : Fin n → P) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => fischer (v i) (v j)

/-- D1 with three arbitrary homogeneous quadratic forms over the complex numbers.
The real parts compare the real values of the Hermitian permanents. -/
def D1gen4 : Prop :=
  ∀ (d : ℕ) (e : Fin d → ℂ), (∑ i, e i * conj (e i)) = 1 →
    ∀ a b c : MvPolynomial (Fin d) ℂ,
      a.IsHomogeneous 2 → b.IsHomogeneous 2 → c.IsHomogeneous 2 →
        (gram ![ell e ^ 2, a, b, c]).permanent.re ≤
          (fischer (ell e * (a * b * c)) (ell e * (a * b * c))).re +
          (gram ![a, b, c]).permanent.re

private lemma ip_mono (m : ι →₀ ℕ) (a : ℂ) (q : P) :
    fischer (monomial m a) q = a * weight m * conj (coeff m q) := by
  unfold fischer
  apply MvPolynomial.sum_monomial_eq
  simp

private lemma ip_add (p q r : P) :
    fischer (p + q) r = fischer p r + fischer q r := by
  unfold fischer
  rw [AddMonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (by simp) (by intros; ring)

private lemma ip_add' (p q r : P) :
    fischer p (q + r) = fischer p q + fischer p r := by
  simp [fischer, Finsupp.sum, mul_add, Finset.sum_add_distrib]

private lemma ip_sub (p q r : P) :
    fischer (p - q) r = fischer p r - fischer q r := by
  rw [eq_sub_iff_add_eq, ← ip_add, sub_add_cancel]

private lemma ip_sub' (p q r : P) :
    fischer p (q - r) = fischer p q - fischer p r := by
  rw [eq_sub_iff_add_eq, ← ip_add', sub_add_cancel]

private lemma ip_flip (p q : P) : conj (fischer p q) = fischer q p := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p r hp hr => rw [ip_add, map_add, hp, hr, ip_add']
  | monomial m a =>
    induction q using MvPolynomial.induction_on' with
    | add q r hq hr => rw [ip_add', map_add, hq, hr, ip_add]
    | monomial n b =>
      by_cases h : m = n
      · subst n
        simp [ip_mono, coeff_monomial, weight]
        ring
      · simp [ip_mono, coeff_monomial, h, Ne.symm h]

private lemma ip_zero (p : P) : fischer p 0 = 0 := by
  simp [fischer]

private lemma ip_one (q : P) : fischer 1 q = conj (constantCoeff q) := by
  change fischer (monomial 0 1) q = _
  rw [ip_mono, constantCoeff_eq]
  simp [weight]

private lemma ip_num (n : ℕ) [n.AtLeastTwo] (p q : P) :
    fischer (ofNat(n) * p) q = ofNat(n) * fischer p q := by
  rw [← map_ofNat (C : ℂ →+* P) n]
  induction p using MvPolynomial.induction_on' with
  | monomial m a => rw [C_mul_monomial, ip_mono, ip_mono]; ring
  | add p r hp hr => rw [mul_add, ip_add, hp, hr, ip_add, mul_add]

private lemma ip_num' (n : ℕ) [n.AtLeastTwo] (p q : P) :
    fischer p (ofNat(n) * q) = ofNat(n) * fischer p q := by
  rw [← ip_flip, ip_num, map_mul, map_ofNat, ip_flip]

private lemma weight_step (i : ι) (m : ι →₀ ℕ) :
    weight (m + Finsupp.single i 1) = (m i + 1 : ℂ) * weight m := by
  classical
  unfold weight
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun j => (Nat.factorial (m j) : ℂ))
        (Finset.mem_univ i)]
  have h : (∏ j ∈ Finset.univ.erase i,
      (Nat.factorial ((m + Finsupp.single i 1 : ι →₀ ℕ) j) : ℂ)) =
      ∏ j ∈ Finset.univ.erase i, (Nat.factorial (m j) : ℂ) := by
    apply Finset.prod_congr rfl
    intro j hj
    simp [Ne.symm (Finset.mem_erase.mp hj).1]
  rw [h]
  simp [Nat.factorial_succ, mul_assoc]

private lemma ip_X (i : ι) (p q : P) :
    fischer (X i * p) q = fischer p (pderiv i q) := by
  induction p using MvPolynomial.induction_on' with
  | add p r hp hr => rw [mul_add, ip_add, hp, hr, ip_add]
  | monomial m a =>
    rw [mul_comm, X, monomial_mul, mul_one, ip_mono, ip_mono, coeff_pderiv, weight_step]
    simp only [map_mul, map_add, map_natCast, map_one]
    ring

private lemma ip_sum {α : Type} (s : Finset α) (p : α → P) (q : P) :
    fischer (∑ i ∈ s, p i) q = ∑ i ∈ s, fischer (p i) q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fischer]
  | @insert i s hi ih => rw [Finset.sum_insert hi, ip_add, ih, Finset.sum_insert hi]

private lemma ip_sum' {α : Type} (s : Finset α) (p : P) (q : α → P) :
    fischer p (∑ i ∈ s, q i) = ∑ i ∈ s, fischer p (q i) := by
  rw [← ip_flip, ip_sum, map_sum]
  simp only [ip_flip]

/- The extra coordinates are collected in one radial quadratic form. -/
def radial (s : Finset ι) : P := ∑ i ∈ s, X i ^ 2

private def lap (s : Finset ι) (p : P) : P := ∑ i ∈ s, pderiv i (pderiv i p)

private def free (s : Finset ι) (p : P) : Prop := ∀ i ∈ s, pderiv i p = 0

private lemma ip_rad (s : Finset ι) (p q : P) :
    fischer (radial s * p) q = fischer p (lap s q) := by
  simp only [radial, lap, Finset.sum_mul, ip_sum, ip_sum', pow_two, mul_assoc, ip_X]

section Differentiation
omit [Fintype ι]

private lemma deriv_rad {s : Finset ι} {i : ι} (hi : i ∈ s) :
    pderiv i (radial s) = 2 * X i := by
  unfold radial
  rw [map_sum, Finset.sum_eq_single_of_mem i hi]
  · simp
  · intro j _ hji
    simp only [pderiv_pow, pderiv_X_of_ne hji, mul_zero]

private lemma deriv_rad_out {s : Finset ι} {i : ι} (hi : i ∉ s) :
    pderiv i (radial s) = 0 := by
  unfold radial
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro j hj
  rw [pderiv_pow, pderiv_X_of_ne (ne_of_mem_of_not_mem hj hi), mul_zero]

private lemma deriv_num (n : ℕ) [n.AtLeastTwo] (i : ι) :
    pderiv i (ofNat(n) : P) = 0 := by
  rw [← map_ofNat (C : ℂ →+* P) n, pderiv_C]

private lemma free_one (s : Finset ι) : free s 1 :=
  fun _ _ => pderiv_one

private lemma lap_free {s : Finset ι} {p : P} (hp : free s p) : lap s p = 0 := by
  exact Finset.sum_eq_zero fun i hi => by rw [hp i hi, map_zero]

private lemma lap_one {s : Finset ι} (hs : s.card = 100000)
    {q : P} (hq : free s q) :
    lap s (radial s * q) = 200000 * q := by
  have h (i : ι) (hi : i ∈ s) :
      pderiv i (pderiv i (radial s * q)) = 2 * q := by
    simp only [pderiv_mul, deriv_rad hi, hq i hi, mul_zero, add_zero, deriv_num,
      pderiv_X_self, zero_mul, zero_add, mul_one]
  unfold lap
  rw [Finset.sum_congr rfl h, Finset.sum_const, hs, nsmul_eq_mul]
  ring

private lemma lap_two {s : Finset ι} (hs : s.card = 100000)
    {q : P} (hq : free s q) :
    lap s (radial s ^ 2 * q) = 400008 * (radial s * q) := by
  have h (i : ι) (hi : i ∈ s) :
      pderiv i (pderiv i (radial s ^ 2 * q)) =
        4 * (radial s * q) + 8 * (X i ^ 2 * q) := by
    simp only [pow_two, pderiv_mul, map_add, deriv_rad hi, hq i hi, mul_zero, add_zero,
      deriv_num, pderiv_X_self, zero_mul, zero_add, mul_one]
    ring
  unfold lap
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.sum_const, hs, nsmul_eq_mul,
      ← Finset.mul_sum, ← Finset.sum_mul]
  unfold radial
  ring

private lemma lap_three {s : Finset ι} (hs : s.card = 100000)
    {q : P} (hq : free s q) :
    lap s (radial s ^ 3 * q) = 600024 * (radial s ^ 2 * q) := by
  have h (i : ι) (hi : i ∈ s) :
      pderiv i (pderiv i (radial s ^ 3 * q)) =
        6 * (radial s ^ 2 * q) + 24 * (X i ^ 2 * (radial s * q)) := by
    rw [pow_succ]
    simp only [pow_two, pderiv_mul, map_add, deriv_rad hi, hq i hi, mul_zero, add_zero,
      deriv_num, pderiv_X_self, zero_mul, zero_add, mul_one]
    ring
  unfold lap
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.sum_const, hs, nsmul_eq_mul,
      ← Finset.mul_sum, ← Finset.sum_mul]
  unfold radial
  ring

end Differentiation

private lemma rad_orth {s : Finset ι} {q : P} (hq : free s q) (p : P) :
    fischer (radial s * p) q = 0 := by
  rw [ip_rad, lap_free hq, ip_zero]

private lemma rad_free {s : Finset ι} {q : P} (hq : free s q) :
    fischer (radial s) q = 0 := by
  simpa only [mul_one] using rad_orth hq 1

private lemma free_rad {s : Finset ι} {q : P} (hq : free s q) :
    fischer q (radial s) = 0 := by
  rw [← ip_flip, rad_free hq, map_zero]

private lemma rad_norm_one {s : Finset ι} (hs : s.card = 100000)
    {q : P} (hq : free s q) :
    fischer (radial s * q) (radial s * q) = 200000 * fischer q q := by
  rw [ip_rad, lap_one hs hq, ip_num']

private lemma rad_norm {s : Finset ι} (hs : s.card = 100000) :
    fischer (radial s) (radial s) = 200000 := by
  simpa only [mul_one, ip_one, map_one] using rad_norm_one hs (free_one s)

private lemma rad_norm_two {s : Finset ι} (hs : s.card = 100000)
    {q : P} (hq : free s q) :
    fischer (radial s ^ 2 * q) (radial s ^ 2 * q) =
      400008 * (200000 * fischer q q) := by
  conv_lhs => arg 1; rw [pow_two, mul_assoc]
  rw [ip_rad, lap_two hs hq, ip_num', rad_norm_one hs hq]

private lemma rad_norm_three {s : Finset ι} (hs : s.card = 100000) :
    fischer (radial s ^ 3 * 1) (radial s ^ 3 * 1) = 600024 * (400008 * 200000) := by
  conv_lhs => arg 1; rw [pow_succ', mul_assoc]
  rw [ip_rad, lap_three hs (free_one s), ip_num', rad_norm_two hs (free_one s),
      ip_one, map_one, map_one, mul_one]

private lemma rad_three_two {s : Finset ι} (hs : s.card = 100000)
    {q : P} (hq : free s q) :
    fischer (radial s ^ 3 * 1) (radial s ^ 2 * q) = 0 := by
  rw [pow_succ' (radial s) 2, mul_one, ip_rad, lap_two hs hq, ip_num',
      pow_two, ip_rad, lap_one hs hq, ip_num', rad_free hq, mul_zero, mul_zero]

private lemma norm_split {s : Finset ι} (hs : s.card = 100000)
    {u v : P} (hu : free s u) (hv : free s v)
    (uu : fischer u u = 5) (vv : fischer v v = 240) :
    let p := radial s ^ 3 * 1 + 60 * (radial s ^ 2 * u) - 216000 * v
    fischer p p = 49454106278400000 := by
  have h32 := rad_three_two hs hu
  have h31 : fischer (radial s ^ 3 * 1) v = 0 := by
    rw [pow_succ', mul_assoc, rad_orth hv]
  have h21 : fischer (radial s ^ 2 * u) v = 0 := by
    rw [pow_two, mul_assoc, rad_orth hv]
  have h23 : fischer (radial s ^ 2 * u) (radial s ^ 3 * 1) = 0 := by
    rw [← ip_flip, h32, map_zero]
  have h13 : fischer v (radial s ^ 3 * 1) = 0 := by
    rw [← ip_flip, h31, map_zero]
  have h12 : fischer v (radial s ^ 2 * u) = 0 := by
    rw [← ip_flip, h21, map_zero]
  simp only [ip_add, ip_add', ip_sub, ip_sub', ip_num, ip_num',
    h32, h31, h21, h23, h13, h12, rad_norm_three hs, rad_norm_two hs hu, uu, vv]
  norm_num

/- The remaining arithmetic takes place in the two variables x and y. -/
def bi (x y : ι) (a b : ℕ) : P := X x ^ a * X y ^ b

private lemma ip_bi {x y : ι} (h : x ≠ y) (a b c d : ℕ) :
    fischer (bi x y a b) (bi x y c d) =
      if c = a ∧ d = b then (a.factorial : ℂ) * b.factorial else 0 := by
  classical
  have key : (Finsupp.single x c + Finsupp.single y d : ι →₀ ℕ) =
      Finsupp.single x a + Finsupp.single y b ↔ c = a ∧ d = b := by
    constructor
    · intro e
      exact ⟨by simpa [Ne.symm h] using DFunLike.congr_fun e x,
        by simpa [h] using DFunLike.congr_fun e y⟩
    · rintro ⟨rfl, rfl⟩
      rfl
  unfold bi
  rw [X_pow_eq_monomial, X_pow_eq_monomial, X_pow_eq_monomial, X_pow_eq_monomial,
      monomial_mul, monomial_mul, ip_mono, coeff_monomial]
  simp only [key]
  split
  · simp only [one_mul, map_one, mul_one, weight]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ x),
      Finset.prod_eq_single_of_mem y (Finset.mem_erase.mpr ⟨Ne.symm h, Finset.mem_univ y⟩)]
    · simp [h, Ne.symm h]
    · intro i hi hiy
      simp [Ne.symm hiy, Ne.symm (Finset.mem_erase.mp hi).1]
  · rw [map_zero, mul_zero]

private def smallS (x y : ι) : P := bi x y 2 0 + bi x y 1 1 + bi x y 0 2
private def smallT (x y : ι) : P := bi x y 4 2 + 2 * bi x y 3 3 + bi x y 2 4

private lemma normS {x y : ι} (h : x ≠ y) : fischer (smallS x y) (smallS x y) = 5 := by
  norm_num [smallS, ip_add, ip_add', ip_bi h, Nat.factorial]

private lemma normT {x y : ι} (h : x ≠ y) : fischer (smallT x y) (smallT x y) = 240 := by
  norm_num [smallT, ip_add, ip_add', ip_num, ip_num', ip_bi h, Nat.factorial]

/-- The three quadrics of the counterexample, with x,y outside s. -/
def first (s : Finset ι) (x y : ι) : P := radial s - 60 * bi x y 1 1
def second (s : Finset ι) (x y : ι) : P := radial s + 60 * (bi x y 2 0 + bi x y 1 1)
def third (s : Finset ι) (x y : ι) : P := radial s + 60 * (bi x y 0 2 + bi x y 1 1)

section LocalCalculations
omit [Fintype ι]

private lemma bi_free {s : Finset ι} {x y : ι} (hx : x ∉ s) (hy : y ∉ s) (a b : ℕ) :
    free s (bi x y a b) := by
  intro i hi
  simp only [bi, pderiv_mul, pderiv_pow, pderiv_X_of_ne (ne_of_mem_of_not_mem hi hx).symm,
    pderiv_X_of_ne (ne_of_mem_of_not_mem hi hy).symm, mul_zero, zero_mul, zero_add]

private lemma product_id (s : Finset ι) (x y : ι) :
    first s x y * second s x y * third s x y =
    radial s ^ 3 * 1 + 60 * (radial s ^ 2 * smallS x y) - 216000 * smallT x y := by
  unfold first second third smallS smallT bi
  ring

private lemma homogeneous (s : Finset ι) (x y : ι) :
    (first s x y).IsHomogeneous 2 ∧ (second s x y).IsHomogeneous 2 ∧
      (third s x y).IsHomogeneous 2 := by
  have hw : (radial s).IsHomogeneous 2 :=
    IsHomogeneous.sum _ _ _ (fun i _ => isHomogeneous_X_pow i 2)
  have hm : (bi x y 1 1).IsHomogeneous 2 :=
    (isHomogeneous_X_pow x 1).mul (isHomogeneous_X_pow y 1)
  have hx : (bi x y 2 0).IsHomogeneous 2 :=
    (isHomogeneous_X_pow x 2).mul (isHomogeneous_X_pow y 0)
  have hy : (bi x y 0 2).IsHomogeneous 2 :=
    (isHomogeneous_X_pow x 0).mul (isHomogeneous_X_pow y 2)
  unfold first second third
  rw [← map_ofNat (C : ℂ →+* P) 60]
  exact ⟨hw.sub (hm.C_mul _), hw.add ((hx.add hm).C_mul _), hw.add ((hy.add hm).C_mul _)⟩

private lemma deriv_out {s : Finset ι} {t x y : ι} (ht : t ∉ s)
    (hx : x ≠ t) (hy : y ≠ t) :
    pderiv t (first s x y) = 0 ∧ pderiv t (second s x y) = 0 ∧
      pderiv t (third s x y) = 0 := by
  simp only [first, second, third, bi, map_add, map_sub, deriv_rad_out ht, pderiv_mul,
    deriv_num, pderiv_pow, pderiv_X_of_ne hx, pderiv_X_of_ne hy, mul_zero, zero_mul,
    zero_add, sub_zero, and_self]

end LocalCalculations

private lemma norm_product {s : Finset ι} {t x y : ι} (hs : s.card = 100000)
    (ht : t ∉ s) (hx : x ∉ s) (hy : y ∉ s) (hxt : x ≠ t) (hyt : y ≠ t) (hxy : x ≠ y) :
    let p := X t * (first s x y * second s x y * third s x y)
    fischer p p = 49454106278400000 := by
  obtain ⟨ha, hb, hc⟩ := deriv_out ht hxt hyt
  have hu : free s (smallS x y) := by
    intro i hi
    simp only [smallS, map_add, bi_free hx hy _ _ i hi, zero_add]
  have hv : free s (smallT x y) := by
    intro i hi
    simp only [smallT, map_add, pderiv_mul, deriv_num, bi_free hx hy _ _ i hi,
      mul_zero, zero_mul, zero_add]
  simp only [ip_X, pderiv_mul, pderiv_X_self, ha, hb, hc, mul_zero, zero_mul,
    add_zero, one_mul]
  rw [product_id]
  exact norm_split hs hu hv (normS hxy) (normT hxy)

/- Permanent expansion along the first column, retaining the order induced by a swap. -/
private lemma per_step {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) :
    A.permanent = ∑ i, A i 0 *
      (Matrix.of fun j k : Fin n => A (Equiv.swap 0 i j.succ) k.succ).permanent := by
  unfold Matrix.permanent
  rw [← Equiv.Perm.decomposeFin.symm.sum_comp _, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Fin.prod_univ_succ, Equiv.Perm.decomposeFin_symm_apply_zero]
  simp only [Matrix.of_apply, Equiv.Perm.decomposeFin_symm_apply_succ]

private lemma pad (u a b c : P) (hu : fischer u u = 2)
    (ha : fischer a u = 0) (hb : fischer b u = 0) (hc : fischer c u = 0) :
    (gram ![u, a, b, c]).permanent = 2 * (gram ![a, b, c]).permanent := by
  rw [per_step, Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
  · have hs : (Matrix.of fun j k : Fin 3 =>
        gram ![u, a, b, c] (Equiv.swap 0 0 j.succ) k.succ) = gram ![a, b, c] := by
      rw [Equiv.swap_self]
      rfl
    rw [hs]
    change fischer u u * _ = _
    rw [hu]
  · intro i _ hi
    refine mul_eq_zero.mpr (Or.inl ?_)
    fin_cases i
    · exact (hi rfl).elim
    · exact ha
    · exact hb
    · exact hc

private def smallGram : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![![203600, 196400, 196400], ![196400, 210800, 203600], ![196400, 203600, 210800]]

private lemma gram_small {s : Finset ι} {x y : ι} (hs : s.card = 100000)
    (hx : x ∉ s) (hy : y ∉ s) (hxy : x ≠ y) :
    gram ![first s x y, second s x y, third s x y] = smallGram := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    norm_num [gram, smallGram, first, second, third, ip_add, ip_add', ip_sub, ip_sub',
      ip_num, ip_num', rad_norm hs, rad_free (bi_free hx hy _ _),
      free_rad (bi_free hx hy _ _), ip_bi hxy, Nat.factorial]

private lemma per_two (A : Matrix (Fin 2) (Fin 2) ℂ) :
    A.permanent = A 0 0 * A 1 1 + A 1 0 * A 0 1 := by
  rw [per_step, Fin.sum_univ_two, Matrix.permanent_unique, Matrix.permanent_unique]
  rfl

private lemma per_small : smallGram.permanent = 49456391808000000 := by
  rw [per_step, Fin.sum_univ_three, per_two, per_two, per_two]
  change (203600 : ℂ) * (210800 * 210800 + 203600 * 203600) +
    196400 * (196400 * 210800 + 203600 * 196400) +
    196400 * (210800 * 196400 + 196400 * 203600) = _
  norm_num

private lemma square_orth (t : ι) {p : P} (hp : pderiv t p = 0) :
    fischer p (X t ^ 2) = 0 := by
  rw [← ip_flip, pow_two, ip_X, hp, ip_zero, map_zero]

private lemma square_norm (t : ι) : fischer (X t ^ 2 : P) (X t ^ 2) = 2 := by
  have h : fischer (X t : P) (X t) = 1 := by
    calc
      _ = fischer (X t * 1 : P) (X t) := by rw [mul_one]
      _ = 1 := by rw [ip_X, pderiv_X_self, ip_one, map_one, map_one]
  conv_lhs => arg 1; rw [pow_two]
  rw [ip_X]
  have hd : pderiv t (X t ^ 2 : P) = 2 * X t := by simp
  rw [hd, ip_num', h, mul_one]

/-- Exact Fischer value and both permanents, with the independent variable indexed by t. -/
theorem counterexample_values {s : Finset ι} {t x y : ι} (hs : s.card = 100000)
    (ht : t ∉ s) (hx : x ∉ s) (hy : y ∉ s) (hxt : x ≠ t) (hyt : y ≠ t) (hxy : x ≠ y) :
    let a := first s x y
    let b := second s x y
    let c := third s x y
    let p := X t * (a * b * c)
    fischer p p = 49454106278400000 ∧
    (gram ![a,b,c]).permanent = 49456391808000000 ∧
    (gram ![X t ^ 2,a,b,c]).permanent = 98912783616000000 := by
  obtain ⟨ha, hb, hc⟩ := deriv_out ht hxt hyt
  refine ⟨norm_product hs ht hx hy hxt hyt hxy, ?_, ?_⟩
  · rw [gram_small hs hx hy hxy, per_small]
  · rw [pad _ _ _ _ (square_norm t) (square_orth t ha) (square_orth t hb) (square_orth t hc),
        gram_small hs hx hy hxy, per_small]
    norm_num

private lemma obstruction {d : ℕ} {s : Finset (Fin d)} {t x y : Fin d}
    (hs : s.card = 100000) (ht : t ∉ s) (hx : x ∉ s) (hy : y ∉ s)
    (hxt : x ≠ t) (hyt : y ≠ t) (hxy : x ≠ y) : ¬ D1gen4 := by
  intro H
  let e : Fin d → ℂ := fun i => if i = t then 1 else 0
  have he : (∑ i, e i * conj (e i)) = 1 := by
    rw [Finset.sum_eq_single_of_mem t (Finset.mem_univ _)]
    · simp [e]
    · intro i _ hi
      simp [e, hi]
  have hl : ell e = X t := by
    unfold ell
    rw [Finset.sum_eq_single_of_mem t (Finset.mem_univ _)]
    · simp [e]
    · intro i _ hi
      simp [e, hi]
  obtain ⟨ha, hb, hc⟩ := homogeneous s x y
  have bound := H d e he _ _ _ ha hb hc
  obtain ⟨h₁, h₂, h₃⟩ := counterexample_values hs ht hx hy hxt hyt hxy
  rw [hl, h₁, h₂, h₃] at bound
  norm_num at bound

/-- Negative answer to the unrestricted D1^gen(4) question in dimension 100003. -/
theorem not_D1gen4 : ¬ D1gen4 := by
  let s : Finset (Fin 100003) := Finset.univ \ {0, 1, 2}
  have hs : s.card = 100000 := by
    unfold s
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    have h : ({0, 1, 2} : Finset (Fin 100003)).card = 3 := by decide
    rw [h]
  exact obstruction (t := 0) (x := 1) (y := 2) hs (by simp [s]) (by simp [s])
    (by simp [s]) (by decide) (by decide) (by decide)

#print axioms counterexample_values
#print axioms not_D1gen4

end PrabhaPattekar
