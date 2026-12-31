import Mathlib.Algebra.Ring.Basic
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Nat.Prime.Defs

/-!
# Two exponents suffice for power symmetry

José María Grau Ribas, "A family of ring classes between symmetric and reversible rings",
arXiv:2612.46269v1, Definitions 3.1 and 9.1, Section 11(1).

The class equality is stated pointwise for every associative unital ring. The last result
chooses a single finite family of prime exponents uniformly over the rings in each universe.
-/

namespace GrauRibas

universe u

/-- The implication of Definition 3.1, used there for positive exponents. -/
def KSymmetric (R : Type u) [Ring R] (k : ℕ) : Prop :=
  ∀ a b c : R, a ^ k * b * c = 0 → a ^ k * c * b = 0

/-- Power symmetry in Definition 9.1(1). The exponent ranges over all integers at least two. -/
def PowerSymmetric (R : Type u) [Ring R] : Prop :=
  ∀ n : ℕ, 2 ≤ n → KSymmetric R n

section

variable {R : Type u} [Ring R] {k m : ℕ}

/-- Substituting the unit yields reversibility, as in Proposition 3.2(1). -/
theorem reversible_of_kSymmetric (hk : KSymmetric R k) (x y : R)
    (hxy : x * y = 0) : y * x = 0 := by
  have h : (1 : R) ^ k * x * y = 0 := by rw [one_pow, one_mul, hxy]
  simpa only [one_pow, one_mul] using hk 1 x y h

/-- Two admissible exponents give their sum by a rotation of two blocks. -/
theorem kSymmetric_add (hk : KSymmetric R k) (hm : KSymmetric R m) :
    KSymmetric R (k + m) := by
  intro a b c h
  have h₁ : a ^ k * (a ^ m * b) * c = 0 := by
    rw [← mul_assoc (a ^ k) (a ^ m) b, ← pow_add]
    exact h
  have h₂ : (a ^ k * c) * (a ^ m * b) = 0 := hk a (a ^ m * b) c h₁
  have h₃ : (a ^ m * b) * (a ^ k * c) = 0 := reversible_of_kSymmetric hk _ _ h₂
  have h₄ : a ^ m * (a ^ k * c) * b = 0 := hm a b (a ^ k * c) h₃
  rw [Nat.add_comm k m, pow_add, mul_assoc (a ^ m) (a ^ k) c]
  exact h₄

end

/-- Section 11(1). Membership in S₂ ∩ S₃ is equivalent to membership in S∞. -/
theorem two_inter_three_iff (R : Type u) [Ring R] :
    (KSymmetric R 2 ∧ KSymmetric R 3) ↔ PowerSymmetric R := by
  constructor
  · rintro ⟨h₂, h₃⟩
    have pair (i : ℕ) : KSymmetric R (i + 2) ∧ KSymmetric R (i + 3) := by
      induction i with
      | zero => exact ⟨h₂, h₃⟩
      | succ i ih =>
        exact ⟨ih.2, kSymmetric_add (k := i + 2) (m := 2) ih.1 h₂⟩
    intro n hn
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_comm]
    exact (pair i).1
  · intro h
    exact ⟨h 2 le_rfl, h 3 (by decide)⟩

/-- Equivalently, the intersection over primes already follows from the two tests. -/
theorem two_inter_three_iff_primes (R : Type u) [Ring R] :
    (KSymmetric R 2 ∧ KSymmetric R 3) ↔ ∀ p : ℕ, Nat.Prime p → KSymmetric R p := by
  constructor
  · intro h p hp
    exact (two_inter_three_iff R).mp h p hp.two_le
  · intro h
    exact ⟨h 2 Nat.prime_two, h 3 Nat.prime_three⟩

/-- A fixed finite subset of the primes suffices for all rings, as asked in Section 11(1). -/
theorem finite_prime_basis :
    ∃ F : Finset ℕ, (∀ p ∈ F, Nat.Prime p) ∧
      ∀ (R : Type u) [Ring R], (∀ p ∈ F, KSymmetric R p) ↔ PowerSymmetric R := by
  have primes : ∀ p ∈ ({2, 3} : Finset ℕ), Nat.Prime p := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · exact Nat.prime_two
    · rw [Finset.mem_singleton.mp hp']
      exact Nat.prime_three
  refine ⟨{2, 3}, primes, ?_⟩
  intro R _
  constructor
  · intro h
    exact (two_inter_three_iff R).mp ⟨h 2 (by decide), h 3 (by decide)⟩
  · intro h p hp
    exact h p (primes p hp).two_le

#print axioms KSymmetric
#print axioms PowerSymmetric
#print axioms reversible_of_kSymmetric
#print axioms kSymmetric_add
#print axioms two_inter_three_iff
#print axioms two_inter_three_iff_primes
#print axioms finite_prime_basis

end GrauRibas
