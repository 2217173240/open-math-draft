import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Max
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Prime.Basic

/-!
# All Boolean comparable-closure witnesses
A binary word represents a subset by its characteristic function. Its order is
pointwise inclusion. We use the complement V of the upper envelope so that
both section trees have the same orientation. All scalar tests are arithmetic.
-/

set_option autoImplicit false
namespace BooleanWitness

/-- Minimum overlap of two ideals, defined entirely by integer recursion. -/
def overlap : ℕ → ℕ → ℕ → ℕ
  | 0, a, b => min a b
  | n+1, a, b =>
    overlap n (min a (2^n)) ((b+1)/2) + overlap n (a-2^n) (b/2)

private theorem width_pos (n : ℕ) : 0 < (2:ℕ)^n := Nat.pow_pos (by decide)

private theorem zero_left (n b : ℕ) : overlap n 0 b = 0 := by
  induction n generalizing b with
  | zero => simp [overlap]
  | succ n ih => simp [overlap, ih]

private theorem zero_right (n a : ℕ) : overlap n a 0 = 0 := by
  induction n generalizing a with
  | zero => simp [overlap]
  | succ n ih => simp [overlap, ih]

private theorem full_left (n b : ℕ) (hb : b ≤ 2^n) : overlap n (2^n) b = b := by
  induction n generalizing b with
  | zero => exact min_eq_right hb
  | succ n ih =>
    rw [pow_succ] at hb
    rw [overlap, pow_succ, show min (2^n*2) (2^n : ℕ) = 2^n by omega,
      show 2^n*2 - (2^n : ℕ) = 2^n by omega, ih _ (by omega), ih _ (by omega)]
    omega

private theorem one_left (n b : ℕ) (hb : 0 < b) : overlap n 1 b = 1 := by
  induction n generalizing b with
  | zero => exact min_eq_left hb
  | succ n ih =>
    have hp := width_pos n
    rw [overlap, min_eq_left hp, Nat.sub_eq_zero_of_le hp, zero_left,
      ih _ (by omega), Nat.add_zero]

private theorem steps (n a b c : ℕ) (h : b ≤ c) :
    overlap n a b ≤ overlap n a c ∧ overlap n a c + b ≤ overlap n a b + c := by
  induction n generalizing a b c with
  | zero => simp only [overlap]; omega
  | succ n ih =>
    have h₀ := ih (min a (2^n)) ((b+1)/2) ((c+1)/2) (by omega)
    have h₁ := ih (a-2^n) (b/2) (c/2) (by omega)
    simp only [overlap]
    omega

private def SymmetricAt (n : ℕ) : Prop :=
  ∀ a b : ℕ, a ≤ 2^n → b ≤ 2^n → overlap n a b = overlap n b a

/-- A split has larger sections at bit zero for each of the two ideals. -/
private def SplitAt (n : ℕ) : Prop :=
  ∀ a b c d : ℕ, b ≤ a → a ≤ 2^n → d ≤ c → c ≤ 2^n →
    overlap (n+1) (a+b) (c+d) ≤ overlap n a c + overlap n b d

private theorem concentrated (n a b c d : ℕ) (ha : a ≤ 2^n) (hb : b ≤ a)
    (hc : c ≤ 2^n) (hd : d ≤ c) (e : b = 0 ∨ a = 2^n) :
    overlap (n+1) (a+b) (c+d) ≤ overlap n a c + overlap n b d := by
  rw [overlap]
  rcases e with rfl | rfl
  · rw [Nat.add_zero, min_eq_left ha, Nat.sub_eq_zero_of_le ha, zero_left, zero_left]
    exact Nat.add_le_add_right (steps n a _ c (by omega)).1 0
  · rw [min_eq_right (by omega), show 2^n+b-(2^n : ℕ) = b by omega,
      full_left _ _ (by omega), full_left _ _ hc]
    have hl := (steps n b d ((c+d)/2) (by omega)).2
    omega

/-- Expand two rows and combine the columns using the bound one level below. -/
private theorem regroup {n : ℕ} (ih : SplitAt n) (a b c d : ℕ)
    (hb : b ≤ a) (ha : a ≤ 2^(n+1)) (hd : d ≤ c) (hc : c ≤ 2^(n+1)) :
    overlap (n+1) (min a (2^n) + min b (2^n)) ((c+1)/2 + (d+1)/2) +
    overlap (n+1) (a-2^n + (b-2^n)) (c/2 + d/2) ≤
      overlap (n+1) a c + overlap (n+1) b d := by
  rw [pow_succ] at ha hc
  have h₀ := ih (min a (2^n)) (min b (2^n)) ((c+1)/2) ((d+1)/2)
    (by omega) (by omega) (by omega) (by omega)
  have h₁ := ih (a-2^n) (b-2^n) (c/2) (d/2)
    (by omega) (by omega) (by omega) (by omega)
  rw [overlap.eq_2 a c n, overlap.eq_2 b d n]
  omega

/-- After a transposed regrouping only one strict straddle is possible. -/
private theorem close_sections {n : ℕ} (ih : SplitAt n) (sym : SymmetricAt (n+1))
    (a b c d : ℕ) (hb : b ≤ a) (ha : a ≤ 2^(n+1)) (hd : d ≤ c) (hc : c ≤ 2^(n+1))
    (near : a ≤ b+2) :
    overlap (n+2) (a+b) (c+d) ≤ overlap (n+1) a c + overlap (n+1) b d := by
  by_cases same : a ≤ 2^n ∨ 2^n ≤ b
  · have r := regroup ih a b c d hb ha hd hc
    rw [pow_succ] at ha hc
    have t := concentrated (n+1) (min a (2^n) + min b (2^n)) (a-2^n + (b-2^n))
      ((c+1)/2 + (d+1)/2) (c/2 + d/2)
      (by rw [pow_succ]; omega) (by omega) (by rw [pow_succ]; omega) (by omega)
      (by rw [pow_succ]; omega)
    rw [show min a (2^n) + min b (2^n) + (a-2^n + (b-2^n)) = a+b by omega,
        show (c+1)/2 + (d+1)/2 + (c/2+d/2) = c+d by omega] at t
    exact t.trans r
  · have hp := width_pos n
    have ha' : a = 2^n+1 := by omega
    have hb' : b+1 = 2^n := by omega
    have hs : a+b = 2^(n+1) := by rw [pow_succ]; omega
    have hh : (c+d+1)/2 ≤ 2^(n+1) := by omega
    have hL : 2^n ≤ (2:ℕ)^(n+1) := by rw [pow_succ]; omega
    have htop : ∀ v ≤ 2^(n+1), overlap (n+1) (2^n) v = (v+1)/2 := by
      intro v hv
      rw [pow_succ] at hv
      rw [overlap, min_self, Nat.sub_self, zero_left, full_left _ _ (by omega), Nat.add_zero]
    have m := (steps (n+1) d b (2^n) (by omega)).2
    rw [← sym _ _ hL (hd.trans hc), ← sym _ _ (hb.trans ha) (hd.trans hc),
        htop d (hd.trans hc)] at m
    rw [hs, overlap, min_self, Nat.sub_self, zero_left, full_left _ _ hh,
      overlap.eq_2 a c n, min_eq_right (by omega), show a-2^n = 1 by omega,
      full_left _ _ (by rw [pow_succ] at hc; omega)]
    by_cases ht : 0 < c/2
    · rw [one_left _ _ ht]
      omega
    · omega

private theorem next_split {n : ℕ} (ih : SplitAt n) (sym : SymmetricAt (n+1)) :
    SplitAt (n+1) := by
  intro a b c d hb ha hd hc
  have r := regroup ih c d a b hd hc hb ha
  have hm := ha
  have hn := hc
  rw [pow_succ] at hm hn
  have h₀ : (a+1)/2 + (b+1)/2 ≤ 2^(n+1) := by rw [pow_succ]; omega
  have h₁ : a/2 + b/2 ≤ 2^(n+1) := by rw [pow_succ]; omega
  have k₀ : min c (2^n) + min d (2^n) ≤ 2^(n+1) := by rw [pow_succ]; omega
  have k₁ : c-2^n + (d-2^n) ≤ 2^(n+1) := by rw [pow_succ]; omega
  rw [sym _ _ k₀ h₀, sym _ _ k₁ h₁, sym _ _ hc ha, sym _ _ (hd.trans hc) (hb.trans ha)] at r
  have t := close_sections ih sym ((a+1)/2 + (b+1)/2) (a/2 + b/2)
    (min c (2^n) + min d (2^n)) (c-2^n + (d-2^n)) (by omega) h₀ (by omega) k₀ (by omega)
  rw [show (a+1)/2 + (b+1)/2 + (a/2+b/2) = a+b by omega,
      show min c (2^n) + min d (2^n) + (c-2^n + (d-2^n)) = c+d by omega] at t
  exact t.trans r

private theorem next_sym {n : ℕ} (split : SplitAt n) (sym : SymmetricAt n) :
    SymmetricAt (n+1) := by
  have aux : ∀ a b : ℕ, a ≤ 2^(n+1) → b ≤ 2^(n+1) →
      overlap (n+1) a b ≤ overlap (n+1) b a := by
    intro a b ha hb
    rw [pow_succ] at ha hb
    have h := split ((a+1)/2) (a/2) (min b (2^n)) (b-2^n)
      (by omega) (by omega) (by omega) (by omega)
    rw [show (a+1)/2 + a/2 = a by omega, show min b (2^n) + (b-2^n) = b by omega,
      sym _ _ (by omega) (by omega), sym (a/2) _ (by omega) (by omega)] at h
    exact h
  exact fun a b ha hb => Nat.le_antisymm (aux a b ha hb) (aux b a hb ha)

private theorem bound_and_sym (n : ℕ) : SplitAt n ∧ SymmetricAt n := by
  induction n with
  | zero =>
    constructor
    · intro a b c d hb ha hd hc
      simp only [overlap, pow_zero] at *
      omega
    · intro a b _ _
      exact min_comm a b
  | succ n ih =>
    have s := next_sym ih.1 ih.2
    exact ⟨next_split ih.1 s, s⟩

/-- The local arithmetic bound for every admissible pair of section sizes. -/
theorem split_bound (n a b c d : ℕ) (hb : b ≤ a) (ha : a ≤ 2^n) (hd : d ≤ c) (hc : c ≤ 2^n) :
    overlap (n+1) (a+b) (c+d) ≤ overlap n a c + overlap n b d :=
  (bound_and_sym n).1 a b c d hb ha hd hc

/-! ## The two sections of a Boolean family -/

abbrev Cube (n : ℕ) := Fin n → Bool
abbrev Family (n : ℕ) := Finset (Cube n)

/-- Downward closure under pointwise comparison of words. -/
def Ideal {n : ℕ} (D : Family n) : Prop :=
  ∀ ⦃x y : Cube n⦄, x ≤ y → y ∈ D → x ∈ D

def prepend {n : ℕ} (i : Bool) (x : Cube n) : Cube (n+1) :=
  Fin.cons (α := fun _ => Bool) i x

def stack {n : ℕ} (A B : Family n) : Family (n+1) :=
  A.image (prepend false) ∪ B.image (prepend true)

def slice {n : ℕ} (D : Family (n+1)) (i : Bool) : Family n :=
  Finset.univ.filter fun x => prepend i x ∈ D

private theorem cube_card (n : ℕ) : Fintype.card (Cube n) = 2^n := by
  simp [Cube]

private theorem cap {n : ℕ} (A : Family n) : A.card ≤ 2^n :=
  (Finset.card_le_univ _).trans_eq (cube_card n)

private theorem prepend_inj {n : ℕ} (i : Bool) : Function.Injective (@prepend n i) := by
  intro x y h
  exact (Fin.cons_inj.mp h).2

private theorem prepend_le {n : ℕ} {i j : Bool} {x y : Cube n} :
    prepend i x ≤ prepend j y ↔ i ≤ j ∧ x ≤ y := by
  constructor
  · intro h
    exact ⟨by simpa [prepend] using h 0, fun k => by simpa [prepend] using h k.succ⟩
  · rintro ⟨h, g⟩ k
    cases k using Fin.cases with
    | zero => simpa [prepend] using h
    | succ k => simpa [prepend] using g k

private theorem expand {n : ℕ} (x : Cube (n+1)) :
    ∃ i y, x = prepend i y :=
  ⟨x 0, Fin.tail x, (Fin.cons_self_tail x).symm⟩

@[simp] private theorem mem_stack_zero {n : ℕ} {A B : Family n} {x : Cube n} :
    prepend false x ∈ stack A B ↔ x ∈ A := by
  simp [stack, prepend, Fin.cons_inj]

@[simp] private theorem mem_stack_one {n : ℕ} {A B : Family n} {x : Cube n} :
    prepend true x ∈ stack A B ↔ x ∈ B := by
  simp [stack, prepend, Fin.cons_inj]

@[simp] private theorem mem_slice {n : ℕ} {D : Family (n+1)} {i : Bool} {x : Cube n} :
    x ∈ slice D i ↔ prepend i x ∈ D := by
  simp [slice]

private theorem reassemble {n : ℕ} (D : Family (n+1)) :
    stack (slice D false) (slice D true) = D := by
  ext x
  obtain ⟨i, y, rfl⟩ := expand x
  cases i <;> simp

private theorem stack_card {n : ℕ} (A B : Family n) :
    (stack A B).card = A.card + B.card := by
  have disj : Disjoint (A.image (prepend false)) (B.image (prepend true)) := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨y, _, h⟩ := Finset.mem_image.mp hz'
    exact Bool.noConfusion (Fin.cons_inj.mp h).1
  rw [stack, Finset.card_union_of_disjoint disj,
      Finset.card_image_of_injective _ (prepend_inj false),
      Finset.card_image_of_injective _ (prepend_inj true)]

private theorem stack_inter {n : ℕ} (A B C D : Family n) :
    stack A B ∩ stack C D = stack (A ∩ C) (B ∩ D) := by
  ext x
  obtain ⟨i, y, rfl⟩ := expand x
  cases i <;> simp

private theorem stack_mono {n : ℕ} {A B C D : Family n} (h : A ⊆ C) (k : B ⊆ D) :
    stack A B ⊆ stack C D := by
  intro x hx
  obtain ⟨i, y, rfl⟩ := expand x
  cases i
  · exact mem_stack_zero.mpr (h (mem_stack_zero.mp hx))
  · exact mem_stack_one.mpr (k (mem_stack_one.mp hx))

private theorem stack_ideal {n : ℕ} {A B : Family n} (ha : Ideal A) (hb : Ideal B) (hs : B ⊆ A) :
    Ideal (stack A B) := by
  intro x y h hy
  obtain ⟨i, u, rfl⟩ := expand x
  obtain ⟨j, v, rfl⟩ := expand y
  obtain ⟨hij, huv⟩ := prepend_le.mp h
  cases i <;> cases j
  · exact mem_stack_zero.mpr (ha huv (mem_stack_zero.mp hy))
  · exact mem_stack_zero.mpr (hs (hb huv (mem_stack_one.mp hy)))
  · exact False.elim ((by decide : ¬ (true ≤ false)) hij)
  · exact mem_stack_one.mpr (hb huv (mem_stack_one.mp hy))

private theorem slice_ideal {n : ℕ} {D : Family (n+1)} (h : Ideal D) (i : Bool) :
    Ideal (slice D i) := by
  intro x y hxy hy
  exact mem_slice.mpr (h (prepend_le.mpr ⟨le_rfl, hxy⟩) (mem_slice.mp hy))

private theorem slice_sub {n : ℕ} {D : Family (n+1)} (h : Ideal D) :
    slice D true ⊆ slice D false := by
  intro x hx
  exact mem_slice.mpr (h (prepend_le.mpr ⟨by decide, le_rfl⟩) (mem_slice.mp hx))

private theorem base_ideal (A : Family 0) : Ideal A := by
  intro x y _ hy
  rwa [Subsingleton.elim x y]

private theorem base_inter (A B : Family 0) :
    (A ∩ B).card = overlap 0 A.card B.card := by
  have h := Finset.card_union_add_card_inter A B
  have m := cap (A ∪ B)
  have t := Finset.card_le_card (Finset.inter_subset_left (s₁ := A) (s₂ := B))
  have u := Finset.card_le_card (Finset.inter_subset_right (s₁ := A) (s₂ := B))
  simp only [overlap, pow_zero] at *
  omega

/-! ## Simultaneous attainment -/

private def front (r : Bool) (n a : ℕ) : ℕ := if r then (a+1)/2 else min a (2^n)
private def back (r : Bool) (n a : ℕ) : ℕ := if r then a/2 else a-2^n

/-- The two orders differ in whether a new bit is most or least significant. -/
def canonical (r : Bool) : (n : ℕ) → ℕ → Family n
  | 0, a => if a = 0 then ∅ else Finset.univ
  | n+1, a => stack (canonical r n (front r n a)) (canonical r n (back r n a))

private theorem parts (r : Bool) (n a : ℕ) (ha : a ≤ 2^(n+1)) :
    back r n a ≤ front r n a ∧ front r n a ≤ 2^n ∧ front r n a + back r n a = a := by
  rw [pow_succ] at ha
  cases r <;> simp only [front, back, Bool.false_eq_true, ↓reduceIte] <;> omega

private theorem nested (r : Bool) (n a b : ℕ) (h : a ≤ b) :
    canonical r n a ⊆ canonical r n b := by
  induction n generalizing a b with
  | zero =>
    by_cases ha : a = 0
    · simp [canonical, ha]
    · have hb : b ≠ 0 := by omega
      simp [canonical, ha, hb]
  | succ n ih =>
    rw [canonical, canonical]
    apply stack_mono
    · apply ih
      unfold front
      split <;> omega
    · apply ih
      unfold back
      split <;> omega

private theorem canonical_spec (r : Bool) (n a : ℕ) (ha : a ≤ 2^n) :
    Ideal (canonical r n a) ∧ (canonical r n a).card = a := by
  induction n generalizing a with
  | zero =>
    refine ⟨base_ideal _, ?_⟩
    rw [pow_zero] at ha
    by_cases hz : a = 0
    · simp [canonical, hz]
    · simp [canonical, show a = 1 by omega]
  | succ n ih =>
    obtain ⟨p, q, s⟩ := parts r n a ha
    obtain ⟨i, j⟩ := ih _ q
    obtain ⟨k, l⟩ := ih _ (p.trans q)
    rw [canonical]
    exact ⟨stack_ideal i k (nested _ _ _ _ p), by rw [stack_card, j, l, s]⟩

private theorem canonical_meet (n a b : ℕ) (ha : a ≤ 2^n) (hb : b ≤ 2^n) :
    (canonical false n a ∩ canonical true n b).card = overlap n a b := by
  induction n generalizing a b with
  | zero =>
    rw [base_inter, (canonical_spec _ _ _ ha).2, (canonical_spec _ _ _ hb).2]
  | succ n ih =>
    obtain ⟨p, q, _⟩ := parts false n a ha
    obtain ⟨u, v, _⟩ := parts true n b hb
    rw [canonical, canonical, stack_inter, stack_card, ih _ _ q v,
      ih _ _ (p.trans q) (u.trans v)]
    rfl

/-- Simultaneous, nested attainment, for all sizes in the same cube. -/
theorem nested_attainment (n : ℕ) :
    (∀ r a b, a ≤ b → canonical r n a ⊆ canonical r n b) ∧
    (∀ r a, a ≤ 2^n → Ideal (canonical r n a) ∧ (canonical r n a).card = a) ∧
    (∀ a b, a ≤ 2^n → b ≤ 2^n →
      (canonical false n a ∩ canonical true n b).card = overlap n a b) :=
  ⟨fun r => nested r n, fun r => canonical_spec r n, canonical_meet n⟩

/-! ## Generation by tight splits -/

/-- At a leaf choose either subset of the singleton cube independently
for each ideal. At a node only cardinalities and two inclusions are tested. -/
inductive Tree : {n : ℕ} → Family n → Family n → Prop where
  | leaf (A C : Family 0) : Tree A C
  | node {n : ℕ} {A B C D : Family n}
      (left : Tree A C) (right : Tree B D) (ba : B ⊆ A) (dc : D ⊆ C)
      (tight : overlap (n+1) (A.card+B.card) (C.card+D.card) =
        overlap n A.card C.card + overlap n B.card D.card) :
      Tree (stack A B) (stack C D)

private theorem tree_sound {n : ℕ} {A C : Family n} (t : Tree A C) :
    Ideal A ∧ Ideal C ∧ (A ∩ C).card = overlap n A.card C.card := by
  induction t with
  | leaf A C => exact ⟨base_ideal A, base_ideal C, base_inter A C⟩
  | node left right ba dc tight ih₀ ih₁ =>
    refine ⟨stack_ideal ih₀.1 ih₁.1 ba, stack_ideal ih₀.2.1 ih₁.2.1 dc, ?_⟩
    rw [stack_inter, stack_card, stack_card, stack_card, ih₀.2.2, ih₁.2.2, tight]

/-- The sharp bound and extraction of the complete tree from equality. -/
theorem ideal_bound {n : ℕ} {A C : Family n} (hA : Ideal A) (hC : Ideal C) :
    overlap n A.card C.card ≤ (A ∩ C).card ∧
    ((A ∩ C).card = overlap n A.card C.card → Tree A C) := by
  induction n with
  | zero => exact ⟨(base_inter A C).ge, fun _ => Tree.leaf A C⟩
  | succ n ih =>
    have nonincA := slice_sub hA
    have nonincC := slice_sub hC
    obtain ⟨lb₀, eq₀⟩ := ih (slice_ideal hA false) (slice_ideal hC false)
    obtain ⟨lb₁, eq₁⟩ := ih (slice_ideal hA true) (slice_ideal hC true)
    have lb := split_bound n _ _ _ _ (Finset.card_le_card nonincA) (cap _)
      (Finset.card_le_card nonincC) (cap _)
    rw [← reassemble A, ← reassemble C, stack_inter, stack_card, stack_card, stack_card]
    refine ⟨lb.trans (Nat.add_le_add lb₀ lb₁), ?_⟩
    intro e
    exact Tree.node (eq₀ (by omega)) (eq₁ (by omega)) nonincA nonincC (by omega)

/-- The recursion describes exactly all pairs of ideals with least intersection. -/
theorem tree_iff {n : ℕ} (A C : Family n) :
    Tree A C ↔ Ideal A ∧ Ideal C ∧ (A ∩ C).card = overlap n A.card C.card :=
  ⟨tree_sound, fun h => (ideal_bound h.1 h.2.1).2 h.2.2⟩

/-- No tight numerical split is spurious. A compatible pair of child
trees exists for every such split, via nested canonical sections. -/
theorem tight_split_realizable {n a b c d : ℕ} (hb : b ≤ a) (ha : a ≤ 2^n)
    (hd : d ≤ c) (hc : c ≤ 2^n)
    (tight : overlap (n+1) (a+b) (c+d) = overlap n a c + overlap n b d) :
    ∃ A B C D : Family n, A.card = a ∧ B.card = b ∧ C.card = c ∧ D.card = d ∧
      Tree (stack A B) (stack C D) := by
  obtain ⟨ia, ca⟩ := canonical_spec false n a ha
  obtain ⟨ib, cb⟩ := canonical_spec false n b (hb.trans ha)
  obtain ⟨ic, cc⟩ := canonical_spec true n c hc
  obtain ⟨id, cd⟩ := canonical_spec true n d (hd.trans hc)
  refine ⟨_, _, _, _, ca, cb, cc, cd, Tree.node ?_ ?_ (nested _ _ _ _ hb) (nested _ _ _ _ hd) ?_⟩
  · exact (tree_iff _ _).mpr ⟨ia, ic, by rw [ca, cc]; exact canonical_meet n a c ha hc⟩
  · refine (tree_iff _ _).mpr ⟨ib, id, ?_⟩
    rw [cb, cd]
    exact canonical_meet n b d (hb.trans ha) (hd.trans hc)
  · rwa [ca, cb, cc, cd]

/-! ## The original optimization problem and the classification -/

private instance cubeDecLE {n : ℕ} : DecidableLE (Cube n) :=
  fun x y => inferInstanceAs (Decidable (∀ i, x i ≤ y i))

def down {n : ℕ} (F : Family n) : Family n :=
  Finset.univ.filter fun x => ∃ y ∈ F, x ≤ y

def up {n : ℕ} (F : Family n) : Family n :=
  Finset.univ.filter fun x => ∃ y ∈ F, y ≤ x

def comparable {n : ℕ} (F : Family n) : Family n := down F ∪ up F

/-- The definition of an (n,m)-witness, with optimality spelled out. -/
def Witness {n : ℕ} (m : ℕ) (F : Family n) : Prop :=
  F.card = m ∧ ∀ G : Family n, G.card = m → (comparable F).card ≤ (comparable G).card

/-- Two bounded integers with sufficient space for m choices. -/
def Feasible (n m a b : ℕ) : Prop :=
  a ≤ 2^n ∧ b ≤ 2^n ∧ m + overlap n a b ≤ a

def cost (n a b : ℕ) : ℕ := 2^n - b + overlap n a b

/-- A purely numerical test independent of any input family. -/
def Best (n m a b : ℕ) : Prop :=
  Feasible n m a b ∧ ∀ i j, Feasible n m i j → cost n a b ≤ cost n i j

/-- Choose any best root, grow a tree, take any m points of its difference. -/
def Generated {n : ℕ} (m : ℕ) (F : Family n) : Prop :=
  F.card = m ∧ ∃ D V : Family n, Best n m D.card V.card ∧ Tree D V ∧ F ⊆ D \ V

@[simp] private theorem mem_down {n : ℕ} {F : Family n} {x : Cube n} :
    x ∈ down F ↔ ∃ y ∈ F, x ≤ y := by simp [down]

@[simp] private theorem mem_up {n : ℕ} {F : Family n} {x : Cube n} :
    x ∈ up F ↔ ∃ y ∈ F, y ≤ x := by simp [up]

private theorem own_envelope {n : ℕ} (F : Family n) :
    Ideal (down F) ∧ Ideal (up F)ᶜ ∧ F ⊆ down F \ (up F)ᶜ := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y h hy
    obtain ⟨z, hz, k⟩ := mem_down.mp hy
    exact mem_down.mpr ⟨z, hz, h.trans k⟩
  · intro x y h hy
    apply Finset.mem_compl.mpr
    intro hx
    obtain ⟨z, hz, k⟩ := mem_up.mp hx
    exact Finset.mem_compl.mp hy (mem_up.mpr ⟨z, hz, k.trans h⟩)
  · intro x hx
    exact Finset.mem_sdiff.mpr ⟨mem_down.mpr ⟨x, hx, le_rfl⟩,
      fun hn => Finset.mem_compl.mp hn (mem_up.mpr ⟨x, hx, le_rfl⟩)⟩

private theorem envelope_card {n : ℕ} (D V : Family n) :
    (D ∪ Vᶜ).card = 2^n - V.card + (D ∩ V).card := by
  have e : D ∩ Vᶜ = D \ V := by ext; simp
  have h := Finset.card_union_add_card_inter D Vᶜ
  rw [e, Finset.card_compl, cube_card] at h
  have k := Finset.card_sdiff_add_card_inter D V
  omega

private theorem envelope_sub {n : ℕ} {F D V : Family n} (hd : Ideal D) (hv : Ideal V)
    (hf : F ⊆ D \ V) : comparable F ⊆ D ∪ Vᶜ := by
  intro x hx
  rcases Finset.mem_union.mp hx with a | b
  · obtain ⟨y, hy, hxy⟩ := mem_down.mp a
    exact Finset.mem_union.mpr (.inl (hd hxy (Finset.mem_sdiff.mp (hf hy)).1))
  · obtain ⟨y, hy, hyx⟩ := mem_up.mp b
    exact Finset.mem_union.mpr (.inr (Finset.mem_compl.mpr fun h =>
      (Finset.mem_sdiff.mp (hf hy)).2 (hv hyx h)))

private theorem envelope_upper {n : ℕ} {F D V : Family n} (hd : Ideal D) (hv : Ideal V)
    (hf : F ⊆ D \ V) : (comparable F).card ≤ 2^n - V.card + (D ∩ V).card := by
  rw [← envelope_card]
  exact Finset.card_le_card (envelope_sub hd hv hf)

private theorem own_lower {n m : ℕ} {F : Family n} (hc : F.card = m) :
    Feasible n m (down F).card (up F)ᶜ.card ∧
    cost n (down F).card (up F)ᶜ.card ≤ (comparable F).card ∧
    (cost n (down F).card (up F)ᶜ.card = (comparable F).card → Tree (down F) (up F)ᶜ) := by
  obtain ⟨hd, hv, hf⟩ := own_envelope F
  obtain ⟨bound, equality⟩ := ideal_bound hd hv
  have h := Finset.card_le_card hf
  have s := Finset.card_sdiff_add_card_inter (down F) (up F)ᶜ
  have eq := envelope_card (down F) (up F)ᶜ
  rw [compl_compl] at eq
  unfold comparable cost
  exact ⟨⟨cap _, cap _, by omega⟩, by omega, fun e => equality (by omega)⟩

private theorem realize {n m a b : ℕ} (t : Feasible n m a b) :
    ∃ F : Family n, F.card = m ∧ (comparable F).card ≤ cost n a b := by
  obtain ⟨ha, hb, room⟩ := t
  obtain ⟨hd, ca⟩ := canonical_spec false n a ha
  obtain ⟨hv, cb⟩ := canonical_spec true n b hb
  have eq := canonical_meet n a b ha hb
  have h := Finset.card_sdiff_add_card_inter (canonical false n a) (canonical true n b)
  rw [eq, ca] at h
  obtain ⟨F, hf, cf⟩ := Finset.exists_subset_card_eq
    (show m ≤ (canonical false n a \ canonical true n b).card by omega)
  have hu := envelope_upper hd hv hf
  rw [cb, eq] at hu
  exact ⟨F, cf, hu⟩

private theorem witness_le {n m : ℕ} {F : Family n} (h : Witness m F)
    (a b : ℕ) (t : Feasible n m a b) : (comparable F).card ≤ cost n a b := by
  obtain ⟨G, hg, hG⟩ := realize t
  exact (h.2 G hg).trans hG

/-- Necessity with the canonical certificate given by the family's own closures. -/
theorem witness_structure {n m : ℕ} {F : Family n} (h : Witness m F) :
    Best n m (down F).card (up F)ᶜ.card ∧ Tree (down F) (up F)ᶜ := by
  obtain ⟨t, lb, get⟩ := own_lower h.1
  have e := Nat.le_antisymm lb (witness_le h _ _ t)
  exact ⟨⟨t, fun i j ht => lb.trans (witness_le h i j ht)⟩, get e⟩

/-- Question 6.2. A structural generation rule for exactly the witness families. -/
theorem classification {n : ℕ} (m : ℕ) (F : Family n) :
    Witness m F ↔ Generated m F := by
  constructor
  · intro h
    obtain ⟨best, tree⟩ := witness_structure h
    exact ⟨h.1, down F, (up F)ᶜ, best, tree, (own_envelope F).2.2⟩
  · rintro ⟨cf, D, V, best, tree, sub⟩
    obtain ⟨hd, hv, eq⟩ := tree_sound tree
    have h := envelope_upper hd hv sub
    rw [eq] at h
    refine ⟨cf, ?_⟩
    intro G cg
    obtain ⟨t, lb, _⟩ := own_lower cg
    exact h.trans ((best.2 _ _ t).trans lb)

/-- Membership can also be tested on just the two given closures. -/
theorem recognition {n : ℕ} (m : ℕ) (F : Family n) :
    Witness m F ↔ F.card = m ∧ Best n m (down F).card (up F)ᶜ.card ∧
      Tree (down F) (up F)ᶜ := by
  refine ⟨fun h => ⟨h.1, witness_structure h⟩, ?_⟩
  rintro ⟨cf, best, tree⟩
  exact (classification m F).mpr ⟨cf, _, _, best, tree, (own_envelope F).2.2⟩

/-- All choices of m points under a fixed generated pair have the same
comparable closure as a set, even when there are more than m available points. -/
theorem exact_envelope {n m : ℕ} {F D V : Family n} (cf : F.card = m)
    (best : Best n m D.card V.card) (tree : Tree D V) (sub : F ⊆ D \ V) :
    comparable F = D ∪ Vᶜ := by
  obtain ⟨hd, hv, eq⟩ := tree_sound tree
  obtain ⟨t, lb, _⟩ := own_lower cf
  apply Finset.eq_of_subset_of_card_le (envelope_sub hd hv sub)
  rw [envelope_card, eq]
  exact (best.2 _ _ t).trans lb

/-- The scalar problem is feasible at every allowed size. -/
theorem exists_best (n m : ℕ) (hm : m ≤ 2^n) : ∃ a b, Best n m a b := by
  let indices := Finset.range (2^n+1)
  let pairs := (indices ×ˢ indices).filter fun p => m + overlap n p.1 p.2 ≤ p.1
  have mem : ∀ a b, (a,b) ∈ pairs ↔ Feasible n m a b := by
    intro a b
    simp only [pairs, indices, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Nat.lt_succ_iff, Feasible, and_assoc]
  have ok : Feasible n m m 0 := ⟨hm, Nat.zero_le _, by rw [zero_right, Nat.add_zero]⟩
  obtain ⟨⟨a, b⟩, hp, least⟩ := Finset.exists_min_image pairs (fun p => cost n p.1 p.2)
    ⟨(m,0), (mem _ _).mpr ok⟩
  exact ⟨a, b, (mem _ _).mp hp, fun i j h => least (i,j) ((mem _ _).mpr h)⟩

/-- Every valid root supports an output. -/
theorem root_output {n m a b : ℕ} (h : Best n m a b) :
    ∃ F : Family n, Generated m F ∧ (comparable F).card = cost n a b := by
  obtain ⟨F, cf, hF⟩ := realize h.1
  have ub : ∀ G : Family n, G.card = m → cost n a b ≤ (comparable G).card := by
    intro G cg
    obtain ⟨t, lb, _⟩ := own_lower cg
    exact (h.2 _ _ t).trans lb
  exact ⟨F, (classification _ _).mp ⟨cf, fun G cg => hF.trans (ub G cg)⟩,
    Nat.le_antisymm hF (ub F cf)⟩

/-- Every valid size has an output of the rule, including size zero. -/
theorem exists_generated (n m : ℕ) (hm : m ≤ 2^n) : ∃ F : Family n, Generated m F := by
  obtain ⟨_, _, h⟩ := exists_best n m hm
  obtain ⟨F, g, _⟩ := root_output h
  exact ⟨F, g⟩

/-! ## Product corollary (Question 6.1) -/

def Upper {n : ℕ} (B : Family n) : Prop :=
  ∀ ⦃x y : Cube n⦄, x ≤ y → x ∈ B → y ∈ B

/-- The images of the two summands specify arbitrary complementary blocks. -/
abbrev Partition (i j n : ℕ) := (Fin i ⊕ Fin j) ≃ Fin n

def divide {i j n : ℕ} (e : Partition i j n) : Cube n ≃ Cube i × Cube j :=
  (e.symm.arrowCongr (Equiv.refl Bool)).trans
    (Equiv.sumArrowEquivProdArrow (Fin i) (Fin j) Bool)

def box {i j n : ℕ} (e : Partition i j n) (A : Family i) (B : Family j) : Family n :=
  Finset.univ.filter fun x => divide e x ∈ A ×ˢ B

/-- Products of nonempty factors as in the product lemma in the question. -/
def ProductFamily {n : ℕ} (F : Family n) : Prop :=
  ∃ i j, i+j = n ∧ ∃ (e : Partition i j n) (A : Family i) (B : Family j),
    A.Nonempty ∧ B.Nonempty ∧ Ideal A ∧ Upper B ∧ F = box e A B

private theorem divide_le {i j n : ℕ} (e : Partition i j n) (x y : Cube n) :
    x ≤ y ↔ (divide e x).1 ≤ (divide e y).1 ∧ (divide e x).2 ≤ (divide e y).2 := by
  constructor
  · intro h
    exact ⟨fun k => h (e (.inl k)), fun k => h (e (.inr k))⟩
  · rintro ⟨h, g⟩ k
    obtain ⟨z, rfl⟩ := e.surjective k
    cases z with
    | inl t => exact h t
    | inr t => exact g t

@[simp] private theorem mem_box {i j n : ℕ} {e : Partition i j n} {A : Family i} {B : Family j}
    {x : Cube n} : x ∈ box e A B ↔ (divide e x).1 ∈ A ∧ (divide e x).2 ∈ B := by
  simp [box]

private theorem box_card {i j n : ℕ} (e : Partition i j n) (A : Family i) (B : Family j) :
    (box e A B).card = A.card * B.card := by
  rw [← Finset.card_product]
  apply Finset.card_bij' (fun x _ => divide e x) (fun y _ => (divide e).symm y)
  · intro x hx
    exact Finset.mem_product.mpr (mem_box.mp hx)
  · intro y hy
    rw [mem_box, Equiv.apply_symm_apply]
    exact Finset.mem_product.mp hy
  · intro x _
    exact Equiv.symm_apply_apply _ x
  · intro y _
    exact Equiv.apply_symm_apply _ y

private theorem box_down {i j n : ℕ} (e : Partition i j n) {A : Family i} {B : Family j}
    (ha : Ideal A) (hb : Upper B) (ne : B.Nonempty) :
    down (box e A B) = box e A Finset.univ := by
  ext x
  rw [mem_down, mem_box, and_iff_left (Finset.mem_univ _)]
  constructor
  · rintro ⟨y, hy, hxy⟩
    exact ha ((divide_le e _ _).mp hxy).1 (mem_box.mp hy).1
  · intro hx
    obtain ⟨v, hv⟩ := ne
    refine ⟨(divide e).symm ((divide e x).1, ⊤), ?_, ?_⟩
    · rw [mem_box, Equiv.apply_symm_apply]
      exact ⟨hx, hb le_top hv⟩
    · rw [divide_le e, Equiv.apply_symm_apply]
      exact ⟨le_rfl, le_top⟩

private theorem box_up {i j n : ℕ} (e : Partition i j n) {A : Family i} {B : Family j}
    (ha : Ideal A) (hb : Upper B) (ne : A.Nonempty) :
    up (box e A B) = box e Finset.univ B := by
  ext x
  rw [mem_up, mem_box, and_iff_right (Finset.mem_univ _)]
  constructor
  · rintro ⟨y, hy, hyx⟩
    exact hb ((divide_le e _ _).mp hyx).2 (mem_box.mp hy).2
  · intro hx
    obtain ⟨u, hu⟩ := ne
    refine ⟨(divide e).symm (⊥, (divide e x).2), ?_, ?_⟩
    · rw [mem_box, Equiv.apply_symm_apply]
      exact ⟨ha bot_le hu, hx⟩
    · rw [divide_le e, Equiv.apply_symm_apply]
      exact ⟨bot_le, le_rfl⟩

/-- Both counts in the product construction, for any partition. -/
theorem product_counts {i j n : ℕ} (e : Partition i j n) {A : Family i} {B : Family j}
    (na : A.Nonempty) (nb : B.Nonempty) (ha : Ideal A) (hb : Upper B) :
    (box e A B).card = A.card * B.card ∧
    (comparable (box e A B)).card + (box e A B).card = A.card * 2^j + 2^i * B.card := by
  have inter : box e A Finset.univ ∩ box e Finset.univ B = box e A B := by
    ext x
    simp
  refine ⟨box_card _ _ _, ?_⟩
  have h := Finset.card_union_add_card_inter (box e A Finset.univ) (box e Finset.univ B)
  rw [inter, box_card e A Finset.univ, box_card e Finset.univ B, Finset.card_univ,
    Finset.card_univ, cube_card, cube_card] at h
  rw [comparable, box_down e ha hb nb, box_up e ha hb na]
  exact h

private theorem witness_at_best {n m a b : ℕ} (h : Best n m a b) (F : Family n) :
    Witness m F ↔ F.card = m ∧ (comparable F).card = cost n a b := by
  constructor
  · intro w
    obtain ⟨t, lb, _⟩ := own_lower w.1
    exact ⟨w.1, Nat.le_antisymm (witness_le w a b h.1) ((h.2 _ _ t).trans lb)⟩
  · rintro ⟨cf, eq⟩
    refine ⟨cf, ?_⟩
    intro G cg
    obtain ⟨t, lb, _⟩ := own_lower cg
    exact eq.le.trans ((h.2 _ _ t).trans lb)

/-- Exactly which products are witnesses, without testing their closures. -/
theorem product_witness_iff {i j n m a b : ℕ} (h : Best n m a b) (e : Partition i j n)
    {A : Family i} {B : Family j} (na : A.Nonempty) (nb : B.Nonempty)
    (ha : Ideal A) (hb : Upper B) :
    Witness m (box e A B) ↔
      A.card * B.card = m ∧ A.card * 2^j + 2^i * B.card = cost n a b + m := by
  rw [witness_at_best h]
  obtain ⟨size, count⟩ := product_counts e na nb ha hb
  omega

private theorem square_iff_factors (s t : ℕ) :
    (∃ k : ℕ, s^2 = k^2 + 4*t) ↔ ∃ u v : ℕ, u+v = s ∧ u*v = t := by
  constructor
  · rintro ⟨k, eq⟩
    have small : k ≤ s := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp (by omega)
    have parity : ∀ x : ℕ, x^2 % 2 = x % 2 := by
      intro x
      rw [Nat.pow_mod]
      rcases Nat.mod_two_eq_zero_or_one x with h | h <;> rw [h]
    have h := congrArg (fun x : ℕ => x % 2) eq
    change s^2 % 2 = (k^2 + 4*t) % 2 at h
    rw [Nat.add_mod, parity, parity, show 4*t % 2 = 0 by omega] at h
    let u := (s+k)/2
    let v := (s-k)/2
    have plus : u+v = s := by unfold u v; omega
    have diff : k+v = u := by unfold u v; omega
    refine ⟨u, v, plus, ?_⟩
    have he : k^2 + 4*(u*v) = k^2 + 4*t := calc
      k^2 + 4*(u*v) = (u+v)^2 := by rw [← diff]; ring
      _ = k^2 + 4*t := by rw [plus, eq]
    omega
  · rintro ⟨u, v, rfl, rfl⟩
    rcases le_total u v with h | h
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      exact ⟨k, by ring⟩
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      exact ⟨k, by ring⟩

private theorem factor_le {N m u v : ℕ} (hm : m ≤ N) (hs : u+v ≤ N+m) (ht : u*v = N*m) :
    u ≤ N := by
  by_cases hv : v < N
  · have h := Nat.mul_le_mul_left N hs
    rw [Nat.mul_add, Nat.mul_add, ← ht, Nat.mul_comm N u] at h
    apply Nat.le_of_mul_le_mul_right _ (show 0 < N-v by omega)
    rw [Nat.mul_sub, Nat.mul_sub]
    omega
  · omega

/-- Peel off a factor of two at each step and record which block receives it. -/
private theorem allocate (n u v m : ℕ) (ht : u*v = 2^n*m) :
    ∃ i j α β : ℕ, i+j = n ∧ α*β = m ∧ u = α*2^j ∧ v = 2^i*β := by
  induction n generalizing u v with
  | zero =>
    simp only [pow_zero, one_mul] at ht
    exact ⟨0, 0, u, v, rfl, ht, by simp, by simp⟩
  | succ n ih =>
    have hd : 2 ∣ u*v := ⟨2^n*m, by rw [ht, pow_succ]; ring⟩
    rcases Nat.prime_two.dvd_mul.mp hd with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · have eq : w*v = 2^n*m := by
        apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
        calc
          2*(w*v) = 2*w*v := by ring
          _ = 2*(2^n*m) := by rw [ht, pow_succ]; ring
      obtain ⟨i, j, α, β, hij, size, hw, hv⟩ := ih w v eq
      exact ⟨i, j+1, α, β, by omega, size, by rw [hw, pow_succ]; ring, hv⟩
    · have eq : u*w = 2^n*m := by
        apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
        calc
          2*(u*w) = u*(2*w) := by ring
          _ = 2*(2^n*m) := by rw [ht, pow_succ]; ring
      obtain ⟨i, j, α, β, hij, size, hu, hw⟩ := ih u w eq
      exact ⟨i+1, j, α, β, by omega, size, hu, by rw [hw, pow_succ]; ring⟩

private theorem upper_size (j β : ℕ) (h : β ≤ 2^j) :
    ∃ B : Family j, Upper B ∧ B.card = β := by
  obtain ⟨hd, hc⟩ := canonical_spec false j (2^j-β) (by omega)
  refine ⟨(canonical false j (2^j-β))ᶜ, ?_, ?_⟩
  · intro x y hxy hx
    exact Finset.mem_compl.mpr (fun hy => Finset.mem_compl.mp hx (hd hxy hy))
  · rw [Finset.card_compl, cube_card, hc]
    omega

private theorem product_from_factors {n m a b u v : ℕ} (h : Best n m a b) (hm : 0 < m)
    (hs : u+v = cost n a b + m) (ht : u*v = 2^n*m) :
    ∃ F : Family n, ProductFamily F ∧ Witness m F := by
  obtain ⟨G, g, score⟩ := root_output h
  have le : u+v ≤ 2^n+m := by rw [hs, ← score]; exact Nat.add_le_add_right (cap _) _
  have hn : m ≤ 2^n := g.1 ▸ cap G
  have hu := factor_le hn le ht
  have hv := factor_le hn (show v+u ≤ 2^n+m by omega) ((Nat.mul_comm v u).trans ht)
  obtain ⟨i, j, α, β, hij, size, eu, ev⟩ := allocate n u v m ht
  have ha : α ≤ 2^i := by
    rw [eu, ← hij, pow_add] at hu
    exact Nat.le_of_mul_le_mul_right hu (width_pos j)
  have hb : β ≤ 2^j := by
    rw [ev, ← hij, pow_add] at hv
    exact Nat.le_of_mul_le_mul_left hv (width_pos i)
  let e : Partition i j n := finSumFinEquiv.trans (finCongr hij)
  let A := canonical false i α
  obtain ⟨ia, ca⟩ := canonical_spec false i α ha
  obtain ⟨B, ib, cb⟩ := upper_size j β hb
  have pos : 0 < α*β := by omega
  have na : A.Nonempty := Finset.card_pos.mp (ca.symm ▸ Nat.pos_of_mul_pos_right pos)
  have nb : B.Nonempty := Finset.card_pos.mp (cb.symm ▸ Nat.pos_of_mul_pos_left pos)
  refine ⟨box e A B, ⟨i, j, hij, e, A, B, na, nb, ia, ib, rfl⟩, ?_⟩
  rw [product_witness_iff h e na nb ia ib, show A.card = α from ca, cb, ← eu, ← ev]
  exact ⟨size, hs⟩

/-- Question 6.1. For any best scalar root, test if the discriminant is a
nonnegative square. The equality avoids truncated subtraction in ℕ. -/
theorem product_criterion {n m a b : ℕ} (h : Best n m a b) :
    (∃ F : Family n, ProductFamily F ∧ Witness m F) ↔
    0 < m ∧ ∃ k : ℕ, (cost n a b + m)^2 = k^2 + 4*(2^n*m) := by
  rw [square_iff_factors]
  constructor
  · rintro ⟨F, ⟨i, j, hij, e, A, B, na, nb, ia, ib, rfl⟩, w⟩
    obtain ⟨sz, sum⟩ := (product_witness_iff h e na nb ia ib).mp w
    refine ⟨sz ▸ Nat.mul_pos (Finset.card_pos.mpr na) (Finset.card_pos.mpr nb),
      A.card * 2^j, 2^i * B.card, sum, ?_⟩
    rw [← hij, pow_add, ← sz]
    ring
  · rintro ⟨hm, u, v, hs, ht⟩
    exact product_from_factors h hm hs ht

/-- An unconditional numerical characterization of the pairs in Question 6.1.
The right side has no family variables. -/
theorem product_sizes (n m : ℕ) :
    (∃ F : Family n, ProductFamily F ∧ Witness m F) ↔
    0 < m ∧ ∃ a b k : ℕ, Best n m a b ∧ (cost n a b + m)^2 = k^2 + 4*(2^n*m) := by
  constructor
  · rintro ⟨F, prod, w⟩
    obtain ⟨a, b, best⟩ := exists_best n m (w.1 ▸ cap F)
    obtain ⟨hm, k, eq⟩ := (product_criterion best).mp ⟨F, prod, w⟩
    exact ⟨hm, a, b, k, best, eq⟩
  · rintro ⟨hm, a, b, k, best, eq⟩
    exact (product_criterion best).mpr ⟨hm, k, eq⟩

#print axioms split_bound
#print axioms nested_attainment
#print axioms ideal_bound
#print axioms tree_iff
#print axioms tight_split_realizable
#print axioms witness_structure
#print axioms classification
#print axioms recognition
#print axioms exact_envelope
#print axioms exists_best
#print axioms root_output
#print axioms exists_generated
#print axioms product_counts
#print axioms product_witness_iff
#print axioms product_criterion
#print axioms product_sizes

end BooleanWitness
