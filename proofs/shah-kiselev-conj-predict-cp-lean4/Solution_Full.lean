import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.List.FinRange
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith

/-!
# Shah–Kiselev, ConjPredictCp (arXiv:2610.35779v1)

A split chain of formal derivatives on 1, X, ..., X^(n-1) has constant
alternation. Differentiating one of its inputs would duplicate the preceding
input. Thus we can move a derivative across the cut with a minus sign.
A cycle then moves the cut by one weight. Evaluation on the two blocks
identifies the split operator with the pinned signed sum.

The second part constructs the unique positive multiplier independently
by a determinant expansion of the alternating operator on ℚ[X]. Applying
that operator to X^p/p! recovers the cut at 1 and hence its integer value.
-/

namespace ShahKiselev
open Equiv Finset

/-! ## The permutation sum (same zero-based definitions as in c13) -/

/-- Product of weights of all nonempty suffix sums. -/
def suffixProduct (w : ℤ → ℤ) : List ℤ → ℤ
  | [] => 1
  | x :: l => w (x :: l).sum * suffixProduct w l

/-- Alternation of a list functional, using Mathlib's permutation sign. -/
def alternate (F : List ℤ → ℤ) {n : ℕ} (v : Fin n → ℤ) : ℤ :=
  ∑ σ : Perm (Fin n), (Perm.sign σ : ℤ) * F (List.ofFn (v ∘ σ))

/-- Alternating product over the 2p monomial degrees 0,...,2p-1.
After centering at p we discard the first letter, so the 2p-1 remaining
nonempty suffix sums are exactly the T_k of Definition 4.1. -/
def total (p : ℕ) (w : ℤ → ℤ) : ℤ :=
  alternate (fun l => suffixProduct w l.tail) (fun i : Fin (2*p) => (i.val : ℤ) - p)

/-- Falling factorial from Claim 5.4. If E=p+s is negative we use zero,
which has the same effect as the paper's late-growth filter for p>0. -/
def falling (p : ℕ) (s : ℤ) : ℤ := ((p : ℤ)+s).toNat.descFactorial p

/-- The original signed numerator in Claim 5.4, on all (2p)! permutations. -/
def numerator (p : ℕ) : ℤ := total p (falling p)

/-- Wronskian of 1,x,...,x^(2p-1). -/
def W (p : ℕ) : ℕ := ∏ i ∈ Finset.range (2*p), i.factorial

/-- The constant in Claim 5.4, written as an exact rational. -/
def c (p : ℕ) : ℚ := (numerator p : ℚ) / (W p : ℚ)

/-- The tail of the one-line permutation, with the entries shifted by p in
zero-based notation. -/
def increments (p : ℕ) (σ : Perm (Fin (2*p))) : List ℤ :=
  (List.ofFn ((fun i : Fin (2*p) => (i.val : ℤ) - p) ∘ σ)).tail

/-- Test all nonempty suffix sums for nonnegativity, as in Definition 4.1. -/
def passes : List ℤ → Bool
  | [] => true
  | x :: l => decide (0 ≤ (x :: l).sum) && passes l

def Phi (p : ℕ) : Finset (Perm (Fin (2*p))) :=
  Finset.univ.filter (fun σ => passes (increments p σ))

theorem invalid_zero {p : ℕ} (hp : 0 < p) (l : List ℤ) (h : ¬passes l) :
    suffixProduct (falling p) l = 0 := by
  induction l with
  | nil => simp [passes] at h
  | cons x l ih =>
    rw [suffixProduct]
    by_cases hs : 0 ≤ (x :: l).sum
    · have ht : ¬passes l := by simpa only [passes, decide_eq_true hs, Bool.true_and] using h
      rw [ih ht, mul_zero]
    · unfold falling
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), Nat.cast_zero, zero_mul]

/-- Formal comparison with the filtered version of Claim 5.4. -/
theorem claim_5_4 (p : ℕ) (hp : 0 < p) :
    c p * (W p : ℚ) =
      ((∑ σ ∈ Phi p, (Perm.sign σ : ℤ) * suffixProduct (falling p) (increments p σ) : ℤ) : ℚ) := by
  have hW : W p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => Nat.factorial_ne_zero _
  rw [c, div_mul_cancel₀ _ (by exact_mod_cast hW)]
  apply congrArg (fun z : ℤ => (z : ℚ))
  symm
  unfold Phi
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro σ hs hσ
  have h : ¬passes (increments p σ) := by simpa using hσ
  rw [invalid_zero hp _ h, mul_zero]

/-- Height after k steps, taking the k rightmost centered entries. -/
def T (p k : ℕ) (σ : Perm (Fin (2*p))) : ℤ :=
  ((increments p σ).drop ((increments p σ).length - k)).sum

/-- All nonempty suffixes, indexed by their lengths. -/
theorem passes_iff (l : List ℤ) :
    passes l ↔ ∀ j, 1 ≤ j → j ≤ l.length → 0 ≤ (l.drop (l.length - j)).sum := by
  induction l with
  | nil => simp [passes]
  | cons x l ih =>
    rw [passes, Bool.and_eq_true, decide_eq_true_eq, ih, List.length_cons]
    constructor
    · rintro ⟨hs, ht⟩ j hj hl
      by_cases he : j = l.length + 1
      · subst j
        simpa using hs
      · rw [show l.length + 1 - j = (l.length - j) + 1 by omega, List.drop_succ_cons]
        exact ht j hj (by omega)
    · intro h
      constructor
      · simpa using h (l.length + 1) (by omega) le_rfl
      · intro j hj hl
        have hh := h j hj (by omega)
        rw [show l.length + 1 - j = (l.length - j) + 1 by omega, List.drop_succ_cons] at hh
        exact hh

theorem mem_Phi_iff (p : ℕ) (σ : Perm (Fin (2*p))) :
    σ ∈ Phi p ↔ ∀ j, 1 ≤ j → j ≤ 2*p - 1 → 0 ≤ T p j σ := by
  simp only [Phi, Finset.mem_filter, mem_univ, true_and, passes_iff, T, increments,
    List.length_tail, List.length_ofFn]

def pinnedNumerator (p k : ℕ) : ℤ :=
  ∑ σ ∈ (Phi p).filter (fun σ => T p k σ = 0),
    (Perm.sign σ : ℤ) * suffixProduct (falling p) (increments p σ)

def P (p k : ℕ) : ℚ := (pinnedNumerator p k : ℚ) / (W p : ℚ)

def epsilon (p k : ℕ) : ℤ :=
  if p % 2 = 0 then (-1)^((k+1)/2) else (-1)^(k/2)

/-! ## The differential expression at a cut -/

open Polynomial
noncomputable section

abbrev Pol := Polynomial ℚ

/-- The exponent d applies to the outermost derivative only. -/
def chain (p : ℕ) : ℕ → List Pol → Pol
  | _, [] => 1
  | d, a :: t => derivative^[d] (a * chain p p t)

def splitChain (p r u v : ℕ) (l : List Pol) : Pol :=
  chain p u (l.take r) * chain p v (l.drop r)

def powers (n : ℕ) : Fin n → Pol := fun i => X ^ i.val

/-- Alternation over permutations of the actual input polynomials. -/
def polyAlt (F : List Pol → Pol) {n : ℕ} (v : Fin n → Pol) : Pol :=
  ∑ σ : Perm (Fin n), ((Perm.sign σ : ℤ) : Pol) * F (List.ofFn (v ∘ σ))

theorem polyAlt_comp (F : List Pol → Pol) {n : ℕ} (v : Fin n → Pol) (τ : Perm (Fin n)) :
    polyAlt F (v ∘ τ) = ((Perm.sign τ : ℤ) : Pol) * polyAlt F v := by
  unfold polyAlt
  conv_rhs =>
    rw [← Equiv.sum_comp (Equiv.mulLeft τ)
      (fun σ => ((Perm.sign σ : ℤ) : Pol) * F (List.ofFn (v ∘ σ)))]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  change ((Perm.sign σ : ℤ) : Pol) * F (List.ofFn ((v ∘ τ) ∘ σ)) =
    ((Perm.sign τ : ℤ) : Pol) * (((Perm.sign (τ * σ) : ℤ) : Pol) * F (List.ofFn ((v ∘ τ) ∘ σ)))
  rw [Perm.sign_mul, Units.val_mul]
  rcases Int.units_eq_one_or (Perm.sign τ) with ht|ht <;> simp [ht]

theorem iter_int_mul (k : ℕ) (z : ℤ) (f : Pol) :
    derivative^[k] ((z : Pol) * f) = (z : Pol) * derivative^[k] f := by
  rw [← C_eq_intCast, iterate_derivative_C_mul]

/-- Alternated product at the cut r. -/
def B (n p r u v : ℕ) : Pol := polyAlt (splitChain p r u v) (powers n)

variable {n : ℕ}

/-- Replace just the i-th weight by the preceding power. The case i = 0
will have multiplier zero. -/
def lower (i j : Fin n) : Pol :=
  if j = i then X ^ (i.val - 1) else powers n j

theorem lower_off {i : Fin n} {l : List (Fin n)} (hi : i ∉ l) :
    l.map (lower i) = l.map (powers n) := by
  apply List.map_congr_left
  intro j hj
  have h : j ≠ i := by rintro rfl; exact hi hj
  simp [lower, h]

theorem lower_alt (F : List Pol → Pol) (i : Fin n) :
    (i.val : Pol) * polyAlt F (lower i) = 0 := by
  by_cases h0 : i.val = 0
  · simp [h0]
  let j : Fin n := ⟨i.val - 1, by omega⟩
  have hne : i ≠ j := by intro h; have := congrArg Fin.val h; dsimp [j] at this; omega
  have he : lower i i = lower i j := by simp [lower, hne.symm, powers, j]
  have hs : lower i ∘ swap i j = lower i := by
    funext a
    by_cases ha : a = i
    · subst a; simp [he]
    by_cases hb : a = j
    · subst a; simp [he]
    simp [swap_apply_of_ne_of_ne ha hb]
  have h := polyAlt_comp F (lower i) (swap i j)
  rw [hs, Perm.sign_swap hne] at h
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at h
  have hz : (2 : Pol) * polyAlt F (lower i) = 0 := by
    rw [two_mul, ← sub_neg_eq_add, sub_eq_zero]
    exact h
  rw [(mul_eq_zero.mp hz).resolve_left two_ne_zero, mul_zero]

/-- Leibniz rule, indexed by distinct monomial labels, for one block. -/
theorem chain_diff (p d : ℕ) (l : List (Fin n)) (hl : l.Nodup) :
    derivative (chain p d (l.map (powers n))) =
      ∑ i ∈ l.toFinset, (i.val : Pol) * chain p d (l.map (lower i)) := by
  induction l generalizing d with
  | nil => simp [chain]
  | cons a l ih =>
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp hl
    have step : derivative (powers n a * chain p p (l.map (powers n))) =
        ∑ i ∈ (a :: l).toFinset, (i.val : Pol) * (lower i a * chain p p (l.map (lower i))) := by
      rw [derivative_mul, ih p ht, List.toFinset_cons, sum_insert (by simpa using ha),
        lower_off ha, Finset.mul_sum]
      congr 1
      · rw [powers, derivative_X_pow, C_eq_natCast, lower, if_pos rfl, mul_assoc]
      · refine Finset.sum_congr rfl fun i hi => ?_
        have h : a ≠ i := by rintro rfl; exact ha (List.mem_toFinset.mp hi)
        rw [lower, if_neg h, mul_left_comm]
    rw [List.map_cons, chain, ← Function.iterate_succ_apply' (derivative (R := ℚ)) d,
      Function.iterate_succ_apply,
      step, iterate_derivative_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [List.map_cons, chain, iterate_derivative_natCast_mul]

theorem split_diff_list (p r u v : ℕ) (l : List (Fin n)) (hl : l.Nodup) :
    derivative (splitChain p r u v (l.map (powers n))) =
      ∑ i ∈ l.toFinset, (i.val : Pol) * splitChain p r u v (l.map (lower i)) := by
  let a := l.take r
  let b := l.drop r
  have hab : a ++ b = l := List.take_append_drop _ _
  obtain ⟨ha, hb, hd⟩ := List.nodup_append.mp (show (a ++ b).Nodup by rw [hab]; exact hl)
  have hdis : Disjoint a.toFinset b.toFinset := by
    refine Finset.disjoint_left.mpr fun i hi hi' => ?_
    exact hd i (List.mem_toFinset.mp hi) i (List.mem_toFinset.mp hi') rfl
  have hu : l.toFinset = a.toFinset ∪ b.toFinset := by rw [← List.toFinset_append, hab]
  simp only [splitChain, ← List.map_take, ← List.map_drop]
  rw [derivative_mul, chain_diff p u a ha, chain_diff p v b hb, hu, sum_union hdis,
    Finset.sum_mul, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    have h : i ∉ b := fun h => hd i (List.mem_toFinset.mp hi) i h rfl
    rw [lower_off h, mul_assoc]
  · refine Finset.sum_congr rfl fun i hi => ?_
    have h : i ∉ a := fun h => hd i h i (List.mem_toFinset.mp hi) rfl
    rw [lower_off h, mul_left_comm]

theorem split_diff_perm (p r u v : ℕ) (σ : Perm (Fin n)) :
    derivative (splitChain p r u v (List.ofFn (powers n ∘ σ))) =
      ∑ i : Fin n, (i.val : Pol) * splitChain p r u v (List.ofFn (lower i ∘ σ)) := by
  have hu : (List.ofFn σ).toFinset = Finset.univ := by
    ext i
    simp only [List.mem_toFinset, List.mem_ofFn, mem_univ, iff_true]
    exact σ.surjective i
  simpa only [List.map_ofFn, hu] using
    split_diff_list p r u v (List.ofFn σ) (List.nodup_ofFn.mpr σ.injective)

/-- The derivative of the alternation vanishes for every split and
every pair of outer derivative orders. No degree bound is needed. -/
theorem B_constant (n p r u v : ℕ) : derivative (B n p r u v) = 0 := by
  unfold B polyAlt
  simp only [map_sum, derivative_mul, derivative_intCast, zero_mul, zero_add,
    split_diff_perm, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← lower_alt (splitChain p r u v) i]
  rw [polyAlt, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [mul_left_comm]

theorem chain_succ (p d : ℕ) {l : List Pol} (hl : l ≠ []) :
    derivative (chain p d l) = chain p (d+1) l := by
  cases l with
  | nil => contradiction
  | cons a t => rw [chain, chain, Function.iterate_succ_apply']

theorem move_one (p r u v : ℕ) (hr : 0 < r) (hn : r < n) :
    B n p r (u+1) v = -B n p r u (v+1) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← B_constant n p r u v]
  unfold B polyAlt
  rw [← Finset.sum_add_distrib, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  let l := List.ofFn (powers n ∘ σ)
  have h₁ : l.take r ≠ [] := by
    intro h
    have h' := congrArg List.length h
    simp only [List.length_take, l, List.length_ofFn, List.length_nil] at h'
    omega
  have h₂ : l.drop r ≠ [] := by
    intro h
    have h' := congrArg List.length h
    simp only [List.length_drop, l, List.length_ofFn, List.length_nil] at h'
    omega
  rw [derivative_mul, derivative_intCast, zero_mul, zero_add, ← mul_add]
  unfold splitChain
  rw [derivative_mul, chain_succ p u h₁, chain_succ p v h₂]

theorem move_many (p r d v : ℕ) (hr : 0 < r) (hn : r < n) :
    B n p r d v = (-1 : Pol)^d * B n p r 0 (v+d) := by
  induction d generalizing v with
  | zero => simp
  | succ d ih =>
    rw [move_one p r d v hr hn, ih, pow_succ, show v+1+d = v+d.succ by omega]
    ring

/-! ## Moving the cut by one place -/

/-- A left rotation of the first i+1 slots exposes slots 1,...,i. -/
theorem cycle_take (w : Fin (n+1) → Pol) (i : Fin (n+1)) :
    (List.ofFn (w ∘ i.cycleRange)).take i.val =
      (List.ofFn (w ∘ Fin.succ)).take i.val := by
  apply List.ext_getElem
  · simp only [List.length_take, List.length_ofFn]
    omega
  intro j hj hj'
  simp only [List.getElem_take, List.getElem_ofFn, Function.comp_apply]
  apply congrArg w
  apply Fin.ext
  apply Fin.coe_cycleRange_of_lt
  simp only [List.length_take, List.length_ofFn] at hj
  exact (show j < i.val by omega)

/-- Slot zero now heads the second block. All later slots are unchanged. -/
theorem cycle_drop (w : Fin (n+1) → Pol) (i : Fin (n+1)) :
    (List.ofFn (w ∘ i.cycleRange)).drop i.val =
      w 0 :: (List.ofFn (w ∘ Fin.succ)).drop i.val := by
  rw [List.drop_eq_getElem_cons (by simpa using i.isLt), List.getElem_ofFn]
  congr 1
  · exact congrArg w (Fin.cycleRange_self i)
  · apply List.ext_getElem
    · simp only [List.length_drop, List.length_ofFn]
      omega
    intro j hj hj'
    simp only [List.getElem_drop, List.getElem_ofFn, Function.comp_apply]
    apply congrArg w
    rw [Fin.cycleRange_of_gt (by apply Fin.mk_lt_mk.mpr; omega)]
    apply Fin.ext
    simp only [Fin.val_succ]
    omega

theorem split_rotate (w : Fin n → Pol) (i : Fin n) (p : ℕ) :
    splitChain p i.val p 0 (List.ofFn (w ∘ i.cycleRange)) =
      splitChain p (i.val+1) 0 p (List.ofFn w) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    unfold splitChain
    rw [cycle_take, cycle_drop]
    conv_rhs => rw [List.ofFn_succ]
    simp only [List.take_succ_cons, List.drop_succ_cons, chain, Function.iterate_zero_apply,
      Function.comp_def]
    ring

theorem cycle_B (p r : ℕ) (hn : r < n) :
    B n p (r+1) 0 p = (-1 : Pol)^r * B n p r p 0 := by
  let i : Fin n := ⟨r, hn⟩
  let τ := i.cycleRange
  have hτ : ((Perm.sign τ : ℤ) : Pol) = (-1 : Pol)^r := by
    simp [τ, Fin.sign_cycleRange, Units.val_pow_eq_pow_val, i]
  unfold B polyAlt
  conv_rhs =>
    rw [← Equiv.sum_comp (Equiv.mulRight τ) (fun σ =>
      ((Perm.sign σ : ℤ) : Pol) * splitChain p r p 0 (List.ofFn (powers n ∘ σ)))]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  change _ = (-1 : Pol)^r * (((Perm.sign (σ * τ) : ℤ) : Pol) *
    splitChain p i.val p 0 (List.ofFn ((powers n ∘ σ) ∘ i.cycleRange)))
  rw [split_rotate, Perm.sign_mul, Units.val_mul, Int.cast_mul, ← hτ]
  rcases Int.units_eq_one_or (Perm.sign τ) with ht|ht <;> simp [ht, i]

theorem step_B (p r : ℕ) (hr : 0 < r) (hn : r < n) :
    B n p (r+1) 0 p = (-1 : Pol)^(r+p) * B n p r 0 p := by
  rw [cycle_B p r hn, move_many p r p 0 hr hn, zero_add, pow_add, mul_assoc]

theorem epsilon_end (p k : ℕ) (hk : 1 + k = 2*p) :
    epsilon p k = 1 := by
  unfold epsilon
  split <;> rw [neg_one_pow_eq_pow_mod_two] <;>
    convert (pow_zero (-1 : ℤ)) using 2 <;> omega

theorem epsilon_step (p r k : ℕ) (h : r + (k+1) = 2*p) :
    (-1 : ℤ)^(r+p) * epsilon p (k+1) = epsilon p k := by
  unfold epsilon
  split <;> rw [← pow_add] <;>
    conv_lhs => rw [neg_one_pow_eq_pow_mod_two]
  all_goals
    conv_rhs => rw [neg_one_pow_eq_pow_mod_two]
    congr 1
    omega

/-- Sign and full alternation for any cut, including the empty right block. -/
theorem B_predict (p r k : ℕ) (hr : 0 < r) (h : r + k = 2*p) :
    B (2*p) p r 0 p = (epsilon p k : Pol) * B (2*p) p 1 0 p := by
  induction r generalizing k with
  | zero => omega
  | succ r ih =>
    by_cases h0 : r = 0
    · subst r
      rw [epsilon_end p k h, Int.cast_one, one_mul]
    have hr' : 0 < r := by omega
    have h' : r + (k+1) = 2*p := by omega
    rw [step_B p r hr' (by omega), ih (k+1) hr' h', ← mul_assoc, ← epsilon_step p r k h',
      Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]

/-! ## From polynomial monomials to the signed permutation formula -/

def weightOf (p : ℕ) (x : ℤ) : Pol := X ^ ((p : ℤ) + x).toNat

/-- The falling factorial product vanishes if the full suffix is illegal. -/
theorem suffix_negative {p : ℕ} (hp : 0 < p) {l : List ℤ} (h : l.sum < 0) :
    suffixProduct (falling p) l = 0 := by
  cases l with
  | nil => simp at h
  | cons x l =>
    rw [suffixProduct, falling, Nat.descFactorial_eq_zero_iff_lt.mpr (by omega),
      Nat.cast_zero, zero_mul]

/-- Increasing order of the possible increments after the fixed first letter. -/
def linear : ℕ → List ℤ
  | 0 => [0]
  | k+1 => -((k : ℤ)+1) :: (linear k ++ [(k : ℤ)+1])

@[simp] theorem sum_linear (k : ℕ) : (linear k).sum = 0 := by
  induction k with
  | zero => simp [linear]
  | succ k ih => simp [linear, ih]

theorem ofFn_linear (k : ℕ) :
    List.ofFn (fun i : Fin (2*k+1) => (i.val : ℤ) - k) = linear k := by
  induction k with
  | zero => simp [List.ofFn_succ, linear]
  | succ k ih =>
    rw [List.ofFn_succ, List.ofFn_succ', List.concat_eq_append, linear]
    simp only [Fin.val_zero, Fin.val_succ, Fin.val_castSucc, Fin.val_last, Nat.cast_succ,
      Nat.cast_zero, add_sub_add_right_eq_sub, zero_sub, List.cons.injEq]
    refine ⟨trivial, congrArg₂ List.append ?_ ?_⟩
    · exact ih
    · congr 1
      change (↑(2*k) : ℤ) + 1 - (k : ℤ) = (k : ℤ)+1
      omega

theorem centered_sum (p : ℕ) (hp : 0 < p) :
    (List.ofFn (fun i : Fin (2*p) => (i.val : ℤ)-p)).sum = -(p : ℤ) := by
  obtain _ | k := p
  · omega
  change (List.ofFn (fun i : Fin (2*k+1+1) => (i.val : ℤ)-↑(k+1 : ℕ))).sum = _
  rw [List.ofFn_succ, List.sum_cons]
  have he : (fun i : Fin (2*k+1) => (i.succ.val : ℤ)-↑(k+1 : ℕ)) =
      (fun i : Fin (2*k+1) => (i.val : ℤ)-k) := by
    funext i
    simp
  rw [he, ofFn_linear, sum_linear]
  simp

/-- Weight-by-weight evaluation. A derivative with insufficient degree
kills its term, making truncation of negative heights harmless. -/
theorem chain_monomials {p : ℕ} (hp : 0 < p) (l : List ℤ)
    (hl : ∀ x ∈ l, -(p : ℤ) ≤ x) :
    chain p p (l.map (weightOf p)) =
      (suffixProduct (falling p) l : Pol) * X ^ l.sum.toNat := by
  induction l with
  | nil => simp [chain, suffixProduct]
  | cons x l ih =>
    rw [List.map_cons, chain, ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)),
      suffixProduct, Int.cast_mul]
    by_cases hn : l.sum < 0
    · rw [suffix_negative hp hn]
      simp
    · have hb := hl x List.mem_cons_self
      have he : ((p : ℤ)+x).toNat + l.sum.toNat = ((p : ℤ)+(x :: l).sum).toNat := by
        rw [List.sum_cons]
        omega
      have hd : ((p : ℤ)+(x :: l).sum).toNat - p = (x :: l).sum.toNat := by omega
      rw [weightOf, mul_left_comm, ← pow_add, he, iter_int_mul,
        iterate_derivative_X_pow_eq_natCast_mul, hd, falling, Int.cast_natCast]
      ring

/-- Appending a zero-sum block leaves earlier suffix heights unchanged. -/
theorem suffix_append {w : ℤ → ℤ} (a b : List ℤ) (hb : b.sum = 0) :
    suffixProduct w (a ++ b) = suffixProduct w a * suffixProduct w b := by
  induction a with
  | nil => simp [suffixProduct]
  | cons x a ih =>
    rw [List.cons_append, suffixProduct, suffixProduct, ih,
      List.sum_cons, List.sum_append, hb, add_zero, List.sum_cons, mul_assoc]

/-- The right block must have degree zero. If it has positive degree, the
left block would have negative degree, so its coefficient vanishes. -/
theorem split_monomials {p : ℕ} (hp : 0 < p) (a b : List ℤ) (ha : a ≠ [])
    (hl : ∀ x ∈ a ++ b, -(p : ℤ) ≤ x) (hs : (a ++ b).sum = -(p : ℤ)) :
    chain p 0 (a.map (weightOf p)) * chain p p (b.map (weightOf p)) =
      if b.sum = 0 then (suffixProduct (falling p) (a ++ b).tail : Pol) else 0 := by
  cases a with
  | nil => contradiction
  | cons x t =>
    have hx := hl x (by simp)
    have ht : ∀ y ∈ t, -(p : ℤ) ≤ y := fun y hy => hl y (by simp [hy])
    have hb : ∀ y ∈ b, -(p : ℤ) ≤ y := fun y hy => hl y (by simp [hy])
    rw [List.sum_append, List.sum_cons] at hs
    rw [List.map_cons, chain, Function.iterate_zero_apply, chain_monomials hp t ht,
      chain_monomials hp b hb, List.cons_append, List.tail_cons]
    by_cases h : b.sum = 0
    · rw [if_pos h, suffix_append t b h, Int.cast_mul]
      by_cases hn : t.sum < 0
      · rw [suffix_negative hp hn]
        simp
      · have h₁ : (p : ℤ)+x = 0 := by omega
        have h₂ : t.sum = 0 := by omega
        simp [weightOf, h₁, h₂, h]
    · rw [if_neg h]
      by_cases hn : b.sum < 0
      · rw [suffix_negative hp hn]
        simp
      · rw [suffix_negative hp (show t.sum < 0 by omega)]
        simp

theorem split_summand (p r k : ℕ) (hp : 0 < p) (hr : 0 < r) (hk : r + k = 2*p)
    (σ : Perm (Fin (2*p))) :
    splitChain p r 0 p (List.ofFn (powers (2*p) ∘ σ)) =
      if T p k σ = 0 then (suffixProduct (falling p) (increments p σ) : Pol) else 0 := by
  let v := fun i : Fin (2*p) => (i.val : ℤ) - p
  let l := List.ofFn (v ∘ σ)
  have he : List.ofFn (powers (2*p) ∘ σ) = l.map (weightOf p) := by
    rw [show l = List.ofFn (v ∘ σ) from rfl, List.map_ofFn]
    congr 1
    funext i
    simp [powers, weightOf, v]
  have hl : ∀ x ∈ l, -(p : ℤ) ≤ x := by
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    dsimp [v]
    omega
  have hs : l.sum = -(p : ℤ) := by
    dsimp only [l]
    rw [(σ.ofFn_comp_perm v).sum_eq]
    exact centered_sum p hp
  have hlen : l.length = 2*p := List.length_ofFn
  have ha : l.take r ≠ [] := by
    intro h
    have h' := congrArg List.length h
    rw [List.length_take, hlen, List.length_nil] at h'
    omega
  have hT : T p k σ = (l.drop r).sum := by
    change (l.tail.drop (l.tail.length - k)).sum = _
    rw [List.length_tail, ← List.drop_one, List.drop_drop, show 1 + (l.length - 1 - k) = r by omega]
  have m := split_monomials hp (l.take r) (l.drop r) ha
    (by rw [List.take_append_drop]; exact hl) (by rw [List.take_append_drop]; exact hs)
  rw [List.take_append_drop] at m
  rw [he, splitChain, ← List.map_take, ← List.map_drop, hT]
  exact m

/-! ## The exact filtered formula and the conjecture -/

theorem pinned_univ (p k : ℕ) (hp : 0 < p) :
    pinnedNumerator p k = ∑ σ : Perm (Fin (2*p)),
      if T p k σ = 0 then (Perm.sign σ : ℤ) * suffixProduct (falling p) (increments p σ)
      else 0 := by
  rw [pinnedNumerator, Finset.sum_filter]
  unfold Phi
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro σ _ hσ
  have h : ¬passes (increments p σ) := by simpa using hσ
  simp [invalid_zero hp _ h]

theorem B_pin (p r k : ℕ) (hp : 0 < p) (hr : 0 < r) (hk : r + k = 2*p) :
    B (2*p) p r 0 p = (pinnedNumerator p k : Pol) := by
  rw [pinned_univ p k hp, B, polyAlt, Int.cast_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [split_summand p r k hp hr hk σ]
  split <;> simp

/-- The auxiliary pin at k = 0 imposes no restriction. -/
theorem pinned_zero (p : ℕ) (hp : 0 < p) :
    pinnedNumerator p 0 = numerator p := by
  rw [pinned_univ p 0 hp]
  have h : ∀ σ, T p 0 σ = 0 := by intro σ; simp [T]
  simp only [h, if_true]
  rfl

theorem B_full (p : ℕ) (hp : 0 < p) :
    B (2*p) p 1 0 p = (numerator p : Pol) := by
  have h := B_predict p (2*p) 0 (by omega) (by omega)
  rw [B_pin p (2*p) 0 hp (by omega) (by omega), pinned_zero p hp,
    show epsilon p 0 = 1 by simp [epsilon], Int.cast_one, one_mul] at h
  exact h.symm

/-- Integral identity, valid also at p = 1 and at the empty pin k = 0. -/
theorem predict_numerator (p k : ℕ) (hp : 0 < p) (hk : k < 2*p) :
    pinnedNumerator p k = epsilon p k * numerator p := by
  have hr : 0 < 2*p-k := by omega
  have he : 2*p-k + k = 2*p := by omega
  have h := B_predict p (2*p-k) k hr he
  rw [B_pin p (2*p-k) k hp hr he, B_full p hp] at h
  apply Int.cast_injective (α := Pol)
  rw [Int.cast_mul]
  exact h

/-- Shah–Kiselev, ConjPredictCp, with the signs of TabSignsP14 in floor form. -/
theorem ConjPredictCp (p k : ℕ) (hp : 2 ≤ p) (_hk₁ : 1 ≤ k) (hk₂ : k ≤ 2*p-1) :
    P p k = (epsilon p k : ℚ) * c p := by
  rw [P, c, predict_numerator p k (by omega) (by omega), Int.cast_mul, mul_div_assoc]

/-- Both sides written as signed sums over the late-growing permutations. -/
theorem EqPredictValue (p k : ℕ) (hp : 2 ≤ p) (hk₁ : 1 ≤ k) (hk₂ : k ≤ 2*p-1) :
    ((∑ σ ∈ (Phi p).filter (fun σ => T p k σ = 0),
      (Perm.sign σ : ℤ) * suffixProduct (falling p) (increments p σ) : ℤ) : ℚ) / (W p : ℚ)
      = (if p % 2 = 0 then (-1 : ℚ)^((k+1)/2) else (-1 : ℚ)^(k/2)) *
        (((∑ σ ∈ Phi p, (Perm.sign σ : ℤ) * suffixProduct (falling p) (increments p σ) : ℤ) : ℚ)
          / (W p : ℚ)) := by
  have hW : W p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => Nat.factorial_ne_zero _
  rw [← claim_5_4 p (by omega), mul_div_cancel_right₀ _ (by exact_mod_cast hW)]
  change P p k = _ * c p
  rw [ConjPredictCp p k hp hk₁ hk₂, epsilon]
  split <;> simp

end

noncomputable section

/-! ## Polynomial operators and alternation

We work over ℚ so that the test polynomial X^p/p! belongs to the ring.
The integral multiplier will be constructed before we evaluate on monomials.
-/
abbrev Family (n : ℕ) := (Fin n → Pol) → Pol → Pol

/-- A composition in one-line order. Its last weight acts first. -/
def composeOp (p : ℕ) : List Pol → Pol → Pol
  | [], f => f
  | a :: l, f => a * derivative^[p] (composeOp p l f)

/-- The alternating weighted operator of Definition 2.1, with variable arity. -/
def bracket (p n : ℕ) : Family n := fun w f => polyAlt (fun l => composeOp p l f) w

/-- The primary operator at the critical arity. -/
def altOp (p : ℕ) : Family (2*p) := bracket p (2*p)

/-- The derivative orders index columns. This is the transpose of the usual
Wronskian matrix when the orders are 0,...,n-1. -/
def jetMatrix {n : ℕ} (a : Fin n → ℕ) (w : Fin n → Pol) : Matrix (Fin n) (Fin n) Pol :=
  Matrix.of fun i j => derivative^[a j] (w i)

def wronskian {n : ℕ} (w : Fin n → Pol) : Pol := (jetMatrix Fin.val w).det

def jet {n : ℕ} (a : Fin n → ℕ) (b : ℕ) : Family n :=
  fun w f => (jetMatrix a w).det * derivative^[b] f

/-- Differentiate the output, holding the weights and the argument fixed. -/
def diff {n : ℕ} (F : Family n) : Family n := fun w f => derivative (F w f)

/-- Laplace expansion after inserting an undifferentiated first column. -/
def prepend {n : ℕ} (F : Family n) : Family (n+1) :=
  fun w f => ∑ i : Fin (n+1), (-1 : Pol)^i.val * w i * F (w ∘ i.succAbove) f

theorem diff_iter {n : ℕ} (k : ℕ) (F : Family n) (w : Fin n → Pol) (f : Pol) :
    (diff^[k] F) w f = derivative^[k] (F w f) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', diff, ih]

theorem polyAlt_succ (F : List Pol → Pol) {n : ℕ} (v : Fin (n+1) → Pol) :
    polyAlt F v = ∑ i : Fin (n+1), (-1 : Pol)^i.val *
      polyAlt (fun l => F (v i :: l)) (v ∘ i.succAbove) := by
  unfold polyAlt
  rw [Finset.univ_perm_fin_succ, ← Finset.univ_product_univ]
  simp only [Finset.sum_map, Equiv.toEmbedding_apply, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ => Fin.cases ?_ (fun j => ?_) i
  · simp only [Perm.decomposeFin.symm_sign, if_true, one_mul, Fin.val_zero, pow_zero,
      Fin.succAbove_zero]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [List.ofFn_succ]
    simp [Function.comp_def]
  · let G := fun l => F (v j.succ :: l)
    have hr := polyAlt_comp G (v ∘ j.succ.succAbove) j.cycleRange
    simp only [Fin.sign_cycleRange, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
      Int.cast_pow, Int.cast_neg, Int.cast_one] at hr
    change _ = (-1 : Pol)^j.succ.val * polyAlt G (v ∘ j.succ.succAbove)
    rw [Fin.val_succ, pow_succ', mul_assoc, ← hr]
    unfold polyAlt
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Perm.decomposeFin.symm_sign, if_neg (Fin.succ_ne_zero j), List.ofFn_succ]
    simp [Function.comp_def, G]

theorem bracket_succ (p n : ℕ) : bracket p (n+1) = prepend (diff^[p] (bracket p n)) := by
  funext w f
  rw [bracket, polyAlt_succ, prepend]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diff_iter, bracket, polyAlt, polyAlt, iterate_derivative_sum, mul_sum, mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [composeOp, iter_int_mul]
  ring

theorem bracket_one (p : ℕ) : bracket p 1 = jet (fun _ => 0) p := by
  funext w f
  have h : (default : Perm (Fin 1)) = 1 := Subsingleton.elim _ _
  simp [bracket, polyAlt, h, composeOp, jet, jetMatrix, Matrix.det_unique]

def bump {n : ℕ} (a : Fin n → ℕ) (i j : Fin n) := a j + if i = j then 1 else 0

theorem derivative_minor {n : ℕ} (a : Fin n → ℕ) (w : Fin n → Pol) :
    derivative (jetMatrix a w).det = ∑ i, (jetMatrix (bump a i) w).det := by
  simp only [Matrix.det_apply', jetMatrix, Matrix.of_apply, map_sum, derivative_mul,
    derivative_intCast, zero_mul, zero_add, derivative_prod_finset, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  rw [← Finset.prod_erase_mul _ (fun j => derivative^[(bump a i j)] (w (σ j))) (mem_univ i)]
  congr 1
  · refine Finset.prod_congr rfl fun j hj => ?_
    have hij := (Finset.mem_erase.mp hj).1.symm
    simp [bump, hij]
  · simp [bump, Function.iterate_succ_apply']

theorem diff_jet {n : ℕ} (a : Fin n → ℕ) (b : ℕ) :
    diff (jet a b) = (∑ i, jet (bump a i) b) + jet a (b+1) := by
  funext w f
  simp only [diff, jet, Pi.add_apply, Finset.sum_apply, derivative_mul, derivative_minor,
    Finset.sum_mul, Function.iterate_succ_apply']

def start {n : ℕ} (a : Fin n → ℕ) : Fin (n+1) → ℕ := Fin.cons 0 a

theorem prepend_jet {n : ℕ} (a : Fin n → ℕ) (b : ℕ) :
    prepend (jet a b) = jet (start a) b := by
  funext w f
  rw [prepend, jet, Matrix.det_succ_column_zero, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : (jetMatrix (start a) w).submatrix i.succAbove Fin.succ =
      jetMatrix a (w ∘ i.succAbove) := by
    ext j k : 2
    simp [jetMatrix, start]
  rw [he, jet, ← mul_assoc]
  simp [jetMatrix, start]

/-! ## The integral expansion

The constructors encode a finite sum with natural multiplicities. In a
strictly increasing list of orders, a single increment or insertion of 0
can only preserve order or cause a collision. A collision kills the
determinant and never produces a negative sign.
-/

inductive Expansion (p : ℕ) {n : ℕ} (h : ℕ) : Family n → Prop
  | zero : Expansion p h 0
  | term (a : Fin n → ℕ) (b : ℕ) (ha : StrictMono a) (hb : p ≤ b)
      (hs : (∑ i, a i) + b = h) : Expansion p h (jet a b)
  | add {F G : Family n} : Expansion p h F → Expansion p h G → Expansion p h (F+G)

variable {n p h : ℕ}

theorem sum_bump (a : Fin n → ℕ) (i : Fin n) : (∑ j, bump a i j) = (∑ j, a j) + 1 := by
  simp [bump, Finset.sum_add_distrib]

theorem sum_start (a : Fin n → ℕ) : (∑ j, start a j) = ∑ j, a j := by
  rw [Fin.sum_univ_succ]
  simp [start]

theorem Expansion.weak {a : Fin n → ℕ} {b : ℕ} (ha : Monotone a)
    (hb : p ≤ b) (hs : (∑ i, a i) + b = h) : Expansion p h (jet a b) := by
  by_cases hi : Function.Injective a
  · exact .term a b (ha.strictMono_of_injective hi) hb hs
  · unfold Function.Injective at hi
    push Not at hi
    obtain ⟨i, j, hij, hne⟩ := hi
    have hz : jet a b = 0 := by
      funext w f
      have hd : (jetMatrix a w).det = 0 := Matrix.det_zero_of_column_eq hne
        (fun k => by simp [jetMatrix, hij])
      simp [jet, hd]
    rw [hz]
    exact .zero

theorem Expansion.sum {ι : Type} (s : Finset ι) (F : ι → Family n)
    (hF : ∀ i, Expansion p h (F i)) : Expansion p h (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero
  | @insert i s hi ih => rw [Finset.sum_insert hi]; exact .add (hF i) ih

theorem bump_mono {a : Fin n → ℕ} (ha : StrictMono a) (i : Fin n) :
    Monotone (bump a i) := by
  intro j k hj
  rcases hj.eq_or_lt with rfl|hlt
  · exact le_rfl
  have := ha hlt
  unfold bump
  split <;> split <;> omega

theorem start_mono {a : Fin n → ℕ} (ha : StrictMono a) : Monotone (start a) := by
  intro i j h
  cases i using Fin.cases with
  | zero => simp [start]
  | succ i =>
    cases j using Fin.cases with
    | zero => exact (not_le_of_gt (Fin.succ_pos _) h).elim
    | succ j => simpa [start] using ha.monotone (Fin.succ_le_succ_iff.mp h)

theorem diff_add (F G : Family n) : diff (F+G) = diff F + diff G := by
  funext w f
  simp [diff]

theorem prepend_add (F G : Family n) : prepend (F+G) = prepend F + prepend G := by
  funext w f
  simp [prepend, mul_add, Finset.sum_add_distrib]

theorem Expansion.diff {F : Family n} (hf : Expansion p h F) :
    Expansion p (h+1) (ShahKiselev.diff F) := by
  induction hf with
  | zero =>
    have hz : ShahKiselev.diff (0 : Family n) = 0 := by funext w f; simp [ShahKiselev.diff]
    rw [hz]
    exact .zero
  | term a b ha hb hs =>
    rw [diff_jet]
    apply Expansion.add
    · apply Expansion.sum
      intro i
      exact .weak (bump_mono ha i) hb (by rw [sum_bump]; omega)
    · exact .term _ _ ha (by omega) (by omega)
  | add _ _ hF hG => rw [diff_add]; exact .add hF hG

theorem Expansion.iter {F : Family n} (hf : Expansion p h F) (r : ℕ) :
    Expansion p (h+r) (ShahKiselev.diff^[r] F) := by
  induction r with
  | zero => exact hf
  | succ r ih => rw [Function.iterate_succ_apply']; exact ih.diff

theorem Expansion.prepend {F : Family n} (hf : Expansion p h F) :
    Expansion p h (ShahKiselev.prepend F) := by
  induction hf with
  | zero =>
    have hz : ShahKiselev.prepend (0 : Family n) = 0 := by funext w f; simp [ShahKiselev.prepend]
    rw [hz]
    exact .zero
  | term a b ha hb hs =>
    rw [prepend_jet]
    exact .weak (start_mono ha) hb (by rw [sum_start]; exact hs)
  | add _ _ hF hG => rw [prepend_add]; exact .add hF hG

theorem bracket_expansion (p n : ℕ) (hn : 0 < n) :
    Expansion p (n*p) (bracket p n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      rw [bracket_one]
      exact .term _ _ (by intro i j h; omega) le_rfl (by simp)
    | succ n =>
      rw [bracket_succ, Nat.succ_mul]
      exact ((ih (by omega)).iter p).prepend

theorem val_le_order {a : Fin n → ℕ} (ha : StrictMono a) (i : Fin n) : i.val ≤ a i := by
  obtain _ | n := n
  · exact Fin.elim0 i
  induction i using Fin.induction with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    have h := ha i.castSucc_lt_succ
    exact Nat.succ_le_of_lt (lt_of_le_of_lt ih h)

theorem sum_val (n : ℕ) : (∑ i : Fin n, i.val) * 2 = n*(n-1) := by
  rw [Finset.sum_fin_eq_sum_range, ← Finset.sum_range_id_mul_two]
  congr 1
  exact Finset.sum_congr rfl fun i hi => dif_pos (Finset.mem_range.mp hi)

theorem sum_critical (p : ℕ) : (∑ i : Fin (2*p), i.val) + p = (2*p)*p := by
  have h := sum_val (2*p)
  cases p with
  | zero => simp
  | succ p =>
    rw [show 2*(p+1)-1 = 2*p+1 by omega] at h
    nlinarith

theorem Expansion.critical {F : Family (2*p)} (hf : Expansion p (2*p*p) F) :
    ∃ c : ℕ, ∀ w f, F w f = (c : Pol) * wronskian w * derivative^[p] f := by
  induction hf with
  | zero => exact ⟨0, by simp⟩
  | term a b ha hb hs =>
    have hv : ∀ i ∈ (Finset.univ : Finset (Fin (2*p))), i.val ≤ a i :=
      fun i _ => val_le_order ha i
    have hsum := Finset.sum_le_sum hv
    have hcrit := sum_critical p
    have he : a = Fin.val := by
      funext i
      exact ((Finset.sum_eq_sum_iff_of_le hv).mp (by omega) i (mem_univ _)).symm
    have hb' : b = p := by omega
    subst b a
    exact ⟨1, by simp [jet, wronskian]⟩
  | add _ _ ih₁ ih₂ =>
    obtain ⟨c, hc⟩ := ih₁
    obtain ⟨d, hd⟩ := ih₂
    exact ⟨c+d, by intro w f; simp [hc, hd, add_mul]⟩

theorem multiplier_exists (p : ℕ) (hp : 0 < p) :
    ∃ c : ℕ, ∀ w f, altOp p w f = (c : Pol) * wronskian w * derivative^[p] f :=
  (bracket_expansion p (2*p) (by omega)).critical

/-- The natural multiplier is specified by the polynomial operator itself. -/
def cNat (p : ℕ) : ℕ := if hp : 0 < p then (multiplier_exists p hp).choose else 0

def cInt (p : ℕ) : ℤ := (cNat p : ℤ)

/-- Polynomial form of the main operator identity in Section 2. -/
theorem operator_identity (p : ℕ) (hp : 0 < p) (w : Fin (2*p) → Pol) (f : Pol) :
    altOp p w f = (cNat p : Pol) * wronskian w * derivative^[p] f := by
  rw [cNat, dif_pos hp]
  exact (multiplier_exists p hp).choose_spec w f

/-! ## The monomial Wronskian and the order-reducing argument -/

def probe (p : ℕ) : Pol := C ((p.factorial : ℚ)⁻¹) * X^p

theorem probe_derivative (p : ℕ) : derivative^[p] (probe p) = 1 := by
  have hf : (p.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero p
  rw [probe, iterate_derivative_C_mul, iterate_derivative_X_pow_eq_C_mul,
    Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one, ← map_mul, inv_mul_cancel₀ hf, map_one]

theorem wronskian_powers (n : ℕ) :
    wronskian (powers n) = ((∏ i ∈ Finset.range n, i.factorial : ℕ) : Pol) := by
  have htri : (jetMatrix Fin.val (powers n)).IsLowerTriangular := by
    intro i j hij
    have h : i.val < j.val := hij
    simp [jetMatrix, powers, iterate_derivative_X_pow_eq_natCast_mul,
      Nat.descFactorial_eq_zero_iff_lt.mpr h]
  rw [wronskian, Matrix.det_of_isLowerTriangular _ htri, Nat.cast_prod,
    Finset.prod_fin_eq_prod_range]
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [dif_pos (Finset.mem_range.mp hi)]
  simp [jetMatrix, powers, iterate_derivative_X_pow_eq_natCast_mul, Nat.descFactorial_self]

theorem reduced_identity (p : ℕ) (hp : 0 < p) (w : Fin (2*p) → Pol) :
    altOp p w (probe p) = (cNat p : Pol) * wronskian w := by
  rw [operator_identity p hp, probe_derivative, mul_one]

theorem multiplier_unique (p : ℕ) (hp : 0 < p) (k : ℚ)
    (hk : ∀ w f, altOp p w f = C k * wronskian w * derivative^[p] f) :
    k = (cNat p : ℚ) := by
  have h := hk (powers (2*p)) (probe p)
  rw [reduced_identity p hp, probe_derivative, mul_one, wronskian_powers] at h
  have hW : (∏ i ∈ Finset.range (2*p), i.factorial) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => Nat.factorial_ne_zero _
  have hW' : ((∏ i ∈ Finset.range (2*p), i.factorial : ℕ) : Pol) ≠ 0 := by exact_mod_cast hW
  have he := mul_right_cancel₀ hW' h
  apply C_injective (R := ℚ)
  rw [C_eq_natCast]
  exact he.symm

/-! ## Strict positivity for every positive order

Mark one term of the expansion by keeping a separate expansion for the
remainder. A backward step lowers the first entry with slack, without
reordering the remaining columns.
-/

/-- One specified determinant occurs with at least unit multiplicity. -/
def Occurs (p h : ℕ) (F : Family n) (a : Fin n → ℕ) : Prop :=
  ∃ G, Expansion p h G ∧ F = jet a p + G

theorem Occurs.diff {F : Family n} {a : Fin n → ℕ} (ho : Occurs p h F a)
    (ha : StrictMono a) (hs : (∑ i, a i) + p = h) (i : Fin n) :
    Occurs p (h+1) (ShahKiselev.diff F) (bump a i) := by
  obtain ⟨G,hG,rfl⟩ := ho
  let J := fun j => jet (bump a j) p
  refine ⟨((∑ j ∈ univ.erase i, J j) + jet a (p+1)) + ShahKiselev.diff G, ?_, ?_⟩
  · apply Expansion.add _ hG.diff
    apply Expansion.add _ (.term _ _ ha (by omega) (by omega))
    apply Expansion.sum
    intro j
    exact .weak (bump_mono ha j) le_rfl (by rw [sum_bump]; omega)
  · rw [diff_add, diff_jet, ← Finset.add_sum_erase univ J (mem_univ i)]
    simp only [J, add_assoc]

theorem Occurs.prepend {F : Family n} {a : Fin n → ℕ} (ho : Occurs p h F a) :
    Occurs p h (ShahKiselev.prepend F) (start a) := by
  obtain ⟨G,hG,rfl⟩ := ho
  exact ⟨_, hG.prepend, by rw [prepend_add, prepend_jet]⟩

theorem minimum_weight_bound (p n : ℕ) (hn : n+1 ≤ 2*p) :
    (∑ i : Fin (n+1), i.val) ≤ n*p := by
  have hv := sum_val (n+1)
  rw [Nat.add_sub_cancel] at hv
  have hl := Nat.mul_le_mul_right n hn
  nlinarith

theorem lower_slack {a : Fin (n+1) → ℕ} (ha : StrictMono a)
    (hs : (∑ i : Fin (n+1), i.val) < ∑ i, a i) {r : ℕ} (hz : a 0 ≤ r+1) :
    ∃ (b : Fin (n+1) → ℕ) (i : Fin (n+1)),
      StrictMono b ∧ b 0 ≤ r ∧ bump b i = a := by
  let S := univ.filter fun i : Fin (n+1) => i.val < a i
  have hS : S.Nonempty := by
    by_contra he
    apply (not_le_of_gt hs)
    refine Finset.sum_le_sum fun i _ => ?_
    by_contra! hi
    exact he ⟨i, Finset.mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  let i := S.min' hS
  have hi : i.val < a i := (Finset.mem_filter.mp (S.min'_mem hS)).2
  have hprev : ∀ j < i, a j ≤ j.val := by
    intro j hj
    by_contra! hj'
    exact (not_le_of_gt hj) (S.min'_le _ (Finset.mem_filter.mpr ⟨mem_univ _, hj'⟩))
  let b := fun j => if i = j then a j - 1 else a j
  refine ⟨b, i, ?_, ?_, ?_⟩
  · intro j k hjk
    have h := ha hjk
    by_cases hk : i = k
    · subst k
      have he := hprev j hjk
      have hl : j.val < i.val := hjk
      dsimp [b]
      split <;> split <;> omega
    · dsimp [b]
      rw [if_neg hk]
      split <;> omega
  · by_cases h : i = 0
    · simp only [b, if_pos h]; omega
    · have h0 := hprev 0 (Fin.pos_of_ne_zero h)
      simp only [b, if_neg h, Fin.val_zero] at *
      omega
  · funext j
    by_cases h : i = j
    · subst j
      simp only [bump, b, if_true]
      omega
    · simp [bump, b, h]

/-- All strictly increasing orders of the prescribed weight whose first
entry is at most the number of extra differentiations are reachable. -/
theorem occurrence (p n : ℕ) (hn : n+1 ≤ 2*p) (r : ℕ) (a : Fin (n+1) → ℕ)
    (ha : StrictMono a) (hs : (∑ i, a i) = n*p+r) (hz : a 0 ≤ r) :
    Occurs p ((n+1)*p+r) (diff^[r] (bracket p (n+1))) a := by
  induction n generalizing r with
  | succ n ih =>
    induction r generalizing a with
    | zero =>
      let b := fun i : Fin (n+1) => a i.succ
      have hb : StrictMono b := fun _ _ h => ha (Fin.succ_lt_succ_iff.mpr h)
      have he : a = start b := by
        funext i
        cases i using Fin.cases with
        | zero => simp [start, Nat.eq_zero_of_le_zero hz]
        | succ j => simp [start, b]
      have ht : (∑ i, b i) = (n+1)*p := by rw [he, sum_start] at hs; exact hs
      have hb0 : b 0 ≤ p := by
        by_contra! hh
        have hlt : (∑ _i : Fin (n+1), p) < ∑ i, b i :=
          Finset.sum_lt_sum_of_nonempty univ_nonempty fun i _ =>
            lt_of_lt_of_le hh (hb.monotone (Fin.zero_le i))
        simp [ht] at hlt
      have hr := ih (by omega) p b hb (by rw [ht, Nat.succ_mul]) hb0
      rw [he, Function.iterate_zero_apply, bracket_succ, Nat.add_zero ((n+1+1)*p), Nat.succ_mul (n+1)]
      exact hr.prepend
    | succ r ir =>
      obtain ⟨b,i,hb,hz',he⟩ := lower_slack ha (by have := minimum_weight_bound p _ hn; omega) hz
      have hsum : (∑ j, b j) = (n+1)*p+r := by rw [← he, sum_bump] at hs; omega
      have hr := ir b hb hsum hz'
      rw [← he, Function.iterate_succ_apply']
      exact hr.diff hb (by rw [hsum, Nat.succ_mul (n+1)]; omega) i
  | zero =>
    induction r generalizing a with
    | zero =>
      have he : a = (fun _ => 0) := by
        funext i
        rw [show i = 0 by omega]
        exact Nat.eq_zero_of_le_zero hz
      rw [he, Function.iterate_zero_apply, bracket_one]
      exact ⟨0, .zero, (add_zero _).symm⟩
    | succ r ir =>
      obtain ⟨b,i,hb,hz',he⟩ := lower_slack ha (by have := minimum_weight_bound p _ hn; omega) hz
      have hsum : (∑ j, b j) = 0*p+r := by rw [← he, sum_bump] at hs; omega
      have hr := ir b hb hsum hz'
      rw [← he, Function.iterate_succ_apply']
      exact hr.diff hb (by rw [hsum]; simp [add_comm]) i

theorem critical_occurrence (p : ℕ) (hp : 0 < p) :
    Occurs p (2*p*p) (altOp p) Fin.val := by
  unfold altOp
  generalize hn : 2*p = n
  obtain _|m := n
  · omega
  have hs : (∑ i : Fin (m+1), i.val) = m*p+0 := by
    have h := sum_critical p
    rw [hn, Nat.succ_mul] at h
    omega
  exact occurrence p m (by omega) 0 Fin.val (fun _ _ h => h) hs le_rfl

theorem cNat_pos (p : ℕ) (hp : 0 < p) : 0 < cNat p := by
  obtain ⟨G,hG,he⟩ := critical_occurrence p hp
  obtain ⟨k,hk⟩ := hG.critical
  have ht : ((1+k : ℕ) : ℚ) = cNat p := by
    apply multiplier_unique p hp
    intro w f
    rw [he, Pi.add_apply, Pi.add_apply, hk, jet, C_eq_natCast]
    unfold wronskian
    push_cast
    ring
  have heq : 1+k = cNat p := by exact_mod_cast ht
  omega

theorem cInt_pos (p : ℕ) (hp : 0 < p) : 0 < cInt p := by
  unfold cInt
  exact_mod_cast cNat_pos p hp

theorem cInt_ne_zero (p : ℕ) (hp : 0 < p) : cInt p ≠ 0 := (cInt_pos p hp).ne'

/-! ## Identifying the operator with the cut, without a second monomial expansion -/

/-- On the probe, one final derivative block gives exactly the chain
with every weight differentiated. This includes the empty list. -/
theorem compose_probe_chain (p : ℕ) (l : List Pol) :
    derivative^[p] (composeOp p l (probe p)) = chain p p l := by
  induction l with
  | nil => rw [composeOp, probe_derivative, chain]
  | cons a t ih => rw [composeOp, ih, chain]

/-- The first weight is the only undifferentiated one. -/
theorem compose_probe_cut (p : ℕ) (l : List Pol) (hl : l ≠ []) :
    composeOp p l (probe p) = splitChain p 1 0 p l := by
  cases l with
  | nil => contradiction
  | cons a t =>
    rw [composeOp, compose_probe_chain]
    simp [splitChain, chain]

theorem operator_cut (p : ℕ) (hp : 0 < p) :
    altOp p (powers (2*p)) (probe p) = B (2*p) p 1 0 p := by
  unfold altOp bracket B polyAlt
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hn : List.ofFn (powers (2*p) ∘ σ) ≠ [] := by
    intro he
    have hh := congrArg List.length he
    rw [List.length_ofFn, List.length_nil] at hh
    omega
  exact congrArg (fun t : Pol => ((Perm.sign σ : ℤ) : Pol) * t) (compose_probe_cut p _ hn)

theorem operator_numerator (p : ℕ) (hp : 0 < p) :
    altOp p (powers (2*p)) (probe p) = (numerator p : Pol) :=
  (operator_cut p hp).trans (B_full p hp)

theorem numerator_integral (p : ℕ) (hp : 0 < p) :
    numerator p = cInt p * (W p : ℤ) := by
  have h := operator_numerator p hp
  rw [reduced_identity p hp, wronskian_powers] at h
  apply Int.cast_injective (α := Pol)
  rw [cInt, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
  exact h.symm

theorem W_dvd_numerator (p : ℕ) : (W p : ℤ) ∣ numerator p := by
  by_cases hp : 0 < p
  · rw [numerator_integral p hp]
    exact dvd_mul_left _ _
  · have : p = 0 := by omega
    simp [this, W]

/-- Claim 5.4 for the integer multiplier constructed from the primary operator. -/
theorem operator_claim_5_4 (p : ℕ) (hp : 0 < p) :
    cInt p * (W p : ℤ) =
      ∑ σ ∈ Phi p, (Perm.sign σ : ℤ) * suffixProduct (falling p) (increments p σ) := by
  rw [← numerator_integral p hp]
  symm
  unfold Phi
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro σ hs hσ
  have h : ¬passes (increments p σ) := by simpa using hσ
  rw [invalid_zero hp _ h, mul_zero]

theorem cInt_cast (p : ℕ) (hp : 0 < p) : (cInt p : ℚ) = c p := by
  have hW : W p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => Nat.factorial_ne_zero _
  rw [c, numerator_integral p hp, Int.cast_mul, Int.cast_natCast,
    mul_div_cancel_right₀ _ (by exact_mod_cast hW)]

/-- The rational constant from the permutation sum obeys the original identity. -/
theorem primary_identity (p : ℕ) (hp : 0 < p) (w : Fin (2*p) → Pol) (f : Pol) :
    altOp p w f = C (c p) * wronskian w * derivative^[p] f := by
  rw [operator_identity p hp, ← cInt_cast p hp, cInt, Int.cast_natCast, C_eq_natCast]

/-! ## Uniqueness, positivity and the pinned integer identity -/

/-- An integer acts as the multiplier on every polynomial input precisely
when it equals the integer constructed by the determinant expansion. -/
theorem int_multiplier_iff (p : ℕ) (hp : 0 < p) (a : ℤ) :
    (∀ w f, altOp p w f = (a : Pol) * wronskian w * derivative^[p] f) ↔ a = cInt p := by
  constructor
  · intro ha
    have h := multiplier_unique p hp (a : ℚ) (by
      intro w f
      rw [C_eq_intCast]
      exact ha w f)
    unfold cInt
    exact_mod_cast h
  · rintro rfl w f
    rw [operator_identity p hp, cInt, Int.cast_natCast]

theorem positive_multiplier_unique (p : ℕ) (hp : 0 < p) :
    ∃! a : ℤ, 0 < a ∧
      ∀ w f, altOp p w f = (a : Pol) * wronskian w * derivative^[p] f := by
  exact ⟨cInt p, ⟨cInt_pos p hp, (int_multiplier_iff p hp _).2 rfl⟩,
    fun a ha => (int_multiplier_iff p hp a).1 ha.2⟩

/-- The unnormalized pinned sum in terms of the primary integer multiplier. -/
theorem ConjPredictCp_primary_int (p k : ℕ) (hp : 2 ≤ p) (_hk₁ : 1 ≤ k) (hk₂ : k ≤ 2*p-1) :
    pinnedNumerator p k = epsilon p k * cInt p * (W p : ℤ) := by
  rw [predict_numerator p k (by omega) (by omega), numerator_integral p (by omega), mul_assoc]

/-- Divisibility also holds at the auxiliary pin k = 0. -/
theorem W_dvd_pinned_numerator (p k : ℕ) (hp : 0 < p) (hk : k < 2*p) :
    (W p : ℤ) ∣ pinnedNumerator p k := by
  rw [predict_numerator p k hp hk]
  exact dvd_mul_of_dvd_right (W_dvd_numerator p) _

/-- The defining operator equation alone determines the value the pin predicts,
even when the candidate multiplier is initially only a rational number. -/
theorem ConjPredictCp_of_multiplier (p k : ℕ) (hp : 2 ≤ p) (hk₁ : 1 ≤ k) (hk₂ : k ≤ 2*p-1)
    (a : ℚ) (ha : ∀ w f, altOp p w f = C a * wronskian w * derivative^[p] f) :
    P p k = (epsilon p k : ℚ) * a := by
  rw [ConjPredictCp p k hp hk₁ hk₂, ← cInt_cast p (by omega), cInt, Int.cast_natCast,
    multiplier_unique p (by omega) a ha]

/-- The full operator statement. The same positive integer is characterized
by all polynomial inputs and evaluates the explicitly filtered signed sum. -/
theorem ConjPredictCp_operator (p k : ℕ) (hp : 2 ≤ p) (hk₁ : 1 ≤ k) (hk₂ : k ≤ 2*p-1) :
    0 < cInt p ∧
    (∀ a : ℤ, (∀ w f, altOp p w f = (a : Pol) * wronskian w * derivative^[p] f) ↔
      a = cInt p) ∧
    (W p : ℤ) ∣ pinnedNumerator p k ∧
    (∑ σ ∈ (Phi p).filter (fun σ => T p k σ = 0),
      (Perm.sign σ : ℤ) * suffixProduct (falling p) (increments p σ)) =
        epsilon p k * cInt p * (W p : ℤ) := by
  exact ⟨cInt_pos p (by omega), int_multiplier_iff p (by omega),
    W_dvd_pinned_numerator p k (by omega) (by omega), ConjPredictCp_primary_int p k hp hk₁ hk₂⟩

end
end ShahKiselev

#print axioms ShahKiselev.mem_Phi_iff
#print axioms ShahKiselev.claim_5_4
#print axioms ShahKiselev.B_constant
#print axioms ShahKiselev.B_predict
#print axioms ShahKiselev.B_pin
#print axioms ShahKiselev.predict_numerator
#print axioms ShahKiselev.ConjPredictCp
#print axioms ShahKiselev.EqPredictValue
#print axioms ShahKiselev.operator_identity
#print axioms ShahKiselev.multiplier_unique
#print axioms ShahKiselev.wronskian_powers
#print axioms ShahKiselev.cNat_pos
#print axioms ShahKiselev.cInt_pos
#print axioms ShahKiselev.operator_cut
#print axioms ShahKiselev.operator_numerator
#print axioms ShahKiselev.numerator_integral
#print axioms ShahKiselev.W_dvd_numerator
#print axioms ShahKiselev.operator_claim_5_4
#print axioms ShahKiselev.cInt_cast
#print axioms ShahKiselev.primary_identity
#print axioms ShahKiselev.int_multiplier_iff
#print axioms ShahKiselev.positive_multiplier_unique
#print axioms ShahKiselev.ConjPredictCp_primary_int
#print axioms ShahKiselev.W_dvd_pinned_numerator
#print axioms ShahKiselev.ConjPredictCp_of_multiplier
#print axioms ShahKiselev.ConjPredictCp_operator
