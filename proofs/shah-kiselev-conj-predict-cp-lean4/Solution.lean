import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.List.FinRange
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.Ring

/-!
# Shah–Kiselev, ConjPredictCp (arXiv:2610.35779v1)

A split chain of formal derivatives on 1, X, ..., X^(n-1) has constant
alternation. Differentiating one of its inputs would duplicate the preceding
input. Thus we can move a derivative across the cut with a minus sign.
A cycle then moves the cut by one weight. Evaluation on the two blocks
identifies the split operator with the pinned signed sum.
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
end ShahKiselev

#print axioms ShahKiselev.mem_Phi_iff
#print axioms ShahKiselev.claim_5_4
#print axioms ShahKiselev.B_constant
#print axioms ShahKiselev.B_predict
#print axioms ShahKiselev.B_pin
#print axioms ShahKiselev.predict_numerator
#print axioms ShahKiselev.ConjPredictCp
#print axioms ShahKiselev.EqPredictValue
