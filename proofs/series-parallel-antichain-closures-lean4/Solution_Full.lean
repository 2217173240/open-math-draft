import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Preorder.Finite
import Mathlib.Order.Hom.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open Finset Polynomial
open scoped Classical
noncomputable section
namespace AntichainClosure

/- An exponent pair is repeated once for each antichain giving that pair. -/
abbrev Pair := ℕ × ℕ
abbrev Bag := Multiset Pair
abbrev R := Polynomial (Polynomial ℚ)

private def wt (U : ℕ) (p : Pair) := U * p.1 - p.2
private def Valid (U : ℕ) (m : Bag) : Prop := ∀ p ∈ m, p.2 ≤ U * p.1
private def term (U : ℕ) (p : Pair) : R := monomial (wt U p) (X ^ p.1)
private def code (U : ℕ) (m : Bag) : R := (m.map (term U)).sum
private def times (m n : Bag) : Bag := (m ×ˢ n).map (fun z => z.1 + z.2)

private theorem mem_times {m n : Bag} {p : Pair} :
    p ∈ times m n ↔ ∃ x ∈ m, ∃ y ∈ n, x + y = p := by
  simp [times, Multiset.mem_map, and_assoc]

private theorem code_times {U : ℕ} {m n : Bag} (hm : Valid U m) (hn : Valid U n) :
    code U (times m n) = code U m * code U n := by
  have mul : ∀ p ∈ m, ∀ q ∈ n, term U (p+q) = term U p * term U q := by
    intro p hp q hq
    have eq : wt U (p+q) = wt U p + wt U q := by
      simp only [wt, Prod.fst_add, Prod.snd_add, Nat.mul_add]
      have := hm p hp
      have := hn q hq
      omega
    simp only [term, eq, Prod.fst_add, monomial_mul_monomial, pow_add]
  clear hm hn
  induction m using Multiset.induction_on with
  | empty => simp [times, code]
  | @cons p m ih =>
    have recu := ih (fun x hx => mul x (Multiset.mem_cons_of_mem hx))
    have row : ((n.map fun q => term U (p+q))).sum = term U p * code U n := by
      have a := mul p (Multiset.mem_cons_self ..)
      clear mul recu ih
      induction n using Multiset.induction_on with
      | empty => simp [code]
      | @cons q n ih =>
        have j := ih fun y hy => a y (Multiset.mem_cons_of_mem hy)
        simp only [code, Multiset.map_cons, Multiset.sum_cons, mul_add] at j ⊢
        rw [a q (Multiset.mem_cons_self ..), j]
    simp only [times, Multiset.cons_product, Multiset.map_add, Multiset.map_map,
      Function.comp_def, code, Multiset.sum_add, Multiset.map_cons, Multiset.sum_cons,
      add_mul] at recu row ⊢
    rw [row, recu]

private theorem code_count {U : ℕ} {m : Bag} (v : Valid U m) (p : Pair)
    (hp : p.2 ≤ U * p.1) :
    ((code U m).coeff (wt U p)).coeff p.1 = (m.count p : ℚ) := by
  induction m using Multiset.induction_on with
  | empty => simp [code]
  | @cons q m ih =>
    have lower := ih fun x hx => v x (Multiset.mem_cons_of_mem hx)
    have hq := v q (Multiset.mem_cons_self ..)
    have pair : (wt U q = wt U p ∧ q.1 = p.1) ↔ q = p := by
      constructor
      · rintro ⟨hw,hi⟩
        apply Prod.ext hi
        unfold wt at hw
        rw [hi] at hq hw
        omega
      · rintro rfl
        exact ⟨rfl,rfl⟩
    rw [show code U (q ::ₘ m) = term U q + code U m by simp [code],
      coeff_add, coeff_add, lower]
    by_cases eq : q = p
    · subst q
      simp [term, coeff_X_pow, add_comm]
    · have neq := mt pair.mp eq
      by_cases h : wt U q = wt U p
      · have h' : q.1 ≠ p.1 := fun h' => neq ⟨h,h'⟩
        simp [term, coeff_X_pow, h, Ne.symm h', Ne.symm eq]
      · simp [term, coeff_monomial, h, Ne.symm eq]

private theorem code_inj {U : ℕ} {m n : Bag} (hm : Valid U m) (hn : Valid U n)
    (e : code U m = code U n) : m = n := by
  apply Multiset.ext.mpr
  intro p
  by_cases hp : p.2 ≤ U * p.1
  · have h := code_count hm p hp
    rw [e, code_count hn p hp] at h
    exact_mod_cast h.symm
  · have h : p ∉ m := fun hx => hp (hm p hx)
    have h' : p ∉ n := fun hx => hp (hn p hx)
    simp [h,h']

private structure Thin (U : ℕ) (m : Bag) : Prop where
  valid : Valid U m
  low : ∀ p ∈ m, p.2 < 2 * U
  pos : ∀ p ∈ m, 0 < p.1
  unique : ∀ p ∈ m, ∀ q ∈ m, wt U p = wt U q → p = q

private theorem coeff_single {U k : ℕ} {m : Bag} {p : Pair}
    (h : ∀ q ∈ m, wt U q = k → q = p) (e : wt U p = k) :
    (code U m).coeff k = C (m.count p : ℚ) * X ^ p.1 := by
  induction m using Multiset.induction_on with
  | empty => simp [code]
  | @cons q m ih =>
    have recu := ih fun x hx => h x (Multiset.mem_cons_of_mem hx)
    rw [show code U (q ::ₘ m) = term U q + code U m by simp [code], coeff_add, recu]
    by_cases eq : q = p
    · subst q
      simp [term, e, add_mul, add_comm]
    · have hw : wt U q ≠ k := fun hk => eq (h q (Multiset.mem_cons_self ..) hk)
      simp [term, coeff_monomial, hw, Ne.symm eq]

private theorem coeff_cases {U : ℕ} {m : Bag} (th : Thin U m) (k : ℕ) :
    (code U m).coeff k = 0 ∨
    ∃ p ∈ m, wt U p = k ∧ (code U m).coeff k = C (m.count p : ℚ) * X ^ p.1 := by
  by_cases h : ∃ p ∈ m, wt U p = k
  · obtain ⟨p,hp,e⟩ := h
    exact .inr ⟨p,hp,e,coeff_single (fun q hq w => th.unique q hq p hp (w.trans e.symm)) e⟩
  · left
    clear th
    induction m using Multiset.induction_on with
    | empty => simp [code]
    | @cons q m ih =>
      have hw : wt U q ≠ k := fun eq => h ⟨q, Multiset.mem_cons_self .., eq⟩
      have j := ih fun ⟨p,hp,e⟩ => h ⟨p,Multiset.mem_cons_of_mem hp,e⟩
      rw [show code U (q ::ₘ m) = term U q + code U m by simp [code], coeff_add, j]
      simp [term, coeff_monomial, hw]

private theorem gap {U : ℕ} {p q : Pair} (hp : p.2 ≤ U*p.1) (hq : q.2 ≤ U*q.1)
    (h : wt U p = wt U q) (lt : p.1 < q.1) : p.2 + U ≤ q.2 := by
  have z := Nat.mul_le_mul_left U lt
  rw [Nat.mul_succ] at z
  unfold wt at h
  omega

private theorem step {U : ℕ} {p q : Pair} (hp : p.2 ≤ U*p.1) (hq : q.2 ≤ U*q.1)
    (h : wt U p = wt U q) (lo : q.2 < 2*U) (lt : p.1 < q.1) : q.1 = p.1+1 := by
  by_contra he
  have z := Nat.mul_le_mul_left U (show p.1+2 ≤ q.1 by omega)
  rw [Nat.mul_add, Nat.mul_two] at z
  unfold wt at h
  omega

private theorem distinguish {U : ℕ} {m n : Bag} (hm : Thin U m) (hn : Thin U n)
    {r : ℚ} (hr : r < 0) (k : ℕ)
    (eq : eval r ((code U m).coeff k) = eval r ((code U n).coeff k)) :
    (code U m).coeff k = (code U n).coeff k := by
  have hr0 := ne_of_lt hr
  rcases coeff_cases hm k with em|⟨p,hp,hk,em⟩ <;>
    rcases coeff_cases hn k with en|⟨q,hq,hl,en⟩ <;> rw [em,en] at eq ⊢
  · have b : (0:ℚ) < n.count q := by exact_mod_cast Multiset.count_pos.mpr hq
    simp only [eval_zero,eval_mul,eval_C,eval_pow,eval_X] at eq
    exact (mul_ne_zero (ne_of_gt b) (pow_ne_zero _ hr0) eq.symm).elim
  · have a : (0:ℚ) < m.count p := by exact_mod_cast Multiset.count_pos.mpr hp
    simp only [eval_zero,eval_mul,eval_C,eval_pow,eval_X] at eq
    exact (mul_ne_zero (ne_of_gt a) (pow_ne_zero _ hr0) eq).elim
  · have a : (0:ℚ) < m.count p := by exact_mod_cast Multiset.count_pos.mpr hp
    have b : (0:ℚ) < n.count q := by exact_mod_cast Multiset.count_pos.mpr hq
    simp only [eval_mul, eval_C, eval_pow, eval_X] at eq
    rcases lt_trichotomy p.1 q.1 with l|l|l
    · rw [step (hm.valid p hp) (hn.valid q hq) (hk.trans hl.symm) (hn.low q hq) l,
        pow_succ, mul_comm (r ^ p.1), ← mul_assoc] at eq
      have w := mul_right_cancel₀ (pow_ne_zero _ hr0) eq
      exact (ne_of_gt (lt_trans (mul_neg_of_pos_of_neg b hr) a) w).elim
    · rw [l] at eq ⊢
      rw [mul_right_cancel₀ (pow_ne_zero _ hr0) eq]
    · rw [step (hn.valid q hq) (hm.valid p hp) (hl.trans hk.symm) (hm.low p hp) l,
        pow_succ, mul_comm (r ^ q.1), ← mul_assoc] at eq
      have w := mul_right_cancel₀ (pow_ne_zero _ hr0) eq
      exact (ne_of_lt (lt_trans (mul_neg_of_pos_of_neg a hr) b) w).elim

private def valAt (r : ℚ) (f : R) := eval r f.trailingCoeff

private theorem val_mul (r : ℚ) (f g : R) :
    valAt r (f*g) = valAt r f * valAt r g := by
  rw [valAt, trailingCoeff_mul, eval_mul]
  rfl

private theorem diff_ne {U : ℕ} {m n : Bag} (hm : Thin U m) (hn : Thin U n)
    {r : ℚ} (hr : r < 0) (h : m ≠ n) : valAt r (code U m - code U n) ≠ 0 := by
  intro e
  let k := (code U m - code U n).natTrailingDegree
  change eval r ((code U m - code U n).coeff k) = 0 at e
  rw [coeff_sub, eval_sub, sub_eq_zero] at e
  have he : (code U m - code U n).coeff k = 0 := by
    rw [coeff_sub, sub_eq_zero]
    exact distinguish hm hn hr k e
  exact h (code_inj hm.valid hn.valid (sub_eq_zero.mp (coeff_natTrailingDegree_eq_zero.mp he)))

private theorem root {U : ℕ} {m : Bag} (th : Thin U m) (hh : (1,U) ∈ m) :
    ∃ r : ℚ, r < 0 ∧ valAt r (1 + code U m) = 0 := by
  have a : (0:ℚ) < m.count (1,U) := by exact_mod_cast Multiset.count_pos.mpr hh
  have ew : wt U (1,U) = 0 := by simp [wt]
  have e := coeff_single (m := m) (fun q hq w => th.unique q hq (1,U) hh (w.trans ew.symm)) ew
  have ne : ((1 : R) + code U m).coeff 0 ≠ 0 := by
    intro h
    have b := congrArg (fun t : Polynomial ℚ => eval 0 t) h
    simp [e] at b
  refine ⟨-((m.count (1,U) : ℚ)⁻¹), neg_neg_of_pos (inv_pos.mpr a), ?_⟩
  rw [valAt,trailingCoeff_eq_coeff_zero ne]
  simp [e, ne_of_gt a]

/-- A polynomial congruent to a polynomial whose trailing coefficient survives at r. -/
private def Survives (r : ℚ) (g f : R) := ∃ t : R, valAt r (f + g*t) ≠ 0

private theorem Survives.mul {r : ℚ} {g a b : R} (ha : Survives r g a)
    (hb : Survives r g b) : Survives r g (a*b) := by
  obtain ⟨x,hx⟩ := ha
  obtain ⟨y,hy⟩ := hb
  refine ⟨a*y + x*b + g*x*y, ?_⟩
  rw [show a*b + g*(a*y + x*b + g*x*y) = (a+g*x)*(b+g*y) by ring, val_mul]
  exact mul_ne_zero hx hy

private theorem no_survival {r : ℚ} {g a : R} (hz : valAt r g = 0)
    (hd : g ∣ a) : ¬Survives r g a := by
  obtain ⟨b,rfl⟩ := hd
  rintro ⟨x,hx⟩
  rw [← mul_add,val_mul,hz,zero_mul] at hx
  exact hx rfl

section Orders
variable {α β : Type*} [PartialOrder α] [PartialOrder β]

/-- Cross-relations. The true case puts all of s below all of t. -/
def Sep (b : Bool) (s t : Finset α) : Prop :=
  ∀ x ∈ s, ∀ y ∈ t, (x ≤ y ↔ b = true) ∧ ¬ y ≤ x

/-- The induced order on s is built by the two series-parallel operations. -/
inductive SP : Finset α → Prop
  | one (x : α) : SP {x}
  | par {s t : Finset α} : SP s → SP t → Sep false s t → SP (s ∪ t)
  | ser {s t : Finset α} : SP s → SP t → Sep true s t → SP (s ∪ t)

def anti (a : Finset α) : Prop := ∀ x ∈ a, ∀ y ∈ a, x ≤ y → x = y

def convex (s a : Finset α) : Prop :=
  ∀ x ∈ a, ∀ y ∈ a, ∀ z ∈ s, x ≤ z → z ≤ y → z ∈ a

def mins (a : Finset α) := a.filter (fun x => ∀ y ∈ a, y ≤ x → y = x)
def maxs (a : Finset α) := a.filter (fun x => ∀ y ∈ a, x ≤ y → x = y)
def down (s a : Finset α) := s.filter (fun x => ∃ y ∈ a, x ≤ y)
def up (s a : Finset α) := s.filter (fun x => ∃ y ∈ a, y ≤ x)
def expPair (s a : Finset α) : Pair := ((down s a).card,(up s a).card)

/-- Coefficient multiset of the w-constant part of Definition 2.1 after substitution.
The two unmarked formal variables have exponents given by the displayed pair. -/
def phiZero (s : Finset α) : Bag :=
  (s.powerset.filter (fun a => convex s a ∧ a.card - (mins a).card = 0)).val.map
    (fun a => ((down s (maxs a)).card, (up s (mins a)).card))

def ac (s : Finset α) := s.powerset.filter anti
def acPlus (s : Finset α) := (ac s).filter Finset.Nonempty
def hist (s : Finset α) : Bag := (ac s).val.map (expPair s)
private def tab (s : Finset α) : Bag := (acPlus s).val.map (expPair s)

variable {s t a d : Finset α} {b : Bool}

private theorem min_of_anti (h : anti a) : mins a = a :=
  filter_true_of_mem fun x hx y hy hyx => h y hy x hx hyx

private theorem max_of_anti (h : anti a) : maxs a = a :=
  filter_true_of_mem fun x hx y hy hxy => h x hx y hy hxy

theorem projection (s : Finset α) : phiZero s = hist s := by
  have h : s.powerset.filter (fun a => convex s a ∧ a.card - (mins a).card = 0) = ac s := by
    ext a
    simp only [ac,mem_filter]
    apply and_congr_right
    intro _
    constructor
    · rintro ⟨_,hc⟩ x hx y hy hxy
      have e : mins a = a := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
      have : y ∈ mins a := e.symm ▸ hy
      exact (mem_filter.mp this).2 x hx hxy
    · intro ha
      refine ⟨?_,by simp [min_of_anti ha]⟩
      intro x hx y hy z _ hxz hzy
      have he := ha x hx y hy (hxz.trans hzy)
      have ez : x = z := le_antisymm hxz (hzy.trans_eq he.symm)
      exact ez ▸ hx
  unfold phiZero hist
  rw [h]
  apply Multiset.map_congr rfl
  intro a ha
  have aa : anti a := (mem_filter.mp (show a ∈ ac s from ha)).2
  rw [max_of_anti aa, min_of_anti aa]
  rfl

@[simp] private theorem mem_ac : a ∈ ac s ↔ a ⊆ s ∧ anti a := by
  simp [ac]
@[simp] private theorem mem_plus : a ∈ acPlus s ↔ (a ⊆ s ∧ anti a) ∧ a.Nonempty := by
  simp [acPlus]
private theorem mem_tab {p : Pair} :
    p ∈ tab s ↔ ∃ a ∈ acPlus s, expPair s a = p := by
  simp [tab]
private theorem hist_eq (s : Finset α) : hist s = 0 ::ₘ tab s := by
  have e : ac s = insert ∅ (acPlus s) := by
    ext a
    by_cases h : a = ∅
    · subst a
      simp [anti]
    · simp [h, nonempty_iff_ne_empty]
  have he : ∅ ∉ acPlus s := by simp
  unfold hist tab
  rw [e, insert_val_of_notMem he, Multiset.map_cons]
  simp [expPair,down,up]

private theorem Sep.disj (h : Sep b s t) : Disjoint s t :=
  disjoint_left.mpr fun x hx hy => (h x hx x hy).2 le_rfl

private theorem Sep.rev (h : Sep false s t) : Sep false t s := by
  intro x hx y hy
  have e := h y hy x hx
  exact ⟨iff_of_false e.2 (by decide), fun h' => Bool.false_ne_true (e.1.mp h')⟩

private theorem Sep.restrict (h : Sep b s t) (l : a ⊆ s) (r : d ⊆ t) : Sep b a d :=
  fun x hx y hy => h x (l hx) y (r hy)

private theorem Sep.right (h : Sep b s t) (g : Sep b s d) : Sep b s (t ∪ d) := by
  intro x hx y hy
  exact (mem_union.mp hy).elim (h x hx y) (g x hx y)

private theorem Sep.left (h : Sep b s d) (g : Sep b t d) : Sep b (s ∪ t) d := by
  intro x hx
  exact (mem_union.mp hx).elim (h x) (g x)

private theorem SP.ne (h : SP s) : s.Nonempty := by
  induction h with
  | one => exact singleton_nonempty _
  | par _ _ _ ih _ | ser _ _ _ ih _ => exact ih.mono subset_union_left

private theorem SP.pos (h : SP s) : 0 < s.card := card_pos.mpr h.ne

private theorem bounds {p : Pair} (h : p ∈ tab s) :
    0 < p.1 ∧ 0 < p.2 ∧ p.1 ≤ s.card ∧ p.2 ≤ s.card := by
  obtain ⟨a,ha,rfl⟩ := mem_tab.mp h
  obtain ⟨⟨hs,_⟩,x,hx⟩ := mem_plus.mp ha
  exact ⟨card_pos.mpr ⟨x,mem_filter.mpr ⟨hs hx,x,hx,le_rfl⟩⟩,
    card_pos.mpr ⟨x,mem_filter.mpr ⟨hs hx,x,hx,le_rfl⟩⟩,
    card_le_card (filter_subset _ _),card_le_card (filter_subset _ _)⟩

private theorem corner (hs : s.Nonempty) : ∃ p ∈ tab s, p.1 = s.card := by
  let a := s.filter (Maximal (· ∈ s))
  have hd : down s a = s := by
    apply filter_true_of_mem
    intro x hx
    obtain ⟨y,hxy,hy⟩ := s.exists_le_maximal hx
    exact ⟨y,mem_filter.mpr ⟨hy.1,hy⟩,hxy⟩
  obtain ⟨x,hx⟩ := s.exists_maximal hs
  refine ⟨expPair s a,mem_tab.mpr ⟨a,mem_plus.mpr ⟨⟨filter_subset _ _,?_⟩,
    ⟨x,mem_filter.mpr ⟨hx.1,hx⟩⟩⟩,rfl⟩, congrArg Finset.card hd⟩
  intro i hi j hj hij
  exact le_antisymm hij ((mem_filter.mp hi).2.2 (mem_filter.mp hj).1 hij)

private theorem endpts (hs : s.Nonempty) :
    (∃ p ∈ tab s, p.1 = 1) ∧ (∃ p ∈ tab s, p.2 = 1) := by
  have unit : ∀ x ∈ s, expPair s {x} ∈ tab s := by
    intro x hx
    exact mem_tab.mpr ⟨{x},mem_plus.mpr ⟨⟨singleton_subset_iff.mpr hx,by simp [anti]⟩,
      singleton_nonempty x⟩,rfl⟩
  constructor
  · obtain ⟨x,hx⟩ := s.exists_minimal hs
    refine ⟨_,unit x hx.1,card_eq_one.mpr ⟨x,?_⟩⟩
    ext y
    simp only [down,mem_filter,mem_singleton,exists_eq_left]
    exact ⟨fun h => le_antisymm h.2 (hx.2 h.1 h.2), by rintro rfl; exact ⟨hx.1,le_rfl⟩⟩
  · obtain ⟨x,hx⟩ := s.exists_maximal hs
    refine ⟨_,unit x hx.1,card_eq_one.mpr ⟨x,?_⟩⟩
    ext y
    simp only [up,mem_filter,mem_singleton,exists_eq_left]
    exact ⟨fun h => le_antisymm (hx.2 h.1 h.2) h.2, by rintro rfl; exact ⟨hx.1,le_rfl⟩⟩

private theorem mono_anti (ha : anti a) (h : d ⊆ a) : anti d :=
  fun x hx y hy => ha x (h hx) y (h hy)

private theorem par_exp (h : Sep false s t) (hs : a ⊆ s) (ht : d ⊆ t) :
    expPair (s ∪ t) (a ∪ d) = expPair s a + expPair t d := by
  have hd : down (s ∪ t) (a ∪ d) = down s a ∪ down t d := by
    ext x
    simp only [down,mem_filter,mem_union]
    unfold Sep at h
    rw [Finset.subset_iff] at hs ht
    grind
  have hu : up (s ∪ t) (a ∪ d) = up s a ∪ up t d := by
    ext x
    simp only [up,mem_filter,mem_union]
    unfold Sep at h
    rw [Finset.subset_iff] at hs ht
    grind
  have dd : Disjoint (down s a) (down t d) :=
    h.disj.mono (filter_subset _ _) (filter_subset _ _)
  have du : Disjoint (up s a) (up t d) :=
    h.disj.mono (filter_subset _ _) (filter_subset _ _)
  unfold expPair
  rw [hd,hu,card_union_of_disjoint dd,card_union_of_disjoint du]
  rfl

private theorem bagSum {ι : Type*} (f : ι → Pair) (S : Finset ι) :
    S.val.map f = ∑ i ∈ S, ({f i} : Bag) := by
  rw [sum_eq_multiset_sum, ← Multiset.sum_map_singleton (S.val.map f)]
  simp

private theorem times_map {ι κ : Type*} (f : ι → Pair) (g : κ → Pair)
    (S : Multiset ι) (T : Multiset κ) :
    times (S.map f) (T.map g) = (S ×ˢ T).map (fun z => f z.1 + g z.2) := by
  induction S using Multiset.induction_on with
  | empty => simp [times]
  | @cons a S ih =>
    simp only [times, Multiset.map_cons, Multiset.cons_product, Multiset.map_add,
      Multiset.map_map, Function.comp_def] at ih ⊢
    rw [ih]

private theorem par_hist (h : Sep false s t) :
    hist (s ∪ t) = times (hist s) (hist t) := by
  unfold hist
  rw [times_map, ← product_val, bagSum, bagSum]
  symm
  apply sum_bij' (fun z _ => z.1 ∪ z.2) (fun z _ => (z ∩ s,z ∩ t))
  · rintro ⟨u,v⟩ hz
    obtain ⟨⟨hu,au⟩,hv,av⟩ := (mem_product.trans (and_congr mem_ac mem_ac)).mp hz
    refine mem_ac.mpr ⟨union_subset_union hu hv,?_⟩
    have e := h.restrict hu hv
    unfold Sep at e
    simp only [anti, mem_union] at au av ⊢
    grind
  · intro z hz
    have az := (mem_ac.mp hz).2
    exact mem_product.mpr ⟨mem_ac.mpr ⟨inter_subset_right,mono_anti az inter_subset_left⟩,
      mem_ac.mpr ⟨inter_subset_right,mono_anti az inter_subset_left⟩⟩
  · rintro ⟨u,v⟩ hz
    have hu : u ⊆ s := (mem_ac.mp (mem_product.mp hz).1).1
    have hv : v ⊆ t := (mem_ac.mp (mem_product.mp hz).2).1
    have he := disjoint_left.mp h.disj
    rw [Finset.subset_iff] at hu hv
    apply Prod.ext <;> ext x <;> simp only [mem_inter,mem_union] <;> grind
  · intro z hz
    have hu := (mem_ac.mp hz).1
    rw [← inter_union_distrib_left, inter_eq_left.mpr hu]
  · intro z hz
    rw [par_exp h (mem_ac.mp (mem_product.mp hz).1).1 (mem_ac.mp (mem_product.mp hz).2).1]

private def liftL (n : ℕ) (p : Pair) : Pair := (p.1,p.2+n)
private def liftR (n : ℕ) (p : Pair) : Pair := (p.1+n,p.2)

private theorem ser_tab (h : Sep true s t) :
    tab (s ∪ t) = (tab s).map (liftL t.card) + (tab t).map (liftR s.card) := by
  have dis : Disjoint (acPlus s) (acPlus t) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨⟨xs,_⟩,i,hi⟩ := mem_plus.mp hx
    exact disjoint_left.mp h.disj (xs hi) ((mem_plus.mp hy).1.1 hi)
  have ea : acPlus (s ∪ t) = acPlus s ∪ acPlus t := by
    ext z
    simp only [mem_plus,mem_union]
    constructor
    · rintro ⟨⟨hz,az⟩,ne⟩
      by_cases hs : z ⊆ s
      · exact .inl ⟨⟨hs,az⟩,ne⟩
      obtain ⟨y,hy,hn⟩ := not_subset.mp hs
      have ht := (mem_union.mp (hz hy)).resolve_left hn
      refine .inr ⟨⟨?_,az⟩,ne⟩
      intro x hx
      refine (mem_union.mp (hz hx)).resolve_left fun hxs => ?_
      exact hn ((az x hx y hy ((h x hxs y ht).1.mpr rfl)) ▸ hxs)
    · rintro (⟨⟨hz,haz⟩,hne⟩|⟨⟨hz,haz⟩,hne⟩)
      · exact ⟨⟨hz.trans subset_union_left,haz⟩,hne⟩
      · exact ⟨⟨hz.trans subset_union_right,haz⟩,hne⟩
  unfold tab
  rw [ea, show (acPlus s ∪ acPlus t).val = (acPlus s).val + (acPlus t).val by
    rw [← disjUnion_eq_union _ _ dis]; rfl, Multiset.map_add, Multiset.map_map, Multiset.map_map]
  congr 1
  · apply Multiset.map_congr rfl
    intro z hz
    obtain ⟨⟨hs,_⟩,x,hx⟩ := mem_plus.mp (show z ∈ acPlus s from hz)
    have d : down t z = ∅ := filter_false_of_mem fun y hy ⟨i,hi,he⟩ => (h i (hs hi) y hy).2 he
    have u : up t z = t := filter_true_of_mem fun y hy => ⟨x,hx,(h x (hs hx) y hy).1.mpr rfl⟩
    have dd : Disjoint (up s z) t := h.disj.mono_left (filter_subset _ _)
    unfold expPair
    rw [show down (s ∪ t) z = down s z ∪ down t z from filter_union _ _ _,
      show up (s ∪ t) z = up s z ∪ up t z from filter_union _ _ _]
    rw [d,u,union_empty,card_union_of_disjoint dd]
    rfl
  · apply Multiset.map_congr rfl
    intro z hz
    obtain ⟨⟨ht,_⟩,x,hx⟩ := mem_plus.mp (show z ∈ acPlus t from hz)
    have d : down s z = s := filter_true_of_mem fun y hy => ⟨x,hx,(h y hy x (ht hx)).1.mpr rfl⟩
    have u : up s z = ∅ := filter_false_of_mem fun y hy ⟨i,hi,he⟩ => (h y hy i (ht hi)).2 he
    have dd : Disjoint s (down t z) := h.disj.mono_right (filter_subset _ _)
    unfold expPair
    rw [show down (s ∪ t) z = down s z ∪ down t z from filter_union _ _ _,
      show up (s ∪ t) z = up s z ∪ up t z from filter_union _ _ _]
    rw [d,u,empty_union,card_union_of_disjoint dd, Nat.add_comm]
    rfl

private theorem tab_eq {v : Finset β} (h : hist s = hist v) : tab s = tab v := by
  rw [hist_eq,hist_eq] at h
  exact (Multiset.cons_inj_right _).mp h

private theorem sizes {v : Finset β} (hs : SP s) (hv : SP v) (e : tab s = tab v) :
    s.card = v.card := by
  obtain ⟨p,hp,ep⟩ := corner hs.ne
  obtain ⟨q,hq,eq⟩ := corner hv.ne
  have bp := bounds (show p ∈ tab v by rw [← e]; exact hp)
  have bq := bounds (show q ∈ tab s by rw [e]; exact hq)
  omega

private theorem mem_par {p : Pair} (h : Sep false s t) (hp : p ∈ tab s) :
    p ∈ tab (s ∪ t) := by
  have w : p ∈ hist (s ∪ t) := by
    rw [par_hist h, hist_eq,hist_eq]
    exact mem_times.mpr ⟨p, Multiset.mem_cons_of_mem hp, 0, Multiset.mem_cons_self .., add_zero _⟩
  rw [hist_eq,Multiset.mem_cons] at w
  exact w.resolve_left (fun e => by subst p; exact (Nat.lt_irrefl 0) (bounds hp).1)

private theorem mem_ser {p : Pair} (h : Sep true s t) :
    p ∈ tab (s ∪ t) ↔
      (∃ q ∈ tab s, liftL t.card q = p) ∨ (∃ q ∈ tab t, liftR s.card q = p) := by
  rw [ser_tab h, Multiset.mem_add, Multiset.mem_map, Multiset.mem_map]

private def Gap (s : Finset α) (a b : ℕ) :=
  ∀ p ∈ tab s, a < p.1 ∨ b < p.2

private theorem gap_ser (h : Sep true s t) : Gap (s ∪ t) s.card t.card := by
  intro p hp
  rcases (mem_ser h).mp hp with ⟨q,hq,rfl⟩ | ⟨q,hq,rfl⟩ <;>
    have := bounds hq <;> simp only [liftL,liftR] <;> omega

private theorem small_gap (hs : SP s) (h : Sep false s t) {i j : ℕ}
    (hi : 0 < i) (hj : 0 < j) (g : Gap (s ∪ t) i j) : s.card > max i j := by
  obtain ⟨⟨p,hp,ep⟩,q,hq,eq⟩ := endpts hs.ne
  have gp := g _ (mem_par h hp)
  have gq := g _ (mem_par h hq)
  have bp := bounds hp
  have bq := bounds hq
  omega

private theorem cut (hs : SP s) {i j : ℕ} (hi : 0 < i) (hj : 0 < j)
    (sum : s.card = i+j) (g : Gap s i j) :
    ∃ l r, SP l ∧ SP r ∧ Sep true l r ∧ s = l ∪ r ∧ l.card = i ∧ r.card = j := by
  induction hs generalizing i j with
  | one x => rw [card_singleton] at sum; omega
  | @par s t hs ht h _ _ =>
    have bs := small_gap hs h hi hj g
    have bt := small_gap ht h.rev hi hj (by rw [union_comm]; exact g)
    rw [card_union_of_disjoint h.disj] at sum
    omega
  | @ser s t hs ht h is it =>
    rw [card_union_of_disjoint h.disj] at sum
    rcases lt_trichotomy i s.card with l|l|l
    · have gl : Gap s i (s.card-i) := by
        intro p hp
        have z := g _ ((mem_ser h).mpr (.inl ⟨p,hp,rfl⟩))
        simp only [liftL] at z
        omega
      obtain ⟨u,v,hu,hv,e,rfl,eu,ev⟩ := is hi (by omega) (by omega) gl
      have f := h.restrict subset_union_right (Subset.refl _)
      refine ⟨u,v ∪ t,hu,.ser hv ht f,e.right (h.restrict subset_union_left (Subset.refl _)),
        union_assoc _ _ _,eu,?_⟩
      rw [card_union_of_disjoint f.disj]
      rw [card_union_of_disjoint e.disj] at sum
      omega
    · exact ⟨s,t,hs,ht,h,rfl,l.symm,by omega⟩
    · have gr : Gap t (i-s.card) j := by
        intro p hp
        have z := g _ ((mem_ser h).mpr (.inr ⟨p,hp,rfl⟩))
        simp only [liftR] at z
        omega
      obtain ⟨u,v,hu,hv,e,rfl,eu,ev⟩ := it (by omega) hj (by omega) gr
      have f := h.restrict (Subset.refl _) subset_union_left
      exact ⟨s ∪ u,v,.ser hs hu f,hv,(h.restrict (Subset.refl _) subset_union_right).left e,
        (union_assoc _ _ _).symm,by rw [card_union_of_disjoint f.disj]; omega,ev⟩

private theorem recover {u v : Finset β} (h : Sep true s t) (g : Sep true u v)
    (a : s.card = u.card) (b : t.card = v.card)
    (e : tab (s ∪ t) = tab (u ∪ v)) : tab s = tab u ∧ tab t = tab v := by
  have ll (n : ℕ) : Function.Injective (liftL n) := by
    rintro ⟨i,j⟩ ⟨k,l⟩
    simp [liftL]
  have rr (n : ℕ) : Function.Injective (liftR n) := by
    rintro ⟨i,j⟩ ⟨k,l⟩
    simp [liftR]
  rw [ser_tab h,ser_tab g,← a,← b] at e
  have leftEq : (tab s).map (liftL t.card) = (tab u).map (liftL t.card) := by
    have z := congrArg (Multiset.filter (fun p : Pair => p.1 ≤ s.card)) e
    simp only [Multiset.filter_add, Multiset.filter_map] at z
    have ls : (tab s).filter ((fun p : Pair => p.1 ≤ s.card) ∘ liftL t.card) = tab s :=
      Multiset.filter_eq_self.mpr fun _ hx => (bounds hx).2.2.1
    have lu : (tab u).filter ((fun p : Pair => p.1 ≤ s.card) ∘ liftL t.card) = tab u :=
      Multiset.filter_eq_self.mpr fun _ hx => (bounds hx).2.2.1.trans_eq a.symm
    have rt : (tab t).filter ((fun p : Pair => p.1 ≤ s.card) ∘ liftR s.card) = 0 :=
      Multiset.filter_eq_nil.mpr fun p hx => by
        have := bounds hx; simp only [Function.comp_apply,liftR]; omega
    have rv : (tab v).filter ((fun p : Pair => p.1 ≤ s.card) ∘ liftR s.card) = 0 :=
      Multiset.filter_eq_nil.mpr fun p hx => by
        have := bounds hx; simp only [Function.comp_apply,liftR]; omega
    simpa only [ls,lu,rt,rv,Multiset.map_zero,add_zero] using z
  rw [leftEq] at e
  exact ⟨Multiset.map_injective (ll _) leftEq,Multiset.map_injective (rr _) (add_left_cancel e)⟩

private def rotate (b : Bool) (p : Pair) : Pair := if b then p.swap else p
private def orient (b : Bool) (s : Finset α) := (tab s).map (rotate b)
private def Boundary (U : ℕ) (s : Finset α) :=
  ∀ p ∈ tab s, (p.1 = 1 → p.2 ≤ U) ∧ (p.2 = 1 → p.1 ≤ U)

private theorem rotate_inj (b : Bool) : Function.Injective (rotate b) := by
  cases b <;> rintro ⟨i,j⟩ ⟨k,l⟩ <;> simp [rotate,and_comm]

private theorem op_mem {p : Pair} :
    p ∈ orient b s ↔ ∃ q ∈ tab s, rotate b q = p :=
  Multiset.mem_map

private theorem op_bounds {p : Pair} (h : p ∈ orient b s) :
    0 < p.1 ∧ 0 < p.2 ∧ p.1 ≤ s.card ∧ p.2 ≤ s.card := by
  obtain ⟨q,hq,rfl⟩ := op_mem.mp h
  have := bounds hq
  cases b <;> simp only [rotate,Bool.false_eq_true,↓reduceIte,Prod.fst_swap,Prod.snd_swap] <;> omega

private theorem op_edge {p : Pair} {U : ℕ} (h : p ∈ orient b s) (e : Boundary U s)
    (a : p.1 = 1) : p.2 ≤ U := by
  obtain ⟨q,hq,rfl⟩ := op_mem.mp h
  cases b
  · exact (e _ hq).1 a
  · exact (e _ hq).2 a

private theorem choose_boundary (h : SP s) :
    ∃ U b, 0 < U ∧ Boundary U s ∧ (1,U) ∈ orient b s := by
  let K := (tab s).toFinset.filter (fun p => p.1 = 1 ∨ p.2 = 1)
  obtain ⟨q,hq,eq⟩ := (endpts h.ne).1
  have hk : K.Nonempty := ⟨q,mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hq,.inl eq⟩⟩
  obtain ⟨p,hp,hmax⟩ := K.exists_max_image (fun p => max p.1 p.2) hk
  obtain ⟨ht,ep⟩ := mem_filter.mp hp
  have ht' := Multiset.mem_toFinset.mp ht
  have bp := bounds ht'
  have edge : Boundary (max p.1 p.2) s := by
    intro z hz
    have le : z.1 = 1 ∨ z.2 = 1 → max z.1 z.2 ≤ max p.1 p.2 :=
      fun e => hmax z (mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hz,e⟩)
    exact ⟨fun e => (le_max_right _ _).trans (le (.inl e)),
      fun e => (le_max_left _ _).trans (le (.inr e))⟩
  rcases ep with e|e
  · exact ⟨_,false,by omega,edge,op_mem.mpr ⟨p,ht',by apply Prod.ext <;> simp [rotate] <;> omega⟩⟩
  · exact ⟨_,true,by omega,edge,op_mem.mpr ⟨p,ht',by apply Prod.ext <;> simp [rotate] <;> omega⟩⟩

private theorem Boundary.sub {U : ℕ} (e : Boundary U (s ∪ t)) (h : Sep false s t) :
    Boundary U s ∧ Boundary U t := by
  refine ⟨fun p hp => e _ (mem_par h hp),fun p hp => e _ ?_⟩
  rw [union_comm]
  exact mem_par h.rev hp

private theorem orient_par (h : Sep false s t) (b : Bool) :
    (0 ::ₘ orient b (s ∪ t)) = times (0 ::ₘ orient b s) (0 ::ₘ orient b t) := by
  have z (u : Finset α) : 0 ::ₘ orient b u = (hist u).map (rotate b) := by
    rw [hist_eq,Multiset.map_cons]
    have e : rotate b 0 = 0 := by cases b <;> rfl
    rw [e]; rfl
  rw [z,z,z,par_hist h,times_map]
  unfold times
  rw [Multiset.map_map]
  apply Multiset.map_congr rfl
  rintro ⟨⟨i,j⟩,⟨k,l⟩⟩ _
  cases b <;> rfl

private inductive Block : Finset α → Prop
  | single (x : α) : Block {x}
  | join {u v : Finset α} : SP u → SP v → Sep true u v → Block (u ∪ v)

private theorem Block.sp (h : Block s) : SP s := by
  cases h with
  | single x => exact .one x
  | join a d v => exact .ser a d v

private theorem sides {U : ℕ} (hs : SP s) (ht : SP t) (h : Sep true s t)
    (e : Boundary U (s ∪ t)) : s.card < U ∧ t.card < U := by
  obtain ⟨p,hp,ep⟩ := (endpts hs.ne).1
  obtain ⟨q,hq,eq⟩ := (endpts ht.ne).2
  have a := (e _ ((mem_ser h).mpr (.inl ⟨p,hp,rfl⟩))).1 ep
  have d := (e _ ((mem_ser h).mpr (.inr ⟨q,hq,rfl⟩))).2 eq
  have bp := bounds hp
  have bq := bounds hq
  simp only [liftL,liftR] at a d
  omega

private theorem shape (h : Sep true s t) {p : Pair} (hp : p ∈ tab (s ∪ t)) :
    (p.1 ≤ s.card ∧ t.card < p.2) ∨ (s.card < p.1 ∧ p.2 ≤ t.card) := by
  rcases (mem_ser h).mp hp with ⟨q,hq,rfl⟩ | ⟨q,hq,rfl⟩ <;>
    have := bounds hq <;> simp only [liftL,liftR] <;> omega

private theorem structure_bound {U : ℕ} (hu : 0 < U) (hs : Block s) (e : Boundary U s) (b : Bool) :
    s.card < 2*U ∧ ∀ p ∈ orient b s, ∀ q ∈ orient b s, p.1 < q.1 → q.2 < p.2+U := by
  cases hs with
  | single x =>
    rw [card_singleton]
    refine ⟨by omega,?_⟩
    intro p hp q hq _
    have vp := op_bounds hp
    have vq := op_bounds hq
    rw [card_singleton] at vp vq
    omega
  | @join s t hs ht h =>
    have sz := sides hs ht h e
    have n := card_union_of_disjoint h.disj
    refine ⟨by omega,?_⟩
    intro p hp q hq
    obtain ⟨x,hx,rfl⟩ := op_mem.mp hp
    obtain ⟨y,hy,rfl⟩ := op_mem.mp hq
    have xp := shape h hx
    have yp := shape h hy
    have xb := bounds hx
    have yb := bounds hy
    cases b <;> simp [rotate] <;> omega

private theorem block_thin {U : ℕ} (hu : 0 < U) (hs : Block s) (e : Boundary U s) (b : Bool) :
    Thin U (orient b s) := by
  obtain ⟨sz,lt⟩ := structure_bound hu hs e b
  have v : Valid U (orient b s) := by
    intro p hp
    have bp := op_bounds hp
    by_cases k : p.1 = 1
    · simpa only [k,mul_one] using op_edge hp e k
    · have w := Nat.mul_le_mul_left U (show 2 ≤ p.1 by omega)
      rw [Nat.mul_two] at w
      omega
  refine ⟨v,fun p hp => (op_bounds hp).2.2.2.trans_lt sz,fun p hp => (op_bounds hp).1,?_⟩
  intro p hp q hq w
  have pv := v p hp
  have qv := v q hq
  rcases lt_trichotomy p.1 q.1 with l|l|l
  · exact (not_lt.mpr (gap pv qv w l) (lt p hp q hq l)).elim
  · apply Prod.ext l
    unfold wt at w
    rw [l] at pv w
    omega
  · exact (not_lt.mpr (gap qv pv w.symm l) (lt q hq p hp l)).elim

private def Small (s : Finset α) := s = ∅ ∨ SP s
private theorem Small.add (h : Sep false s t) (hs : Small s) (ht : SP t) :
    Small (s ∪ t) := by
  rcases hs with rfl|hs
  · rw [empty_union]; exact .inr ht
  · exact .inr (.par hs ht h)

private theorem validSP {U : ℕ} (hu : 0 < U) (hs : Small s) (e : Boundary U s) (b : Bool) :
    Valid U (0 ::ₘ orient b s) := by
  have atom (z : Finset α) (hz : Block z) (he : Boundary U z) :
      Valid U (0 ::ₘ orient b z) := by
    intro p hp
    rcases Multiset.mem_cons.mp hp with rfl|h
    · exact Nat.zero_le _
    · exact (block_thin hu hz he b).valid p h
  rcases hs with rfl|hs
  · intro p hp
    rcases Multiset.mem_cons.mp hp with rfl|h
    · exact Nat.zero_le _
    · have := op_bounds h; rw [card_empty] at this; omega
  induction hs with
  | one x => exact atom _ (.single _) e
  | ser a d h _ _ => exact atom _ (.join a d h) e
  | @par s t hs ht h is it =>
    rw [orient_par h]
    intro p hp
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_times.mp hp
    simp only [Prod.fst_add,Prod.snd_add,Nat.mul_add]
    exact Nat.add_le_add (is (e.sub h).1 x hx) (it (e.sub h).2 y hy)

private def poly (U : ℕ) (b : Bool) (s : Finset α) : R :=
  code U (0 ::ₘ orient b s)

private theorem poly_add (U : ℕ) (b : Bool) (s : Finset α) :
    poly U b s = 1 + code U (orient b s) := by
  simp [poly,code,term,wt]

private theorem poly_mul {U : ℕ} (hu : 0 < U) (b : Bool)
    (hs : Small s) (ht : Small t) (h : Sep false s t) (e : Boundary U (s ∪ t)) :
    poly U b (s ∪ t) = poly U b s * poly U b t := by
  unfold poly
  rw [orient_par h,code_times (validSP hu hs (e.sub h).1 b) (validSP hu ht (e.sub h).2 b)]

private theorem poly_ne {U : ℕ} (hu : 0 < U) (b : Bool)
    (hs : Small s) (e : Boundary U s) : poly U b s ≠ 0 := by
  intro z
  have w := code_count (validSP hu hs e b) 0 (Nat.zero_le _)
  unfold poly at z
  rw [z] at w
  have nz : (0 : ℚ) < (0 ::ₘ orient b s).count (0 : Pair) := by
    exact_mod_cast Multiset.count_pos.mpr (Multiset.mem_cons_self (s := orient b s) (0 : Pair))
  exact (ne_of_gt nz) (by simpa using w.symm)

private theorem poly_inj {U : ℕ} {v : Finset β} (hu : 0 < U) (b : Bool)
    (hs : Small s) (hv : Small v) (e : Boundary U s) (f : Boundary U v)
    (eq : poly U b s = poly U b v) : tab s = tab v :=
  Multiset.map_injective (rotate_inj b) ((Multiset.cons_inj_right _).mp
    (code_inj (validSP hu hs e b) (validSP hu hv f b) eq))

private theorem extract_block {U : ℕ} (P : Finset α → Prop)
    (split : ∀ {l r : Finset α}, SP l → SP r → Sep false l r →
      Boundary U (l ∪ r) → P (l ∪ r) → P l ∨ P r)
    (hs : SP s) (e : Boundary U s) (ps : P s) :
    ∃ a d, Block a ∧ Small d ∧ Sep false a d ∧ s = a ∪ d ∧ P a := by
  have atom (z : Finset α) (hz : Block z) (pz : P z) :
      ∃ a d, Block a ∧ Small d ∧ Sep false a d ∧ z = a ∪ d ∧ P a :=
    ⟨z,∅,hz,.inl rfl,by simp [Sep],(union_empty _).symm,pz⟩
  induction hs with
  | one _ => exact atom _ (.single _) ps
  | ser a d h _ _ => exact atom _ (.join a d h) ps
  | @par s t hs ht h is it =>
    rcases split hs ht h e ps with l|r
    · obtain ⟨a,d,ha,hd,y,rfl,pa⟩ := is (e.sub h).1 l
      have dt := h.restrict subset_union_right (Subset.refl _)
      exact ⟨a,d ∪ t,ha,hd.add dt ht,y.right (h.restrict subset_union_left (Subset.refl _)),
        union_assoc _ _ _,pa⟩
    · obtain ⟨a,d,ha,hd,y,rfl,pa⟩ := it (e.sub h).2 r
      have ds := h.rev.restrict subset_union_right (Subset.refl _)
      exact ⟨a,d ∪ s,ha,hd.add ds hs,y.right (h.rev.restrict subset_union_left (Subset.refl _)),
        (union_comm _ _).trans (union_assoc _ _ _),pa⟩

private theorem split_hit (b : Bool) (U : ℕ) (h : Sep false s t)
    (hit : (1,U) ∈ orient b (s ∪ t)) :
    (1,U) ∈ orient b s ∨ (1,U) ∈ orient b t := by
  have hm : (1,U) ∈ (0 ::ₘ orient b (s ∪ t)) := Multiset.mem_cons_of_mem hit
  rw [orient_par h] at hm
  obtain ⟨p,hp,q,hq,z⟩ := mem_times.mp hm
  rcases Multiset.mem_cons.mp hp with rfl|hp <;>
    rcases Multiset.mem_cons.mp hq with rfl|hq
  · exact (Nat.zero_ne_one (congrArg Prod.fst z)).elim
  · rw [zero_add] at z; exact .inr (z ▸ hq)
  · rw [add_zero] at z; exact .inl (z ▸ hp)
  · have bp := op_bounds hp
    have bq := op_bounds hq
    have f := congrArg Prod.fst z
    simp only [Prod.fst_add] at f
    omega

private theorem match_block {v : Finset β} (hs : SP s) (hv : SP v) (e : tab s = tab v) :
    ∃ a d c f, Block a ∧ Small d ∧ Sep false a d ∧ s = a ∪ d ∧
      Block c ∧ Small f ∧ Sep false c f ∧ v = c ∪ f ∧ tab a = tab c ∧ tab d = tab f := by
  obtain ⟨U,b,hu,es,hit⟩ := choose_boundary hs
  have ev : Boundary U v := by unfold Boundary; rw [← e]; exact es
  obtain ⟨a,d,ha,hd,h,rfl,pa⟩ := extract_block (fun l => (1,U) ∈ orient b l)
    (fun _ _ yy _ => split_hit b U yy) hs es hit
  have th := block_thin hu ha (es.sub h).1 b
  obtain ⟨r,hr,hz⟩ := root th pa
  rw [← poly_add] at hz
  have prod : poly U b v = poly U b a * poly U b d := by
    rw [← poly_mul hu b (.inr ha.sp) hd h es]
    unfold poly orient
    rw [e]
  have factor := no_survival hz (show poly U b a ∣ poly U b v from ⟨_,prod⟩)
  obtain ⟨c,f,hc,hf,g,rfl,pc⟩ := extract_block (fun l => ¬Survives r (poly U b a) (poly U b l))
    (U := U) (by
      intro l w hl hw hw' he hn
      by_contra! k
      apply hn
      rw [poly_mul hu b (.inr hl) (.inr hw) hw' he]
      exact k.1.mul k.2) hv ev factor
  have same : orient b c = orient b a := by
    by_contra neq
    apply pc
    refine ⟨-1,?_⟩
    rw [poly_add,poly_add,show (1:R) + code U (orient b c) +
        (1+code U (orient b a)) * -1 = code U (orient b c) - code U (orient b a) by ring]
    exact diff_ne (block_thin hu hc (ev.sub g).1 b) th hr neq
  have pc' : poly U b c = poly U b a := by unfold poly; rw [same]
  rw [poly_mul hu b (.inr hc.sp) hf g ev,pc'] at prod
  have rest := (mul_left_cancel₀ (poly_ne hu b (.inr ha.sp) (es.sub h).1) prod).symm
  exact ⟨a,d,c,f,ha,hd,h,rfl,hc,hf,g,rfl,Multiset.map_injective (rotate_inj b) same.symm,
    poly_inj hu b hd hf (es.sub h).2 (ev.sub g).2 rest⟩

/- Matching induced orders by a function whose values outside the carrier do not matter. -/
private def Match (s : Finset α) (u : Finset β) : Prop :=
  ∃ f : α → β, s.image f = u ∧ ∀ x ∈ s, ∀ y ∈ s, f x ≤ f y ↔ x ≤ y

private theorem glue {u v : Finset β} (h : Sep b s t) (k : Sep b u v)
    (l : Match s u) (r : Match t v) : Match (s ∪ t) (u ∪ v) := by
  obtain ⟨f,rfl,hf⟩ := l
  obtain ⟨g,rfl,hg⟩ := r
  let w (x : α) := if x ∈ s then f x else g x
  have ws : ∀ x ∈ s, w x = f x := fun x hx => if_pos hx
  have wt : ∀ x ∈ t, w x = g x :=
    fun x hx => if_neg (disjoint_left.mp h.disj.symm hx)
  refine ⟨w,?_,?_⟩
  · rw [image_union,image_congr ws,image_congr wt]
  · intro x hx y hy
    rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
    · rw [ws x hx,ws y hy]; exact hf x hx y hy
    · rw [ws x hx,wt y hy]
      exact (k _ (mem_image_of_mem f hx) _ (mem_image_of_mem g hy)).1.trans (h x hx y hy).1.symm
    · rw [wt x hx,ws y hy]
      exact iff_of_false (k _ (mem_image_of_mem f hy) _ (mem_image_of_mem g hx)).2
        (h y hy x hx).2
    · rw [wt x hx,wt y hy]; exact hg x hx y hy

private theorem tab_empty : tab (∅ : Finset α) = 0 := by
  have e : acPlus (∅ : Finset α) = ∅ := by ext; simp; grind
  simp [tab,e]

private theorem eq_empty (hs : Small s) (e : tab s = 0) : s = ∅ := by
  rcases hs with rfl|h
  · rfl
  obtain ⟨p,hp,_⟩ := corner h.ne
  rw [e] at hp
  exact (Multiset.notMem_zero p hp).elim

private theorem reconstruct [Nonempty β] {v : Finset β} (n : ℕ) (size : s.card = n)
    (hs : Small s) (hv : Small v) (e : tab s = tab v) : Match s v := by
  induction n using Nat.strong_induction_on generalizing s v with
  | h n ih =>
    rcases hs with rfl|hs
    · rw [tab_empty] at e
      obtain rfl := eq_empty hv e.symm
      exact ⟨fun _ => Classical.arbitrary β, by simp,by simp⟩
    rcases hv with rfl|hv
    · rw [tab_empty] at e
      have z := eq_empty (.inr hs) e
      exact (hs.ne.ne_empty z).elim
    obtain ⟨a,d,c,f,ha,hd,h,rfl,hc,hf,g,rfl,same,rest⟩ := match_block hs hv e
    rw [card_union_of_disjoint h.disj] at size
    have ap := ha.sp.pos
    refine glue h g ?_ (ih d.card (by omega) rfl hd hf rest)
    have sz := sizes ha.sp hc.sp same
    cases ha with
    | single x =>
      rw [card_singleton] at sz
      obtain ⟨y,rfl⟩ := card_eq_one.mp sz.symm
      exact ⟨fun _ => y,by simp,by simp⟩
    | @join l r hl hr sep =>
      have gap' : Gap c l.card r.card := by unfold Gap; rw [← same]; exact gap_ser sep
      rw [card_union_of_disjoint sep.disj] at size sz
      obtain ⟨u,w,hu,hw,cut',rfl,leq,req⟩ := cut hc.sp hl.pos hr.pos sz.symm gap'
      obtain ⟨leftEq,rightEq⟩ := recover sep cut' leq.symm req.symm same
      have pl := hl.pos
      have pr := hr.pos
      exact glue sep cut' (ih l.card (by omega) rfl (.inr hl) (.inr hu) leftEq)
        (ih r.card (by omega) rfl (.inr hr) (.inr hw) rightEq)

variable [Fintype α] [Fintype β]

private theorem iso_of_match (h : Match (univ : Finset α) (univ : Finset β)) :
    Nonempty (α ≃o β) := by
  obtain ⟨f,im,hf⟩ := h
  have le : ∀ x y, f x ≤ f y ↔ x ≤ y := fun x y => hf x (mem_univ _) y (mem_univ _)
  have inj : Function.Injective f := by
    intro x y e
    exact le_antisymm ((le x y).mp e.le) ((le y x).mp e.ge)
  have surj : Function.Surjective f := by
    intro y
    obtain ⟨x,_,hx⟩ := mem_image.mp (show y ∈ univ.image f by rw [im]; exact mem_univ y)
    exact ⟨x,hx⟩
  exact ⟨⟨Equiv.ofBijective f ⟨inj,surj⟩,fun {x y} => le x y⟩⟩

private theorem along {γ δ : Type*} [PartialOrder γ] [PartialOrder δ] [Fintype γ] [Fintype δ]
      (g : γ ≃o δ) (a : Finset γ) (h : a ∈ ac univ) : a.image g ∈ ac univ := by
    refine mem_ac.mpr ⟨subset_univ _,?_⟩
    intro x hx y hy hxy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact congrArg g ((mem_ac.mp h).2 i hi j hj (g.le_iff_le.mp hxy))

private theorem iso_hist (f : α ≃o β) :
    hist (univ : Finset α) = hist (univ : Finset β) := by
  unfold hist
  rw [bagSum,bagSum]
  refine sum_bij' (fun a _ => a.image f) (fun a _ => a.image f.symm)
    (along f) (along f.symm) ?_ ?_ ?_
  · intro a _
    simp [image_image,Function.comp_def]
  · intro a _
    simp [image_image,Function.comp_def]
  · intro a _
    have dn : (down univ a).image f = down univ (a.image f) := by
      ext y
      obtain ⟨x,rfl⟩ := f.surjective y
      simp [down]
    have up' : (up univ a).image f = up univ (a.image f) := by
      ext y
      obtain ⟨x,rfl⟩ := f.surjective y
      simp [up]
    unfold expPair
    rw [← dn,← up',card_image_of_injective _ f.injective,card_image_of_injective _ f.injective]

/-- The last specialization listed after George–Yeats Corollary 3.6 is complete
on finite series-parallel orders. Equality of coefficient multisets is equality
of formal two-variable polynomials, including the constant term. -/
theorem antichain_reconstruction (h : SP (univ : Finset α)) (k : SP (univ : Finset β)) :
    phiZero (univ : Finset α) = phiZero (univ : Finset β) ↔ Nonempty (α ≃o β) := by
  rw [projection,projection]
  constructor
  · intro eq
    obtain ⟨y,_⟩ := k.ne
    let _ : Nonempty β := ⟨y⟩
    exact iso_of_match (reconstruct _ rfl (.inr h) (.inr k) (tab_eq eq))
  · rintro ⟨f⟩
    exact iso_hist f

/-- Ordinary bivariate polynomial over the rationals, outer variable x, inner y. -/
def polynomialOf (m : Bag) : R := (m.map fun p => monomial p.1 (X ^ p.2)).sum

private theorem polynomial_count (m : Bag) (p : Pair) :
    ((polynomialOf m).coeff p.1).coeff p.2 = (m.count p : ℚ) := by
  induction m using Multiset.induction_on with
  | empty => simp [polynomialOf]
  | @cons q m ih =>
    rw [show polynomialOf (q ::ₘ m) =
      monomial q.1 (X ^ q.2) + polynomialOf m by simp [polynomialOf],coeff_add,coeff_add,ih]
    by_cases e : p = q
    · subst q
      simp [coeff_X_pow,add_comm]
    · by_cases h : q.1 = p.1
      · have k : p.2 ≠ q.2 := fun k => e (Prod.ext h.symm k)
        simp [coeff_X_pow,h,k,e]
      · simp [coeff_monomial,h,e]

private theorem polynomial_inj : Function.Injective polynomialOf := by
  intro m n e
  apply Multiset.ext.mpr
  intro p
  have z := polynomial_count m p
  rw [e,polynomial_count] at z
  exact_mod_cast z.symm

/-- Definition 2.1 after substituting (1/w,1,x,y,w) and collecting w powers.
Since mins a is a subset of a, the natural-number subtraction is exact. -/
def substituted (s : Finset α) : Polynomial R :=
  ∑ a ∈ s.powerset.filter (convex s),
    monomial (a.card - (mins a).card)
      (monomial (down s (maxs a)).card (X ^ (up s (mins a)).card))

omit [Fintype α] in
private theorem coefficient_zero (s : Finset α) :
    (substituted s).coeff 0 = polynomialOf (phiZero s) := by
  unfold substituted phiZero polynomialOf
  rw [finsetSum_coeff, Multiset.map_map, ← sum_eq_multiset_sum, ← filter_filter]
  conv_rhs => rw [sum_filter]
  apply sum_congr rfl
  intro a _
  rw [coeff_monomial]
  rfl

omit [Fintype α] in
/-- The exact surviving polynomial is the sum over all antichains,
including the empty antichain, with exponents given by inclusive closure sizes. -/
theorem antichain_formula (s : Finset α) :
    (substituted s).coeff 0 =
      ∑ a ∈ ac s, (monomial (down s a).card (X ^ (up s a).card) : R) := by
  rw [coefficient_zero,projection]
  unfold polynomialOf hist
  rw [Multiset.map_map,sum_eq_multiset_sum]
  rfl

/-- George–Yeats, Section 3, last specialization after Corollary 3.6. -/
theorem george_yeats (h : SP (univ : Finset α)) (k : SP (univ : Finset β)) :
    (substituted (univ : Finset α)).coeff 0 = (substituted (univ : Finset β)).coeff 0 ↔
      Nonempty (α ≃o β) := by
  rw [coefficient_zero,coefficient_zero,polynomial_inj.eq_iff,antichain_reconstruction h k]

end Orders

#print axioms projection
#print axioms antichain_reconstruction
#print axioms antichain_formula
#print axioms george_yeats

end AntichainClosure
