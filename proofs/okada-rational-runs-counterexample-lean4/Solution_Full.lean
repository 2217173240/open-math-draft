import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
Okada, Conjecture 8.2, at m = p = 3 and q = 2.
The alphabet is fixed by the zero-intercept floor convention.
One position in a bag stands for one coloring, with the indicated extra balance.
-/
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1400000

namespace Okada
open Finset
abbrev Bag := List ℕ

/-- East edges of the periodic path ENENN, indexed from zero. -/
def east (a : ℕ) : Bool := a % 5 == 0 || a % 5 == 2

/-- Number of grades' color choices for three arrows. -/
def colors (j : ℕ) : ℕ := if j = 0 ∨ j = 3 then 1 else if j < 3 then 3 else 0

def down : Bag → Bag
  | [] => []
  | 0 :: xs => down xs
  | (n+1) :: xs => n :: down xs

def triple (x : Bag) : Bag := x ++ x ++ x

/-- All eight potential north color choices, dropping those that overspend. -/
def spend (x : Bag) : Bag :=
  x ++ triple (down x) ++ triple (down (down x)) ++ down (down (down x))

def bump (x : Bag) : Bag := x.map Nat.succ

/-- Closing a child credits one horizontal edge plus that child's spare balance. -/
def graft : Bag → Bag → Bag
  | [], _ => []
  | d :: xs, ys => (ys.map (fun e => d+e+1)) ++ graft xs ys

def collect (f : ℕ → Bag) : ℕ → Bag
  | 0 => []
  | n+1 => collect f n ++ f n

def direct (n a j : ℕ) (v : ℕ → Bag) : Bag :=
  if east (a+n) then
    if j = 0 then [] else
    if n = 0 then List.replicate (colors j) 0 else bump (v j)
  else spend (v (j+1))

/-- Root debt j after h edges starting at a. Keep every surplus separately. -/
def bags : ℕ → ℕ → ℕ → Bag
  | 0, _, _ => []
  | n+1, a, j =>
    direct n a j (bags n a) ++
    if j = 0 ∨ east (a+n) then [] else
      collect (fun r => if _ : r < n then
        graft (bags (r+1) a j) (bags (n-r) (a+r+1) 0) else []) n
termination_by h _ _ => h
decreasing_by all_goals omega

theorem down_length (x : Bag) : (down x).length ≤ x.length := by
  induction x with
  | nil => simp [down]
  | cons a x ih => cases a <;> simp [down] <;> omega

theorem spend_length (x : Bag) : (spend x).length ≤ 8 * x.length := by
  have := down_length x
  have := down_length (down x)
  have := down_length (down (down x))
  simp only [spend, triple, List.length_append]
  omega

theorem graft_length (x y : Bag) : (graft x y).length = x.length * y.length := by
  induction x with
  | nil => simp [graft]
  | cons a x ih => simp [graft, ih, Nat.add_mul, Nat.add_comm]

theorem collect_sum (f : ℕ → Bag) (n : ℕ) (g : Bag → ℕ) (h : g [] = 0)
    (ha : ∀ x y, g (x ++ y) = g x + g y) :
    g (collect f n) = ∑ i ∈ range n, g (f i) := by
  induction n with
  | zero => simp [collect,h]
  | succ n ih => rw [collect, sum_range_succ, ha, ih]

theorem collect_congr (f g : ℕ → Bag) (n : ℕ) (h : ∀ r < n, f r = g r) :
    collect f n = collect g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [collect, collect, ih (fun r hr => h r (by omega)), h n (by omega)]

theorem bags_step (n a j : ℕ) :
    bags (n+1) a j =
    direct n a j (bags n a) ++
    if j = 0 ∨ east (a+n) then [] else
      collect (fun r => graft (bags (r+1) a j) (bags (n-r) (a+r+1) 0)) n := by
  rw [bags]
  congr 1
  split
  · rfl
  · apply collect_congr
    intro r hr
    simp [hr]

@[simp] theorem bags_zero (a j : ℕ) : bags 0 a j = [] := by rw [bags]

theorem count_down (x : Bag) (d : ℕ) : (down x).count d = x.count (d+1) := by
  induction x with
  | nil => simp [down]
  | cons a x ih => cases a <;> simp [down, List.count_cons, ih]

theorem count_bump (x : Bag) (d : ℕ) :
    (bump x).count d = if d = 0 then 0 else x.count (d-1) := by
  induction x with
  | nil => simp [bump]
  | cons a x ih =>
    cases d <;> simp [bump, List.count_cons] at ih ⊢ <;> omega

theorem count_spend (x : Bag) (d : ℕ) :
    (spend x).count d = x.count d + 3*x.count (d+1) +
      3*x.count (d+2) + x.count (d+3) := by
  simp only [spend, triple, List.count_append, count_down, Nat.add_assoc, Nat.reduceAdd]
  omega

theorem count_graft (x y : Bag) (d : ℕ) :
    (graft x y).count d = ∑ t ∈ range d, x.count t * y.count (d-1-t) := by
  induction x with
  | nil => simp [graft]
  | cons a x ih =>
    rw [graft, List.count_append, ih]
    simp_rw [List.count_cons, Nat.add_mul, sum_add_distrib]
    rw [add_comm]
    congr 1
    by_cases h : a < d
    · rw [sum_eq_single_of_mem a (mem_range.mpr h)]
      · simp only [beq_self_eq_true, ↓reduceIte, one_mul]
        clear ih
        induction y with
        | nil => simp
        | cons b y hy =>
          rw [List.map_cons, List.count_cons, List.count_cons, hy]
          simp only [beq_iff_eq]
          split <;> split <;> omega
      · intro b _ hn
        simp [Ne.symm hn]
    · rw [sum_eq_zero]
      · clear ih
        induction y with
        | nil => simp
        | cons b y hy =>
          rw [List.map_cons, List.count_cons, hy]
          simp [show a+b+1 ≠ d by omega]
      · intro b hb
        have := mem_range.mp hb
        simp [show a ≠ b by omega]


/- A direct account of all legal one-edge histories, independent of bags.
A frame is (number of pending north edges, surplus over the owner's balance).
The first entry is the top. A suspended parent remembers its old surplus.
The state is normalized immediately after a north step closes a child.
-/
abbrev Stack := List (ℕ × ℕ)
abbrev Weight := Stack → ℕ

/-- Incoming histories at an unmerged top frame, by the last edge alone. -/
def lastEdge (n : ℕ) (v : Weight) (s : Stack) (j d : ℕ) : ℕ :=
  if east n then
    if j = 0 then 0 else
    if d = 0 then colors j * v s else v ((j,d-1)::s)
  else v ((j+1,d)::s) + 3*v ((j+1,d+1)::s) +
    3*v ((j+1,d+2)::s) + v ((j+1,d+3)::s)

/-- Match-type transitions. An empty prefix may open a root only at the start.
If the top closes, join it to the suspended parent, or finish the path. -/
def advance (n : ℕ) (v : Weight) : Weight
  | [] => 0
  | (j,d) :: s => if j = 0 then 0 else
      lastEdge n v s j d +
        if east n then 0 else ∑ t ∈ range d, lastEdge n v ((j,t)::s) 0 (d-1-t)

/-- Histories that have not closed their first frame. -/
def pending : ℕ → Weight
  | 0 => fun s => if s = [] then 1 else 0
  | n+1 => advance n (pending n)

/-- Final root closes with balance exactly one and no suspended owner. -/
def connected : ℕ → ℕ
  | 0 => 0
  | n+1 => lastEdge n (pending n) [] 0 0

def Split (n : ℕ) : Prop :=
  ∀ (s : Stack) (j d : ℕ), j ≠ 0 →
    pending n ((j,d)::s) = ∑ r ∈ range n, pending r s * (bags (n-r) r j).count d

theorem split_long (n : ℕ) (ih : Split n) (s : Stack) (j d : ℕ) (hj : j ≠ 0) :
    pending n ((j,d)::s) =
      ∑ r ∈ range (n+1), pending r s * (bags (n-r) r j).count d := by
  rw [sum_range_succ, ← ih s j d hj]
  simp

theorem split_direct (n : ℕ) (ih : Split n) (s : Stack) (j d : ℕ) :
    lastEdge n (pending n) s j d =
    ∑ r ∈ range (n+1), pending r s * (direct (n-r) r j (bags (n-r) r)).count d := by
  unfold lastEdge
  by_cases he : east n
  · rw [if_pos he, sum_range_succ]
    have hm :
        (∑ r ∈ range n, pending r s * (direct (n-r) r j (bags (n-r) r)).count d) =
          if j = 0 ∨ d = 0 then 0 else pending n ((j,d-1)::s) := by
      split
      · rename_i h
        apply sum_eq_zero
        intro r hr
        have := mem_range.mp hr
        by_cases hz : j = 0
        · simp [direct, show r+(n-r) = n by omega, he, hz]
        · simp [direct, show r+(n-r) = n by omega, he, hz, show d = 0 by omega,
            show n-r ≠ 0 by omega, count_bump]
      · rename_i h
        rw [ih s j (d-1) (by omega)]
        apply sum_congr rfl
        intro r hr
        have := mem_range.mp hr
        simp [direct, show r+(n-r) = n by omega, he,
          show j ≠ 0 by omega, show n-r ≠ 0 by omega, count_bump, show d ≠ 0 by omega]
    rw [hm]
    by_cases hj : j = 0
    · simp [hj, direct, he]
    by_cases hd : d = 0
    · simp [hj, hd, direct, he, mul_comm]
    · simp [hj, Ne.symm hd, hd, direct, he, List.count_replicate]
  · rw [if_neg he]
    simp only [split_long n ih s (j+1) _ (Nat.succ_ne_zero _), mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro r hr
    have := mem_range.mp hr
    simp only [direct, show r+(n-r) = n by omega, if_neg he, count_spend]
    ring

theorem triangle (n : ℕ) (f : ℕ → ℕ → ℕ) :
    (∑ c ∈ range (n+1), ∑ b ∈ range c, f b c) =
    ∑ b ∈ range (n+1), ∑ i ∈ range (n-b), f b (b+i+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ (fun b => ∑ i ∈ range (n+1-b), f b (b+i+1))]
    simp only [Nat.sub_self, range_zero, sum_empty, add_zero, ← sum_add_distrib]
    apply sum_congr rfl
    intro b hb
    have := mem_range.mp hb
    rw [show n+1-b = n-b+1 by omega, sum_range_succ, show b+(n-b)+1 = n+1 by omega]

theorem split_closed (n : ℕ) (ih : Split n) (s : Stack) (d : ℕ) :
    lastEdge n (pending n) s 0 d =
    ∑ r ∈ range (n+1), pending r s * (bags (n-r+1) r 0).count d := by
  rw [split_direct n ih]
  apply sum_congr rfl
  intro r _
  rw [bags_step]
  simp

theorem split_children (n : ℕ) (ih : ∀ i ≤ n, Split i)
    (s : Stack) (j d : ℕ) (hj : j ≠ 0) :
    (∑ t ∈ range d, lastEdge n (pending n) ((j,t)::s) 0 (d-1-t)) =
    ∑ b ∈ range (n+1), pending b s *
      (collect (fun i => graft (bags (i+1) b j) (bags (n-b-i) (b+i+1) 0)) (n-b)).count d := by
  let f := fun t b c => pending b s * (bags (c-b) b j).count t *
      (bags (n-c+1) c 0).count (d-1-t)
  calc
    _ = ∑ t ∈ range d, ∑ c ∈ range (n+1), ∑ b ∈ range c, f t b c := by
      apply sum_congr rfl
      intro t _
      rw [split_closed n (ih n le_rfl)]
      apply sum_congr rfl
      intro c hc
      rw [ih c (Nat.le_of_lt_succ (mem_range.mp hc)) s j t hj, sum_mul]
    _ = ∑ t ∈ range d, ∑ b ∈ range (n+1), ∑ i ∈ range (n-b), f t b (b+i+1) := by
      exact sum_congr rfl fun t _ => triangle n (f t)
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro b hb
      rw [sum_comm, collect_sum _ _ (fun x => x.count d) (by simp)
        (fun _ _ => List.count_append), mul_sum]
      apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      simp only [f, show b+i+1-b = i+1 by omega,
        show n-(b+i+1)+1 = n-b-i by omega, count_graft, mul_sum, mul_assoc]

theorem pending_split (n : ℕ) : Split n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro s j d hj
    cases n with
    | zero => simp [pending]
    | succ n =>
      rw [pending, advance, if_neg hj, split_direct n (ih n (by omega))]
      by_cases h : east n
      · rw [if_pos h, add_zero]
        apply sum_congr rfl
        intro r hr
        have := mem_range.mp hr
        rw [show n+1-r = n-r+1 by omega, bags_step]
        simp [show r+(n-r) = n by omega, h]
      · rw [if_neg h, split_children n (fun i hi => ih i (by omega)) s j d hj, ← sum_add_distrib]
        apply sum_congr rfl
        intro r hr
        have := mem_range.mp hr
        rw [show n+1-r = n-r+1 by omega, bags_step]
        simp [show r+(n-r) = n by omega, h, hj, mul_add]

theorem connected_eq (h : ℕ) : connected h = (bags h 0 0).count 0 := by
  cases h with
  | zero => simp [connected]
  | succ n =>
    rw [connected, split_closed n (pending_split n), sum_eq_single_of_mem 0 (by simp)]
    · simp [pending]
    · intro b _ hb
      cases b with
      | zero => contradiction
      | succ b => simp [pending, advance]

/- A bound that needs neither uniqueness of parsing nor asymptotic estimates.
A length n+1 derivation has at most n possible child cuts. -/
theorem bags_bound (h : ℕ) (hh : h ≤ 170) (a j : ℕ) :
    (bags h a j).length ≤ 3 * 1024^(h-1) := by
  induction h using Nat.strong_induction_on generalizing a j with
  | h h ih =>
    cases h with
    | zero => simp
    | succ n =>
      rw [bags_step, List.length_append, Nat.add_sub_cancel]
      by_cases hn : n = 0
      · subst n
        have hc : colors j ≤ 3 := by unfold colors; split_ifs <;> decide
        simp [direct, collect, spend, triple, down]
        split_ifs <;> simp
        omega
      have hdir : (direct n a j (bags n a)).length ≤ 24 * 1024^(n-1) := by
        have h1 := ih n (by omega) (by omega) a j
        have h2 := ih n (by omega) (by omega) a (j+1)
        have h3 := spend_length (bags n a (j+1))
        unfold direct
        rw [if_neg hn]
        split
        · split
          · simp
          · rw [bump, List.length_map]; omega
        · omega
      have hc : (collect (fun r => graft (bags (r+1) a j) (bags (n-r) (a+r+1) 0)) n).length
          ≤ 169 * (9 * 1024^(n-1)) := by
        rw [collect_sum _ _ List.length rfl (fun _ _ => List.length_append)]
        calc
          _ ≤ ∑ _r ∈ range n, 9 * 1024^(n-1) := by
            apply sum_le_sum
            intro r hr
            have := mem_range.mp hr
            rw [graft_length]
            have h1 := ih (r+1) (by omega) (by omega) a j
            have h2 := ih (n-r) (by omega) (by omega) (a+r+1) 0
            apply le_trans (Nat.mul_le_mul h1 h2)
            rw [Nat.add_sub_cancel, mul_mul_mul_comm, ← pow_add, show r+(n-r-1) = n-1 by omega]
            exact le_rfl
          _ ≤ _ := by
            rw [sum_const, card_range, smul_eq_mul]
            exact Nat.mul_le_mul_right _ (by omega)
      have hp : (1024:ℕ)^n = 1024^(n-1)*1024 := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      rw [hp]
      split
      · rw [List.length_nil]; omega
      · omega

def B : ℕ := 2^1700

theorem bags_small (h : ℕ) (hh : h ≤ 170) (a j : ℕ) : (bags h a j).length < B := by
  calc
    _ ≤ 3 * 1024^(h-1) := bags_bound h hh a j
    _ ≤ 3 * 1024^169 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ < B := by decide +kernel

def enc : Bag → ℕ
  | [] => 0
  | d :: xs => B^d + enc xs

theorem enc_append (x y : Bag) : enc (x ++ y) = enc x + enc y := by
  induction x with
  | nil => simp [enc]
  | cons d x ih => simp [enc, ih, add_assoc]

theorem enc_zeros (n : ℕ) : enc (List.replicate n 0) = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, enc, ih, pow_zero, add_comm]

theorem enc_map (x : Bag) (d : ℕ) :
    enc (x.map (fun e => d+e+1)) = B * B^d * enc x := by
  induction x with
  | nil => simp [enc]
  | cons e x ih =>
    rw [List.map_cons, enc, ih, enc, pow_succ, pow_add]
    ring

theorem enc_bump (x : Bag) : enc (bump x) = B * enc x := by
  simpa only [zero_add, pow_zero, mul_one, bump] using enc_map x 0

theorem enc_graft (x y : Bag) : enc (graft x y) = B * (enc x * enc y) := by
  induction x with
  | nil => simp [graft, enc]
  | cons d x ih => rw [graft, enc_append, enc_map, ih, enc]; ring

theorem enc_split (x : Bag) : enc x = x.count 0 + B * enc (down x) := by
  induction x with
  | nil => simp [enc,down]
  | cons d x ih =>
    cases d with
    | zero => simp [enc, down, ih]; omega
    | succ d =>
      simp [enc, down, ih, pow_succ]
      ring

theorem enc_mod (x : Bag) (h : x.length < B) : enc x % B = x.count 0 := by
  have h0 : x.count 0 < B := lt_of_le_of_lt List.count_le_length h
  rw [enc_split, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]

theorem enc_down (x : Bag) (h : x.length < B) : enc (down x) = enc x / B := by
  have h0 : x.count 0 < B := lt_of_le_of_lt List.count_le_length h
  rw [enc_split x, Nat.add_mul_div_left _ _ (by exact Nat.zero_lt_of_lt h), Nat.div_eq_of_lt h0,
    zero_add]

def DD (n : ℕ) : ℕ := n + 3 * (n / B) + 3 * (n / (B*B)) + n / (B*B*B)

theorem enc_spend (x : Bag) (h : x.length < B) : enc (spend x) = DD (enc x) := by
  have h1 := lt_of_le_of_lt (down_length x) h
  have h2 := lt_of_le_of_lt (down_length (down x)) h1
  simp only [spend, triple, enc_append, enc_down _ h2, enc_down _ h1, enc_down _ h,
    Nat.div_div_eq_div_mul, DD]
  ring

theorem bags_invalid (h a j : ℕ) (bad : j > 3 ∨ ¬ east a) : bags h a j = [] := by
  induction h using Nat.strong_induction_on generalizing j with
  | h h ih =>
    cases h with
    | zero => simp
    | succ n =>
      have hx : direct n a j (bags n a) = [] := by
        have ht := ih n (by omega) j bad
        have hu := ih n (by omega) (j+1) (bad.imp_left fun hj => by omega)
        by_cases hn : n = 0
        · subst n
          rcases bad with hb|hb
          · have hc : colors j = 0 := by unfold colors; split_ifs <;> omega
            simp [direct, hc, spend, triple, down]
          · simp [direct, hb, spend, triple, down]
        · simp [direct, hn, ht, hu, bump, spend, triple, down]
      rw [bags_step, hx, List.nil_append]
      split
      · rfl
      · refine List.length_eq_zero_iff.mp ?_
        rw [collect_sum _ _ List.length rfl (fun _ _ => List.length_append)]
        apply sum_eq_zero
        intro r hr
        have := mem_range.mp hr
        rw [ih (r+1) (by omega) j bad]
        rfl

theorem bags_periodic (h a b j : ℕ) (hab : a % 5 = b % 5) :
    bags h a j = bags h b j := by
  induction h using Nat.strong_induction_on generalizing a b j with
  | h h ih =>
    cases h with
    | zero => simp
    | succ n =>
      have he : east (a+n) = east (b+n) := by
        unfold east
        rw [Nat.add_mod a, Nat.add_mod b, hab]
      have hh : bags n a = bags n b := funext (fun k => ih n (by omega) a b k hab)
      rw [bags_step, bags_step n b, hh, he]
      unfold direct
      rw [he]
      congr 1
      split
      · rfl
      · apply collect_congr
        intro r hr
        rw [ih (r+1) (by omega) a b j hab, ih (n-r) (by omega) (a+r+1) (b+r+1) 0 (by omega)]

/- Kernel evaluator. One table row retains the three possible positive
debts and the zero-debt answer. At each length only two phases can start. -/
def sumN (f : Nat → Nat) : Nat → Nat
| 0 => 0
| n+1 => sumN f n + f n
abbrev T := Nat → Nat → Nat → Nat
def forceNat (n : Nat) (f : Nat → Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) (f 0) (fun i _ => f (i+1)) n
def get (p : T) (h a j : Nat) : Nat :=
  if j > 3 then 0 else if east a then
    forceNat h fun k =>
      forceNat j fun d =>
        if a % 5 == 0 then p k 0 d else p k 2 d
  else 0
def row (p : T) (n a j : Nat) : Nat :=
  if j == 0 then
    if east (a+n) then 0 else DD (get p n a 1)
  else if n == 0 then (if j == 3 then 1 else 3)
  else if east (a+n) then B * get p n a j
  else DD (get p n a (j+1)) + B * sumN (fun r =>
    if east (a+r+1) then get p (r+1) a j * get p (n-r) (a+r+1) 0 else 0) n
def tbl : Nat → T
| 0 => fun _ _ _ => 0
| n+1 => fun h a j =>
  if h == n+1 then row (tbl n) n a j else tbl n h a j

theorem sumN_eq (f : ℕ → ℕ) (n : ℕ) : sumN f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [sumN]
  | succ n ih => rw [sumN, sum_range_succ, ih]

theorem force_eq (n : ℕ) (f : ℕ → ℕ) : forceNat n f = f n := by
  cases n <;> rfl

theorem get_spec (p : T) (h a j : ℕ) (ha : east a) (hj : j ≤ 3) :
    get p h a j = p h (a%5) j := by
  simp only [get, not_lt.mpr hj, ha, ↓reduceIte, force_eq]
  simp [east] at ha
  rcases ha with ha|ha <;> simp [ha]

theorem enc_row (n a j : ℕ) (hn : n < 170) (ha : east a) (hj : j ≤ 3)
    (p : T) (ih : ∀ h ≤ n, ∀ b k, enc (bags h b k) = get p h b k) :
    enc (bags (n+1) a j) = row p n a j := by
  rw [bags_step, enc_append]
  by_cases hj0 : j = 0
  · subst j
    by_cases he : east (a+n)
    · simp [direct, he, enc, row]
    · simp [direct, he, enc, row, enc_spend _ (bags_small n (by omega) a 1), ih n le_rfl]
  by_cases hn0 : n = 0
  · subst n
    have hc : colors j = if j == 3 then 1 else 3 := by
      unfold colors
      simp only [beq_iff_eq]
      split_ifs <;> omega
    simp [direct, ha, hj0, enc_zeros, row, hc, enc]
  by_cases he : east (a+n)
  · simp [direct, he, hj0, hn0, enc_bump, row, enc, ih n le_rfl]
  simp only [direct, he, hj0, hn0, Bool.false_eq_true, or_self, if_false, enc_spend _ (bags_small n (by omega) a (j+1)),
    ih n le_rfl, row, beq_iff_eq, sumN_eq]
  rw [collect_sum _ _ enc rfl enc_append, mul_sum]
  congr 1
  apply sum_congr rfl
  intro r hr
  have := mem_range.mp hr
  rw [enc_graft, ih (r+1) (by omega), ih (n-r) (by omega)]
  by_cases h : east (a+r+1)
  · simp [h]
  · have hh : get p (n-r) (a+r+1) 0 = 0 := by simp [get,h]
    simp [hh,h]

theorem enc_table (n : ℕ) (hn : n ≤ 170) (h : ℕ) (hh : h ≤ n) (a j : ℕ) :
    enc (bags h a j) = get (tbl n) h a j := by
  induction n generalizing h a j with
  | zero =>
    have : h = 0 := by omega
    simp [this, tbl, get, enc, force_eq]
  | succ n ih =>
    by_cases hb : j > 3 ∨ ¬ east a
    · rw [bags_invalid _ _ _ hb, enc]
      rcases hb with hb|hb <;> simp [get,hb]
    simp only [not_or, not_lt, not_not] at hb
    obtain ⟨hj,ha⟩ := hb
    rw [get_spec _ _ _ _ ha hj, tbl]
    by_cases hh' : h = n+1
    · subst h
      simp only [beq_self_eq_true, ↓reduceIte]
      rw [bags_periodic (n+1) a (a%5) j (by omega)]
      exact enc_row n (a%5) j (by omega) (by simpa [east] using ha) hj
        (tbl n) (ih (by omega))
    · simp only [beq_iff_eq, hh', ↓reduceIte]
      rw [← get_spec (tbl n) h a j ha hj]
      exact ih (by omega) h (by omega) a j

theorem count_readout (h : ℕ) (hh : h ≤ 170) :
    connected h = get (tbl 170) h 0 0 % B := by
  rw [connected_eq, ← enc_table 170 le_rfl h hh, enc_mod _ (bags_small h hh 0 0)]

/- Actual colored words. With three colors per edge, the eight possible
(grade,color) choices are indexed in order, one, three, three, one.
The most recently read letter is stored first. -/
def grade (c : Fin 8) : ℕ :=
  if c.val = 0 then 0 else if c.val ≤ 3 then 1 else if c.val ≤ 6 then 2 else 3

def Words : ℕ → Type
  | 0 => Unit
  | n+1 => Fin 8 × Words n

instance wordType : (n : ℕ) → Fintype (Words n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n+1 => @instFintypeProd (Fin 8) (Words n) inferInstance (wordType n)

/-- Consume one grade, before returning any completed child's credit. -/
def consume (e : Bool) (k : ℕ) (s : Stack) : Option Stack :=
  if e then
    if k = 0 then
      match s with
      | (j+1,d)::t => some ((j+1,d+1)::t)
      | _ => none
    else some ((k,0)::s)
  else
    match s with
    | (j+1,d)::t => if k ≤ d then some ((j,d-k)::t) else none
    | _ => none

/-- A child returns to a live parent. Closing the sole root early is forbidden. -/
def resumeFrame (e : Bool) : Stack → Option Stack
  | (j+1,d)::s => some ((j+1,d)::s)
  | (0,d)::(j+1,t)::s => if e then none else some ((j+1,t+d+1)::s)
  | _ => none

def runPrefix : (n : ℕ) → Words n → Option Stack
  | 0, _ => some []
  | n+1, w =>
    ((runPrefix n w.2).bind (consume (east n) (grade w.1))).bind (resumeFrame (east n))

def finalState (n : ℕ) (w : Words (n+1)) : Option Stack :=
  (runPrefix n w.2).bind (consume (east n) (grade w.1))

/-- Number of colored words with exact root closure and zero surplus. -/
def gradingCount : ℕ → ℕ
  | 0 => 0
  | n+1 => #{w : Words (n+1) | finalState n w = some [(0,0)]}

def hit (x : Option Stack) (s : Stack) : ℕ := if x = some s then 1 else 0
def weight {α : Type} [Fintype α] (F : α → Option Stack) (s : Stack) : ℕ :=
  ∑ w, hit (F w) s

theorem pay_hit (x : Option Stack) (k j d : ℕ) (s : Stack) :
    hit (x.bind (consume false k)) ((j,d)::s) = hit x ((j+1,d+k)::s) := by
  cases x with
  | none => rfl
  | some x =>
    cases x with
    | nil => rfl
    | cons v t =>
      rcases v with ⟨l,b⟩
      cases l with
      | zero => simp [hit,consume]
      | succ l =>
        by_cases h : k ≤ b
        · have he : b-k = d ↔ b = d+k := by omega
          simp [hit, consume, h, he]
        · have he : b ≠ d+k := by omega
          simp [hit, consume, h, he]

theorem push_hit (x : Option Stack) (k j d : ℕ) (s : Stack) (hk : k ≠ 0) :
    hit (x.bind (consume true k)) ((j,d)::s) =
      if k = j ∧ d = 0 then hit x s else 0 := by
  cases x <;> simp [hit,consume,hk,eq_comm (a := 0) (b := d), ite_and]

theorem rise_hit (x : Option Stack) (j d : ℕ) (s : Stack) :
    hit (x.bind (consume true 0)) ((j,d)::s) =
      if j = 0 ∨ d = 0 then 0 else hit x ((j,d-1)::s) := by
  cases x with
  | none => simp [hit]
  | some x =>
    cases x with
    | nil => simp [hit,consume]
    | cons v t =>
      rcases v with ⟨l,b⟩
      cases l <;> cases j <;> cases d <;> simp [hit,consume]

theorem direct_words (n : ℕ) (s : Stack) (j d : ℕ) :
    weight (finalState n) ((j,d)::s) =
      lastEdge n (weight (runPrefix n)) s j d := by
  change (∑ w : Fin 8 × Words n,
    hit ((runPrefix n w.2).bind (consume (east n) (grade w.1))) ((j,d)::s)) = _
  rw [Fintype.sum_prod_type, Fin.sum_univ_eight]
  have h0 : grade 0 = 0 := rfl
  have h1 : grade 1 = 1 := rfl
  have h2 : grade 2 = 1 := rfl
  have h3 : grade 3 = 1 := rfl
  have h4 : grade 4 = 2 := rfl
  have h5 : grade 5 = 2 := rfl
  have h6 : grade 6 = 2 := rfl
  have h7 : grade 7 = 3 := rfl
  simp only [h0,h1,h2,h3,h4,h5,h6,h7,lastEdge,weight]
  cases he : east n with
  | false =>
    simp only [pay_hit, Bool.false_eq_true, if_false, add_zero]
    omega
  | true =>
    simp only [rise_hit, push_hit _ 1 _ _ _ (by decide), push_hit _ 2 _ _ _ (by decide),
      push_hit _ 3 _ _ _ (by decide), ↓reduceIte]
    by_cases hj : j = 0
    · simp [hj]
    by_cases hd : d = 0
    · have casesj : j = 1 ∨ j = 2 ∨ j = 3 ∨ 3 < j := by omega
      rcases casesj with h|h|h|h
      · subst j; simp [hd,colors]; omega
      · subst j; simp [hd,colors]; omega
      · subst j; simp [hd,colors]
      · simp [hd,colors,hj,show j ≠ 3 by omega,show ¬j < 3 by omega,
          show 1 ≠ j by omega,show 2 ≠ j by omega,show 3 ≠ j by omega]
    · simp [hj,hd]


theorem merged_hit (x : Option Stack) (e : Bool) (j d : ℕ) (s : Stack) :
    hit (x.bind (resumeFrame e)) ((j+1,d)::s) =
      hit x ((j+1,d)::s) + if e then 0 else
        ∑ r ∈ range d, hit x ((0,d-1-r)::(j+1,r)::s) := by
  cases x with
  | none => simp [hit]
  | some x =>
    cases x with
    | nil => simp [hit,resumeFrame]
    | cons top t =>
      rcases top with ⟨l,b⟩
      cases l with
      | succ l => simp [hit,resumeFrame]
      | zero =>
        cases t with
        | nil => simp [hit,resumeFrame]
        | cons parent u =>
          rcases parent with ⟨k,c⟩
          cases k with
          | zero => simp [hit,resumeFrame]
          | succ k =>
            cases e with
            | true => simp [hit,resumeFrame]
            | false =>
              simp only [Bool.false_eq_true, if_false]
              by_cases hc : c < d
              · rw [sum_eq_single_of_mem c (mem_range.mpr hc)]
                · have h : c+b+1 = d ↔ b = d-1-c := by omega
                  simp [hit,resumeFrame,h,and_left_comm,and_assoc,and_comm]
                · intro r _ hr
                  simp [hit, Ne.symm hr]
              · rw [sum_eq_zero]
                · simp [hit,resumeFrame,show c+b+1 ≠ d by omega]
                · intro r hr
                  have := mem_range.mp hr
                  simp [hit,show c ≠ r by omega]

theorem resume_live (x : Option Stack) (e : Bool) :
    hit (x.bind (resumeFrame e)) [] = 0 ∧
    ∀ d s, hit (x.bind (resumeFrame e)) ((0,d)::s) = 0 := by
  cases x with
  | none => simp [hit]
  | some x =>
    cases x with
    | nil => simp [hit,resumeFrame]
    | cons top t =>
      rcases top with ⟨l,b⟩
      cases l with
      | succ l => simp [hit,resumeFrame]
      | zero =>
        cases t with
        | nil => simp [hit,resumeFrame]
        | cons parent u =>
          rcases parent with ⟨k,c⟩
          cases k <;> cases e <;> simp [hit,resumeFrame]

theorem run_next (n : ℕ) (w : Words (n+1)) :
    runPrefix (n+1) w = (finalState n w).bind (resumeFrame (east n)) := by
  rw [runPrefix,finalState]

theorem words_pending (n : ℕ) : weight (runPrefix n) = pending n := by
  induction n with
  | zero =>
    funext s
    change (∑ _w : Unit, hit (some []) s) = if s = [] then 1 else 0
    simp [hit,eq_comm (a := ([] : Stack))]
  | succ n ih =>
    funext s
    rw [pending]
    cases s with
    | nil =>
      rw [advance,weight]
      apply sum_eq_zero
      intro w _
      rw [run_next]
      exact (resume_live _ _).1
    | cons top t =>
      rcases top with ⟨j,d⟩
      cases j with
      | zero =>
        rw [advance, if_pos rfl, weight]
        apply sum_eq_zero
        intro w _
        rw [run_next]
        exact (resume_live _ _).2 _ _
      | succ j =>
        rw [advance, if_neg (Nat.succ_ne_zero _), weight]
        simp only [run_next, merged_hit, sum_add_distrib]
        have hr (s : Stack) (j d : ℕ) :
            (∑ w, hit (finalState n w) ((j,d)::s)) = lastEdge n (pending n) s j d := by
          rw [← ih]
          exact direct_words n s j d
        rw [hr]
        cases he : east n with
        | true => simp
        | false =>
          simp only [Bool.false_eq_true, if_false]
          rw [sum_comm (s := univ) (t := range d)]
          simp_rw [hr]

theorem gradingCount_eq (h : ℕ) : gradingCount h = connected h := by
  cases h with
  | zero => rfl
  | succ n =>
    rw [gradingCount, connected, ← words_pending n, ← direct_words]
    simp only [weight, hit, ← Finset.sum_filter, sum_const, smul_eq_mul, mul_one]

def wants : List ℕ := [
  33,
  1712,
  141630,
  14591502,
  1711451612,
  218702781864,
  29702342619483,
  4221719745891936,
  621609823375366146,
  94142433269214946404,
  14589853713225462378186,
  2304822618652398539835570,
  370047622350272171015614824,
  60242254950386965679393239982,
  9925703983623748144680554548875,
  1652657867098572695900180840609238,
  277732855606626859962754950545054361,
  47059308676091876588376660551996039502,
  8032675711884298459084189520893842052374,
  1380227266841807275981579462419823922585658,
  238584316388083601617000705464841713581290524,
  41466457099113390204992667430323919672341939624,
  7242851494044361796166346611847026945682659716422,
  1270865361923442512670705691294051443312409299331728,
  223927904077102721441510766102530555951389567112205012,
  39609133642280059114946446702621738618368084657986388156,
  7031310818909595406478389367318173005297256771242581636184,
  1252333011828074564413608505588822842045162632620039263177912,
  223741337717405539743974273254810220865209561647103978384367763,
  40089051734447062378443560410866718725207576885867726937840842348,
  7202403900582639021617426793820542830998221041334896427838662790512,
  1297262581479675934902009555782040966582526514233784029942551332027294,
  234212636049059612234178354133992251588962552322319898564540174518346662,
  42380291941063935164567128130407864045178476646076274284943169127194598906
]

def rows : List (List ℤ) := [
  [
    1
  ],
  [
    -70815,
    856
  ],
  [
    1052891471127,
    -30836097553,
    175771233
  ],
  [
    -2895594102392456046641803,
    148939686959778718338957,
    -1951949118458844123297,
    7213057394387429410
  ],
  [
    4703798526188164309394847311740812267879,
    -368731227925789377658986385818730965516,
    8179641240617748496412319060161494056,
    -67416645846316975806602612140318614,
    183800023389040151886798670363442
  ],
  [
    -1835614839503950580622026085037675782476022617320770517839,
    201848180803993226138056257310652178125289320034574713084,
    -6639813555455947351323466891083116101261337771326247208,
    90480989778629530526792146948349886146576847313757094,
    -539477187367963079113111116496205840722557125277314,
    1163914705060875288958552497399290316726856055904
  ],
  [
    7150315149299357117720670396926656810775777884891325362938545510029850171336160,
    -1043116623243303885921717506487847933289813740118817846559874423144605588850970,
    47137964251045987954951559564719569205908725526787696867923540408068361477282,
    -934907035825972100460389924567618363611770110917533952866415148567313920412,
    9069322186922477087013919160131915007647768674079587260889004121833696802,
    -42206271571794168999759284217705588334047749008624621651789513600181328,
    75293692583130218171246461667944024517044061681500660105928896835871
  ],
  [
    -62789153605198297859398680665333302007559519262475526936952980179542471867408064163347310966569817083556,
    11663435880766074139217624395604281059668249002154902703745714835803295712786091634378074007540590316806,
    -688033204671531396844660060603732813369422328071823918700011880756770043695650790218577773235780937274,
    18464564008951813584842564531855790407433038432340880118791769494616812442079502525929269875473782280,
    -257239623423701184224370767305563466086460436346966950702586453704634111309515700130849023267509230,
    1925142524295084258594161857382106224153698551312176849156527026626427219373517768758622422039436,
    -7332774443074838859196496689859572961553639362821351727254009419647827006628688111268476774969,
    11146107171462239375604505896563349881777073457199529145922972068476602059266009255435640626
  ],
  [
    11308940921927492484198607494409897840970977125322380946706284379596324839797537999397687448447460653396246863636457112604584283722475,
    -2589677657629639397653012241606956119007586449688425524291935939830035350074339364928505417948555060594738223647677630651261429978276,
    192116383760789361998731283498095496450919910883195713505049364292056657004417729807464974239640411093431876077257745653375948638718,
    -6647352036315171419926470513068593346183071503249239855210409280852003013029610385657068225755212536266635282787099525490426750136,
    123903768406126832007557899054071743498836765122450803403951497531817978924664996875483792698234275936845817977522921778217207242,
    -1318408543553734472553219879913183413045794096788133639127685890409360606843788494724814968995417190543595991031358233985343688,
    8004288692330283353948657719998989883073830813130145855883157965382748796710395357445842757425294540436841319302386951246907,
    -25773791572415380539300357435755971212049437835208821313617426172007329712368805322750885254106963950852777885473015257524,
    34117152388209952022121841478513175285607200156935558203800233937985931939717642298401209347034460362702787792912365461
  ],
  [
    -519713706078709567453102394962553487973679917717204755719052736126951177288547434146706972664360799772048623927863895869190416392290974601047843408187425773854436259,
    142806620191227940658332356641322079643844150073788541143687952061813088374158436373429560379760864528279051184951488029456677546596106461528454098100468521540538796,
    -12939464848802053171861603243772289622284944378937543639248394420708804041115386836850583643251497011043840340883987339005128097787262085615380640264904740612871950,
    557313274712361379180424943158116301241788607862001852485495239372063362954474732118012570971004420651861592927814542494709436211219014654267634422737826724638216,
    -13265289306604440435787247247195322407068032445725406655670275711124068548124953397635544277999155284329678295066276290246346629605575429273765574944185074251802,
    187212988553731975144041416108526555630287484897021454340833849973806160111424069374103002559838200288465121821988171920886554775166741238119252840161908805176,
    -1603438853231576524171968358021016556802600509224881632898423384119199369984489219544810998949610807468012339093655320543696888077643503924282892934038502899,
    8172004687902078169283718488544441450150005558251018726463225498068287469429455412360731446360421474049195400459267232616574986309702320471962982126841788,
    -22771157189326950631648837942593261619178297800073728126372285864123121612221338788651872380204451600918924038501080245780766386604323145276690215086909,
    26686363617985793439554242430218458345256143367371627579068781656446272803746089818155267984108214257128071227983653622057155819181791773312579829528
  ],
  [
    55146987671466380464841347643525469317702890941907698957317549799403640245286017982799180454898357407598649891348217352373852216065357104203457824715585130110998870739347221288189483452927911954785475,
    -17757812277636026099313793691810374389702641973417471169125121506120402380466186655329020608652686057222443537046014739495397982300002610925409659408000445345880702359466783443525592917223526606689364,
    1918197990911438928944191106486348849918164600596056200895322555104702642008842762254480653027646160547337702200431318030023647461607012912150136125589119550348233227733111866951245270127478600871625,
    -100064852055102432897893565110108706443254430364923230309981760722049589792133622366299923928052081731394462970151481859776543843619991391448137153278366859784762455923034348477672242791400501443576,
    2940401672496889128666897262949710514848946830040287950314254375163668077460728691024488311764787253928477804495665559677177548842618271858917649460595859768655888943684289472954917648916843580374,
    -52586789203302832368486603896259163072625866131504842072901154656342428125241939374268283839636737584424186420809185389822825214597418066653789966681827453461851278146592177206930820134547378152,
    593217023188697524737460490888004333994607917303644620048729223351075551117370159387869730174834991598978602164762529601401994492565642587396220440790803612895857784521334964571812260361018884,
    -4238237051295961002427429262776604324485947425594004293353711290117820282715568686473689034741569499938609749571024728726338592333589211301859188963419244397786657898305688546558428035007912,
    18585424219190984954332297151391283298102876343158317752725492850514442436452880753402437257158951877402973079629245371081140399115361071694897799713489554455458228048650634879257229713462,
    -45611927733714784514409712480196085975104339068155227983062202056606388740953109120855679546011156727040960063661231993150256775402442172095367863744830024092965613102326978811973236998,
    47939590627754137972823402226145362254998994852351082956809503231138199543040407883491311725527918117270587957864877297983881890133527783116370909483740203950571698189721253780440491
  ],
  [
    -13562939513291865423665029011632692284701306074970766864987946968686558395707913183968796110617886185456677804837746257064131713649404932967994853008977743730280423259706128851061079576814032494923094394572430130740573413230548275474325659,
    5008261597118567583306710373071009151775135633760896423392030468465323955740958506566716390530850514151217114667737319675038577310350106190068215334528086394269052337468479235664454143691873586820681184493990203940859351820083681038561680,
    -631444760291730353822489286472089309855118803168298899665159149828535122762327339792661410429118672541118162645051220077954737602377390161922369936321504215879643217641601487993327001926303257620502702112476780546537510752921626278409873,
    39001357219004071462853763520937538255174282836645228925768238037818396528931402202550985390903682474296790391473129750879041823371987571036194379713452665666427596492097765512178118312123095632509120665254683401298453219829613342018572,
    -1378102274219082012419230382258290481024047507270707202189251922952153655618653042732419077554062182774990745582685108177045044006927952765672699010285228836639619949801406765741028815022607785570697719722180515913747997321371907658278,
    30218730613751470861824585819557265202275403281407126509276402504655429122493239224852018414566481674904254525921674878302059040928087470114798630505681533220746042043451205686838561956416146980814918634459322555088596523421396241056,
    -429244311492948126884881983508363196310119368572879971658267050490123746924471989870493786625711154833248918088782165965395976835452380758428342362968582464851468154380577332193805639638637743438680119647041720401645796800764545492,
    4015786752195368521172379295414956935654587643157853426658500510835730012851140062842250886377753252653583163263286578789476493057281597384969316662267812190112078609651299029268469101456349832893546162915654569956412273338979448,
    -24555421145240949415206259244929786990936206859963068849526849873390629522101492790622009456806583338208342903663124262870190413861440815821688688321826951742336314614041220603819300055506567644098975694530259162671985064106390,
    94379637645659943820289535358892229279768645642811566547388505369113618770919003043480285697278535221005015881415948183608440322113469102981482408460922394804223794769342891312448386509484230732931453380462948321662009719950,
    -206808950495887602343655685966138592433306491493757799581353342950556511828079143163666025562207824916587107993726184677563517961667413646148055053095238041385577863059355228745433793209486976911190331267483374119338270507,
    196955814480739650086221702582110456244783267475606666148770920691825205711849106264192041043736490070146258588154695494111995513994763112921638756895036636741177533722611490725252448120269504746073523659774230069130812
  ],
  [
    7749980369243118785751026140205234565747428239896913920792598281788343890730109579168719455685572668382356917183573345307197280038291415617670724096132729836739580958289066496454098400502383148209346026544258887257461693110999203579356453705767047357908399596682018338030854327365,
    -3214588505830405434351766317019357038157843166357706254614082592146883560559591134520503165981923086611576192276295565801772632289384719719271644350392565566839950280952115136005222754025352464899326407300991409113984983209749994455849247175978399820668540964731789702603374525930,
    463905920269984252039890312829218791282458900392573506358923312676994076276584956120189820230441772293074986439394920006197325698911054187738149791003495058396652472244635677485685842267347924713643266289808432046629713346710276547122448084993484685176572510793364017624065502335,
    -33255499995429556379267755490752367964923970293206957016548620949418086502552293702536834731056708150555591303678109228369514247693840279167429477719664805128544591411808736811262145743122749005445437603550886713605065535870554936054037452327906151027959670071103169899967273802,
    1382366032556125840589292534322237303026073846163953060248028340053872345234889944634121012918050352516034502635359628362811683856879127658771847745531229409710678496811616557567613280995225727006159157896282987175586372575826583855160270887538883291904579899498891802257371893,
    -36219174480418234059473508550313104082541116178065162691897438894099414340253497850488975058741738960278485837840276588540733639185403341644395774368396071670543250587054543130659948228197191088189238966466019388918188622867500945543045426840245643455362987564311816751845676,
    627045448090014297707167756632064511828051342750067240379597850147946542846384838056209752859343498565450793452285016984019650323440990730511017137372243687097130695392518081834138440636248485240793552922640185503476832065821273028279071283634981177740301317126933876028847,
    -7346129021932830383257592431772471996228876961249517893244589045575846809568947018064735840144877891644326633633397182678622644530219799668173660471153503665094193160734324627595445135763792259176125222520715170356470631197583199005773044195845587825135190670615878619440,
    58522853891338100938124556438550501096723714533778890140152560550692641305107742683718338714508904723957181121595275078624219851816787048776434039088844390118366776078517404627853530267622575706826230980238258849669365083288123934851513753433449750311874382732399415751,
    -312192669138642865965719881317621300808968063025409372651092762944811116244655259987542327594405102495775688179517241147941026681699893627771761822583541014973311147939060485166135463158115444568125266364236102148432825896865574953163088236124298835426688764199194232,
    1066793420128045575724122404409622045106700619565917834165381881441084365832609044379452167548956539052515435489993832487832339744431805516490415291563131600120383074215012807845486763288851343979332805522619792654938551667493953783352964233290171420464285131163134,
    -2109818088719617904798012262823101867472898131400853346899198540554658251178021305204918062012731402844106060943676860758978007125292120030695595254464574685693809077236004227092194647686775596549939843384498098964605592236466318023175013870532106307251435069172,
    1835854671340348236978437764645057173139206908462374648250085271423036202586340250737376020458326505468508515590298702025649401575648156151029698107894898597434750445082971887297363232682106168233836417662022504604438381904114274888687894274340971499756636157
  ],
  [
    -5149054634131869569745724408724341958109963043457386417512188493178084038046177007979986239109855319923607225205334057100826222960891457488006268820267856799573734597651589932556479946127466871414498116340233473352263779013005736164551275190733631445909036620744192147807213968648543824109591188369278770140589622451022135397,
    2350655400264005639547905572891581251639280200076764843737271253898590769892925327934066551899176657480486292887669045372945239634322409604993331070724524213189551723366429168800280492217729389719283922495632093128236961480661727308176576590485037544367074050521575649914588291266814781563687661847930877855766085480924112290,
    -380909987235132136650317354044727215135205981242059134327794495213499919326398760773585623668943658137887377891799070913873158535311319950866276234760962086118440440552717612292606770811184401323125891596854006251671665810937590634969049822772278918080322720530632083508837812825536570958362630891698558628219419374026432719,
    31099730300072994376635318524193719476197952550379546789605247460183231745902914293705337713443231896758253730897319540876403534838287500208195688598156333493163988807118701654805995058957424538049793146763157590722804621725366401820248173621135194993008163463351274950200064916888275870373273612918980781440811895113271922,
    -1491174173994069113972570532985929403635838780914308863430842568597963473799298337781850144245938785237384607733941717180763762037383867378496879541469963312352689698109807042990443458840062337672747439469627349051866445382027794195238319834722615303525896477977459128665517702704389457197329429148294859311518451175198341,
    45675159730224545195780695804567689783934525756840948827009383861877532446536585200177221576118872868686056499936264552531874772356152366230763875337115163214904442487854661879383803837849730959006842352461016424027684387617726621794864232711860491779251202306888923716071282115869519307333022356808665033835827919887268,
    -939204495113776508323236836336894575585930345918976579748662670409292985719256474998712450214718216166691262620852597154329771450264016900670840843063917350213132969611415876455219518184934945104938623789313553777071749603432007576939839166498774781735530095068542620327927097352036497944319937491420675585117421802671,
    13335966252600850119214809365720753323999377329210806587537367742505637457657725517646051177330690815310801377448037183265478985426535993176967312210291779681700584987868788489241196798764899990820325929571755993642877767948226702002381762230850241776196173602376694847851557148321380373112053365174964793163543476632,
    -132355293936747086260224648632891452622244447368793440132597595567581372187541542831339463701789264197308986676755046943363098918455873725578217190606389408704146102640683757130042223133977230650687972548453242214741031359945762466502090180932021552507523159347467864158276228721326824965275710092955653504375393063,
    915507750847255633823589807835854338578092185350567653737678089616482077267465011683526878967116511243223418443443385793104591311187291038371546629634312622651428217268452878783825667702940825583588224493632483120357453613580774008983588771849901058184033033970547203110694172547894155201401601583531862467712800,
    -4322977122646308919348371054123584866781615835883505262342706440486406005390368880591588088460488620759079655227919891748088500119195982130318298574331712862071479668292937202790517097256670894909632111214547221876750885573253194306335550718636406778016473342443941186366020282590815180785632305993176696966526,
    13278838511087030795707519623939964260045307307221020550549282064476511811986721570040604948014863781145058763465184063289645285301299986584187352781279210176671904737951145508350788451362173389353056786750481974923690583278637655592440520485786939904744521323202687986924852426966130925994292413218326429508,
    -23905551534209782844132081781054452171477538378080508156719034718984458924963384636008417283071690619957987634735282132386157069971984129465619945366816790041910372696798639233518195047970007074788719079548146381465266662259776609029821793577950016521702482746071695839461516543579617151831895598199034749,
    19132740872143248303693410323117971892199777056916568158044418524401244973989488361786801010710140325516481831582739557753247805678504019836340827088309643132164042320655734173810054261364198223736170773018382528475808338999622348874868481554260173638763207639993850023547764734823095535657049466196408
  ],
  [
    7948075093525571334737124492170641266198045945898488064159625744790074557679252817809884981457723958227733279042857758624839119889645101316910165077374734228829943828502865668612094738104068931777477288101950581988013048849846127290847522249938770854611916718443189837185238329704680406692007931317454735557069949705664665943766924648533871149352026746503350093970366990748,
    -3911190837015653518821776630252517518418059237582894192287033001817109862418786649273595364803051737686267687014600867863317910119333704390355042098127528816116808118991469814432660641640868320399555720364424947784825603659777136514272056998035455457848224732027745383537388520701635961508380122955413269878550830505573493921542839957361223094858874913665917279858445289158,
    697404609818371204303911301282703915718011124585095750066378191242195943089197265495702460957300113997150901401355506094856521579776102840204528017356502300484298443333819464807136464447987019249619615746731572226121382890115830723175569184839576258400339317147605467115034465099807746147462506316990081536049528979609470496899050368585848943910017061573251077909778998051,
    -63594457729414258390310356411106259035716357913365872533733705852498698234260538702145520757124588195068808507532340934089892500230721262058393337502401737815110867560555215604795657441999970653006989809438418616571901446968968799278072679828874667406311551427069284506327668339885699328043705164524297846252551382019299743492812777336223066806506265576653441934597069992,
    3448998520780871650957022636078888906826349347062456548858179340515580753517580328810171459239917808274833355368842575743323711329721792587706983909884822324583675165135136754273891466278010680027890970562473024671704527215601287487321082371346255340099954665080794271017714125449862382666180361332167328706187115428181360549223015418791566421419507703648316219386458299,
    -120990718111397882384157150746583795735016308495768536202898968282006133893469840653909191876000303307192828103617503714161744673291586899003782547240155168427033735557036442132778188214602292060745335009743779021156185022940596094546084842024128024918182628967916659448379032209488712819454320597949206885751848349908667683428501026171417265711187313697004385299318080,
    2888488023235612720121187574503535710753196290412535453679806836421772508144739403668745337438268591275217871999630772251036665448844795401312042446831747227141319610059612787663197287426929493655690291150865931198726348821315748644723320447384443034434324849264131831937575924052523683904256090259028519196709950543336022106127244136253774802122540872025944367279969,
    -48399476064722506153334001755151450213983657856034012802504277584198867170642274156936180254476995370436313128934110969930511889507470116282518739210831535709031478418939048629070644279773854749377151661626792405701414619196795984554392859088107552098983834391888260022681735129193761446275984447167586499232899375811699436841047496069036852804233538926487080766042,
    578699357741606440955899034478245307787111164505367174101521896345317876910582737146836084560900805109791932041680996472316805006094466133234632837425321255690725019752419259178984810410357856707114901287539026204834061637227889564611523866403762189918775779443874318840803814173468289538517967604388645331047060920801766517250449305146870731173570322217640262619,
    -4959248846201143449039539292462835026514686609297611265795559588865808948779555178202692890344037974880022330362556146124946972394931551558731414331714099659050227925266579817890756986271477496073937833980922896342710570997855620085466856815399525820305779039015734594507632725710748691475404608228226841926196109473433739519344233900633793264014157634745486730,
    30209371448550971664698248022171345893336125164544069268503156622516666089236565474733913553940985115960201899665733084433193554566945415615733880591846398471813841893325621994571238450463951160957319861163577043315042771804810813475679199978445426192837906386394102573826932793199217840145122010413530695829797067168814303498481111287068881897457354024561295,
    -127625301083368635549876954014082233702580848197580417993290812404115313780358235214821046260413251754706520394382108985246451660953070758662616822067691013952246549851761448278888470380714554710902869202602100497335513036077256233453775320751441096979298713232686157808814934211366817993067968655497738873852798158839722576258479335376209565647179779313684,
    355303638770403794299275876852494329297731943360337572833952649665511263275522738421514293806539153334918324248281569595099469296135635289262073773793064032597310618204570071967458079979646815749533945411181217879558317828438951283974301175518157512665044272107300486390731915400187877613599973584868815184654661571639153387734169500767731277008586294956,
    -585972012215873984261772974522564585344298041881445193997718799656237200187191595244401201971920319012471448996132283272043841698217741222760012198102788360775351720255076689859118312956576487990986712530880027111773644653259974861711475723502763451809943754164471403340410006268225307802491271176672474886313181470781424966190349958609834797846539758,
    433511689644985963166227712797255546991849568803578106633267064070632098900420130656534945432119735062841203836104202708873479697997172340564054803230640093842458463224087372996182246463550926470579027790898741210074197564949268995985184504738848645232030522936297748481869812808100036852591987315495200340137292079119461438654392517658711558549267
  ],
  [
    -14201409219636739670525877302010207135878019397009775182865379906825772072657230408813235950225602291431533757021993058892596939266852978890875437339556658127335372254287692515471830531535595625356759328189498955791493592346991416963569127793298663960979214368310867002448882571794615237675812956992467287832286723854755365715263086061908772745202826826862639200041944240713750440695384450608825353616431894107962370746387274,
    7366767190479204292599981971815697104522199720063780207091542045810852963242523235654374944627944669537283983708597607920775273935593795828691226620443165518787428374906142229778822523053048998001225955861421042809788716452654928246182778058879854660163656943701881357022391324585402492504389713565015508577099615233358767445154153554125409895317194626066904698050623911565449978356050031639798621071146202883555425724694994,
    -1411811795650333088447659493322998796357246439735991806387891008211805997832493714087617953088038847134204055094424021184217207806057914831057682003136543169576777424134601694277703210426447776193506259427369864592231211510799247037282082461486361170671129154937588178940642008865693971948588594602873796551012947836754700515367612090569760552525565816748883243526805099890437936883044140229911407240230286720625417987837797,
    140470042185563326782874913183708821546425289603971119041917356354495694644816902570855226374995211913642388484754815095235458946435381585465649602871889695807498120484544672043258552188745404141903535550496737618721008620843442030242242191940240323768285971876469413237983904529725901050165491274356565090222278975138033103669156869374254667182239646301754377886105063688543342094619077557395060675275888713727930975357587,
    -8420983248888857186440949431156710832122110810935050324609297331400028803791523283635375414531693427546679897994511902411058760259908590274960757686734079833758514425754866848860866836889190857293325424940593165025802653274372960559699226107513227885130892788564515973161517924369151789348159902406617513572243873638450520005995559161394145988437986932179381461829333494077520692971187698032491776227110955594779056629323,
    330574579982430742442279089458939671608213080154910528843051370188369670735855415443501989409197089007099967896596548017224120496827521428778722615432937608785202983164856815371880494646491042609120802167718237822197611218096774929719969360249710205405168280712684370850390662531715573290108296735448074184355236948479831135353083860381304926526186291085745155323936560731824024937592598405626033036582458121777509008623,
    -8944725876167215118264329099017887500667809091709716686910789065683515112276290862743577017097994614251133082934216850521042226755681425729623448809488651704339969512820705204071220763840996329473305234506051752920942664964311645280839389430288099630498281990469025791136014819261591183980818232108093536628872635139552372244033773341917542215124172681707936914912382335376451689493166231788073006987565580425676654297,
    172302365706808157042443805499674279756305151321464789332072229829817177441207085220033393406367027025853592036806724415731640054459974874776080312644517600137581913285057287994171522619273459374625215762034151196007379592321157823446953151512820334893500519847652454328748537124383231635516177446897796124853526200207765461215041190325346120637688976662503391898209180934275647784833955775127221736775108390678704411,
    -2408849315269283659228845519569651985103566346111633942715370847815402624359606177499369339416287060122081352666404869791409571358124748908973014340011596243893490972474205578664248501791898143347354216656040773356706659026231357345243452477921553819205159542118870998235462597281366874179276671672880899894330121136726580932034619737442340003714397273425478148562298510698815093309640840810075195828442024922602977,
    24657979886598134012654524080637077844495616054451276030520421041209877001957468172963075986341942948719795342052041514105156721890268823066007062804016350492229150144433982336605619817718672719120855803549750408394194482469123964005219700858469522787240256258404417974660200700616900713739108645179811403565203378066155742267559648909590702460073052423548467770859945688327852862020401487021170591676580134364957,
    -184625678663138831185666049835877378016493396955389137343491279988762770713901119951364964960248118368734531242812392640675139914103748863197018947723140556769589464678491793749804020078989467616001349608652152448792523549244710742691201373208921905481435021506737580096339296257443430578030068556390202155669960630712967762851091585946333339367469031997835464703646333579831325514244307770096098707107458421247,
    998888296998013017634007400299978461423842662829752520283746528469743688007922970513615966725555406879509063735529233597722028155003376344308115510813425745110286902680384029430855304802697206666372424507237507691374484977241605962166273767370353313358555595265113378853283372499250079202502720003445288859312894464635762642150472697912303284005444279482685350358264533378379837420534145848923665929597955551,
    -3798915198590926109123659179165011690506008398732553623491990976778526778698756708062060431872132748453423715645839487412964187456679126994041538966802689577404474678410585699921503324886416971258854837722700205632361766212175340905414108415602322411163941624530321144477221288652126469840150201139676201605397239775779753633190150363282122022893267915193073786886077028140992640896454642437541969717400110,
    9628058587988471871084691565949914650228969418168643496001994988471077036566834411607706141665640068240783542818880700126322425407409932208775018938700758765023727150488745919843341495426400300782569540631607399541681586321430361502201250245049489068288260398912059104461858077104080667865425467729880726359400776753598172134429287634228178677020226696524110836453032467058447523475994767955873297782894,
    -14592678340308233517889919609471569073090529735800140941397658161523780865370119022990005565744098037182439643427632410874128041961981816059917732384902643953393599118024805635591066294863977089133830435459536349346955836115489555687066606009016112729558698467683862274705204402807779742688695189493443592496727828362843640767328776796929891835680174422854603883523802453269643226019983257328234630379,
    10001661409924310583186372630606752345574447065671004395145215615554046774414826176077128231103969593205511334897628712267207103599187382700220668643687036697200089979580854337430827984332412451946710961320775208421263920740032606078333903110114572569131421966289738493085226461200833366056815880749842218234833184257763912979676669352694627725773763394336916792918173227887968574142808662776131951
  ],
  [
    233146843144274861450592444035537439743910154393927208840656202445355207262201889983864535345147365910982407607085782381308582081948409370795830826878568688122704977833611561051130544449673716169389209809576201867427215229995582951461361232116446107136376197593721669940487509557241077205339357382741325571424871013152181078771670625995587091409761192976947429834315544454730128474194431923215931873653723894079187478772347703903891174311271482489406722439426569597379762045773718,
    -124240408989994261161582880143407706883911755944724340210435801530821808504246970763075879354871771221378144503696925002047565155406891347640859795569591962340515315389389618351939612026940249613172925208912837828849533754244349560842161725059254966954588796155216612239562712008145227609831879532973709235964589929834652128920852796257877691914762393140290017397392950858288813749839949115385733983349065559264859362593561155327609525415314438496126358288347947462639795914596702,
    24793996693422378430896887446805220806559050350299258798266151356466060439008898009799293168478892770106665824973739374252446747861409240975660839510017671723305623561231743621148428788487881580681936199601245580482301948803185035571195176960501981827348336967007732696368769333338621225390560810458798533715169820053433412826685264368873397621516929106983337615754368858418199870069293823283586087949437365399117070382604962674346079416116294997444054989911882509276862685579115,
    -2600506178418109272448435382789557259356417030059169767601335121831558530158194174237404955523861519698359415637159140879045633630692628518026211247009155935417832263431964334396980826659382894794808636825978436312513294658931260304329159480995819989983681246582839954145542748801783084407926666076065720037395722203805007646203947806418577264354237263801525793538226833158362151909692013621551061434090345123563507223139252949265182138203954578795785223109054213985362476434389,
    166254228056611919822302115321773019275459086709562690499166056693340171738081296171963378761941899174517134459808686664299434749293284359755003133414495832776261348945211303396449791734790268677447709417278758922908758407375161859174914563930714907877231087109069991595118880482706685447790824359404317425917358627443500818687813786399823219387560656285831910589267565480520046794438072959638958348483499035533757590999972516119297261829466329642387970087608693265090498551741,
    -7040545234708787872956826978885615383163353558869215430318333826525084518970486140170501293930962540652136308502098545213008874157032615434898150057921272359293844584525654420798461821991842888660038051816401905963194476680205455108808032982111811761815333096699543496334979362973532851789395583960447858692738274532100283794470847679627091374866868935430307110089795901546681723265168621113869989021604819935639536223451964697121473245677782634362773818252614263941101965513,
    207981199235127868499667844651426997077506962758581138019153787008872239378681880276861640019640131888136254760169054300504550624254524066727680538544789542467247695684784370793461679819743890716538893399163824539382682785699027676073774750408268303059444280302807471383405060868022589251021253468923268938398564105790146179975706099636054093121251587677554386102884598624227162885820358697335739886408634437467525091703321350160981743447939537854257201185463990502778869327,
    -4431289533216761612261326944340493539781209009798393729547997827448560736877045387833343878443887913468187561922302906093188026081389547261312164091517275514487072752528073013786524936248719359617144099496809464304923911244629805038668329678932545382146865861635841322431237676360104357763346758303847469896671374602868126966731462520551915047354581273238885845261476216732033578595007428715132609844716751485613222866518713035039530320670978434751359390574322856117597069,
    69549170966306497188580245024219475215946569971723997756427545523510800122070558515244322606018868999769425465310851583834196061769300793663367091961494248008188827615249799015887902382796730807812884049162826777215997152172105130855923882112198166051615109561752759463016948418295015964706285473694007239942228254664407205497690794944621723776440173719377865325914821785176765781322820818789370366909659215686280758591649697982302083018688513106202149407287503854879815,
    -813590313973645693626143929099682934803510070872564718541361340463865885302698795990454431451059347797467298311147263888575156257197566224650991546165924994858534841870244664891908340392759964669000703301499115900971771961183610093578270684968143142900480339121023420112238614333725992711132171008499622439344329397819199545794987494970523921588506612620310203941320049302567636018816297542988566154546963689004269745047251864964519681030336961427289145803258871504747,
    7118632494157465732542427196494436191789968557488412447063436144784886018876054978532469051640682989396039319121917330261544243298065671577307809331682578155562683128455449970461746461590372750616003696165411413845266906288644382078032941483327908592459888907899960154853006759930924981463523997205346914421656678206695263198647755458796576995214745389546739320222715544187537981062905312647074225399122852656893464182879401334021413043242477587500444516921648151417,
    -46358293068706239501683917365106550530556940322552958172908004358989742705954401866351293753871281151627066865943023990404210637205640581875531380133485599803495337104849116567211469121773051265544854285484053908431765184319807626665113189494654409669986751952181585174313173468758158150745862587152281141051698232440903679909433015709845666248200136006903695707348988517233435678357719026995790221544201519546031697709396306447910120517533553673610524676012499321,
    221320675495796201158885472378506780535617810884338617776583020932919220613188078074492513252910890362957337824052939125650643459668189571026355756429220706778043944267649898788860351041429743016715821272074574807078868417524536595287750672045419044626388008532428852405198739093842564703300897597517942466804566178608464552686350206183513914822514473993974368777483311903312144034025570840922116705233534952224489380638216834844621073958487174013629684662519962,
    -751826433538413181093442381921658110353588536760277875811895759274613861586483982195321506254651602690360061668426537944498055798868958294657581042056021142958304746841778422356482336266081611637259290370997657233234648220886483272358754011330276560175463758775544019258019920643425958865672689912026232619597239990787002444188666509803497711731721807544143131957927797751761522169443436590655154100935465864037020464314039365865368883322180480899298458429538,
    1719694334004078834943797355481861694862438054626848978286183904013904890091176697210238804665757025116505346466802216331350577805488582356582473085385603957820328573134727158213255721722288819564199149324231945147810951430988804019445007884582798147823278109691893581306226554868268844374882244741895952997546592493967413205632737318402895043824122278409463061441093151979106243480697107075554230442619077395776154949543033439292370877014582492736113168101,
    -2373430047697104757686771114379378229578524989508821122005213802096348356321971563399835933921442373701505723034952347559642660293179479006558244313976459324858799733079179924926723211290696270786036602606411863585543835300344347118316873160437536307174909441739185625774232100331996721699981515657136716731099022206828430800551932393659628944851044131813550695463731730963000283855275875811248997995664836492551216603535819379506133742808331283674539849,
    1492815546105355332050725779702037535759251204194366875509634290940310477134241755015967497702076352553642050131888531576483929227241355477639378750399318572598061588341154910670230936112943450829208202750163797562326488443353110281846203274476507530260003012055211519156506019386404170944207481844147614263042469979852883867178844980890502377920997884557700466470657992999130241618367379228182189947522563191404664039799601900666272097722292502951976
  ]
]


/- The table of signed integer rows below is a certificate. The checker
multiplies it into the sample Hankel matrix. No elimination is trusted. -/
def sample (i : ℕ) : ℕ := wants[i]?.getD 0

def allBelow (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => allBelow f n && f n

theorem allBelow_spec (f : ℕ → Bool) (n : ℕ) (h : allBelow f n = true) (i : ℕ) (hi : i < n) :
    f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allBelow, Bool.and_eq_true] at h
    by_cases hv : i = n
    · exact hv.symm ▸ h.2
    · exact ih h.1 (by omega)

def coeff (i j : ℕ) : ℤ := (rows[i]?.getD [])[j]?.getD 0
def entry (i j : ℕ) : ℤ := sample (i+j+1)

def dot (i j : ℕ) : ℕ → ℤ
  | 0 => 0
  | n+1 => dot i j n + coeff i n * entry n j

def checkCell (i j : ℕ) : Bool :=
  if i < j then decide (coeff i j = 0)
  else if j < i then decide (dot i j 17 = 0)
  else decide (0 < coeff i i) &&
    (if i < 16 then decide (0 < dot i i 17) else decide (dot i i 17 < 0))

theorem sign_check :
    allBelow (fun i => allBelow (checkCell i) 17) 17 = true := by decide +kernel

theorem checked (i j : Fin 17) : checkCell i j = true :=
  allBelow_spec _ _ (allBelow_spec _ _ sign_check i i.isLt) j j.isLt

def L : Matrix (Fin 17) (Fin 17) ℤ := Matrix.of fun i j => coeff i j
def H : Matrix (Fin 17) (Fin 17) ℤ := Matrix.of fun i j => entry i j

theorem prod_entry (i j : Fin 17) : (L * H) i j = dot i j 17 := by
  have form (n : ℕ) : dot i j n = ∑ r ∈ range n, coeff i r * entry r j := by
    induction n with
    | zero => simp [dot]
    | succ n ih => rw [dot, ih, sum_range_succ]
  rw [form, Finset.sum_range, Matrix.mul_apply]
  rfl

theorem lower : L.IsLowerTriangular := by
  intro i j hij
  have h : i.val < j.val := hij
  change coeff i j = 0
  simpa [checkCell,h] using checked i j

theorem upper : (L * H).IsUpperTriangular := by
  intro i j hij
  have h : j.val < i.val := hij
  rw [prod_entry]
  simpa [checkCell, h, not_lt.mpr (Nat.le_of_lt h)] using checked i j

theorem diagonals (i : Fin 17) :
    0 < L i i ∧ (if i.val < 16 then 0 < (L * H) i i else (L * H) i i < 0) := by
  rw [prod_entry]
  change 0 < coeff i i ∧ _
  by_cases h : i.val < 16 <;> simpa [checkCell,h] using checked i i

theorem determinant_neg : H.det < 0 := by
  have hL : 0 < L.det := by
    rw [Matrix.det_of_isLowerTriangular L lower]
    exact Finset.prod_pos fun i _ => (diagonals i).1
  have hU : (L * H).det < 0 := by
    rw [Matrix.det_of_isUpperTriangular upper, Fin.prod_univ_castSucc]
    apply mul_neg_of_pos_of_neg
    · apply Finset.prod_pos
      intro i _
      have hi := (diagonals i.castSucc).2
      rw [if_pos (show i.castSucc.val < 16 from i.isLt)] at hi
      exact hi
    · have ht := (diagonals (Fin.last 16)).2
      rw [if_neg (by decide)] at ht
      exact ht
  rw [Matrix.det_mul] at hU
  exact lt_of_not_ge fun h => (not_lt_of_ge (mul_nonneg hL.le h)) hU


/-- Compare every low digit with the supplied data in a single kernel check. -/
def sampleCheck (n : ℕ) : Bool :=
  get (tbl 170) (5*(n+1)) 0 0 % B == sample n

theorem table_check : allBelow sampleCheck 34 = true := by decide +kernel

theorem first_34 (i : ℕ) (hi : i < 34) :
    gradingCount (5*(i+1)) = sample i := by
  rw [gradingCount_eq, count_readout _ (by omega)]
  exact beq_iff_eq.mp (allBelow_spec _ _ table_check i hi)

/-- Okada's strict lower and weak upper slope constraints, with denominators cleared. -/
def admissible (m p q : ℕ) : Prop :=
  3 ≤ m ∧ 2 ≤ q ∧ q < p ∧ 2*p ≤ m*q ∧ Nat.Coprime p q

/-- true denotes E and false denotes N. -/
def rationalRun (p q : ℕ) : List Bool :=
  (List.range q).flatMap fun i =>
    true :: List.replicate ((i+1)*p/q - i*p/q) false

theorem eligible : admissible 3 3 2 := by unfold admissible; decide

theorem floor_word : rationalRun 3 2 = [true,false,true,false,false] := by decide

theorem phase_eq (a : ℕ) :
    east a = ((rationalRun 3 2)[a % 5]?).getD false := by
  have h : ∀ i : Fin 5, (i.val == 0 || i.val == 2) =
      ((rationalRun 3 2)[i.val]?).getD false := by decide
  exact h ⟨a%5, by omega⟩

theorem grade_colors (j : ℕ) : colors j = Nat.choose 3 j := by
  by_cases hj : 3 < j
  · rw [Nat.choose_eq_zero_of_lt hj]
    unfold colors
    split_ifs <;> omega
  · have h : ∀ i : Fin 4, colors i.val = Nat.choose 3 i.val := by decide
    exact h ⟨j,by omega⟩

theorem letter_multiplicity (j : ℕ) :
    #{c : Fin 8 | grade c = j} = Nat.choose 3 j := by
  by_cases hj : 3 < j
  · rw [Nat.choose_eq_zero_of_lt hj]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_of_forall_notMem
    intro c hc
    have hm : grade c = j := (Finset.mem_filter.mp hc).2
    unfold grade at hm
    split_ifs at hm <;> omega
  · have h : ∀ i : Fin 4, #{c : Fin 8 | grade c = i.val} = Nat.choose 3 i.val := by
      decide +kernel
    exact h ⟨j,by omega⟩

/-- The surplus-zero connected count on n unrotated periods, for m=3. -/
def rationalCount (n : ℕ) : ℕ := gradingCount ((rationalRun 3 2).length * n)

/-- Square minors of the matrix in Definition 8.1 at the selected parameters. -/
def minor {k : ℕ} (r s : Fin k → ℕ) : ℤ :=
  (Matrix.of fun i j => (rationalCount (r i + s j + 1) : ℤ)).det

def rowIndex (i : Fin 17) : ℕ := i.val
def colIndex (i : Fin 17) : ℕ := i.val+1

theorem rows_strict : StrictMono rowIndex := fun _ _ h => h
theorem cols_strict : StrictMono colIndex := fun _ _ h => Nat.succ_lt_succ h

theorem shifted_negative : minor rowIndex colIndex < 0 := by
  have heq : (Matrix.of fun i j =>
      (rationalCount (rowIndex i + colIndex j + 1) : ℤ)) = H := by
    ext i j
    change (gradingCount ((rationalRun 3 2).length * (i.val + (j.val+1) + 1)) : ℤ) =
      (sample (i.val+j.val+1) : ℤ)
    rw [show (rationalRun 3 2).length = 5 by decide, ← Nat.add_assoc i.val j.val 1,
      first_34 _ (by omega)]
  unfold minor
  rw [heq]
  exact determinant_neg

/-- This is the negation of the all-minors assertion at an admissible triple. -/
theorem counterexample :
    admissible 3 3 2 ∧
    ¬ (∀ k : ℕ, 1 ≤ k → ∀ (r s : Fin k → ℕ),
      StrictMono r → StrictMono s → 0 < minor r s) := by
  refine ⟨eligible, fun h => ?_⟩
  exact (not_lt_of_ge shifted_negative.le)
    (h 17 (by decide) rowIndex colIndex rows_strict cols_strict)

end Okada


#print axioms Okada.down_length
#print axioms Okada.spend_length
#print axioms Okada.graft_length
#print axioms Okada.collect_sum
#print axioms Okada.collect_congr
#print axioms Okada.bags_step
#print axioms Okada.bags_zero
#print axioms Okada.count_down
#print axioms Okada.count_bump
#print axioms Okada.count_spend
#print axioms Okada.count_graft
#print axioms Okada.split_long
#print axioms Okada.split_direct
#print axioms Okada.triangle
#print axioms Okada.split_closed
#print axioms Okada.split_children
#print axioms Okada.pending_split
#print axioms Okada.connected_eq
#print axioms Okada.bags_bound
#print axioms Okada.bags_small
#print axioms Okada.enc_append
#print axioms Okada.enc_zeros
#print axioms Okada.enc_map
#print axioms Okada.enc_bump
#print axioms Okada.enc_graft
#print axioms Okada.enc_split
#print axioms Okada.enc_mod
#print axioms Okada.enc_down
#print axioms Okada.enc_spend
#print axioms Okada.bags_invalid
#print axioms Okada.bags_periodic
#print axioms Okada.sumN_eq
#print axioms Okada.force_eq
#print axioms Okada.get_spec
#print axioms Okada.enc_row
#print axioms Okada.enc_table
#print axioms Okada.count_readout
#print axioms Okada.pay_hit
#print axioms Okada.push_hit
#print axioms Okada.rise_hit
#print axioms Okada.direct_words
#print axioms Okada.merged_hit
#print axioms Okada.resume_live
#print axioms Okada.run_next
#print axioms Okada.words_pending
#print axioms Okada.gradingCount_eq
#print axioms Okada.allBelow_spec
#print axioms Okada.sign_check
#print axioms Okada.checked
#print axioms Okada.prod_entry
#print axioms Okada.lower
#print axioms Okada.upper
#print axioms Okada.diagonals
#print axioms Okada.determinant_neg
#print axioms Okada.table_check
#print axioms Okada.first_34
#print axioms Okada.eligible
#print axioms Okada.floor_word
#print axioms Okada.phase_eq
#print axioms Okada.grade_colors
#print axioms Okada.letter_multiplicity
#print axioms Okada.rows_strict
#print axioms Okada.cols_strict
#print axioms Okada.shifted_negative
#print axioms Okada.counterexample

/-!
## From the definition by last boundaries to the original filter

An edge at offset i is source edge i+1. Its pre-edge boundary is i and
its post-edge boundary is i+1. Each operation below on a word of length n
only looks at offsets less than n. The direction true is east.
-/
namespace Okada
open Finset

structure Trace where
  dir : ℕ → Bool
  g : ℕ → ℕ

/-- Integer prefix height. Each north decreases it by one, irrespective of grade. -/
def height (x : Trace) : ℕ → ℤ
  | 0 => 0
  | i+1 => if x.dir i then height x i + x.g i else height x i - 1

/-- Integer boundary balance, also the edge balance at the post-edge boundary. -/
def balance (x : Trace) : ℕ → ℤ
  | 0 => 0
  | i+1 => if x.dir i then balance x i + 1 else balance x i - x.g i

/-- The recursive updates give the two integer formulas on the entire prefix. -/
theorem height_prefix (x : Trace) (n : ℕ) :
    height x n = (∑ i ∈ range n, if x.dir i then (x.g i : ℤ) else 0) -
      (#{i ∈ range n | x.dir i = false} : ℤ) := by
  rw [← sum_boole]
  induction n with
  | zero => simp [height]
  | succ n ih =>
    rw [height, ih, sum_range_succ, sum_range_succ]
    cases x.dir n <;> simp <;> omega

theorem balance_prefix (x : Trace) (n : ℕ) :
    balance x n = (#{i ∈ range n | x.dir i = true} : ℤ) -
      ∑ i ∈ range n, if x.dir i = false then (x.g i : ℤ) else 0 := by
  rw [← sum_boole]
  induction n with
  | zero => simp [balance]
  | succ n ih =>
    rw [balance, ih, sum_range_succ, sum_range_succ]
    cases x.dir n <;> simp <;> omega

def Nonnegative (x : Trace) (n : ℕ) : Prop :=
  ∀ i ≤ n, 0 ≤ height x i

/-- The greatest eligible boundary strictly before boundary r+1. -/
def LastBoundary (x : Trace) (b r : ℕ) : Prop :=
  b ≤ r ∧ height x b ≤ height x (r+1) ∧
    ∀ i, b < i → i ≤ r → height x (r+1) < height x i

/-- Graph of the precursor map. The north at offset r is assigned to offset b. -/
def Assigned (x : Trace) (b r : ℕ) : Prop :=
  x.dir r = false ∧ Nonnegative x (r+1) ∧ LastBoundary x b r

def HasPrecursors (x : Trace) (n : ℕ) : Prop :=
  ∀ r < n, x.dir r = false → ∃ b, Assigned x b r

/-- Occurrence indices in the inverse image of an east, up through boundary n. -/
noncomputable def fiber (x : Trace) (n b : ℕ) : Finset ℕ := by
  classical
  exact (range n).filter (Assigned x b)

def NodeRoot (x : Trace) (n b : ℕ) : Prop :=
  b < n ∧ x.dir b = true ∧ HasPrecursors x n ∧
    (fiber x n b).card = x.g b ∧ 0 < x.g b

def NodeEnd (x : Trace) (n b r : ℕ) : Prop :=
  r ∈ fiber x n b ∧ ∀ t ∈ fiber x n b, t ≤ r

/-- The node covers boundaries b through r+1, here required to be 0 through n. -/
def Spanning (x : Trace) (n : ℕ) : Prop :=
  ∃ b r, NodeRoot x n b ∧ NodeEnd x n b r ∧ b = 0 ∧ r+1 = n

def NodeBalances (x : Trace) (n : ℕ) : Prop :=
  ∀ b, NodeRoot x n b → ∀ r ∈ fiber x n b, balance x (b+1) ≤ balance x (r+1)

/-- Connectedness with zero surplus, before specifying a palette or a path. -/
def SourceTrace (x : Trace) (n : ℕ) : Prop :=
  HasPrecursors x n ∧ NodeBalances x n ∧ Spanning x n ∧ balance x n - 1 = 0

variable {x : Trace} {n b c r t : ℕ}

theorem mem_fiber : r ∈ fiber x n b ↔ r < n ∧ Assigned x b r := by
  classical
  simp [fiber]

theorem assigned_unique (h : Assigned x b r) (k : Assigned x c r) : b = c := by
  rcases h.2.2 with ⟨hb, lb, ub⟩
  rcases k.2.2 with ⟨hc, lc, uc⟩
  rcases lt_trichotomy b c with he|he|he
  · exact False.elim ((not_lt_of_ge lc) (ub c he hc))
  · exact he
  · exact False.elim ((not_lt_of_ge lb) (uc b he hb))

theorem assigned_exists (hn : Nonnegative x (r+1)) (hd : x.dir r = false) :
    ∃ b, Assigned x b r := by
  classical
  let s := (range (r+1)).filter fun k => height x k ≤ height x (r+1)
  have hs : s.Nonempty := ⟨0, mem_filter.mpr
    ⟨mem_range.mpr (by omega), show (0 : ℤ) ≤ _ from hn _ le_rfl⟩⟩
  have hm := mem_filter.mp (max'_mem s hs)
  refine ⟨s.max' hs, hd, hn, Nat.le_of_lt_succ (mem_range.mp hm.1), hm.2, ?_⟩
  intro i hi hir
  exact lt_of_not_ge fun he => (not_le_of_gt hi)
    (le_max' s i (mem_filter.mpr ⟨mem_range.mpr (by omega), he⟩))

theorem assigned_east (ha : Assigned x b r) :
    b < r ∧ x.dir b = true ∧ height x b ≤ height x (r+1) ∧
      height x (r+1) < height x b + x.g b ∧ 0 < x.g b := by
  rcases ha with ⟨hr, _, hb, hl, hu⟩
  have he : height x (r+1) = height x r - 1 := by simp [height, hr]
  have hbr : b < r := by
    by_contra h
    obtain rfl : b = r := by omega
    omega
  have hu' := hu (b+1) (by omega) hbr
  cases hd : x.dir b with
  | false =>
    have : height x (b+1) = height x b - 1 := by simp [height, hd]
    omega
  | true =>
    have : height x (b+1) = height x b + x.g b := by simp [height, hd]
    exact ⟨hbr, rfl, hl, by omega, by omega⟩

/-- Zero-based slot within the jump at b. Its absolute lower level is H(r+1). -/
def slot (x : Trace) (b r : ℕ) : ℕ := (height x (r+1) - height x b).toNat

theorem slot_lt (h : Assigned x b r) : slot x b r < x.g b := by
  have := assigned_east h
  unfold slot
  omega

theorem slot_injective (h : Assigned x b r) (k : Assigned x b t)
    (he : slot x b r = slot x b t) : r = t := by
  unfold slot at he
  rcases h.2.2 with ⟨hr, lr, ur⟩
  rcases k.2.2 with ⟨ht, lt, ut⟩
  rcases lt_trichotomy r t with hl|hl|hl
  · have := ut (r+1) (by omega) hl
    omega
  · exact hl
  · have := ur (t+1) (by omega) hl
    omega

/-- Each level crossed by a positive east is used at its first subsequent
downcrossing. This works for jumps of any size, independently of balances. -/
theorem slot_hit (hn : Nonnegative x n) (hd : x.dir b = true)
    (hk : ∃ k, b < k ∧ k ≤ n ∧ height x k ≤ height x b)
    {a : ℕ} (ha : a < x.g b) :
    ∃ r ∈ fiber x n b, slot x b r = a := by
  classical
  let level := height x b + (a : ℤ)
  have hex : ∃ i, b < i ∧ i ≤ n ∧ height x i ≤ level := by
    obtain ⟨k, hbk, hkn, hl⟩ := hk
    exact ⟨k, hbk, hkn, by unfold level; omega⟩
  obtain ⟨r, hr⟩ : ∃ r, Nat.find hex = r+1 := by
    have := Nat.find_spec hex
    exact ⟨Nat.find hex - 1, by omega⟩
  have hmin := Nat.find_spec hex
  rw [hr] at hmin
  rcases hmin with ⟨hbr, hrn, hl⟩
  have hprev : ∀ i, b < i → i ≤ r → level < height x i := by
    intro i hi hi'
    exact lt_of_not_ge fun h => Nat.find_min hex (m := i) (by omega) ⟨hi, by omega, h⟩
  have hup : height x (b+1) = height x b + x.g b := by simp [height, hd]
  have hbr' : b < r := by
    by_contra he
    have : b = r := by omega
    rw [← this, hup] at hl
    unfold level at hl
    omega
  have hp := hprev r hbr' le_rfl
  have hd' : x.dir r = false := by
    cases he : x.dir r with
    | false => rfl
    | true => simp [height, he] at hl; omega
  have heq : height x (r+1) = level := by
    have : height x (r+1) = height x r - 1 := by simp [height, hd']
    omega
  refine ⟨r, mem_fiber.mpr ⟨hrn, hd', fun i hi => hn i (by omega),
    by omega, by rw [heq]; unfold level; omega, by rw [heq]; exact hprev⟩, ?_⟩
  rw [slot, heq]
  unfold level
  omega

/-- A positive east is fully assigned exactly when the height has returned
to its pre-edge level or below. No return assumption is used for injectivity. -/
theorem fiber_full_iff (hn : Nonnegative x n) (hd : x.dir b = true) (hg : 0 < x.g b) :
    (fiber x n b).card = x.g b ↔
      ∃ k, b < k ∧ k ≤ n ∧ height x k ≤ height x b := by
  have hc : ((fiber x n b).image (slot x b)).card = (fiber x n b).card :=
    card_image_of_injOn fun _ hr _ ht he =>
      slot_injective (mem_fiber.mp hr).2 (mem_fiber.mp ht).2 he
  have hsub : (fiber x n b).image (slot x b) ⊆ range (x.g b) := by
    intro i hi
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (slot_lt (mem_fiber.mp hr).2)
  constructor
  · intro hall
    have hsurj := eq_of_subset_of_card_le hsub (by rw [hc, hall, card_range])
    have hz : 0 ∈ (fiber x n b).image (slot x b) := by rw [hsurj]; exact mem_range.mpr hg
    obtain ⟨r, hr, he⟩ := mem_image.mp hz
    obtain ⟨hrn, ha⟩ := mem_fiber.mp hr
    have := ha.2.2.1
    unfold slot at he
    exact ⟨r+1, by omega, hrn, by omega⟩
  · intro hk
    have heq := Subset.antisymm hsub (fun i hi =>
      mem_image.mpr (slot_hit hn hd hk (mem_range.mp hi)))
    rw [← hc, heq, card_range]

/-- A nontrivial first return. Length one with a zero-grade east is excluded. -/
def FirstReturn (x : Trace) (n : ℕ) : Prop :=
  1 < n ∧ height x n = 0 ∧ ∀ i, 0 < i → i < n → 0 < height x i

def PaidStep (x : Trace) (r : ℕ) : Prop :=
  ∀ b, Assigned x b r → balance x (b+1) ≤ balance x (r+1)

def Paid (x : Trace) (n : ℕ) : Prop :=
  ∀ r < n, PaidStep x r

theorem return_nonnegative (h : FirstReturn x n) : Nonnegative x n := by
  intro i hi
  rcases h with ⟨_, hz, hp⟩
  by_cases he : i = 0
  · subst i; exact le_rfl
  by_cases he' : i = n
  · rw [he', hz]
  exact le_of_lt (hp i (by omega) (by omega))

theorem return_precursors (h : FirstReturn x n) : HasPrecursors x n :=
  fun r hr hd => assigned_exists (fun i hi => return_nonnegative h i (by omega)) hd

theorem return_node (h : FirstReturn x n) (hb : b < n)
    (hd : x.dir b = true) (hg : 0 < x.g b) : NodeRoot x n b := by
  have hn := return_nonnegative h
  refine ⟨hb, hd, return_precursors h, (fiber_full_iff hn hd hg).mpr ?_, hg⟩
  exact ⟨n, hb, le_rfl, by rw [h.2.1]; exact hn b hb.le⟩

theorem spanning_iff_return : Spanning x n ↔ FirstReturn x n := by
  constructor
  · rintro ⟨b, r, hnode, hend, rfl, rfl⟩
    obtain ⟨_, ha⟩ := mem_fiber.mp hend.1
    have hpos := (assigned_east ha).1
    obtain ⟨_, hd, _, hc, hg⟩ := hnode
    have hn := ha.2.1
    obtain ⟨k, hk, hkr, hl⟩ := (fiber_full_iff hn hd hg).mp hc
    have h0 : height x 0 = 0 := rfl
    have hlast := hn (r+1) le_rfl
    have hprev := ha.2.2.2.2
    have he : k = r+1 := by
      by_contra hne
      have := hprev k hk (by omega)
      omega
    subst k
    exact ⟨by omega, by omega, fun i hi hir =>
      lt_of_le_of_lt hlast (hprev i hi (by omega))⟩
  · intro h
    cases n with
    | zero => exact False.elim (by have := h.1; omega)
    | succ r =>
      obtain ⟨hr, hz, hp⟩ := h
      have hprev := hp r (by omega) (by omega)
      have hd : x.dir r = false := by
        cases he : x.dir r with
        | false => rfl
        | true => simp [height, he] at hz; omega
      have hret : FirstReturn x (r+1) := ⟨hr, hz, hp⟩
      have ha : Assigned x 0 r :=
        ⟨hd, return_nonnegative hret, Nat.zero_le _, by rw [hz]; exact le_rfl,
          fun i hi hir => by rw [hz]; exact hp i hi (by omega)⟩
      obtain ⟨_, he, _, _, hg⟩ := assigned_east ha
      refine ⟨0, r, return_node hret (by omega) he hg, ⟨mem_fiber.mpr ⟨by omega, ha⟩,
        fun t ht => Nat.le_of_lt_succ (mem_fiber.mp ht).1⟩, rfl, rfl⟩

theorem node_balances_iff_paid (h : FirstReturn x n) :
    NodeBalances x n ↔ Paid x n := by
  constructor
  · intro hbal r hr b ha
    obtain ⟨hbr, hd, _, _, hg⟩ := assigned_east ha
    exact hbal b (return_node h (by omega) hd hg) r (mem_fiber.mpr ⟨hr, ha⟩)
  · intro hpaid b _ r hr
    exact hpaid r (mem_fiber.mp hr).1 b (mem_fiber.mp hr).2

theorem source_trace_iff :
    SourceTrace x n ↔ FirstReturn x n ∧ Paid x n ∧ balance x n = 1 := by
  constructor
  · rintro ⟨_, hbal, hs, hz⟩
    have h := spanning_iff_return.mp hs
    exact ⟨h, (node_balances_iff_paid h).mp hbal, by omega⟩
  · rintro ⟨h, hpaid, hz⟩
    exact ⟨return_precursors h, (node_balances_iff_paid h).mpr hpaid,
      spanning_iff_return.mpr h, by omega⟩

/-!
## The prefix invariant

The top frame has one slot for each level from H(b) to H(n)-1.
No intermediate height fell below H(n), so the top slot survives.
The tail is certified at boundary b, just before the active east opened.
In particular its credit is frozen there. The indices in this relation
are witnesses in the proof, with no change to the original Stack type.
-/
inductive Frames (x : Trace) : ℕ → Stack → Prop where
  | empty : Frames x 0 []
  | frame {b n j d : ℕ} {s : Stack}
      (tail : Frames x b s) (earlier : b < n) (dir : x.dir b = true)
      (debt : height x n = height x b + ↑(j+1 : ℕ))
      (survives : ∀ i, b < i → i ≤ n → height x n ≤ height x i)
      (credit : balance x n = balance x (b+1) + d) :
      Frames x n ((j+1,d)::s)

def Live (x : Trace) (n : ℕ) : Prop :=
  (∀ i, 0 < i → i ≤ n → 0 < height x i) ∧ Paid x n

def LiveStep (x : Trace) (n : ℕ) : Prop :=
  0 < height x (n+1) ∧ PaidStep x n

def Closes (x : Trace) (n : ℕ) : Prop :=
  0 < n ∧ height x (n+1) = 0 ∧ PaidStep x n ∧ balance x (n+1) = 1

theorem live_nonnegative (h : Live x n) : Nonnegative x n := by
  intro i hi
  cases i with
  | zero => exact le_rfl
  | succ i => exact le_of_lt (h.1 _ (by omega) hi)

theorem paid_succ : Paid x (n+1) ↔ Paid x n ∧ PaidStep x n := by
  constructor
  · exact fun h => ⟨fun r hr => h r (by omega), h n (by omega)⟩
  · rintro ⟨h, hn⟩ r hr
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hr) with rfl|hlt
    · exact hn
    · exact h r hlt

theorem live_succ : Live x (n+1) ↔ Live x n ∧ LiveStep x n := by
  unfold Live LiveStep
  rw [paid_succ]
  constructor
  · rintro ⟨h, hp, hs⟩
    exact ⟨⟨fun i hi hl => h i hi (by omega), hp⟩, h _ (by omega) le_rfl, hs⟩
  · rintro ⟨⟨h, hp⟩, hn, hs⟩
    refine ⟨?_, hp, hs⟩
    intro i hi hl
    rcases Nat.eq_or_lt_of_le hl with rfl|hlt
    · exact hn
    · exact h i hi (by omega)

theorem source_succ : SourceTrace x (n+1) ↔ Live x n ∧ Closes x n := by
  rw [source_trace_iff, paid_succ]
  constructor
  · rintro ⟨⟨hn, hz, hp⟩, ⟨hpaid, hs⟩, hb⟩
    exact ⟨⟨fun i hi hl => hp i hi (by omega), hpaid⟩, by omega, hz, hs, hb⟩
  · rintro ⟨⟨hp, hpaid⟩, hn, hz, hs, hb⟩
    exact ⟨⟨by omega, hz, fun i hi hl => hp i hi (by omega)⟩, ⟨hpaid, hs⟩, hb⟩

/-- The actual top at a north step is the unique precursor. The comparison
is made after paying for the north, relative to the balance after the east. -/
theorem top_owner {j d : ℕ} (hl : Live x n) (hd : x.dir n = false) (hbn : b < n)
    (debt : height x n = height x b + ↑(j+1 : ℕ))
    (hs : ∀ i, b < i → i ≤ n → height x n ≤ height x i)
    (credit : balance x n = balance x (b+1) + d) :
    Assigned x b n ∧ (PaidStep x n ↔ x.g n ≤ d) := by
  have hh : height x (n+1) = height x n - 1 := by simp [height, hd]
  have hb : balance x (n+1) = balance x n - x.g n := by simp [balance, hd]
  have hbase := live_nonnegative hl b hbn.le
  have ha : Assigned x b n := by
    refine ⟨hd, ?_, hbn.le, by omega, fun i hi hl' => ?_⟩
    · intro i hi
      rcases Nat.eq_or_lt_of_le hi with rfl|hlt
      · omega
      · exact live_nonnegative hl i (by omega)
    · have := hs i hi hl'
      omega
  refine ⟨ha, ?_, ?_⟩
  · intro hp
    have := hp b ha
    omega
  · intro hk c hc
    rw [assigned_unique hc ha]
    omega

/-- A failed computation rules out the condition. A successful one certifies
both the condition and the invariant for the exact output stack. -/
def Represents (x : Trace) (n : ℕ) (p : Prop) : Option Stack → Prop
  | none => ¬p
  | some s => p ∧ Frames x n s

variable {s : Stack}

theorem east_transition (hl : Live x n) (hf : Frames x n s) (hd : x.dir n = true) :
    Represents x (n+1) (LiveStep x n)
      ((consume true (x.g n) s).bind (resumeFrame true)) ∧
    (consume true (x.g n) s = some [(0,0)] ↔ Closes x n) := by
  have hh : height x (n+1) = height x n + x.g n := by simp [height, hd]
  have hb : balance x (n+1) = balance x n + 1 := by simp [balance, hd]
  have hp : PaidStep x n := by
    intro b ha
    exact False.elim (Bool.noConfusion (hd.symm.trans ha.1))
  have hn := live_nonnegative hl n le_rfl
  have hc : ¬Closes x n := by
    rintro ⟨hpos, hz, _⟩
    have := hl.1 n hpos le_rfl
    omega
  cases hk : x.g n with
  | succ j =>
    -- Push a whole block, suspending the previous stack at boundary n.
    simp [consume, resumeFrame, Represents, LiveStep, hp, hc]
    refine ⟨by omega, .frame hf (by omega) hd (by omega) ?_ (by omega)⟩
    intro i hi hl'
    rw [show i = n+1 by omega]
  | zero =>
    -- A leaf adds one credit to a live top. It cannot open a root.
    cases hf with
    | empty => simp [consume, Represents, LiveStep, height, hd, hk, hc]
    | @frame b n j d s tail hbn he hdebt hs hcredit =>
      have hpos := hl.1 n (by omega) le_rfl
      simp [consume, resumeFrame, Represents, LiveStep, hp, hc]
      refine ⟨by omega, .frame tail (by omega) he (by omega) ?_ (by omega)⟩
      intro i hi hl'
      rcases Nat.eq_or_lt_of_le hl' with rfl|hlt
      · exact le_rfl
      · have := hs i hi (by omega)
        omega

theorem north_transition (hl : Live x n) (hf : Frames x n s) (hd : x.dir n = false) :
    Represents x (n+1) (LiveStep x n)
      ((consume false (x.g n) s).bind (resumeFrame false)) ∧
    (consume false (x.g n) s = some [(0,0)] ↔ Closes x n) := by
  have hh : height x (n+1) = height x n - 1 := by simp [height, hd]
  have hb : balance x (n+1) = balance x n - x.g n := by simp [balance, hd]
  cases hf with
  | empty => simp [consume, Represents, LiveStep, Closes, height, hd]
  | @frame b n j d s tail hbn he hdebt hs hcredit =>
    have hp := (top_owner hl hd hbn hdebt hs hcredit).2
    have hbase := live_nonnegative hl b hbn.le
    by_cases hk : x.g n ≤ d
    · cases j with
      | succ j =>
        have hpos : 0 < height x (n+1) := by omega
        have hc : ¬ Closes x n := fun h => (ne_of_gt hpos) h.2.1
        simp [consume, hk, resumeFrame, Represents, LiveStep, hp, hpos, hc]
        refine .frame tail (by omega) he (by omega) ?_ (by omega)
        intro i hi hl'
        rcases Nat.eq_or_lt_of_le hl' with rfl|hlt
        · exact le_rfl
        · have := hs i hi (by omega)
          omega
      | zero =>
        have hret : height x (n+1) = height x b := by omega
        have heast : balance x (b+1) = balance x b + 1 := by simp [balance, he]
        cases tail with
        | empty =>
          -- The root is finished. Resumption fails even if the final test succeeds.
          have hzero : height x 0 = 0 := rfl
          have hbzero : balance x 0 = 0 := rfl
          simp [consume, hk, resumeFrame, Represents, LiveStep, Closes, hp, hret, hzero, hbn]
          omega
        | @frame c b k v u rest hcb hc hparent hsurv hstored =>
          -- The parent's credit resumes as v + (d - x.g n) + 1.
          have hpos : 0 < height x (n+1) := by
            have := hl.1 b (by omega) hbn.le
            omega
          have hnc : ¬ Closes x n := fun h => (ne_of_gt hpos) h.2.1
          simp [consume, hk, resumeFrame, Represents, LiveStep, hp, hpos, hnc]
          refine .frame rest (by omega) hc (by omega) ?_ (by omega)
          intro i hi hl'
          by_cases hib : i ≤ b
          · rw [hret]; exact hsurv i hi hib
          rcases Nat.eq_or_lt_of_le hl' with rfl|hlt
          · exact le_rfl
          · have := hs i (by omega) (by omega)
            omega
    · simp [consume, hk, Represents, LiveStep, Closes, hp]

theorem transition (hl : Live x n) (hf : Frames x n s) :
    Represents x (n+1) (LiveStep x n)
      ((consume (x.dir n) (x.g n) s).bind (resumeFrame (x.dir n))) ∧
    (consume (x.dir n) (x.g n) s = some [(0,0)] ↔ Closes x n) := by
  cases hd : x.dir n with
  | true => exact east_transition hl hf hd
  | false => exact north_transition hl hf hd

/-!
## Color functions and chronological reading

Grades and colors are natural numbers. The palette imposes exactly the two
bounds on the one-based color, with no separate restriction on the grade.
-/
structure Colored (m : ℕ) where
  g : ℕ
  color : ℕ
  positive : 1 ≤ color
  bound : color ≤ Nat.choose m g

theorem colored_grade_le {m : ℕ} (c : Colored m) : c.g ≤ m := by
  by_contra h
  have hb := c.bound
  rw [Nat.choose_eq_zero_of_lt (by omega)] at hb
  have := c.positive
  omega

/-- Finiteness follows from the color bound. Grades above m have no colors. -/
def colorBox (m : ℕ) : Colored m ≃ (Σ g : Fin (m+1), Fin (Nat.choose m g.val)) where
  toFun c := ⟨⟨c.g, Nat.lt_succ_of_le (colored_grade_le c)⟩,
    ⟨c.color - 1, by
      change c.color - 1 < Nat.choose m c.g
      have := c.positive
      have := c.bound
      omega⟩⟩
  invFun p := ⟨p.1.val, p.2.val + 1, Nat.succ_pos _, p.2.isLt⟩
  left_inv c := by
    cases c with
    | mk g k hk hbound =>
      dsimp
      congr
      omega
  right_inv p := by cases p; rfl

instance coloredFintype (m : ℕ) : Fintype (Colored m) :=
  Fintype.ofEquiv _ (colorBox m).symm

def colorRank (c : Fin 8) : ℕ :=
  if c.val = 0 then 1 else if c.val ≤ 3 then c.val else if c.val ≤ 6 then c.val - 3 else 1

theorem color_rank_bounds (c : Fin 8) :
    1 ≤ colorRank c ∧ colorRank c ≤ Nat.choose 3 (grade c) := by
  have h : ∀ i : Fin 8, 1 ≤ colorRank i ∧ colorRank i ≤ Nat.choose 3 (grade i) := by
    decide +kernel
  exact h c

def decodeLetter (c : Fin 8) : Colored 3 :=
  ⟨grade c, colorRank c, (color_rank_bounds c).1, (color_rank_bounds c).2⟩

def encodeLetter (p : Colored 3) : Fin 8 :=
  ⟨if p.g = 0 then 0 else if p.g = 1 then p.color else if p.g = 2 then p.color+3 else 7,
   by
    have hb := p.bound
    rw [← grade_colors] at hb
    unfold colors at hb
    split_ifs at * <;> omega⟩

theorem encode_decode (c : Fin 8) : encodeLetter (decodeLetter c) = c := by
  have h : ∀ i : Fin 8, encodeLetter (decodeLetter i) = i := by decide +kernel
  exact h c

theorem decode_encode (p : Colored 3) : decodeLetter (encodeLetter p) = p := by
  have hg := colored_grade_le p
  have hb := p.bound
  rw [← grade_colors] at hb
  cases p with
  | mk g k hk h =>
    simp only [colors] at hb
    dsimp only at hg hb
    dsimp only [decodeLetter, encodeLetter, grade, colorRank]
    congr 1 <;> split_ifs at * <;> omega

def palette : Fin 8 ≃ Colored 3 :=
  ⟨decodeLetter, encodeLetter, encode_decode, decode_encode⟩

/-- Unpack the last letter at the last offset. The equivalence gives all
independent functions on edge occurrences, including the empty function. -/
def chronological : (n : ℕ) → Words n ≃ (Fin n → Colored 3)
  | 0 => {
      toFun := fun _ => Fin.elim0
      invFun := fun _ => ()
      left_inv := fun w => by cases w; rfl
      right_inv := fun _ => funext fun i => Fin.elim0 i }
  | n+1 => (Equiv.prodCongr palette (chronological n)).trans
      (Fin.snocEquiv (fun _ : Fin (n+1) => Colored 3))

theorem chronological_last (w : Words (n+1)) :
    chronological (n+1) w (Fin.last n) = decodeLetter w.1 := by
  change Fin.snoc (α := fun _ => Colored 3) (chronological n w.2) (decodeLetter w.1)
    (Fin.last n) = _
  rw [Fin.snoc_last]

theorem chronological_earlier (w : Words (n+1)) (i : Fin n) :
    chronological (n+1) w i.castSucc = chronological n w.2 i := by
  change Fin.snoc (α := fun _ => Colored 3) (chronological n w.2) (decodeLetter w.1)
    i.castSucc = _
  rw [Fin.snoc_castSucc]

def projected {m n : ℕ} (e : ℕ → Bool) (c : Fin n → Colored m) : Trace :=
  ⟨e, fun i => if hi : i < n then (c ⟨i,hi⟩).g else 0⟩

/-- The literal filter on exactly the same finite domain as gradingCount. -/
def sourceOK (n : ℕ) (w : Words n) : Prop :=
  SourceTrace (projected east (chronological n w)) n

def Reads (x : Trace) (n : ℕ) (w : Words n) : Prop :=
  ∀ i : Fin n, x.dir i.val = east i.val ∧ x.g i.val = (chronological n w i).g

theorem reads_projected (w : Words n) :
    Reads (projected east (chronological n w)) n w := by
  intro i
  exact ⟨rfl, by simp [projected]⟩

theorem reads_init {w : Words (n+1)} (h : Reads x (n+1) w) : Reads x n w.2 := by
  intro i
  have he := h i.castSucc
  rw [chronological_earlier] at he
  exact he

theorem reads_last {w : Words (n+1)} (h : Reads x (n+1) w) :
    x.dir n = east n ∧ x.g n = grade w.1 := by
  have he := h (Fin.last n)
  rw [chronological_last] at he
  exact he

/-- Induction over the actual runPrefix, allowing any completion of the trace. -/
theorem run_represents {w : Words n} (h : Reads x n w) :
    Represents x n (Live x n) (runPrefix n w) := by
  induction n with
  | zero =>
    exact ⟨⟨fun i hi hi' => False.elim (by omega), fun r hr => False.elim (by omega)⟩,
      .empty⟩
  | succ n ih =>
    have hi := ih (reads_init h)
    obtain ⟨hd, hg⟩ := reads_last h
    rw [runPrefix, ← hd, ← hg]
    cases hr : runPrefix n w.2 with
    | none =>
      rw [hr] at hi
      change ¬ Live x n at hi
      exact fun h' => hi (live_succ.mp h').1
    | some s =>
      rw [hr] at hi
      change Live x n ∧ Frames x n s at hi
      rw [live_succ, and_iff_right hi.1]
      exact (transition hi.1 hi.2).1

/-- The last consume is left unmerged. Only a sole closing frame with zero
remaining credit has final post-edge balance one and a first return here. -/
theorem final_iff_source {w : Words (n+1)} (h : Reads x (n+1) w) :
    finalState n w = some [(0,0)] ↔ SourceTrace x (n+1) := by
  have hi := run_represents (reads_init h)
  obtain ⟨hd, hg⟩ := reads_last h
  rw [source_succ, finalState, ← hd, ← hg]
  cases hr : runPrefix n w.2 with
  | none =>
    rw [hr] at hi
    change ¬Live x n at hi
    simp [hi]
  | some s =>
    rw [hr] at hi
    change Live x n ∧ Frames x n s at hi
    rw [and_iff_right hi.1]
    exact (transition hi.1 hi.2).2

theorem sourceOK_iff (n : ℕ) (w : Words (n+1)) :
    sourceOK (n+1) w ↔ finalState n w = some [(0,0)] :=
  (final_iff_source (reads_projected w)).symm

theorem source_empty (w : Words 0) : ¬sourceOK 0 w := by
  intro h
  have := (source_trace_iff.mp h).1.1
  omega

theorem sourceOK_on (e : ℕ → Bool) (he : ∀ i < n, e i = east i) (w : Words n) :
    sourceOK n w ↔ SourceTrace (projected e (chronological n w)) n := by
  cases n with
  | zero => simp [sourceOK, source_trace_iff, FirstReturn]
  | succ n =>
    rw [sourceOK_iff]
    apply final_iff_source
    intro i
    exact ⟨he i i.isLt, by simp only [projected, dif_pos i.isLt]⟩

theorem chronological_iff (n : ℕ) (c : Fin (n+1) → Colored 3) :
    SourceTrace (projected east c) (n+1) ↔
      finalState n ((chronological (n+1)).symm c) = some [(0,0)] := by
  rw [← sourceOK_iff, sourceOK, Equiv.apply_symm_apply]

noncomputable def sourceCount (n : ℕ) : ℕ := by
  classical
  exact #{w : Words n | sourceOK n w}

theorem sourceCount_eq (n : ℕ) : sourceCount n = gradingCount n := by
  classical
  cases n with
  | zero => simp [sourceCount, source_empty, gradingCount]
  | succ n =>
    rw [sourceCount, gradingCount]
    exact congrArg Finset.card (filter_congr fun w _ => sourceOK_iff n w)

/-!
## Rational runs and the quantified assertion

Use chronological functions from edge occurrences into the literal palette
for every m. Only the specialization to m = p = 3, q = 2 is evaluated.
-/
noncomputable def ctdColCount (m : ℕ) (e : ℕ → Bool) (n : ℕ) : ℕ := by
  classical
  exact #{c : Fin n → Colored m | SourceTrace (projected e c) n}

theorem ctdColCount_eq (e : ℕ → Bool) (n : ℕ) (hd : ∀ i < n, e i = east i) :
    ctdColCount 3 e n = sourceCount n := by
  classical
  let p := fun c : Fin n → Colored 3 => SourceTrace (projected e c) n
  have he : {w : Words n // sourceOK n w} ≃ {c : Fin n → Colored 3 // p c} :=
    (chronological n).subtypeEquiv (sourceOK_on e hd)
  have h := Fintype.card_congr he
  rw [Fintype.card_subtype, Fintype.card_subtype] at h
  exact h.symm

/-- Translated concatenation preserves directions and appends the new occurrences. -/
def runPower (p q : ℕ) : ℕ → List Bool
  | 0 => []
  | n+1 => runPower p q n ++ rationalRun p q

theorem runPower_length (p q n : ℕ) :
    (runPower p q n).length = (rationalRun p q).length * n := by
  induction n with
  | zero => simp [runPower]
  | succ n ih => rw [runPower, List.length_append, ih, Nat.mul_succ]

theorem runPower_lookup (p q n i : ℕ) (hi : i < (rationalRun p q).length * n) :
    (runPower p q n)[i]? = (rationalRun p q)[i % (rationalRun p q).length]? := by
  induction n with
  | zero => simp at hi
  | succ n ih =>
    rw [runPower, List.getElem?_append, runPower_length]
    split
    · exact ih (by assumption)
    · rw [Nat.mul_succ] at hi
      let d := (rationalRun p q).length
      have hmod : i % d = i - d*n := by
        have hdecomp : i = d*n + (i - d*n) := by unfold d; omega
        calc
          i % d = (d*n + (i - d*n)) % d := congrArg (· % d) hdecomp
          _ = (i - d*n) % d := Nat.mul_add_mod d n _
          _ = i - d*n := Nat.mod_eq_of_lt (by unfold d; omega)
      rw [hmod]

theorem period_direction_eq (n i : ℕ) (hi : i < (rationalRun 3 2).length * n) :
    ((runPower 3 2 n)[i]?).getD false = east i := by
  rw [runPower_lookup 3 2 n i hi, show (rationalRun 3 2).length = 5 by decide]
  exact (phase_eq i).symm

noncomputable def ratCtdColCount (m p q n : ℕ) : ℕ :=
  ctdColCount m (fun i => ((runPower p q n)[i]?).getD false) (runPower p q n).length

theorem ratCtdColCount_eq (n : ℕ) : ratCtdColCount 3 3 2 n = rationalCount n := by
  rw [ratCtdColCount, runPower_length, ctdColCount_eq _ _ (period_direction_eq n),
    sourceCount_eq, rationalCount]

theorem source_first_34 (i : ℕ) (hi : i < 34) :
    ratCtdColCount 3 3 2 (i+1) = sample i := by
  rw [ratCtdColCount_eq, rationalCount, show (rationalRun 3 2).length = 5 by decide]
  exact first_34 i hi

noncomputable def sourceMinor (m p q : ℕ) {k : ℕ} (r s : Fin k → ℕ) : ℤ :=
  (Matrix.of fun i j => (ratCtdColCount m p q (r i + s j + 1) : ℤ)).det

theorem sourceMinor_eq {k : ℕ} (r s : Fin k → ℕ) : sourceMinor 3 3 2 r s = minor r s := by
  simp only [sourceMinor, minor, ratCtdColCount_eq]

theorem source_shifted_negative : sourceMinor 3 3 2 rowIndex colIndex < 0 := by
  rw [sourceMinor_eq]
  exact shifted_negative

theorem source_counterexample :
    admissible 3 3 2 ∧
    ¬ (∀ k : ℕ, 1 ≤ k → ∀ (r s : Fin k → ℕ),
      StrictMono r → StrictMono s → 0 < sourceMinor 3 3 2 r s) := by
  refine ⟨eligible, fun h => ?_⟩
  exact (not_lt_of_ge source_shifted_negative.le)
    (h 17 (by decide) rowIndex colIndex rows_strict cols_strict)

/-- Negation of Conjecture 8.2 for the literal counts, with both index
sequences independent and with the upper slope endpoint included. -/
theorem okada_conjecture_false :
    ¬ (∀ m p q : ℕ, admissible m p q → ∀ k : ℕ, 1 ≤ k → ∀ (r s : Fin k → ℕ),
      StrictMono r → StrictMono s → 0 < sourceMinor m p q r s) :=
  fun h => source_counterexample.2 (h 3 3 2 source_counterexample.1)

end Okada

#print axioms Okada.Trace
#print axioms Okada.height
#print axioms Okada.balance
#print axioms Okada.height_prefix
#print axioms Okada.balance_prefix
#print axioms Okada.Nonnegative
#print axioms Okada.LastBoundary
#print axioms Okada.Assigned
#print axioms Okada.HasPrecursors
#print axioms Okada.fiber
#print axioms Okada.NodeRoot
#print axioms Okada.NodeEnd
#print axioms Okada.Spanning
#print axioms Okada.NodeBalances
#print axioms Okada.SourceTrace
#print axioms Okada.mem_fiber
#print axioms Okada.assigned_unique
#print axioms Okada.assigned_exists
#print axioms Okada.assigned_east
#print axioms Okada.slot
#print axioms Okada.slot_lt
#print axioms Okada.slot_injective
#print axioms Okada.slot_hit
#print axioms Okada.fiber_full_iff
#print axioms Okada.FirstReturn
#print axioms Okada.PaidStep
#print axioms Okada.Paid
#print axioms Okada.return_nonnegative
#print axioms Okada.return_precursors
#print axioms Okada.return_node
#print axioms Okada.spanning_iff_return
#print axioms Okada.node_balances_iff_paid
#print axioms Okada.source_trace_iff
#print axioms Okada.Frames
#print axioms Okada.Live
#print axioms Okada.LiveStep
#print axioms Okada.Closes
#print axioms Okada.live_nonnegative
#print axioms Okada.paid_succ
#print axioms Okada.live_succ
#print axioms Okada.source_succ
#print axioms Okada.top_owner
#print axioms Okada.Represents
#print axioms Okada.east_transition
#print axioms Okada.north_transition
#print axioms Okada.transition
#print axioms Okada.Colored
#print axioms Okada.colored_grade_le
#print axioms Okada.colorBox
#print axioms Okada.coloredFintype
#print axioms Okada.colorRank
#print axioms Okada.color_rank_bounds
#print axioms Okada.decodeLetter
#print axioms Okada.encodeLetter
#print axioms Okada.encode_decode
#print axioms Okada.decode_encode
#print axioms Okada.palette
#print axioms Okada.chronological
#print axioms Okada.chronological_last
#print axioms Okada.chronological_earlier
#print axioms Okada.projected
#print axioms Okada.sourceOK
#print axioms Okada.Reads
#print axioms Okada.reads_projected
#print axioms Okada.reads_init
#print axioms Okada.reads_last
#print axioms Okada.run_represents
#print axioms Okada.final_iff_source
#print axioms Okada.sourceOK_iff
#print axioms Okada.source_empty
#print axioms Okada.sourceOK_on
#print axioms Okada.chronological_iff
#print axioms Okada.sourceCount
#print axioms Okada.sourceCount_eq
#print axioms Okada.ctdColCount
#print axioms Okada.ctdColCount_eq
#print axioms Okada.runPower
#print axioms Okada.runPower_length
#print axioms Okada.runPower_lookup
#print axioms Okada.period_direction_eq
#print axioms Okada.ratCtdColCount
#print axioms Okada.ratCtdColCount_eq
#print axioms Okada.source_first_34
#print axioms Okada.sourceMinor
#print axioms Okada.sourceMinor_eq
#print axioms Okada.source_shifted_negative
#print axioms Okada.source_counterexample
#print axioms Okada.okada_conjecture_false
