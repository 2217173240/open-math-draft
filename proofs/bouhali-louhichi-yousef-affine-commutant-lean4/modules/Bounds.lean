import Three
import Mathlib.Tactic.IntervalCases

noncomputable section
namespace Bouhali.Three
open Filter Set MeasureTheory
open scoped Topology

/-- Outward integer enclosures, with 15 places after the decimal point. -/
def S : ℕ := 1000000000000000

structure Box where
  lo : ℕ
  hi : ℕ

def Box.Holds (I : Box) (x : ℝ) : Prop := I.lo ≤ (S:ℝ)*x ∧ (S:ℝ)*x ≤ I.hi

def Box.frac (a b : ℕ) : Box := ⟨S*a/b,S*a/b+1⟩
def Box.plus (I J : Box) : Box := ⟨I.lo+J.lo,I.hi+J.hi⟩
def Box.times (I J : Box) : Box := ⟨I.lo*J.lo/S,I.hi*J.hi/S+1⟩
def Box.minus (I J : Box) : Box := ⟨I.lo-J.hi,I.hi-J.lo⟩
def Box.contains (I J : Box) : Bool := decide (I.lo ≤ J.lo) && decide (J.hi ≤ I.hi)

private theorem Spos : 0 < (S:ℝ) := by norm_num [S]
private theorem divBound (a b : ℕ) (hb : 0 < b) :
    ((a/b:ℕ):ℝ) ≤ (a:ℝ)/b ∧ (a:ℝ)/b ≤ ((a/b+1:ℕ):ℝ) := by
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  rw [le_div_iff₀ hb',div_le_iff₀ hb',mul_comm _ (b:ℝ),mul_comm _ (b:ℝ)]
  constructor
  · exact_mod_cast Nat.mul_div_le a b
  · exact_mod_cast (Nat.lt_mul_div_succ a hb).le

theorem Box.enclose (a b : ℕ) (hb : 0 < b) : (Box.frac a b).Holds ((a:ℝ)/b) := by
  unfold Box.Holds Box.frac
  have h := divBound (S*a) b hb
  rw [Nat.cast_mul,mul_div_assoc] at h
  exact h

theorem Box.Holds.mono {I J : Box} {x : ℝ} (h : I.Holds x) (hs : J.contains I = true) :
    J.Holds x := by
  simp only [Box.contains,Bool.and_eq_true,decide_eq_true_eq] at hs
  exact ⟨(Nat.cast_le.mpr hs.1).trans h.1, h.2.trans (Nat.cast_le.mpr hs.2)⟩

theorem Box.Holds.nonneg {I : Box} {x : ℝ} (h : I.Holds x) : 0 ≤ x :=
  nonneg_of_mul_nonneg_right ((Nat.cast_nonneg _).trans h.1) Spos

theorem Box.Holds.add {I J : Box} {x y : ℝ} (h : I.Holds x) (g : J.Holds y) :
    (I.plus J).Holds (x+y) := by
  unfold Box.Holds Box.plus
  simp only [Nat.cast_add,mul_add]
  exact ⟨add_le_add h.1 g.1, add_le_add h.2 g.2⟩

theorem Box.Holds.mul {I J : Box} {x y : ℝ} (h : I.Holds x) (g : J.Holds y) :
    (I.times J).Holds (x*y) := by
  have h1 := (divBound (I.lo*J.lo) S (by decide)).1
  have h2 := (divBound (I.hi*J.hi) S (by decide)).2
  rw [Nat.cast_mul] at h1 h2
  have hs : ((S:ℝ)*x)*((S:ℝ)*y)/(S:ℝ) = (S:ℝ)*(x*y) := by
    have hp := Spos
    field_simp
  unfold Box.Holds Box.times
  rw [← hs]
  exact ⟨h1.trans (div_le_div_of_nonneg_right
      (mul_le_mul h.1 g.1 (Nat.cast_nonneg _) (mul_nonneg Spos.le h.nonneg)) Spos.le),
    (div_le_div_of_nonneg_right
      (mul_le_mul h.2 g.2 (mul_nonneg Spos.le g.nonneg) (Nat.cast_nonneg _)) Spos.le).trans h2⟩

theorem Box.Holds.sub {I J : Box} {x y : ℝ} (h : I.Holds x) (g : J.Holds y)
    (he : y ≤ x) : (I.minus J).Holds (x-y) := by
  unfold Box.Holds Box.minus
  simp only [mul_sub]
  constructor
  · rcases le_total J.hi I.lo with hji | hij
    · rw [Nat.cast_sub hji]
      exact sub_le_sub h.1 g.2
    · rw [Nat.sub_eq_zero_of_le hij,Nat.cast_zero]
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left he Spos.le)
  · have hji : J.lo ≤ I.hi := Nat.cast_le (α := ℝ) |>.mp
      (g.1.trans ((mul_le_mul_of_nonneg_left he Spos.le).trans h.2))
    rw [Nat.cast_sub hji]
    exact sub_le_sub h.2 g.1

def boxL (n x : ℕ) := Box.frac n ((x+1)*(x+n+1))
def boxB (x : ℕ) := Box.frac 2 (x+1)
def boxK (x : ℕ) := Box.frac 1 (x*(x+1))

theorem L_box (n x : ℕ) : (boxL n x).Holds (L n x) := by
  unfold boxL L
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_one] using
    Box.enclose n ((x+1)*(x+n+1)) (by positivity)

theorem B_box (x : ℕ) : (boxB x).Holds (B x) := by
  unfold boxB B
  simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] using
    Box.enclose 2 (x+1) (by positivity)

theorem K_box (x : ℕ) (hx : 1 ≤ x) : (boxK x).Holds (K x) := by
  unfold boxK K
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_one] using
    Box.enclose 1 (x*(x+1)) (by positivity)

/-- One simultaneous row of the backward recurrence. -/
structure Pack where
  a : Box
  b : Box
  c : Box
  j : Box

def Pack.Valid (r : Pack) (x : ℕ) : Prop :=
  r.a.Holds (P 2 x) ∧ r.b.Holds (P 4 x) ∧ r.c.Holds (P 5 x) ∧ r.j.Holds (V x)

def Pack.step (x : ℕ) (p : Pack) : Pack :=
  let a := p.a.plus (boxL 2 x)
  let b := p.b.plus (boxL 4 x)
  let c := p.c.plus (boxL 5 x)
  ⟨a,b,c,p.j.plus ((boxL 2 x).times c)⟩

def Pack.test (x : ℕ) (r p : Pack) : Bool :=
  let s := Pack.step x p
  r.a.contains s.a && r.b.contains s.b && r.c.contains s.c && r.j.contains s.j

theorem Pack.step_valid {x : ℕ} {p r : Pack} (h : p.Valid (x+3)) (ht : Pack.test x r p) :
    r.Valid x := by
  simp only [Pack.test,Bool.and_eq_true] at ht
  have hp (n : ℕ) := (P_step n x).trans (add_comm _ _)
  obtain ⟨ha,hb,hc,hj⟩ := h
  have h5 : (Pack.step x p).c.Holds (P 5 x) := by rw [hp 5]; exact hc.add (L_box _ _)
  refine ⟨?_,?_,h5.mono ht.1.2,?_⟩
  · rw [hp 2]; exact (ha.add (L_box _ _)).mono ht.1.1.1
  · rw [hp 4]; exact (hb.add (L_box _ _)).mono ht.1.1.2
  · rw [V_step,add_comm]; exact (hj.add ((L_box _ _).mul h5)).mono ht.2

def Pack.init (x : ℕ) (p : Pack) : Prop :=
  ((p.a.lo:ℝ) ≤ S * trial 2 (-20) x ∧ S * trial 2 20 x ≤ p.a.hi) ∧
  ((p.b.lo:ℝ) ≤ S * trial 4 (-20) x ∧ S * trial 4 20 x ≤ p.b.hi) ∧
  ((p.c.lo:ℝ) ≤ S * trial 5 (-20) x ∧ S * trial 5 20 x ≤ p.c.hi) ∧
  p.j.lo = 0 ∧ (p.a.times p.c).hi ≤ p.j.hi

private theorem init_hold {x n : ℕ} {I : Box} (hn : n = 2 ∨ n = 4 ∨ n = 5)
    (hi : (I.lo:ℝ) ≤ S*trial n (-20) x ∧ S*trial n 20 x ≤ I.hi) :
    I.Holds (P n x) := by
  have h := trial_bounds hn x
  exact ⟨hi.1.trans (mul_le_mul_of_nonneg_left h.1 Spos.le),
    (mul_le_mul_of_nonneg_left h.2 Spos.le).trans hi.2⟩

theorem Pack.init_valid {x : ℕ} {p : Pack} (h : Pack.init x p) : p.Valid x := by
  obtain ⟨ha,hb,hc,hj,hJ⟩ := h
  have h2 := init_hold (I := p.a) (by decide) ha
  have h4 := init_hold (I := p.b) (by decide) hb
  have h5 := init_hold (I := p.c) (by decide) hc
  refine ⟨h2,h4,h5,?_,?_⟩
  · rw [hj,Nat.cast_zero]
    exact mul_nonneg Spos.le (V_bounds x).1
  exact (mul_le_mul_of_nonneg_left (V_bounds x).2 Spos.le).trans
    ((h2.mul h5).2.trans (Nat.cast_le.mpr hJ))

def band (table : ℕ → Pack) (i x : ℕ) : Box :=
  let a := table x
  let b := table (x-1)
  match i with
  | 0 => boxL 1 x
  | 1 => boxL 2 x
  | 2 => (boxL 1 x).times a.b
  | 3 => (boxL 1 x).times a.c
  | 4 => (boxL 2 x).times a.c
  | 5 => b.b.minus a.b
  | 6 => (boxB x).times (b.b.minus a.b)
  | 7 => b.c.minus a.c
  | 8 => (boxB x).times (b.c.minus a.c)
  | 9 => boxK x
  | 10 => (boxK x).times a.a
  | _ => (boxK x).times a.j

theorem band_holds {table : ℕ → Pack} {x : ℕ} (hx : 1 ≤ x)
    (h : (table x).Valid x) (g : (table (x-1)).Valid (x-1)) (i : ℕ) :
    (band table i x).Holds (kernel i x) := by
  obtain ⟨ha,hb,hc,hj⟩ := h
  obtain ⟨_,hb',hc',_⟩ := g
  have h4 := hb'.sub hb (sub_nonneg.mp ((G_down 4 (by decide)).nn x hx))
  have h5 := hc'.sub hc (sub_nonneg.mp ((G_down 5 (by decide)).nn x hx))
  by_cases hi : i ≤ 10
  swap
  · obtain ⟨k,rfl⟩ : ∃ k : ℕ, i = k+11 := ⟨i-11,by omega⟩
    exact (K_box x hx).mul hj
  interval_cases i
  · exact L_box 1 x
  · exact L_box 2 x
  · exact (L_box 1 x).mul hb
  · exact (L_box 1 x).mul hc
  · exact (L_box 2 x).mul hc
  · exact h4
  · exact (B_box x).mul h4
  · exact h5
  · exact (B_box x).mul h5
  · exact K_box x hx
  · exact (K_box x hx).mul ha

/-- An enclosure for the entire infinite difference sum, with the final
nonnegative tail bounded by the kernel at the first omitted point. -/
def runBand (table : ℕ → Pack) (i : ℕ) : ℕ → ℕ → Box
  | 0,x => ⟨0,(band table i x).hi⟩
  | k+1,x => ((band table i x).minus (band table i (x+1))).plus (runBand table i k (x+3))

theorem runBand_holds {table : ℕ → Pack} {M : ℕ}
    (hc : ∀ j ≤ M, (table j).Valid j) (i k x : ℕ)
    (hx : 1 ≤ x) (hM : x+3*k ≤ M) :
    (runBand table i k x).Holds (residue (kernel i) x) := by
  have hh (j : ℕ) (hj : 1 ≤ j) (hjm : j ≤ M) :=
    band_holds (table := table) hj (hc j hjm) (hc (j-1) (by omega)) i
  have hg := kernel_down i
  induction k generalizing x with
  | zero =>
    rw [runBand]
    have hb := residue_bounds hg hx
    refine ⟨?_,(mul_le_mul_of_nonneg_left hb.2 Spos.le).trans (hh x hx (by omega)).2⟩
    simpa only [Nat.cast_zero] using mul_nonneg Spos.le hb.1
  | succ k ih =>
    rw [runBand,residue_step hg hx]
    exact ((hh x hx (by omega)).sub (hh (x+1) (by omega) (by omega)) (hg.dec x hx)).add
      (ih _ (by omega) (by omega))

def allBefore (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => allBefore p n && p n

private theorem all_before {p : ℕ → Bool} {n : ℕ} (h : allBefore p n = true) :
    ∀ i < n, p i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    rw [allBefore,Bool.and_eq_true] at h
    intro i hi
    rcases Nat.eq_or_lt_of_le (show i ≤ n by omega) with rfl | hlt
    · exact h.2
    · exact ih h.1 i hlt

theorem validated {table : ℕ → Pack} {M : ℕ}
    (hi : ∀ x, M ≤ x → x ≤ M+2 → Pack.init x (table x))
    (ht : allBefore (fun x => Pack.test x (table x) (table (x+3))) M = true) :
    ∀ j ≤ M+2, (table j).Valid j := by
  intro j hj
  induction h : M+2-j using Nat.strong_induction_on generalizing j with
  | h k ih =>
    by_cases hm : M ≤ j
    · exact Pack.init_valid (hi j hm hj)
    exact Pack.step_valid (ih (M+2-(j+3)) (by omega) (j+3) (by omega) rfl)
      (all_before ht j (by omega))
