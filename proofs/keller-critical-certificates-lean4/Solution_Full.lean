import Mathlib.Order.Preorder.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finite.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Push

/-!
# Keller, Question 8.4

All graphs are undirected. Triangle-freeness below includes looplessness.
A copy retains edges, with no condition on nonedges. The predicates use
edge criticality even when the underlying type contains isolated vertices.
-/

namespace Keller84

abbrev Edges (V : Type) := V → V → Prop
abbrev Color := Fin 3

variable {V W : Type}

def Coloring {n : ℕ} (R : Edges V) (d : V → Fin n) : Prop :=
  ∀ ⦃u v⦄, R u v → d u ≠ d v

def Paint (R : Edges V) (n : ℕ) : Prop := ∃ d : V → Fin n, Coloring R d

def Undirected (R : Edges V) : Prop := ∀ ⦃u v⦄, R u v → R v u

def Free (R : Edges V) : Prop := ∀ ⦃u v w⦄, R u v → R v w → R u w → False

structure Good (R : Edges V) : Prop where
  sym : Undirected R
  tri : Free R
  colors : Paint R 3

def PairOf (x z u v : V) : Prop := (u = x ∧ v = z) ∨ (u = z ∧ v = x)

def add (R : Edges V) (x z : V) : Edges V := fun u v => R u v ∨ PairOf x z u v

def erase (R : Edges V) (x z : V) : Edges V := fun u v => R u v ∧ ¬ PairOf x z u v

structure Critical (K : Edges V) : Prop where
  sym : Undirected K
  tri : Free K
  upper : Paint K 4
  lower : ¬ Paint K 3
  drop : ∀ ⦃x z⦄, K x z → Paint (erase K x z) 3

def Common (R : Edges V) (x z : V) : Prop := ∃ b, R x b ∧ R z b

structure Far (R : Edges V) (x z : V) : Prop where
  ne : x ≠ z
  miss : ¬ R x z
  apart : ¬ Common R x z

structure Star (R : Edges V) (x a b c : V) : Prop where
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  leaves : ∀ v, R x v ↔ v = a ∨ v = b ∨ v = c

def DegreeThree (R : Edges V) (x : V) := ∃ a b c, Star R x a b c

def MaxGood (R : Edges V) := Maximal Good R

def Saturation (S G : Edges V) := S ≤ G ∧ MaxGood G

/-- Connectedness of the complement, in the equivalent cut formulation. -/
def CoConnected (R : Edges V) :=
  ∀ U : V → Prop, (∃ u, U u) → (∃ v, ¬ U v) → ∃ u v, U u ∧ ¬ U v ∧ ¬ R u v

structure MPGC (G : Edges V) : Prop where
  two : ∃ u v : V, u ≠ v
  maximal : MaxGood G
  conn : CoConnected G

/-- The three conditions in Definition 5.1, with (S1) and (S2) written as
equality in every coloring, equivalent to obstruction of the added edge. -/
structure Seed (S : Edges V) (x z : V) : Prop where
  good : Good S
  degree : DegreeThree S x
  far : Far S x z
  s1 : ∀ d : V → Color, Coloring S d → d x = d z
  s2 : ∀ w, x ≠ w → ¬ S x w → w ≠ z →
    Common S x w ∨ ∀ d : V → Color, Coloring S d → d x = d w
  s3 : ∀ y, S x y → Common S y z

def H (K : Edges V) (x z : V) :=
  ∀ w, x ≠ w → ¬ K x w →
    (∃ y, K x y ∧ y ≠ z ∧ K w y) ∨
      ∀ d : V → Color, Coloring (erase K x z) d → d x = d w

/-- Membership in the set Y of Theorem 5.3. -/
def Exceptional (K : Edges V) (x z y : V) :=
  K x y ∧ y ≠ z ∧ ∀ w, K y w → K z w → w = x

/-- The case of the canonical construction in which no vertices are added. -/
def CanonicalSame (K S : Edges V) (x z : V) :=
  (∀ y, ¬ Exceptional K x z y) ∧ S = erase K x z ∧ Seed S x z

/-- The map embeds K as a subgraph of G + (f x)(f z). -/
def CopyIn (K : Edges V) (x z : V) (G : Edges W) (f : V → W) :=
  Function.Injective f ∧ ∀ ⦃u v⦄, K u v → add G (f x) (f z) (f u) (f v)

structure Certificate (K : Edges V) (x z : V) (G : Edges W) (f : V → W) : Prop where
  critical : Critical K
  edge : K x z
  host : MPGC G
  degree : DegreeThree G (f x)
  far : Far G (f x) (f z)
  copy : CopyIn K x z G f

def Occurs (K : Edges V) (x z : V) : Prop :=
  ∃ W : Type, Finite W ∧ ∃ (G : Edges W) (f : V → W), Certificate K x z G f

/-- A transversal of the equal-open-neighborhood classes. -/
structure Core (R : Edges V) (rep : W → V) : Prop where
  covers : ∀ v, ∃ i, R v = R (rep i)
  separates : ∀ i j, R (rep i) = R (rep j) → i = j
  twinFree : ∀ i j, (∀ k, R (rep i) (rep k) ↔ R (rep j) (rep k)) → i = j

private lemma irrefl {R : Edges V} (h : Free R) (x : V) : ¬ R x x :=
  fun e => h e e e

private lemma sat_exists [Finite V] {S : Edges V} (h : Good S) :
    ∃ G, Saturation S G := by
  classical
  exact (Set.toFinite {G : Edges V | Good G}).exists_le_maximal (a := S) h

private lemma connected {R : Edges V} {x z : V} (s : Undirected R) (h : Far R x z) :
    CoConnected R := by
  intro U hu hv
  by_contra bad
  have same : ∀ a b, ¬ R a b → (U a ↔ U b) := by
    intro a b e
    constructor
    · intro ha
      by_contra hb
      exact bad ⟨a, b, ha, hb, e⟩
    · intro hb
      by_contra ha
      exact bad ⟨b, a, hb, ha, fun f => e (s f)⟩
  have all : ∀ a, U x ↔ U a := by
    intro a
    by_cases e : R x a
    · exact (same x z h.miss).trans (same z a (fun g => h.apart ⟨a, e, g⟩))
    · exact same x a e
  obtain ⟨u, h₁⟩ := hu
  obtain ⟨v, h₂⟩ := hv
  exact h₂ ((all v).mp ((all u).mpr h₁))

private lemma seed_sat {S G : Edges V} {x z : V} (t : Seed S x z) (sat : Saturation S G) :
    MPGC G ∧ DegreeThree G x ∧ Far G x z := by
  have g := sat.2.1
  obtain ⟨d, hd⟩ := g.colors
  have hs : Coloring S d := fun _ _ e => hd (sat.1 _ _ e)
  have miss : ¬ G x z := fun e => hd e (t.s1 d hs)
  have leaves : ∀ w, G x w ↔ S x w := by
    intro w
    refine ⟨fun e => ?_, sat.1 _ _⟩
    by_contra ne
    have e₁ : x ≠ w := fun p => hd e (congrArg d p)
    have e₂ : w ≠ z := fun p => miss (p ▸ e)
    rcases t.s2 w e₁ ne e₂ with ⟨b, h₁, h₂⟩ | forced
    · exact g.tri e (sat.1 _ _ h₂) (sat.1 _ _ h₁)
    · exact hd e (forced d hs)
  have far : Far G x z := by
    refine ⟨t.far.ne, miss, ?_⟩
    rintro ⟨y, hy, hz⟩
    obtain ⟨w, e, f⟩ := t.s3 y ((leaves y).mp hy)
    exact g.tri hz (sat.1 _ _ e) (sat.1 _ _ f)
  obtain ⟨a,b,c,t₀⟩ := t.degree
  exact ⟨⟨⟨x,z,far.ne⟩,sat.2,connected g.sym far⟩,
    ⟨a,b,c,t₀.ab,t₀.ac,t₀.bc,fun v => (leaves v).trans (t₀.leaves v)⟩,far⟩

private lemma core_bound [Finite V] {R : Edges V} (s : Undirected R) {n : ℕ}
    (v : Fin n → V) (hv : Function.Injective (R ∘ v)) :
    ∃ (W : Type) (_ : Finite W) (rep : W → V), Core R rep ∧ n ≤ Nat.card W := by
  classical
  let W := Set.range R
  let rep (i : W) : V := i.property.choose
  have spec (i : W) : R (rep i) = i.val := i.property.choose_spec
  have cov (u : V) : ∃ i, R u = R (rep i) := ⟨⟨R u,u,rfl⟩,(spec ⟨R u,u,rfl⟩).symm⟩
  have sep (i j : W) (h : R (rep i) = R (rep j)) : i = j :=
    Subtype.ext ((spec i).symm.trans (h.trans (spec j)))
  have tw (i j : W) (h : ∀ k, R (rep i) (rep k) ↔ R (rep j) (rep k)) : i = j := by
    apply sep
    funext u
    obtain ⟨k,hk⟩ := cov u
    have swap (a : V) : R a u ↔ R a (rep k) :=
      (show R a u ↔ R u a from ⟨fun e => s e, fun e => s e⟩).trans ((congrFun hk a).to_iff.trans ⟨fun e => s e, fun e => s e⟩)
    exact propext ((swap _).trans ((h k).trans (swap _).symm))
  let f (i : Fin n) : W := ⟨R (v i),v i,rfl⟩
  have hf : Function.Injective f := fun _ _ e => hv (congrArg Subtype.val e)
  exact ⟨W, inferInstance, rep, ⟨cov, sep, tw⟩, by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using
      Nat.card_le_card_of_injective f hf⟩

/-! ## The fixed part of the family

Vertices 0 through 4 are x,a,b,c,z. The three long paths occupy 5–8,
9–12,13–16. The two edges occupy 17–18 and 19–20. Bit j of mask i records
adjacency. Each color word has its least significant trit first. The
word at key 21i+j colors the graph with ij removed, where i < j.
The rows can be reproduced with finite.py. The following universal
finite checks verify them in Lean independently of that program.
-/

private def mask : ℕ → ℕ
  | 0 => 30
  | 1 => 693057
  | 2 => 865409
  | 3 => 1263905
  | 4 => 1319457
  | 5 => 88
  | 6 => 162
  | 7 => 324
  | 8 => 138
  | 9 => 1042
  | 10 => 2564
  | 11 => 5128
  | 12 => 2054
  | 13 => 16404
  | 14 => 40968
  | 15 => 81922
  | 16 => 32780
  | 17 => 262154
  | 18 => 131092
  | 19 => 1048582
  | 20 => 524312
  | _ => 0

/-- Base-three digits 0 to 20 give the fixed colors and 21 to 23 the ring period. -/
private def rowData : ℕ → ℕ
  | 1 => 201354643674 -- 0,1  001120102120202102020102
  | 2 => 222477740157 -- 0,2  010120210010212020120012
  | 3 => 160741549425 -- 0,3  011021202021001022001021
  | 4 => 161199031080 -- 0,4  011201020201020200201021
  | 27 => 160039328970 -- 1,6  011210120020201200220021
  | 29 => 160039331886 -- 1,8  011210201020201200220021
  | 30 => 118986120525 -- 1,9  012220210101001010101201
  | 33 => 118986514185 -- 1,12  012220210010101010101201
  | 36 => 226923609288 -- 1,15  012110202012002102002012
  | 38 => 160555889217 -- 1,17  011221020020201201001021
  | 40 => 221247819489 -- 1,19  012120202012010200110012
  | 49 => 160039327512 -- 2,7  011210210020201200220021
  | 52 => 118986218940 -- 2,10  012220210021001010101201
  | 54 => 118987045626 -- 2,12  012220210010201010101201
  | 55 => 226931580903 -- 2,13  012110202012020202002012
  | 58 => 226995353823 -- 2,16  012110202012002022002012
  | 60 => 160814169543 -- 2,18  011221020020201200101021
  | 61 => 222410080956 -- 2,19  012120202012010200120012
  | 68 => 160039328727 -- 3,5  011212020020201200220021
  | 71 => 160039338447 -- 3,8  011210202020201200220021
  | 74 => 118986337038 -- 3,11  012220210012001010101201
  | 77 => 226933175226 -- 3,14  012110202012001202002012
  | 79 => 226952307102 -- 3,16  012110202012002012002012
  | 80 => 160685029380 -- 3,17  011221020020201202001021
  | 83 => 223572342423 -- 3,20  012120202012010200101012
  | 89 => 160039328484 -- 4,5  011211020020201200220021
  | 93 => 118986140208 -- 4,9  012220210201001010101201
  | 97 => 226929986580 -- 4,13  012110202012010202002012
  | 102 => 161201590032 -- 4,18  011221020020201200201021
  | 104 => 227059126824 -- 4,20  012120202012010200102012
  | 111 => 160039328241 -- 5,6  011210020020201200220021
  | 133 => 160039329699 -- 6,7  011210220020201200220021
  | 155 => 160039325325 -- 7,8  011210200020201200220021
  | 199 => 118986100842 -- 9,10  012220210001001010101201
  | 221 => 118986159891 -- 10,11  012220210011001010101201
  | 243 => 118985982744 -- 11,12  012220210010001010101201
  | 287 => 226928392257 -- 13,14  012110202012000202002012
  | 309 => 226937958195 -- 14,15  012110202012002202002012
  | 331 => 226909260381 -- 15,16  012110202012002002002012
  | 375 => 160426749054 -- 17,18  011221020020201200001021
  | 419 => 220085558022 -- 19,20  012120202012010200100012
  | _ => 0

private def monoData : ℕ := 9152808841 -- 100001212121212121212
private abbrev F := Fin 21

private abbrev fixed (u v : F) : Prop := mask u.val / 2^v.val % 2 = 1

private def trit (s i : ℕ) : Color := ⟨s / 3^i % 3, Nat.mod_lt _ (by decide)⟩

private def row (u v : F) : ℕ :=
  if u.val < v.val then rowData (21*u.val+v.val) else rowData (21*v.val+u.val)

private def leaf (r : Fin 3) : F := ⟨r.val+1,by omega⟩

set_option maxHeartbeats 2000000 in
private lemma finiteData :
    (∀ i j : F, fixed i j → fixed j i) ∧
    (∀ i j k : F, fixed i j → fixed j k → ¬ fixed i k) ∧
    (∀ i : F, fixed 0 i ↔ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) ∧
    (∀ i : F, 5 ≤ i.val → fixed i 1 ∨ fixed i 2 ∨ fixed i 3) ∧
    (∀ i j : F, fixed i j → trit monoData i.val ≠ trit monoData j.val) ∧
    (∀ i : Fin 3, trit monoData (leaf i).val = 0) := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private lemma finiteRows :
    ∀ i j : F, fixed i j →
      (∀ u v : F, fixed u v → trit (row i j) u.val = trit (row i j) v.val →
        (u = i ∧ v = j) ∨ (u = j ∧ v = i)) ∧
      (∀ r s : Fin 3, trit (row i j) (21+r.val) = trit (row i j) (21+s.val) → r = s) ∧
      (∀ r : Fin 3, trit (row i j) (leaf r).val ≠ trit (row i j) (21+r.val)) := by
  decide +kernel

private lemma fixedSym : Undirected fixed := fun i j => finiteData.1 i j
private lemma fixedFree : Free fixed := fun i j k => finiteData.2.1 i j k

private lemma fixedDrop {i j : F} (h : fixed i j) :
    ∃ (d : F → Color) (p : Fin 3 → Color), Coloring (erase fixed i j) d ∧
      Function.Injective p ∧ ∀ r, d (leaf r) ≠ p r := by
  obtain ⟨hd,hp,hl⟩ := finiteRows i j h
  exact ⟨fun v => trit (row i j) v.val,fun r => trit (row i j) (21+r.val),
    fun u v e he => e.2 (hd u v e.1 he),fun r s => hp r s,hl⟩

private lemma pathRule : ∀ a b c z : Color, ∀ p : Color, p ≠ c → p ≠ z →
    ∀ q : Color, q ≠ p → q ≠ a → ∀ r : Color, r ≠ q → r ≠ b →
    ∀ s : Color, s ≠ r → s ≠ c → s ≠ a → ¬ (a = b ∧ a = z ∧ a ≠ c) := by
  decide +kernel

private lemma edgeRule : ∀ a b c z : Color, ∀ p : Color, p ≠ a → p ≠ b →
    ∀ q : Color, q ≠ c → q ≠ z → p ≠ q →
    ¬ (a ≠ b ∧ c ≠ z ∧ ((a = c ∧ b = z) ∨ (a = z ∧ b = c))) := by
  decide +kernel

private lemma combineRules : ∀ x a b c z : Color, x ≠ a → x ≠ b → x ≠ c → x ≠ z →
    (¬ (a = b ∧ a = z ∧ a ≠ c)) →
    (¬ (b = c ∧ b = z ∧ b ≠ a)) →
    (¬ (c = a ∧ c = z ∧ c ≠ b)) →
    (¬ (c ≠ a ∧ b ≠ z ∧ ((c = b ∧ a = z) ∨ (c = z ∧ a = b)))) →
    (¬ (a ≠ b ∧ c ≠ z ∧ ((a = c ∧ b = z) ∨ (a = z ∧ b = c)))) →
    a = b ∧ b = c := by
  decide +kernel

private lemma monoLeaves (d : F → Color) (h : Coloring fixed d) : ∀ r, d (leaf r) = d 1 := by
  have h₁ := pathRule (d 1) (d 2) (d 3) (d 4)
    (d 5) (h (by decide)) (h (by decide)) (d 6) (h (by decide)) (h (by decide))
    (d 7) (h (by decide)) (h (by decide)) (d 8) (h (by decide)) (h (by decide)) (h (by decide))
  have h₂ := pathRule (d 2) (d 3) (d 1) (d 4)
    (d 9) (h (by decide)) (h (by decide)) (d 10) (h (by decide)) (h (by decide))
    (d 11) (h (by decide)) (h (by decide)) (d 12) (h (by decide)) (h (by decide)) (h (by decide))
  have h₃ := pathRule (d 3) (d 1) (d 2) (d 4)
    (d 13) (h (by decide)) (h (by decide)) (d 14) (h (by decide)) (h (by decide))
    (d 15) (h (by decide)) (h (by decide)) (d 16) (h (by decide)) (h (by decide)) (h (by decide))
  have e₁ := edgeRule (d 3) (d 1) (d 2) (d 4)
    (d 17) (h (by decide)) (h (by decide)) (d 18) (h (by decide)) (h (by decide)) (h (by decide))
  have e₂ := edgeRule (d 1) (d 2) (d 3) (d 4)
    (d 19) (h (by decide)) (h (by decide)) (d 20) (h (by decide)) (h (by decide)) (h (by decide))
  obtain ⟨ab,bc⟩ := combineRules (d 0) (d 1) (d 2) (d 3) (d 4)
    (h (by decide)) (h (by decide)) (h (by decide)) (h (by decide)) h₁ h₂ h₃ e₁ e₂
  intro r
  fin_cases r
  · rfl
  · exact ab.symm
  · exact (ab.trans bc).symm

/-- The length of the odd ring. Every odd multiple of three from nine onward occurs. -/
def length (t : ℕ) := 6*t+9

abbrev RingV (t : ℕ) := Fin (length t)
abbrev Vert (t : ℕ) := Fin 21 ⊕ RingV t

variable {t : ℕ}

private def phase (i : RingV t) : Fin 3 := ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩

private def step (i j : RingV t) := j.val = i.val+1 ∨ (i.val+1 = length t ∧ j.val = 0)

private def arc (wide : Bool) (i j : RingV t) :=
  step i j ∨ (wide = true ∧ i.val % 3 = 2 ∧ j.val % 3 = 0 ∧ i.val ≠ j.val+2)

private def rim (wide : Bool) (i j : RingV t) := arc wide i j ∨ arc wide j i

private def shape (i j : ℕ) :=
  (i % 3 = 0 ∧ j % 3 = 1 ∧ j = i+1) ∨
  (i % 3 = 1 ∧ j % 3 = 2 ∧ j = i+1) ∨
  (i % 3 = 2 ∧ j % 3 = 0 ∧ i ≠ j+2)

variable {wide : Bool}

private lemma arcShape {i j : RingV t} (h : arc wide i j) : shape i.val j.val := by
  unfold arc step length at h
  unfold shape
  omega

private lemma rimShape {i j : RingV t} (h : rim wide i j) :
    shape i.val j.val ∨ shape j.val i.val := h.imp arcShape arcShape

private lemma diff {i j : RingV t} (h : rim wide i j) : phase i ≠ phase j := by
  have a := rimShape h
  unfold shape at a
  intro e
  have he : i.val % 3 = j.val % 3 := congrArg Fin.val e
  omega

private lemma rimFree : Free (rim (t := t) wide) := by
  intro i j k hij hjk hik
  have a := rimShape hij
  have b := rimShape hjk
  have c := rimShape hik
  unfold shape at a b c
  omega

private def graph (t : ℕ) (wide : Bool) : Edges (Vert t)
  | .inl u, .inl v => fixed u v
  | .inl u, .inr j => u = leaf (phase j)
  | .inr i, .inl v => v = leaf (phase i)
  | .inr i, .inr j => rim wide i j

/-- The proposed critical certificate, before adding any extra edges. -/
def family (t : ℕ) : Edges (Vert t) := graph t false

private lemma graphSym : Undirected (graph t wide) := by
  rintro (i|i) (j|j) h
  · exact fixedSym h
  · exact h
  · exact h
  · exact Or.symm h

private lemma noMixed {i j : RingV t} {u : F} (e : rim wide i j)
    (a : u = leaf (phase i)) (b : u = leaf (phase j)) : False := by
  have eq := congrArg Fin.val (a.symm.trans b)
  exact diff e (Fin.ext (Nat.succ.inj eq))

private lemma noPair {i j : F} {u : RingV t} (e : fixed i j)
    (a : i = leaf (phase u)) (b : j = leaf (phase u)) : False :=
  irrefl fixedFree i ((a.trans b.symm).symm ▸ e : fixed i i)

private lemma graphFree : Free (graph t wide) := by
  rintro (i|i) (j|j) (k|k) a b c
  · exact fixedFree a b c
  · exact noPair a c b
  · exact noPair c a b
  · exact noMixed b a c
  · exact noPair b a c
  · exact noMixed c a b
  · exact noMixed a c b
  · exact rimFree a b c

private lemma thin {i j : RingV t} (h : rim false i j) : step i j ∨ step j i := by
  rcases h with (h | ⟨f,_⟩) | (h | ⟨f,_⟩)
  · exact .inl h
  · cases f
  · exact .inr h
  · cases f

private lemma wider : family t ≤ graph t true := by
  rintro (i|i) (j|j) h
  · exact h
  · exact h
  · exact h
  · exact (thin h).imp Or.inl Or.inl

private lemma twoColors : ∀ u v w a : Color,
    u ≠ a → v ≠ a → w ≠ a → u ≠ v → v ≠ w → u = w := by decide

private lemma oddRing (a : Color) (d : RingV t → Color)
    (avoid : ∀ i, d i ≠ a) (walk : ∀ i j, step i j → d i ≠ d j) : False := by
  let start : RingV t := ⟨0,by unfold length; omega⟩
  have every : ∀ k : ℕ, ∀ hk : 2*k < length t, d ⟨2*k,hk⟩ = d start := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      let i : RingV t := ⟨2*k, by omega⟩
      let j : RingV t := ⟨2*k+1, by omega⟩
      let l : RingV t := ⟨2*(k+1), hk⟩
      have h₁ : step i j := .inl rfl
      have h₂ : step j l := .inl (by dsimp [j,l]; omega)
      exact (twoColors (d i) (d j) (d l) a (avoid i) (avoid j) (avoid l)
        (walk i j h₁) (walk j l h₂)).symm.trans (ih i.isLt)
  let last : RingV t := ⟨2*(3*t+4),by unfold length; omega⟩
  have close : step last start := .inr ⟨by dsimp [last,length]; omega,rfl⟩
  exact walk last start close (every (3*t+4) last.isLt)

private lemma obstruction (t : ℕ) : ¬ Paint (family t) 3 := by
  rintro ⟨d,hd⟩
  have h : Coloring fixed (fun i => d (.inl i)) := fun _ _ e => hd e
  apply oddRing (t := t) (d (.inl 1)) (fun i => d (.inr i))
  · intro i
    rw [← show d (.inl (leaf (phase i))) = d (.inl 1) from monoLeaves _ h (phase i)]
    exact hd (show family t (.inr i) (.inl (leaf (phase i))) from rfl)
  · intro i j e
    exact hd (show family t (.inr i) (.inr j) from Or.inl (Or.inl e))

private lemma fixedDeletion (t : ℕ) (wide : Bool) {u v : F} (h : fixed u v) :
    Paint (erase (graph t wide) (.inl u) (.inl v)) 3 := by
  obtain ⟨d,p,hd,hp,hl⟩ := fixedDrop h
  refine ⟨Sum.elim d (p ∘ phase), ?_⟩
  rintro (i|i) (j|j) ⟨e,f⟩
  · apply hd
    exact ⟨e,fun z => f (by simpa [PairOf] using z)⟩
  · change i = leaf (phase j) at e
    subst i
    exact hl _
  · change j = leaf (phase i) at e
    subst j
    exact (hl _).symm
  · exact fun he => diff e (hp he)

/-- Two alternating colors with a break immediately after the vertex i. -/
private def alt (i j : RingV t) : Color :=
  ⟨(j.val + (if j.val ≤ i.val then 0 else 1)) % 2 + 1, by omega⟩

private lemma altNotZero (i j : RingV t) : alt i j ≠ 0 := by
  intro e
  have h := congrArg Fin.val e
  dsimp [alt] at h
  omega

private lemma broken {i j a b : RingV t} (cut : step i j) (e : step a b)
    (h : alt i a = alt i b) : a = i ∧ b = j := by
  unfold step at cut e
  have ell : length t = 6*t+9 := rfl
  have h' := congrArg Fin.val h
  dsimp only [alt] at h'
  suffices a.val = i.val ∧ b.val = j.val from ⟨Fin.ext this.1,Fin.ext this.2⟩
  split_ifs at h' <;> omega

private lemma eraseColor {R : Edges V} {u v : V} (d : V → Color)
    (h : ∀ a b, R a b → d a = d b → PairOf u v a b) : Paint (erase R u v) 3 :=
  ⟨d,fun a b e he => e.2 (h a b e.1 he)⟩

private lemma ringDeletion {i j : RingV t} (e : step i j) :
    Paint (erase (family t) (.inr i) (.inr j)) 3 := by
  let d (u : F) := trit monoData u.val
  have mono (r) : d (leaf r) = 0 := finiteData.2.2.2.2.2 r
  apply eraseColor (Sum.elim d (alt i))
  rintro (u|u) (v|v) h he
  · exact (finiteData.2.2.2.2.1 u v h he).elim
  · change u = leaf (phase v) at h
    subst u
    exact (altNotZero i v (he.symm.trans (mono _))).elim
  · change v = leaf (phase u) at h
    subst v
    exact (altNotZero i u (he.trans (mono _))).elim
  · rcases thin h with h|h
    · obtain ⟨rfl,rfl⟩ := broken e h he
      exact .inl ⟨rfl,rfl⟩
    · obtain ⟨rfl,rfl⟩ := broken e h he.symm
      exact .inr ⟨rfl,rfl⟩

private lemma spokeDeletion (i : RingV t) :
    Paint (erase (family t) (.inr i) (.inl (leaf (phase i)))) 3 := by
  let d (u : F) := trit monoData u.val
  let f (u : RingV t) : Color := if u = i then 0 else alt i u
  have mono (r) : d (leaf r) = 0 := finiteData.2.2.2.2.2 r
  have only (u) (h : f u = 0) : u = i := by
    by_contra hn
    exact altNotZero i u (by simpa [f,hn] using h)
  obtain ⟨j,cut⟩ : ∃ j, step i j := by
    by_cases h : i.val + 1 < length t
    · exact ⟨⟨_,h⟩, .inl rfl⟩
    · exact ⟨⟨0,by unfold length; omega⟩,.inr ⟨by omega,rfl⟩⟩
  have okay (a b) (h : step a b) (he : f a = f b) : False := by
    have ne : a ≠ b := fun h' =>
      diff (wide := false) (Or.inl (Or.inl h)) (congrArg phase h')
    by_cases ha : a = i
    · have hb := only b (he.symm.trans (by simp [f,ha]))
      exact ne (ha.trans hb.symm)
    by_cases hb : b = i
    · exact ha (only a (he.trans (by simp [f,hb])))
    exact ha (broken cut h (by simpa [f,ha,hb] using he)).1
  apply eraseColor (Sum.elim d f)
  rintro (u|u) (v|v) h he
  · exact (finiteData.2.2.2.2.1 u v h he).elim
  · change u = leaf (phase v) at h
    subst u
    have hv := only v (he.symm.trans (mono _))
    subst v
    exact .inr ⟨rfl,rfl⟩
  · change v = leaf (phase u) at h
    subst v
    have hu := only u (he.trans (mono _))
    subst u
    exact .inl ⟨rfl,rfl⟩
  · rcases thin h with h|h
    · exact (okay _ _ h he).elim
    · exact (okay _ _ h he.symm).elim

private lemma reverseErase {R : Edges V} {u v : V} (h : Paint (erase R u v) 3) :
    Paint (erase R v u) 3 := by
  have e : erase R v u = erase R u v := by
    funext i j
    exact propext (by simp only [erase,PairOf, or_comm])
  exact e.symm ▸ h

private lemma dropAll {a b : Vert t} (h : family t a b) : Paint (erase (family t) a b) 3 := by
  rcases a with i|i <;> rcases b with j|j
  · exact fixedDeletion t false h
  · change i = leaf (phase j) at h
    subst i
    exact reverseErase (spokeDeletion j)
  · change j = leaf (phase i) at h
    subst j
    exact spokeDeletion i
  · rcases thin h with h|h
    · exact ringDeletion h
    · exact reverseErase (ringDeletion h)

private lemma fourth {R : Edges V} {x z : V} (tri : Free R) (h : Paint (erase R x z) 3) :
    Paint R 4 := by
  classical
  obtain ⟨d,hd⟩ := h
  refine ⟨fun v => if v = x then (3 : Fin 4) else (d v).castSucc,?_⟩
  intro u v e he
  by_cases a : u = x
  · subst u
    have b : v ≠ x := fun b => irrefl tri x (b ▸ e)
    simp [b] at he
    exact (by decide : ∀ r : Color, (3 : Fin 4) ≠ r.castSucc) _ he
  by_cases b : v = x
  · subst v
    simp [a] at he
    exact (by decide : ∀ r : Color, r.castSucc ≠ (3 : Fin 4)) _ he
  simp only [if_neg a,if_neg b] at he
  exact hd (u := u) (v := v) ⟨e,fun p => p.elim (fun f => a f.1) (fun f => b f.2)⟩
    (Fin.castSucc_injective _ he)

def center (t : ℕ) : Vert t := .inl 0
def endpt (t : ℕ) : Vert t := .inl 4
def seedGraph (t : ℕ) : Edges (Vert t) := erase (family t) (center t) (endpt t)

private lemma xz (t : ℕ) : family t (center t) (endpt t) := by
  exact (by decide : fixed 0 4)

theorem family_critical (t : ℕ) : Critical (family t) :=
  ⟨graphSym,graphFree,fourth graphFree (dropAll (xz t)),obstruction t,fun _ _ => dropAll⟩

private lemma erasedSym {K : Edges V} (s : Undirected K) {x z : V} :
    Undirected (erase K x z) := by
  rintro u v ⟨e,h⟩
  refine ⟨s e,fun p => h ?_⟩
  rcases p with ⟨a,b⟩|⟨a,b⟩
  · exact .inr ⟨b,a⟩
  · exact .inl ⟨b,a⟩

private lemma erasedGood {K : Edges V} (s : Undirected K) (tri : Free K) {x z : V}
    (col : Paint (erase K x z) 3) : Good (erase K x z) :=
  ⟨erasedSym s,fun _ _ _ a b c => tri a.1 b.1 c.1,col⟩

private lemma forced {K : Edges V} {x z : V} (low : ¬ Paint K 3)
    (d : V → Color) (hd : Coloring (erase K x z) d) : d x = d z := by
  by_contra ne
  apply low
  refine ⟨d,fun u v e he => hd (u := u) (v := v) ⟨e,?_⟩ he⟩
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact ne he
  · exact ne he.symm

private lemma centerStar (t : ℕ) :
    Star (seedGraph t) (center t) (.inl 1) (.inl 2) (.inl 3) := by
  refine ⟨by simp,by simp,by simp,?_⟩
  rintro (u|u)
  · simp only [seedGraph,erase,center,endpt,family,graph,PairOf,Sum.inl.injEq,
      finiteData.2.2.1]
    constructor
    · rintro ⟨e,h⟩
      rcases e with rfl|rfl|rfl|rfl
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr rfl)
      · exact (h (.inl ⟨trivial,rfl⟩)).elim
    · rintro (rfl|rfl|rfl) <;> decide
  · have ne : (0 : F) ≠ leaf (phase u) := by
      intro e
      have h := congrArg Fin.val e
      simp [leaf] at h
    simp [seedGraph,erase,center,endpt,family,graph,ne]

private lemma centerFar (t : ℕ) : Far (seedGraph t) (center t) (endpt t) := by
  refine ⟨by simp [center,endpt],fun e => e.2 (.inl ⟨rfl,rfl⟩),?_⟩
  rintro ⟨w,h,g⟩
  exact (family_critical t).tri (xz t) g.1 h.1

private lemma contact (t : ℕ) (w : Vert t) (ne : center t ≠ w)
    (miss : ¬ seedGraph t (center t) w) (nz : w ≠ endpt t) :
    Common (seedGraph t) (center t) w := by
  have h := mt ((centerStar t).leaves w).mpr miss
  have via (y : F) (hy : y = 1 ∨ y = 2 ∨ y = 3) (he : family t w (.inl y)) :
      Common (seedGraph t) (center t) w := by
    have xy := ((centerStar t).leaves (.inl y)).mpr (by simpa using hy)
    exact ⟨.inl y,xy,he,fun p => p.elim (fun f => ne f.1.symm) (fun f => nz f.1)⟩
  rcases w with i|i
  · simp only [center,endpt,Sum.inl.injEq] at ne h nz
    have hi : 5 ≤ i.val :=
      (by decide : ∀ u : F, 0 ≠ u → ¬ (u = 1 ∨ u = 2 ∨ u = 3) → u ≠ 4 → 5 ≤ u.val)
        i (by simpa using ne) h (by simpa using nz)
    rcases finiteData.2.2.2.1 i hi with e|e|e
    · exact via 1 (.inl rfl) e
    · exact via 2 (.inr (.inl rfl)) e
    · exact via 3 (.inr (.inr rfl)) e
  · exact via (leaf (phase i)) (by
      have h₀ : ∀ r : Fin 3, leaf r = 1 ∨ leaf r = 2 ∨ leaf r = 3 := by decide
      exact h₀ _) rfl

private lemma bridges (t : ℕ) (y : Vert t) (hy : seedGraph t (center t) y) :
    Common (seedGraph t) y (endpt t) := by
  rcases ((centerStar t).leaves y).mp hy with rfl|rfl|rfl
  · refine ⟨.inl 9, ?_, ?_⟩ <;>
      simp only [seedGraph,erase,PairOf,family,graph,center,endpt,Sum.inl.injEq] <;> decide
  · refine ⟨.inl 13, ?_, ?_⟩ <;>
      simp only [seedGraph,erase,PairOf,family,graph,center,endpt,Sum.inl.injEq] <;> decide
  · refine ⟨.inl 5, ?_, ?_⟩ <;>
      simp only [seedGraph,erase,PairOf,family,graph,center,endpt,Sum.inl.injEq] <;> decide

/-- Four neighbors in K consist of the indicated edge and three others. -/
def DegreeFourAt (K : Edges V) (x z : V) := K x z ∧ DegreeThree (erase K x z) x

theorem family_seed (t : ℕ) :
    DegreeFourAt (family t) (center t) (endpt t) ∧ H (family t) (center t) (endpt t) ∧
    CanonicalSame (family t) (seedGraph t) (center t) (endpt t) := by
  have deg : DegreeThree (seedGraph t) (center t) := ⟨_,_,_,centerStar t⟩
  have good : Good (seedGraph t) := erasedGood graphSym graphFree (dropAll (xz t))
  have seed : Seed (seedGraph t) (center t) (endpt t) :=
    ⟨good,deg,centerFar t,forced (obstruction t),fun w a b c => .inl (contact t w a b c),bridges t⟩
  refine ⟨⟨xz t,deg⟩,?_,?_,rfl,seed⟩
  · intro w h e
    obtain ⟨y,xy,wy⟩ := contact t w h (fun f => e f.1) (fun p => e (p.symm ▸ xz t))
    exact .inl ⟨y,xy.1,fun p => xy.2 (.inl ⟨rfl,p⟩),wy.1⟩
  · rintro y ⟨hy,ny,bad⟩
    have h : seedGraph t (center t) y :=
      ⟨hy,fun p => p.elim (fun f => ny f.2) (fun f => seed.far.ne f.1)⟩
    obtain ⟨w,a,b⟩ := bridges t y h
    exact b.2 (.inr ⟨rfl,bad w a.1 b.1⟩)

private def preSat (t : ℕ) := erase (graph t true) (center t) (endpt t)

private lemma preGood (t : ℕ) : Good (preSat t) :=
  erasedGood graphSym graphFree (fixedDeletion t true (by decide : fixed 0 4))

private def first (i : Fin (2*t+3)) : RingV t := ⟨3*i.val,by unfold length; omega⟩
private def second (i : Fin (2*t+3)) : RingV t := ⟨3*i.val+1,by unfold length; omega⟩
private def third (i : Fin (2*t+3)) : RingV t := ⟨3*i.val+2,by unfold length; omega⟩

private lemma ringSub {G : Edges (Vert t)} (inc : preSat t ≤ G) {i j : RingV t}
    (e : rim true i j) : G (.inr i) (.inr j) :=
  inc _ _ ⟨e,by simp [PairOf,center,endpt]⟩

private lemma distinct {G : Edges (Vert t)} (sat : Saturation (preSat t) G) :
    Function.Injective (G ∘ (fun i : Fin (2*t+3) => Sum.inr (first i))) := by
  intro i j same
  by_contra ne
  have a : G (.inr (first i)) (.inr (second i)) :=
    ringSub sat.1 (.inl (.inl (.inl rfl)))
  have b : G (.inr (second i)) (.inr (third i)) :=
    ringSub sat.1 (.inl (.inl (.inl rfl)))
  have c : G (.inr (first j)) (.inr (third i)) := by
    apply ringSub sat.1
    right
    right
    have h : i.val ≠ j.val := fun eq => ne (Fin.ext eq)
    dsimp [third,first]
    exact ⟨rfl,by omega,by omega,by omega⟩
  change G (.inr (first i)) = G (.inr (first j)) at same
  rw [same] at a
  exact sat.2.1.tri a b c

/-- The second question. We give an exact, strictly increasing order and
a growing lower bound for a twin-free core of a saturation of the canonical seed. -/
theorem infinite_family (t : ℕ) :
    Nat.card (Vert t) = 6*t+30 ∧ Critical (family t) ∧
    DegreeFourAt (family t) (center t) (endpt t) ∧ H (family t) (center t) (endpt t) ∧
    CanonicalSame (family t) (seedGraph t) (center t) (endpt t) ∧
    ∃ G, Saturation (seedGraph t) G ∧ Certificate (family t) (center t) (endpt t) G id ∧
      ∃ (W : Type) (_ : Finite W) (rep : W → Vert t), Core G rep ∧ 2*t+3 ≤ Nat.card W := by
  obtain ⟨G,sat⟩ := sat_exists (preGood t)
  have ss : Saturation (seedGraph t) G :=
    ⟨fun u v e => sat.1 u v ⟨wider _ _ e.1,e.2⟩,sat.2⟩
  obtain ⟨deg,h,can⟩ := family_seed t
  obtain ⟨host,star,far⟩ := seed_sat can.2.2 ss
  have copy : CopyIn (family t) (center t) (endpt t) G id := by
    refine ⟨Function.injective_id,?_⟩
    intro u v e
    by_cases p : PairOf (center t) (endpt t) u v
    · exact .inr p
    · exact .inl (ss.1 _ _ ⟨e,p⟩)
  refine ⟨?_,family_critical t,deg,h,can,G,ss,
    ⟨family_critical t,xz t,host,star,far,copy⟩,core_bound sat.2.1.sym _ (distinct sat)⟩
  simp only [Vert,RingV,length,Nat.card_eq_fintype_card,Fintype.card_sum,Fintype.card_fin]
  omega

/-! ## The occurrence test

In a trial the vertex set is exactly the image of the input graph together
with the three leaves. The only possible extra edges are at the center.
Thus, up to renaming, the search is finite. A contact can already be present.
-/

def Eligible (Y : Edges W) (x : W) (d : W → Color) (w : W) :=
  ∃ y, Y x y ∧ d y ≠ d w ∧ ¬ Common Y y w

structure Trial (K : Edges V) (x z : V) (Y : Edges W) (f : V → W)
    (a b c : W) (d : W → Color) : Prop where
  copy : CopyIn K x z Y f
  covers : ∀ u, (∃ i, f i = u) ∨ Y (f x) u
  onlyStar : ∀ ⦃u v⦄, Y u v → u = f x ∨ v = f x ∨ ∃ i j, K i j ∧ f i = u ∧ f j = v
  sym : Undirected Y
  tri : Free Y
  colors : Coloring Y d
  leaves : Star Y (f x) a b c
  far : Far Y (f x) (f z)
  matchAB : d a = d b
  splitAC : d a ≠ d c
  sameXZ : d (f x) = d (f z)
  localCheck : ∀ w, f x ≠ w → ¬ Y (f x) w → d (f x) ≠ d w → Eligible Y (f x) d w

def Test (K : Edges V) (x z : V) :=
  K x z ∧ ∃ (W : Type) (_ : Finite W) (Y : Edges W) (f : V → W)
    (a b c : W) (d : W → Color), Trial K x z Y f a b c d

private lemma addSym {R : Edges V} (s : Undirected R) {x z : V} : Undirected (add R x z) := by
  rintro u v (e|⟨a,b⟩|⟨a,b⟩)
  · exact .inl (s e)
  · exact .inr (.inr ⟨b,a⟩)
  · exact .inr (.inl ⟨b,a⟩)

private lemma maxForces {G : Edges W} (g : MaxGood G) {x z : W} (f : Far G x z)
    {d : W → Color} (col : Coloring G d) : d x = d z := by
  by_contra ne
  have co : Coloring (add G x z) d := by
    rintro u v (e|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact col e
    · exact ne
    · exact fun he => ne he.symm
  have s : Undirected (add G x z) := addSym g.1.sym
  have no : ¬ Common (add G x z) x z := by
    rintro ⟨w,a,b⟩
    have nx : w ≠ x := fun p => co a (congrArg d p.symm)
    have nz : w ≠ z := fun p => co b (congrArg d p.symm)
    have old (v) (e : add G x z v w) : G v w :=
      e.resolve_right (fun h => h.elim (fun p => nz p.2) (fun p => nx p.2))
    exact f.apart ⟨w,old x a,old z b⟩
  have avoid {u v w} (e : PairOf x z u v) (a : add G x z u w) (b : add G x z v w) : False := by
    rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact no ⟨w,a,b⟩
    · exact no ⟨w,b,a⟩
  have tri : Free (add G x z) := by
    intro u v w a b c
    rcases a with a | a
    · rcases b with b | b
      · rcases c with c | c
        · exact g.1.tri a b c
        · exact avoid c (.inl a) (s (.inl b))
      · exact avoid b (s (.inl a)) (s c)
    · exact avoid a c b
  have big : Good (add G x z) := ⟨s,tri,d,co⟩
  exact f.miss (g.2 big (fun _ _ h => .inl h) x z (.inr (.inl ⟨rfl,rfl⟩)))

private lemma sortedStar {G : Edges W} (hg : MaxGood G) {x z : W} (far : Far G x z)
    (deg : DegreeThree G x) {d : W → Color} (col : Coloring G d) :
    ∃ a b c, Star G x a b c ∧ d a = d b ∧ d a ≠ d c := by
  classical
  obtain ⟨a,b,c,e⟩ := deg
  have ha := col ((e.leaves a).mpr (.inl rfl))
  have hb := col ((e.leaves b).mpr (.inr (.inl rfl)))
  have hc := col ((e.leaves c).mpr (.inr (.inr rfl)))
  have nm : ¬ (d a = d b ∧ d b = d c) := by
    rintro ⟨ab,bc⟩
    obtain ⟨k,kx,ka⟩ := (by decide : ∀ i j : Color, ∃ k : Color, k ≠ i ∧ k ≠ j) (d x) (d a)
    have avoid (w : W) (h : G x w) : k ≠ d w := by
      rcases (e.leaves w).mp h with rfl|rfl|rfl
      · exact ka
      · exact fun eq => ka (eq.trans ab.symm)
      · exact fun eq => ka (eq.trans (ab.trans bc).symm)
    let p (w : W) := if w = x then k else d w
    have cp : Coloring G p := by
      intro u v h
      by_cases a : u = x
      · subst u
        have vne : v ≠ x := fun e => irrefl hg.1.tri x (e ▸ h)
        simpa [p,vne] using avoid v h
      by_cases b : v = x
      · subst v
        simpa [p,a] using (avoid u (hg.1.sym h)).symm
      simpa [p,a,b] using col h
    have kdz := maxForces hg far cp
    rw [show p x = k by simp [p],show p z = d z by simp [p,far.ne.symm]] at kdz
    exact kx (kdz.trans (maxForces hg far col).symm)
  have pat : ∀ i j k l : Color, i ≠ j → i ≠ k → i ≠ l → ¬ (j = k ∧ k = l) →
      (j = k ∧ j ≠ l) ∨ (k = l ∧ k ≠ j) ∨ (l = j ∧ l ≠ k) := by decide
  rcases pat _ _ _ _ ha hb hc nm with h | h | h
  · exact ⟨a,b,c,e,h⟩
  · refine ⟨b,c,a,⟨e.bc,e.ab.symm,e.ac.symm,?_⟩,h⟩
    intro u
    rw [e.leaves]
    tauto
  · refine ⟨c,a,b,⟨e.ac.symm,e.bc.symm,e.ab,?_⟩,h⟩
    intro u
    rw [e.leaves]
    tauto

private lemma restrictTrial {K : Edges V} {x z : V} (occ : Occurs K x z) : Test K x z := by
  obtain ⟨W,fin,G,f,h⟩ := occ
  let X := f x
  have gm := h.host.maximal
  obtain ⟨d,hd⟩ := gm.1.colors
  obtain ⟨a,b,c,st,hab,hac⟩ := sortedStar gm h.far h.degree hd
  let I := {u : W // (∃ i, f i = u) ∨ G X u}
  let g (i : V) : I := ⟨f i,.inl ⟨i,rfl⟩⟩
  let A : I := ⟨a,.inr ((st.leaves a).mpr (.inl rfl))⟩
  let B : I := ⟨b,.inr ((st.leaves b).mpr (.inr (.inl rfl)))⟩
  let C : I := ⟨c,.inr ((st.leaves c).mpr (.inr (.inr rfl)))⟩
  let Y : Edges I := fun u v =>
    G u.val v.val ∧ (u = g x ∨ v = g x ∨ ∃ i j, K i j ∧ g i = u ∧ g j = v)
  have top (u : I) (p : G X u.val) : Y (g x) u := ⟨p,.inl rfl⟩
  have ys : Undirected Y := by
    rintro u v ⟨e,p⟩
    refine ⟨gm.1.sym e,?_⟩
    rcases p with p | p | ⟨i,j,hij,hi,hj⟩
    · exact .inr (.inl p)
    · exact .inl p
    · exact .inr (.inr ⟨j,i,h.critical.sym hij,hj,hi⟩)
  have ss : Star Y (g x) A B C := by
    refine ⟨fun e => st.ab (congrArg Subtype.val e),fun e => st.ac (congrArg Subtype.val e),
      fun e => st.bc (congrArg Subtype.val e),?_⟩
    intro u
    constructor
    · intro e
      rcases (st.leaves u.val).mp e.1 with p|p|p
      · exact .inl (Subtype.ext p)
      · exact .inr (.inl (Subtype.ext p))
      · exact .inr (.inr (Subtype.ext p))
    · rintro (rfl|rfl|rfl)
      · exact top A ((st.leaves a).mpr (.inl rfl))
      · exact top B ((st.leaves b).mpr (.inr (.inl rfl)))
      · exact top C ((st.leaves c).mpr (.inr (.inr rfl)))
  have copy : CopyIn K x z Y g := by
    refine ⟨fun _ _ p => h.copy.1 (congrArg Subtype.val p),?_⟩
    intro i j e
    rcases h.copy.2 e with p|⟨u,v⟩|⟨u,v⟩
    · exact .inl ⟨p,.inr (.inr ⟨i,j,e,rfl,rfl⟩)⟩
    · exact .inr (.inl ⟨Subtype.ext u,Subtype.ext v⟩)
    · exact .inr (.inr ⟨Subtype.ext u,Subtype.ext v⟩)
  have yf : Far Y (g x) (g z) := by
    refine ⟨fun e => h.far.ne (congrArg Subtype.val e),fun e => h.far.miss e.1,?_⟩
    rintro ⟨u,e,l⟩
    exact h.far.apart ⟨u.val,e.1,l.1⟩
  refine ⟨h.edge,I,inferInstance,Y,g,A,B,C,fun u => d u.val,copy,?_,fun _ _ p => p.2,
    ys,fun _ _ _ p q r => gm.1.tri p.1 q.1 r.1,fun _ _ p => hd p.1,
    ss,yf,hab,hac,maxForces gm h.far hd,?_⟩
  · intro u
    rcases u.property with ⟨i,hi⟩|p
    · exact .inl ⟨i,Subtype.ext hi⟩
    · exact .inr (top _ p)
  · intro w nw miss diff
    have existsLeaf : Common G X w.val := by
      by_contra no
      have f₀ : Far G X w.val :=
        ⟨fun p => nw (Subtype.ext p),fun p => miss (top _ p),no⟩
      exact diff (maxForces gm f₀ hd)
    obtain ⟨u,e,p⟩ := existsLeaf
    let U : I := ⟨u,.inr e⟩
    refine ⟨U,top U e,hd (gm.1.sym p),?_⟩
    rintro ⟨v,a',b'⟩
    exact gm.1.tri p a'.1 b'.1

/-- One color class is reserved for x. If two new edges share a leaf,
their two outside endpoints each have just one remaining color. -/
private lemma thirdUnique : ∀ x a b c : Color,
    x ≠ a → x ≠ b → x ≠ c → a ≠ b → a ≠ c → b = c := by decide

private structure NewLink (Y : Edges W) (X : W) (d : W → Color) (a w : W) : Prop where
  leaf : Y X a
  far : Far Y X w
  different : d X ≠ d w
  proper : d a ≠ d w
  clear : ¬ Common Y a w

private def joined (Y : Edges W) (X : W) (d : W → Color) : Edges W :=
  fun u v => Y u v ∨ NewLink Y X d u v ∨ NewLink Y X d v u

private structure Ready (R : Edges W) (X Z a b c : W) (d : W → Color) : Prop where
  sym : Undirected R
  tri : Free R
  col : Coloring R d
  star : Star R X a b c
  far : Far R X Z
  ab : d a = d b
  ac : d a ≠ d c
  same : ∀ w, Far R X w → d X = d w

private lemma prepare {K : Edges V} {x z : V} {Y : Edges W} {f : V → W}
    {a b c : W} {d : W → Color} (h : Trial K x z Y f a b c d) :
    Ready (joined Y (f x) d) (f x) (f z) a b c d := by
  let X := f x
  let R := joined Y X d
  have sym : Undirected R := by
    rintro u v (e | e | e)
    · exact .inl (h.sym e)
    · exact .inr (.inr e)
    · exact .inr (.inl e)
  have col : Coloring R d := by
    rintro u v (e | e | e)
    · exact h.colors e
    · exact e.proper
    · exact e.proper.symm
  have block {u v w} (p : NewLink Y X d u v) (e : R u w) (g : R v w) : False := by
    have nw : ¬ Y X w := by
      intro hw
      rcases e with e | e | e
      · exact h.tri p.leaf e hw
      · exact e.far.miss hw
      · exact e.far.miss p.leaf
    have old : Y v w :=
      g.resolve_right (fun q => q.elim (fun k => p.far.miss k.leaf) (fun k => nw k.leaf))
    rcases e with e | e | e
    · exact p.clear ⟨w,e,old⟩
    · exact h.colors old (thirdUnique _ _ _ _ (h.colors p.leaf)
        p.different e.different p.proper e.proper)
    · exact nw e.leaf
  have tri : Free R := by
    intro u v w e g k
    rcases e with e | e | e
    · rcases g with g | g | g
      · rcases k with k | k | k
        · exact h.tri e g k
        · exact block k (.inl e) (sym (.inl g))
        · exact block k (sym (.inl g)) (.inl e)
      · exact block g (sym (.inl e)) (sym k)
      · exact block g (sym k) (sym (.inl e))
    · exact block e k g
    · exact block e g k
  have atX (u) : R X u ↔ Y X u := by
    refine ⟨?_,Or.inl⟩
    rintro (e|e|e)
    · exact e
    · exact (irrefl h.tri X e.leaf).elim
    · exact (e.far.ne rfl).elim
  have far : Far R X (f z) := by
    refine ⟨h.far.ne,fun p => h.far.miss ((atX _).mp p),?_⟩
    rintro ⟨w,g,k⟩
    have l := (atX w).mp g
    rcases k with k | k | k
    · exact h.far.apart ⟨w,l,k⟩
    · exact h.far.miss k.leaf
    · exact k.different h.sameXZ
  refine ⟨sym,tri,col,⟨h.leaves.ab,h.leaves.ac,h.leaves.bc,
    fun u => (atX u).trans (h.leaves.leaves u)⟩,far,h.matchAB,h.splitAC,?_⟩
  intro w fw
  by_contra ne
  have fy : Far Y X w := by
    refine ⟨fw.ne,fun e => fw.miss (.inl e),?_⟩
    rintro ⟨u,e,g⟩
    exact fw.apart ⟨u,.inl e,.inl g⟩
  obtain ⟨u,e,p,q⟩ := h.localCheck w fy.ne fy.miss ne
  exact fw.apart ⟨u,.inl e,.inr (.inr ⟨e,fy,ne,p,q⟩)⟩

/-! ## A simultaneous extension for every remaining far vertex

Private indices are u₂, u₃, w₀, w₂, w₃, c, t of Keller's G₁₂, in that order.
The sockets 0,1,2,3 denote the leaves a,b,c and the whole far set. -/

private abbrev P := Fin 7
private abbrev Socket := Fin 4

private abbrev inside (u v : P) : Prop :=
  (u = 0 ∧ (v = 1 ∨ v = 4)) ∨
  (u = 1 ∧ (v = 0 ∨ v = 3)) ∨
  (u = 2 ∧ v = 5) ∨
  (u = 3 ∧ (v = 1 ∨ v = 5)) ∨
  (u = 4 ∧ (v = 0 ∨ v = 5)) ∨
  (u = 5 ∧ (v = 2 ∨ v = 3 ∨ v = 4))

private abbrev pin (k : Socket) (v : P) : Prop :=
  (k = 0 ∧ (v = 0 ∨ v = 2 ∨ v = 3 ∨ v = 6)) ∨
  (k = 1 ∧ (v = 1 ∨ v = 2 ∨ v = 4 ∨ v = 6)) ∨
  (k = 2 ∧ (v = 1 ∨ v = 5)) ∨
  (k = 3 ∧ (v = 0 ∨ v = 5 ∨ v = 6))

private instance decInside (u v : P) : Decidable (inside u v) := by
  unfold inside
  infer_instance

private instance decPin (k : Socket) (v : P) : Decidable (pin k v) := by
  unfold pin
  infer_instance

private def ink (x a c : Color) (i : P) : Color :=
  if i = 1 ∨ i = 4 then x else if i = 5 then a else c

private def socketInk (x a c : Color) (s : Socket) : Color :=
  if s = 3 then x else if s = 2 then c else a

private lemma wiring :
    (∀ i j : P, inside i j → inside j i) ∧
    (∀ i j k : P, inside i j → inside j k → ¬ inside i k) ∧
    (∀ i j : P, ∀ k : Socket, inside i j → pin k i → ¬ pin k j) ∧
    (∀ i : P, pin 0 i ∨ pin 1 i ∨ pin 2 i) ∧
    (∀ x a c : Color, x ≠ a → x ≠ c → a ≠ c →
      (∀ i j : P, inside i j → ink x a c i ≠ ink x a c j) ∧
      (∀ k : Socket, ∀ i : P, pin k i → socketInk x a c k ≠ ink x a c i)) := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

/-- A pruned exhaustive check of the forcing property. The final vertex t
is needed for a common neighbor, not for these inequalities. -/
private lemma gadgetRule :
    ∀ x a : Color, x ≠ a → ∀ b : Color, x ≠ b → ∀ c : Color, x ≠ c →
    ∀ z : Color, ∀ u : Color, a ≠ u → z ≠ u →
    ∀ v : Color, b ≠ v → c ≠ v → u ≠ v →
    ∀ m : Color, c ≠ m → z ≠ m →
    ∀ w : Color, a ≠ w → b ≠ w → w ≠ m →
    ∀ q : Color, a ≠ q → v ≠ q → q ≠ m →
    ∀ r : Color, b ≠ r → u ≠ r → r ≠ m → x = z := by
  decide +kernel

section
variable [DecidableEq W] {R : Edges W} {X Z a b c : W} {d : W → Color}

private def socket (a b c u : W) : Socket :=
  if u = a then 0 else if u = b then 1 else if u = c then 2 else 3

private def interface (R : Edges W) (X u : W) := R X u ∨ Far R X u

private def wire (R : Edges W) (X a b c u : W) (i : P) :=
  interface R X u ∧ pin (socket a b c u) i

private def glue (R : Edges W) (X a b c : W) : Edges (W ⊕ P)
  | .inl u, .inl v => R u v
  | .inl u, .inr i => wire R X a b c u i
  | .inr i, .inl u => wire R X a b c u i
  | .inr i, .inr j => inside i j

omit [DecidableEq W] in
private lemma boundary (h : Ready R X Z a b c d) : R X a ∧ R X b ∧ R X c :=
  ⟨(h.star.leaves a).mpr (.inl rfl),(h.star.leaves b).mpr (.inr (.inl rfl)),
    (h.star.leaves c).mpr (.inr (.inr rfl))⟩

private lemma codes (h : Ready R X Z a b c d) :
    socket a b c a = 0 ∧ socket a b c b = 1 ∧ socket a b c c = 2 ∧
    ∀ w, Far R X w → socket a b c w = 3 := by
  refine ⟨by simp [socket],by simp [socket,h.star.ab.symm],
    by simp [socket,h.star.ac.symm,h.star.bc.symm],?_⟩
  intro w fw
  have n := mt (h.star.leaves w).mpr fw.miss
  have n₁ : w ≠ a := fun e => n (.inl e)
  have n₂ : w ≠ b := fun e => n (.inr (.inl e))
  have n₃ : w ≠ c := fun e => n (.inr (.inr e))
  simp [socket,n₁,n₂,n₃]

omit [DecidableEq W] in
private lemma boundaryIndependent (h : Ready R X Z a b c d) {u v : W}
    (hu : interface R X u) (hv : interface R X v) (e : R u v) : False := by
  rcases hu with hu|hu <;> rcases hv with hv|hv
  · exact h.tri hu e hv
  · exact hv.apart ⟨u,hu,h.sym e⟩
  · exact hu.apart ⟨v,hv,e⟩
  · exact h.col e ((h.same u hu).symm.trans (h.same v hv))

private lemma gluedGood (h : Ready R X Z a b c d) : Good (glue R X a b c) := by
  have indep {u v : W} {i : P} (e : R u v)
      (p : wire R X a b c u i) (q : wire R X a b c v i) : False :=
    boundaryIndependent h p.1 q.1 e
  have clear {u : W} {i j : P} (e : inside i j)
      (p : wire R X a b c u i) (q : wire R X a b c u j) : False :=
    wiring.2.2.1 _ _ _ e p.2 q.2
  obtain ⟨ha,_,hc⟩ := boundary h
  obtain ⟨proper,attach⟩ := wiring.2.2.2.2 _ _ _ (h.col ha) (h.col hc) h.ac
  have ok {u : W} {i : P} (p : wire R X a b c u i) : d u ≠ ink (d X) (d a) (d c) i := by
    obtain ⟨ca,cb,cc,cf⟩ := codes h
    have e : d u = socketInk (d X) (d a) (d c) (socket a b c u) := by
      rcases p.1 with hu|hu
      · rcases (h.star.leaves u).mp hu with rfl|rfl|rfl
        · rw [ca]; rfl
        · rw [cb]; exact h.ab.symm
        · rw [cc]; rfl
      · rw [cf u hu]; exact (h.same u hu).symm
    rw [e]
    exact attach _ _ p.2
  refine ⟨?_,?_,Sum.elim d (ink (d X) (d a) (d c)),?_⟩
  · rintro (u|u) (v|v) e
    · exact h.sym e
    · exact e
    · exact e
    · exact wiring.1 _ _ e
  · rintro (u|u) (v|v) (w|w) p q r
    · exact h.tri p q r
    · exact indep p r q
    · exact indep r p q
    · exact clear q p r
    · exact indep q p r
    · exact clear r p q
    · exact clear p r q
    · exact wiring.2.1 _ _ _ p q r
  · rintro (u|u) (v|v) e
    · exact h.col e
    · exact ok e
    · exact (ok e).symm
    · exact proper _ _ e

private lemma gluedForce (h : Ready R X Z a b c d) {w : W} (fw : Far R X w)
    (f : W ⊕ P → Color) (hf : Coloring (glue R X a b c) f) :
    f (.inl X) = f (.inl w) := by
  obtain ⟨xa,xb,xc⟩ := boundary h
  obtain ⟨ca,cb,cc,cf⟩ := codes h
  have pa (i) (p : pin 0 i) : f (.inl a) ≠ f (.inr i) :=
    hf ⟨.inl xa,ca.symm ▸ p⟩
  have pb (i) (p : pin 1 i) : f (.inl b) ≠ f (.inr i) :=
    hf ⟨.inl xb,cb.symm ▸ p⟩
  have pc (i) (p : pin 2 i) : f (.inl c) ≠ f (.inr i) :=
    hf ⟨.inl xc,cc.symm ▸ p⟩
  have pw (i) (p : pin 3 i) : f (.inl w) ≠ f (.inr i) :=
    hf ⟨.inr fw,(cf w fw).symm ▸ p⟩
  have pp (i j) (p : inside i j) : f (.inr i) ≠ f (.inr j) := hf p
  exact gadgetRule (f (.inl X)) (f (.inl a)) (hf xa) (f (.inl b)) (hf xb)
    (f (.inl c)) (hf xc) (f (.inl w))
    _ (pa 0 (by decide)) (pw 0 (by decide))
    _ (pb 1 (by decide)) (pc 1 (by decide)) (pp 0 1 (by decide))
    _ (pc 5 (by decide)) (pw 5 (by decide))
    _ (pa 2 (by decide)) (pb 2 (by decide)) (pp 2 5 (by decide))
    _ (pa 3 (by decide)) (pp 1 3 (by decide)) (pp 3 5 (by decide))
    _ (pb 4 (by decide)) (pp 0 4 (by decide)) (pp 4 5 (by decide))

private lemma gluedSeed (h : Ready R X Z a b c d) :
    Seed (glue R X a b c) (.inl X) (.inl Z) := by
  obtain ⟨ha,hb,hc⟩ := boundary h
  obtain ⟨ca,cb,cc,cf⟩ := codes h
  have noX (i : P) : ¬ wire R X a b c X i := by
    rintro ⟨e,_⟩
    exact e.elim (irrefl h.tri X) (fun f => f.ne rfl)
  have st : Star (glue R X a b c) (.inl X) (.inl a) (.inl b) (.inl c) := by
    refine ⟨fun e => h.star.ab (Sum.inl.inj e),fun e => h.star.ac (Sum.inl.inj e),
      fun e => h.star.bc (Sum.inl.inj e),?_⟩
    rintro (u|i)
    · simpa only [glue,Sum.inl.injEq] using h.star.leaves u
    · simp [glue,noX]
  have f : Far (glue R X a b c) (.inl X) (.inl Z) := by
    refine ⟨fun e => h.far.ne (Sum.inl.inj e),h.far.miss,?_⟩
    rintro ⟨u|i,p,q⟩
    · exact h.far.apart ⟨u,p,q⟩
    · exact noX i p
  refine ⟨gluedGood h,⟨_,_,_,st⟩,f,gluedForce h h.far,?_,?_⟩
  · rintro (w|i) ne miss _
    · by_cases p : Common R X w
      · obtain ⟨u,e,g⟩ := p
        exact .inl ⟨.inl u,e,g⟩
      · exact .inr (gluedForce h ⟨fun e => ne (congrArg Sum.inl e),miss,p⟩)
    · left
      rcases wiring.2.2.2.1 i with p|p|p
      · exact ⟨.inl a,ha,.inl ha,ca.symm ▸ p⟩
      · exact ⟨.inl b,hb,.inl hb,cb.symm ▸ p⟩
      · exact ⟨.inl c,hc,.inl hc,cc.symm ▸ p⟩
  · intro u hu
    have z (i : P) (p : pin 3 i) : wire R X a b c Z i := ⟨.inr h.far,(cf Z h.far).symm ▸ p⟩
    rcases (st.leaves u).mp hu with rfl|rfl|rfl
    · exact ⟨.inr 0,⟨.inl ha,by rw [ca]; decide⟩,z 0 (by decide)⟩
    · exact ⟨.inr 6,⟨.inl hb,by rw [cb]; decide⟩,z 6 (by decide)⟩
    · exact ⟨.inr 5,⟨.inl hc,by rw [cc]; decide⟩,z 5 (by decide)⟩

end

private lemma extendTrial [Finite W] {K : Edges V} {x z : V} (critical : Critical K)
    (edge : K x z) {Y : Edges W} {f : V → W} {a b c : W} {d : W → Color}
    (t : Trial K x z Y f a b c d) :
    ∃ G : Edges (W ⊕ P), Certificate K x z G (fun u => .inl (f u)) := by
  classical
  let R := joined Y (f x) d
  have seed : Seed (glue R (f x) a b c) (.inl (f x)) (.inl (f z)) := gluedSeed (prepare t)
  obtain ⟨G,sat⟩ := sat_exists seed.good
  obtain ⟨hg,deg,far⟩ := seed_sat seed sat
  refine ⟨G,critical,edge,hg,deg,far,
    fun _ _ e => t.copy.1 (Sum.inl.inj e),?_⟩
  intro u v e
  rcases t.copy.2 e with p|⟨q,r⟩|⟨q,r⟩
  · exact .inl (sat.1 (.inl (f u)) (.inl (f v)) (Or.inl p))
  · exact .inr (.inl ⟨congrArg Sum.inl q,congrArg Sum.inl r⟩)
  · exact .inr (.inr ⟨congrArg Sum.inl q,congrArg Sum.inl r⟩)

private lemma fromTrial {K : Edges V} {x z : V} (critical : Critical K)
    (test : Test K x z) : Occurs K x z := by
  obtain ⟨edge,W,fin,Y,f,a,b,c,d,t⟩ := test
  obtain ⟨G,h⟩ := extendTrial critical edge t
  exact ⟨W ⊕ P,inferInstance,G,_,h⟩

/-- An intrinsic necessary and sufficient test, for each orientation separately. -/
theorem certificate_criterion {K : Edges V} (critical : Critical K) (x z : V) :
    Occurs K x z ↔ Test K x z := ⟨restrictTrial, fromTrial critical⟩

/-- The unoriented version of the first question. -/
theorem which_graphs {K : Edges V} (critical : Critical K) :
    (∃ x z, Occurs K x z) ↔ ∃ x z, Test K x z := by
  simp only [certificate_criterion critical]

/-! ## Explicit finite search bound

Recoloring the center of K shows that at least two of the three leaves
already come from K. This uses only neighbors of a nonisolated center.
-/

private lemma neededColor {K : Edges V} (crit : Critical K) {x z : V} {Y : Edges W}
    {f : V → W} {a b c : W} {d : W → Color} (h : Trial K x z Y f a b c d)
    (k : Color) (ne : d (f x) ≠ k) : ∃ i, Y (f x) (f i) ∧ d (f i) = k := by
  classical
  by_contra bad
  have diff (i) (e : K x i) : k ≠ d (f i) := by
    intro p
    rcases h.copy.2 e with g | ⟨_,g⟩ | ⟨_,g⟩
    · exact bad ⟨i,g,p.symm⟩
    · exact ne (h.sameXZ.trans ((congrArg d g).symm.trans p.symm))
    · exact ne ((congrArg d g).symm.trans p.symm)
  let q (i : V) := if i = x then k else d (f i)
  apply crit.lower
  refine ⟨q,?_⟩
  intro u v e
  by_cases p : u = x
  · subst u
    have vn : v ≠ x := fun t => irrefl crit.tri x (t ▸ e)
    simpa [q,vn] using diff v e
  by_cases r : v = x
  · subst v
    simpa [q,p] using (diff u (crit.sym e)).symm
  rcases h.copy.2 e with g | ⟨g,_⟩ | ⟨_,g⟩
  · simpa [q,p,r] using h.colors g
  · exact (p (h.copy.1 g)).elim
  · exact (r (h.copy.1 g)).elim

private lemma trialBound [Finite V] {K : Edges V} (crit : Critical K) {x z : V} {Y : Edges W}
    {f : V → W} {a b c : W} {d : W → Color} (h : Trial K x z Y f a b c d) :
    Nat.card W ≤ Nat.card V + 1 := by
  classical
  obtain ⟨i,hi,ci⟩ := neededColor crit h (d a) (h.colors ((h.leaves.leaves a).mpr (.inl rfl)))
  obtain ⟨j,hj,cj⟩ := neededColor crit h (d c)
    (h.colors ((h.leaves.leaves c).mpr (.inr (.inr rfl))))
  have ij : f i = a ∨ f i = b := by
    rcases (h.leaves.leaves _).mp hi with p|p|p
    · exact .inl p
    · exact .inr p
    · exact (h.splitAC (ci.symm.trans (congrArg d p))).elim
  have jc : f j = c := by
    rcases (h.leaves.leaves _).mp hj with p|p|p
    · exact (h.splitAC ((congrArg d p).symm.trans cj)).elim
    · exact (h.splitAC (h.matchAB.trans ((congrArg d p).symm.trans cj))).elim
    · exact p
  let other := if f i = a then b else a
  let onto : Option V → W := fun o => o.elim other f
  have surj : Function.Surjective onto := by
    intro u
    rcases h.covers u with ⟨l,p⟩|p
    · exact ⟨some l,p⟩
    rcases (h.leaves.leaves u).mp p with rfl|rfl|rfl
    · by_cases q : f i = u
      · exact ⟨some i,q⟩
      · exact ⟨none,if_neg q⟩
    · by_cases q : f i = a
      · exact ⟨none,if_pos q⟩
      · exact ⟨some i,ij.resolve_left q⟩
    · exact ⟨some j,jc⟩
  simpa only [Finite.card_option] using Nat.card_le_card_of_surjective onto surj

/-- Version of the test involving only finite labels and bounded order. -/
def FiniteTest (K : Edges V) (x z : V) :=
  K x z ∧ ∃ m ≤ Nat.card V + 1, ∃ (Y : Edges (Fin m)) (f : V → Fin m)
    (a b c : Fin m) (d : Fin m → Color), Trial K x z Y f a b c d

private lemma labelTrial [Finite V] {K : Edges V} (crit : Critical K) {x z : V}
    (p : Test K x z) : FiniteTest K x z := by
  obtain ⟨edge,W,finite,Y,f,a,b,c,d,h⟩ := p
  let e := Finite.equivFin W
  let R : Edges (Fin (Nat.card W)) := fun u v => Y (e.symm u) (e.symm v)
  let g := e ∘ f
  have pull (u v : W) : R (e u) (e v) ↔ Y u v := by simp [R]
  have gc : CopyIn K x z R g := by
    refine ⟨e.injective.comp h.copy.1,?_⟩
    intro i j ij
    rcases h.copy.2 ij with l|⟨p,q⟩|⟨p,q⟩
    · exact .inl ((pull _ _).mpr l)
    · exact .inr (.inl ⟨congrArg e p,congrArg e q⟩)
    · exact .inr (.inr ⟨congrArg e p,congrArg e q⟩)
  have com (u v : W) (q : Common R (e u) (e v)) : Common Y u v := by
    obtain ⟨w,p,t⟩ := q
    obtain ⟨r,rfl⟩ := e.surjective w
    exact ⟨r,(pull _ _).mp p,(pull _ _).mp t⟩
  have st : Star R (g x) (e a) (e b) (e c) := by
    refine ⟨e.injective.ne h.leaves.ab,e.injective.ne h.leaves.ac,e.injective.ne h.leaves.bc,?_⟩
    intro u
    obtain ⟨v,rfl⟩ := e.surjective u
    simpa only [g,Function.comp_apply,pull,e.injective.eq_iff] using h.leaves.leaves v
  have far : Far R (g x) (g z) :=
    ⟨e.injective.ne h.far.ne,fun q => h.far.miss ((pull _ _).mp q),fun q => h.far.apart (com _ _ q)⟩
  refine ⟨edge, Nat.card W,trialBound crit h,R,g,e a,e b,e c,d ∘ e.symm,gc,?_,?_,
    fun _ _ q => h.sym q,fun _ _ _ p q r => h.tri p q r,fun _ _ q => h.colors q,st,far,
    by simpa using h.matchAB,by simpa using h.splitAC,by simpa [g] using h.sameXZ,?_⟩
  · intro u
    obtain ⟨v,rfl⟩ := e.surjective u
    rcases h.covers v with ⟨i,q⟩|q
    · exact .inl ⟨i,congrArg e q⟩
    · exact .inr ((pull _ _).mpr q)
  · intro u v p
    obtain ⟨i,rfl⟩ := e.surjective u
    obtain ⟨j,rfl⟩ := e.surjective v
    rcases h.onlyStar ((pull _ _).mp p) with q|q|⟨k,l,r,s,t⟩
    · exact .inl (congrArg e q)
    · exact .inr (.inl (congrArg e q))
    · exact .inr (.inr ⟨k,l,r,congrArg e s,congrArg e t⟩)
  · intro w ne miss diff
    obtain ⟨u,rfl⟩ := e.surjective w
    obtain ⟨y,q,r,s⟩ := h.localCheck u (fun p => ne (congrArg e p))
      (fun p => miss ((pull _ _).mpr p)) (by simpa [g] using diff)
    exact ⟨e y,(pull _ _).mpr q,by simpa using r,fun p => s (com _ _ p)⟩

/-- The test on n+1 labels or fewer is complete, for every input order. -/
theorem finite_criterion [Finite V] {K : Edges V} (critical : Critical K) (x z : V) :
    Occurs K x z ↔ FiniteTest K x z := by
  refine ⟨fun h => labelTrial critical (restrictTrial h),?_⟩
  rintro ⟨edge,m,_,p⟩
  exact fromTrial critical ⟨edge,Fin m,inferInstance,p⟩

/-- A host can always be found within eight vertices of the input order. -/
theorem small_host [Finite V] {K : Edges V} (critical : Critical K) {x z : V}
    (occ : Occurs K x z) :
    ∃ (W : Type) (_ : Finite W), Nat.card W ≤ Nat.card V + 8 ∧
      ∃ (G : Edges W) (f : V → W), Certificate K x z G f := by
  obtain ⟨edge,m,hm,Y,f,a,b,c,d,t⟩ := (finite_criterion critical x z).mp occ
  obtain ⟨G,h⟩ := extendTrial critical edge t
  refine ⟨Fin m ⊕ P,inferInstance,?_,G,_,h⟩
  simp only [P,Nat.card_eq_fintype_card,Fintype.card_sum,Fintype.card_fin]
  omega

#print axioms family_critical
#print axioms family_seed
#print axioms infinite_family
#print axioms certificate_criterion
#print axioms which_graphs
#print axioms finite_criterion
#print axioms small_host

end Keller84
