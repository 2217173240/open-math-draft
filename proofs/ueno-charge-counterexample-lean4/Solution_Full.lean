import Mathlib.Data.Set.Card

/-!
# A counterexample to CHARGE (Ueno, arXiv:2612.46238v1, Conjecture 7.4)

The witness starts with the disk of Righi's witness67.txt, vertex 0 deleted and
the remaining labels decreased by one. Two successive vertices are placed over
the boundary paths 0,1,2 and 0,66,2 respectively. All graph and coloring checks
below concern the enlarged disk. No fact about the smaller graph is assumed.

A vertex set is encoded by a natural number with bit i for vertex i. A coloring
is an ordered quadruple of sets. The mathematical move relation uses paths in
an induced subgraph. Counts are set cardinalities on the entire reachable class.
The kernel checks the finite certificates, including a construction by gluing
triangles, exact components, all outgoing moves, and paths from the root.
-/

namespace UenoCharge

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

abbrev Edges := List (Nat × Nat)

def Adj (e : Edges) (i j : Nat) : Prop := (i,j) ∈ e ∨ (j,i) ∈ e

def vertices : List Nat → Nat
  | [] => 0
  | x :: xs => 2^x ||| vertices xs

structure Disk where
  ring : List Nat
  verts : Nat
  edges : Edges
  deriving DecidableEq

/-- Elementary constructions of a triangulated closed disk. The boundary is
oriented counterclockwise. One may change its starting corner, glue along
one edge with a fresh apex, or glue along two edges with a new diagonal.
The last operation requires at least four old boundary vertices. -/
inductive Triangulated : Disk → Prop
  | triangle (a b c : Nat) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
      Triangulated ⟨[a,b,c], vertices [a,b,c], [(a,b),(b,c),(c,a)]⟩
  | rotate {b v e} (k : Nat) (h : Triangulated ⟨b,v,e⟩) :
      Triangulated ⟨b.drop k ++ b.take k,v,e⟩
  | add {a c b v e} (x : Nat) (h : Triangulated ⟨a::c::b,v,e⟩)
      (fresh : v.testBit x = false) :
      Triangulated ⟨a::x::c::b,v ||| 2^x,(a,x)::(x,c)::e⟩
  | cap {a x c d b v e} (h : Triangulated ⟨a::x::c::d::b,v,e⟩)
      (fresh : ¬Adj e a c) :
      Triangulated ⟨a::c::d::b,v,(a,c)::e⟩

/-- A chain in the subgraph induced by m, including a path of length zero. -/
inductive Chain (e : Edges) (m u : Nat) : Nat → Prop
  | start (h : m.testBit u = true) : Chain e m u u
  | step {v w : Nat} (p : Chain e m u v) (a : Adj e v w)
      (h : m.testBit w = true) : Chain e m u w

/-- The entire set reachable from one of its vertices, in the two-color subgraph. -/
def Component (e : Edges) (m s : Nat) : Prop :=
  ∃ u, m.testBit u = true ∧ ∀ v, s.testBit v = true ↔ Chain e m u v

structure Coloring where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq

inductive Pair where
  | ab | ac | ad | bc | bd | cd

def both (f : Coloring) : Pair → Nat
  | .ab => f.a ||| f.b
  | .ac => f.a ||| f.c
  | .ad => f.a ||| f.d
  | .bc => f.b ||| f.c
  | .bd => f.b ||| f.d
  | .cd => f.c ||| f.d

/-- Toggle membership of every vertex of s in exactly the chosen two classes. -/
def swap (f : Coloring) (s : Nat) : Pair → Coloring
  | .ab => ⟨f.a ^^^ s, f.b ^^^ s, f.c, f.d⟩
  | .ac => ⟨f.a ^^^ s, f.b, f.c ^^^ s, f.d⟩
  | .ad => ⟨f.a ^^^ s, f.b, f.c, f.d ^^^ s⟩
  | .bc => ⟨f.a, f.b ^^^ s, f.c ^^^ s, f.d⟩
  | .bd => ⟨f.a, f.b ^^^ s, f.c, f.d ^^^ s⟩
  | .cd => ⟨f.a, f.b, f.c ^^^ s, f.d ^^^ s⟩

def classes (f : Coloring) := [f.a, f.b, f.c, f.d]

/-- The four labelled sets partition V and are each independent. -/
def Proper (G : Disk) (f : Coloring) : Prop :=
  (f.a ||| f.b ||| f.c ||| f.d) = G.verts ∧
  f.a &&& f.b = 0 ∧ f.a &&& f.c = 0 ∧ f.a &&& f.d = 0 ∧
  f.b &&& f.c = 0 ∧ f.b &&& f.d = 0 ∧ f.c &&& f.d = 0 ∧
  ∀ s ∈ classes f, ∀ i j, Adj G.edges i j → s.testBit i = true → s.testBit j = false

def Full (G : Disk) (f : Coloring) : Prop :=
  ∀ s ∈ classes f, s &&& vertices G.ring ≠ 0

def Exchange (e : Edges) (f g : Coloring) : Prop :=
  ∃ p s, Component e (both f p) s ∧ g = swap f s p

def Move (G : Disk) (f g : Coloring) : Prop :=
  Proper G f ∧ Proper G g ∧ Exchange G.edges f g

def kempeClass (G : Disk) (f : Coloring) : Set Coloring :=
  {g | Relation.ReflTransGen (Move G) f g}

def exits (G : Disk) (f : Coloring) : Set Coloring := {g | Move G f g ∧ ¬ Full G g}

noncomputable def F (G : Disk) (C : Set Coloring) (j : Nat) : Nat :=
  {f ∈ C | Full G f ∧ (exits G f).ncard = j}.ncard

/-- The proposed universal bound, on disks given by elementary triangle gluings. -/
def Charge : Prop :=
  ∀ (G : Disk) (f : Coloring), Triangulated G → G.ring.length = 5 → Proper G f →
    (∃ g ∈ kempeClass G f, ¬Full G g) →
    2 * F G (kempeClass G f) 0 ≤ F G (kempeClass G f) 2 + 4 * F G (kempeClass G f) 4

/- The construction is checked one triangle at a time. -/
private inductive Op where
  | add (k x : Nat)
  | cap (k : Nat)

private def rotate (g : Disk) (k : Nat) : Disk :=
  ⟨g.ring.drop k ++ g.ring.take k, g.verts, g.edges⟩

private def oneAdd (x : Nat) : Disk → Option Disk
  | ⟨a::c::b,v,e⟩ =>
    if v.testBit x then none else some ⟨a::x::c::b,v ||| 2^x,(a,x)::(x,c)::e⟩
  | _ => none

private def oneCap : Disk → Option Disk
  | ⟨a::_::c::d::b,v,e⟩ =>
    if e.contains (a,c) || e.contains (c,a) then none else some ⟨a::c::d::b,v,(a,c)::e⟩
  | _ => none

private def build : List Op → Disk → Option Disk
  | [], G => some G
  | .add k x :: t, G => (oneAdd x (rotate G k)).bind (build t)
  | .cap k :: t, G => (oneCap (rotate G k)).bind (build t)

private theorem rotate_ok {g : Disk} (h : Triangulated g) (k : Nat) :
    Triangulated (rotate g k) := by
  cases g
  exact .rotate k h

private theorem add_ok {g g' : Disk} {x : Nat} (h : Triangulated g)
    (he : oneAdd x g = some g') : Triangulated g' := by
  unfold oneAdd at he
  split at he
  · split at he
    · contradiction
    · cases he
      apply Triangulated.add x h
      rename_i hf
      simpa using hf
  · contradiction

private theorem cap_ok {g g' : Disk} (h : Triangulated g)
    (he : oneCap g = some g') : Triangulated g' := by
  unfold oneCap at he
  split at he
  · split at he
    · contradiction
    · cases he
      apply Triangulated.cap h
      rename_i hf
      simpa only [Adj, Bool.or_eq_true, List.contains_iff_mem] using hf
  · contradiction

private theorem build_ok {ops : List Op} {g g' : Disk} (h : Triangulated g)
    (he : build ops g = some g') : Triangulated g' := by
  induction ops generalizing g with
  | nil => cases he; exact h
  | cons op t ih =>
    cases op with
    | add k x =>
      simp only [build, Option.bind_eq_some_iff] at he
      obtain ⟨mid,hm,ht⟩ := he
      exact ih (add_ok (rotate_ok h k) hm) ht
    | cap k =>
      simp only [build, Option.bind_eq_some_iff] at he
      obtain ⟨mid,hm,ht⟩ := he
      exact ih (cap_ok (rotate_ok h k) hm) ht

/- Reachability and an independently checked finite component certificate. -/
private theorem chainEnd {e m i j} (h : Chain e m i j) : m.testBit j = true := by
  cases h with
  | start h => exact h
  | step _ _ h => exact h

private theorem chainJoin {e m i j k} (a : Chain e m i j) (b : Chain e m j k) :
    Chain e m i k := by
  induction b with
  | start _ => exact a
  | step _ edge mem ih => exact ih.step edge mem

private theorem chainRev {e m i j} (a : Chain e m i j) : Chain e m j i := by
  induction a with
  | start h => exact .start h
  | step p edge mem ih =>
    exact chainJoin ((Chain.start mem).step (Or.symm edge) (chainEnd p)) ih

private def touch : Edges → Nat → Nat
  | [], _ => 0
  | (a,b) :: es, s =>
    (if s.testBit a then 2^b else 0) |||
    (if s.testBit b then 2^a else 0) ||| touch es s

private theorem touch_iff {e : Edges} {s v : Nat} :
    (touch e s).testBit v = true ↔ ∃ u, s.testBit u = true ∧ Adj e u v := by
  induction e with
  | nil => simp [touch, Adj]
  | cons edge es ih =>
    obtain ⟨a,b⟩ := edge
    simp only [touch, Nat.testBit_or, Bool.or_eq_true, ih, Adj, List.mem_cons,
      Prod.mk.injEq]
    have aux (x y : Nat) :
        (if s.testBit x then 2^y else 0 : Nat).testBit v = true ↔
          s.testBit x = true ∧ v = y := by
      cases hn : s.testBit x <;> simp [Nat.testBit_two_pow, eq_comm]
    rw [aux, aux]
    grind

private def grow (nb : Nat → Nat) (m : Nat) : Nat → Nat → Nat
  | 0, s => s
  | n+1, s =>
    let t := s ||| (nb s &&& m)
    if t == s then s else grow nb m n t

private theorem grow_sound {e : Edges} {m u n s : Nat}
    (h : ∀ v, s.testBit v = true → Chain e m u v) :
    ∀ v, (grow (touch e) m n s).testBit v = true → Chain e m u v := by
  induction n generalizing s with
  | zero => exact h
  | succ n ih =>
    simp only [grow]
    split
    · exact h
    · apply ih
      intro v hv
      simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_and, Bool.and_eq_true] at hv
      rcases hv with hv | ⟨ht,hm⟩
      · exact h _ hv
      obtain ⟨w,hw,ha⟩ := touch_iff.mp ht
      exact (h w hw).step ha hm

private def pieceOK (nb : Nat → Nat) (m s : Nat) : Bool :=
  m.testBit s.log2 && s.testBit s.log2 &&
  (grow nb m 68 (2^s.log2) == s) && ((s ||| (nb s &&& m)) == s)

private theorem piece_ok {e m s} (h : pieceOK (touch e) m s = true) : Component e m s := by
  simp only [pieceOK, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hm,hs⟩,hg⟩,hc⟩ := h
  refine ⟨s.log2,hm,fun v => ⟨?_,?_⟩⟩
  · intro hv
    rw [← hg] at hv
    refine grow_sound (fun w hw => ?_) v hv
    rw [Nat.testBit_two_pow, decide_eq_true_eq] at hw
    rw [← hw]
    exact .start hm
  · intro hp
    induction hp with
    | start _ => exact hs
    | step p edge mem ih =>
      rw [← hc, Nat.testBit_or, Bool.or_eq_true]
      exact .inr (by rw [Nat.testBit_and, Bool.and_eq_true]
                     exact ⟨touch_iff.mpr ⟨_,ih,edge⟩, mem⟩)

private def cover : List Nat → Nat
  | [] => 0
  | s :: t => s ||| cover t

private theorem cover_iff {l : List Nat} {i : Nat} :
    (cover l).testBit i = true ↔ ∃ s ∈ l, s.testBit i = true := by
  induction l with
  | nil => simp [cover]
  | cons s t ih => simp [cover, ih]

private def partsOK (nb : Nat → Nat) (m : Nat) (l : List Nat) : Bool :=
  (cover l == m) && l.all (pieceOK nb m)

private theorem parts_iff {e m l} (h : partsOK (touch e) m l = true) (s : Nat) :
    s ∈ l ↔ Component e m s := by
  simp only [partsOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  constructor
  · exact fun hs => piece_ok (h.2 s hs)
  · rintro ⟨u,hu,hc⟩
    have hm : (cover l).testBit u = true := h.1.symm ▸ hu
    obtain ⟨t,ht,htu⟩ := cover_iff.mp hm
    obtain ⟨w,_,hw⟩ := piece_ok (h.2 t ht)
    have wu := (hw u).mp htu
    have eq : s = t := by
      apply Nat.eq_of_testBit_eq
      intro v
      rw [Bool.eq_iff_iff, hc, hw]
      exact ⟨chainJoin wu, chainJoin (chainRev wu)⟩
    exact eq.symm ▸ ht

private def independent (e : Edges) (s : Nat) := (touch e s &&& s) == 0

private theorem independent_ok {e s} (h : independent e s = true) :
    ∀ i j, Adj e i j → s.testBit i = true → s.testBit j = false := by
  intro i j ha hi
  have eq := beq_iff_eq.mp h
  have hj := (touch_iff (e := e) (s := s) (v := j)).mpr ⟨i, hi, ha⟩
  have hk := congrArg (fun z : Nat => z.testBit j) eq
  simpa only [Nat.testBit_and, hj, Bool.true_and, Nat.zero_testBit] using hk


/- Choosing an unordered pair gives an involution on any fixed component. -/
private theorem xor_union {a b s : Nat} (dis : a &&& b = 0)
    (sub : ∀ i, s.testBit i = true → (a ||| b).testBit i = true) :
    (a ^^^ s) ||| (b ^^^ s) = a ||| b := by
  apply Nat.eq_of_testBit_eq
  intro i
  have no := congrArg (fun x : Nat => x.testBit i) dis
  have yes := sub i
  simp only [Nat.testBit_and,Nat.zero_testBit] at no
  simp only [Nat.testBit_or] at yes
  simp only [Nat.testBit_or,Nat.testBit_xor]
  cases ha : a.testBit i <;> cases hb : b.testBit i <;> cases hs : s.testBit i <;>
    simp_all

private theorem swap_both {G : Disk} {f : Coloring} {p : Pair} {s : Nat}
    (h : Proper G f) (hc : Component G.edges (both f p) s) :
    both (swap f s p) p = both f p := by
  obtain ⟨_,hab,hac,had,hbc,hbd,hcd,_⟩ := h
  obtain ⟨_,_,hw⟩ := hc
  have hsub (i : Nat) (hs : s.testBit i = true) :
      (both f p).testBit i = true := chainEnd ((hw i).mp hs)
  cases p with
  | ab => exact xor_union hab hsub
  | ac => exact xor_union hac hsub
  | ad => exact xor_union had hsub
  | bc => exact xor_union hbc hsub
  | bd => exact xor_union hbd hsub
  | cd => exact xor_union hcd hsub

/-- Every edge in the move relation can be traversed in either direction. -/
theorem move_symmetric {G : Disk} {f g : Coloring} (h : Move G f g) : Move G g f := by
  obtain ⟨hf,hg,p,s,hc,rfl⟩ := h
  refine ⟨hg,hf,p,s,?_,?_⟩
  · rw [swap_both hf hc]
    exact hc
  · cases p <;> simp [swap,Nat.xor_assoc]


/- Finite data. Every row of every lookup used in the proof is checked.
   Each packed table has index zero in its least significant field. -/
private def shell : List Op := [
    .add 0 43, .add 1 45, .add 1 47, .add 1 56, .add 1 65, .add 1 2, .add 0 64,
    .add 1 63, .add 1 1, .add 1 66, .add 1 67, .add 12 59, .add 1 54, .add 1 42,
    .add 1 37, .add 1 36, .add 1 9, .add 0 34, .add 1 5, .add 1 10, .add 1 14,
    .add 0 15, .add 1 13, .add 0 12, .add 1 7, .add 0 6, .add 1 18, .add 1 24,
    .add 0 22, .add 1 26, .add 1 31, .add 0 29, .add 1 40, .add 1 44, .add 0 46,
    .add 0 48, .add 1 49, .add 0 50, .add 1 51, .add 0 52, .add 1 55, .add 1 57,
    .add 1 58, .add 0 60, .add 1 61, .add 0 62, .add 46 53, .add 47 41, .add 0 39,
    .add 1 38, .add 0 28, .add 1 35, .add 0 33, .add 0 16, .add 0 23, .add 1 19,
    .add 1 17, .add 0 20, .add 60 21, .add 0 25, .add 0 27, .add 55 11, .add 47 30,
    .add 0 8, .add 0 0, .cap 42, .cap 0, .cap 0, .cap 57, .cap 60,
    .cap 60, .cap 0, .cap 0, .cap 59, .cap 0, .cap 57, .cap 0,
    .cap 0, .cap 54, .cap 0, .cap 52, .cap 0, .cap 48, .cap 49,
    .cap 48, .cap 0, .cap 0, .cap 0, .cap 44, .cap 0, .cap 42,
    .cap 41, .cap 0, .cap 39, .cap 0, .cap 0, .cap 36, .cap 0,
    .cap 0, .cap 33, .cap 0, .cap 0, .cap 30, .cap 29, .cap 0,
    .cap 27, .cap 26, .cap 0, .cap 0, .cap 23, .cap 0, .cap 0,
    .cap 20, .cap 0, .cap 18, .cap 0, .cap 16, .cap 0, .cap 14,
    .cap 0, .cap 12, .cap 0, .cap 0, .cap 0, .cap 8, .cap 0,
    .cap 0, .cap 0]

private def initial : Disk := ⟨[32,3,4],vertices [32,3,4],[(32,3),(3,4),(4,32)]⟩

/-- The resulting 68-vertex disk, with its ordered outer face. -/
def graph : Disk := ⟨[0,67,2,3,4], 2^68 - 1,
  [
    (0,67), (0,66), (0,1), (0,9), (8,9), (8,14), (8,13), (8,7), (30,7), (30,24),
    (32,24), (32,31), (43,31), (43,44), (45,44), (45,46), (47,46), (47,49), (47,51), (56,51),
    (56,58), (56,61), (65,61), (64,61), (64,62), (63,62), (59,62), (59,60), (59,57), (54,57),
    (54,55), (54,53), (42,53), (42,41), (42,38), (37,38), (37,35), (36,35), (34,35), (34,33),
    (5,33), (5,16), (5,6), (5,11), (10,11), (15,11), (6,16), (6,17), (18,17), (18,20),
    (22,20), (22,21), (22,25), (26,25), (26,27), (29,27), (29,28), (29,39), (28,27), (21,20),
    (41,53), (41,52), (41,50), (4,0), (0,8), (4,8), (8,30), (4,30), (30,32), (12,11),
    (11,6), (23,27), (27,25), (23,25), (25,21), (23,21), (21,19), (19,20), (20,17), (19,17),
    (17,16), (23,19), (19,16), (28,23), (23,16), (28,16), (16,33), (28,33), (33,35), (28,35),
    (35,38), (39,28), (28,38), (39,38), (38,41), (40,39), (39,41), (40,41), (41,48), (52,53),
    (53,55), (60,62), (62,61), (60,61), (61,58), (57,60), (60,58), (57,58), (58,51), (55,57),
    (57,51), (52,55), (55,51), (50,52), (52,51), (50,51), (51,49), (48,50), (50,49), (48,49),
    (49,46), (40,48), (48,46), (40,46), (46,44), (40,44), (44,31), (29,40), (40,31), (26,29),
    (29,31), (26,31), (31,24), (22,26), (26,24), (18,22), (22,24), (18,24), (24,7), (6,18),
    (18,7), (12,6), (6,7), (12,7), (7,13), (15,12), (12,13), (15,13), (13,14), (10,15),
    (15,14), (10,14), (14,9), (5,10), (10,9), (34,5), (5,9), (36,34), (34,9), (36,9),
    (9,1), (37,36), (36,1), (42,37), (37,1), (54,42), (42,1), (59,54), (54,1), (63,59),
    (59,1), (66,67), (67,2), (1,66), (66,2), (63,1), (1,2), (64,63), (63,2), (65,64),
    (64,2), (65,2), (2,3), (56,65), (65,3), (47,56), (56,3), (45,47), (47,3), (43,45),
    (45,3), (32,43), (43,3), (32,3), (3,4), (4,32)]⟩

private theorem construction : build shell initial = some graph := by decide +kernel

theorem graph_triangulated : Triangulated graph :=
  build_ok (.triangle 32 3 4 (by decide) (by decide) (by decide)) construction

private def pick (width table i : Nat) : Nat := (table >>> (width*i)) &&& (2^width-1)

private def matrix : List (Nat × Nat) := [
    (0,221360928884514620178), (1,83604828086710829573), (2,285924533142498050058), (3,36965730463705464852),
    (4,5368709385), (5,25769872960), (6,465056), (7,1090793792),
    (8,1073767057), (9,85899363619), (10,51744), (11,37984),
    (12,43200), (13,53632), (14,42752), (15,31744),
    (16,8867414112), (17,1900608), (18,22151360), (19,11730944),
    (20,7208960), (21,47710208), (22,120848384), (23,438894592),
    (24,7587758208), (25,216006656), (26,2873098240), (27,914358272),
    (28,868262936576), (29,1651884687360), (30,4311744912), (31,27492706418688),
    (32,8799331024920), (33,51808108576), (34,111669150240), (35,507074576384),
    (36,188978561538), (37,4776003633154), (38,7318892707840), (39,3574218096640),
    (40,372187370356736), (41,14924495957524480), (42,27024209104338946), (43,52783000584200),
    (44,115450868400128), (45,237494511599624), (46,1039038488248320), (47,74977896921301000),
    (48,1762517139324928), (49,3870280929771520), (50,7602023394443264), (51,546765142260449280),
    (52,48415895017488384), (53,58553392225583104), (54,765616334699495426), (55,177892185281134592),
    (56,39489954070086549512), (57,2073907628404113408), (58,3677189095748009984), (59,15150109146474348546),
    (60,7926335344172072960), (61,61465127714352529408), (62,31705341376688291840), (63,23634890844440363014),
    (64,53034389211914960900), (65,20824644676961173516), (66,147573952589676412935), (67,73786976294838206469)]
private def tag : Nat → Nat := pick 3 0x6db6db6db6db6db6db6c06c001b6c06c001b01b6c00006db01b01b2496db2492492492492496db6db6db6db6db24924925b6c92492492492492496db6db6db6db6db2492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492496c924964924924924920964924924861b0090c90db0c92492496db2592492492492d80c30036d86492492492c96d92492486c90c360000061801b6c96c364b04b61b6c00d861b2586db0000006c00c001801b25b6d92d80000d861b2586d92d800000361b0000d800001b0006c0000
private def single : Nat → Nat := pick 68 0xa9029202090488250a9029202090482250a1029200490488142a1029200490488052a1029200490484052a1029200490480542909844c8809225030903120904140c5012903120904140c4812903021205221148828a202122062052a088288444880922812882884448809221128822120104140c810a822120104140c090a8220212046205480a8220212046205280a6902920209048825069029202090482250509844c88092250304a202122062052a084288444880922812842884448809221128290292052c0c0244129029202090488250290292020904822502102920049048814221029200490480542109844c8809225030109844489049080a1109844489049040a1103021205221148820a2120152448428090a2120152448424090a202122062052a080445089524484240504450895244841405044508952092250140445089520922150404450895209221414044508920140c8214044508920140c121404450815304908085044508153049004850444092212211828404440922122110a8402884448844848029028844488448420290288444880922812802884448809221128
private def singleIndex (s : Nat) := pick 7 0x111f12006800c0800800000002c0000000000000000000520000000000000000000003c0006000000180000000000000000000000000000000000010000000000e008c0000000e800000000000000000000000001600000000000000002a84000000038000000000000ba7000000000000190000000000000000000130000000007808000000000000000004800000000005a000004000a000000180004400000a8000000159c00000000000dae0000d005e00018000000000c40000000505000000b004002400000004c0000000000250000028 (s % 245)
private def joint : Nat → Nat := pick 68 0xf932b3225b259cad2f932b3225b2596ad2f19ad6c8c996ad172f19ad6c8c996a5572eb8ad64a8996aa378eb8ad64a8996a9378eb22b3224f24dab4aeb22b3224f24daa5aeb22b3224f24d6a5aeb22b3224f24d2f4adab865ea86b277a38d2b964d8c1d2ed13ad2b964d8c1d2e593ad2b86568d2b33c9aad2b86568d2b3359aab933b2956d4cc7453b933b2956d4cc6c53b932b3257e2d16cc3b932b3225b259cad2b932b3225b2596ad2b19ad6c8c996ad172b19ad6c8c996a5572b19ad648d94d8c1e3b19ad648d94d8c0f3b19ad648d94d885e3ad479a972d4cca655ad479a972d4cc3655ab23b2156d4cca54bab23b2156d4cc2d4bab22b3224f24dab4aab22b3224f24d2f4aa5479a956996a9556a5479a956996a5556a5479a15794d885c7a5469b225b2598bc6a5469b225b25987c694dd4cddb0db2d0b594dd4cddb0db254b5947529b5766956c87947529b5766955c87947529b572b335d86947529b25361dca96947529b25361d5a9692b86568d6695c8ab92b86568d669568ab92b86568d2b33c9aa92b86568d2b3359aa8e65293736695aa8d8e652937366952e8d86cd4cdda4da6952d86cd4cdda4da6352d866529b566b275d0e866529b566b273d0e866529325361d8b8e799ad6cdac9e27471799ad64a994d8c2f1799ad64a994d8a2f17932b3225b259cad27932b3225b2596ad2719ad6c8c996ad172719ad6c8c996a55726d479a972d4cca6556d479a972d4cc36556d479a972996a97546d479a972996a37546b8ad64dac9e2a5696b8ad64dac9e235696b8ad64a8d4cca2796b8ad64a8996aa3786b8ad64a8996a93786b22b3224f24dab4a6b22b3224f24d2f4a5ab964dda4da678395ab964dda4da674395ab865ea86b277a385ab8656a96695aaa95ab8656a966956aa954dd4cddb0db2d0b554dd4cddb0db254b554dc4dea92b33d2b454dc4dea92b335ab452b86568d2b33c9aa52b86568d2b3359aa4e6529b726b277a1c4e6529b726b273f0c4e6529b726b273e1c4e65293736695aa8d4e652937366952e8d46cd4cdda4da6952d46cd4cdda4da6352d46cd4cda81d2e933c46cc4d6a92b3393ac46cc4d6a92b338bac2d479a972d4cca6552d479a972d4cc36552d469b273e2d1a6c52d469b273e2d12ec525479a15794d885c714dd4cddb0db2d0b514dd4cddb0db295a514dd4cddb0db255a514dd4cddb0db254b5147529b5766956c87147529b5766955c870e65293736695aa8d0e652937366952e8d06cd4cdda4da6952d06cd4cdda4da6352d
private def jointIndex (s : Nat) := pick 7 0x1a4000000010000000000000000000000000000000000066010a31c00000000000a80000000000000000000000000000000000000000000b601a800001c800068000012438000000000000000000000000000000165a0000000800090f8000004000000000000000000011e1010470001a0000000000081390008800580aa0000000000000000000000000000000000000a0f0064000000000000000000000000017c067000048000c40000001e000000000940000000000000000000000000000006ac000000000e001700f8000010c000000000000000110000000000000001ac0000000980a1340000000000000000000000000000000000170000c0000000000001940008a00000a60000000000180000026000030000000000001d8000f400000000000000000000000000000000000f1b0160000000000000000000000000b400000000000000014000001680a80198000000007f780000000000000000000000000000021000000000bc0000001d00018800008006000000000000000000000000002900b95c000000000000000000000000000000000000160180027012ceab000000000001800175500152000000000000000000018c000013238001a800000dc90000000000000000000000000000000191100000288000c800000d8010000000000000000000000000000000000000000000015800000000009e954800a000000000000 (s % 608)

private def pieces (m : Nat) : List Nat :=
  let t := pick 68 0x2b8ad64a8996aa3782b8ad64a8996a9378000000000000000002322b3200f24da8582322b3200f24d0858000000000000000001ab865ea86b277a381210008000000d1181210008000000411800000000000000000000000000000000000000000000000000000000000000000000000000000000000003932b3225b259cad23932b3225b2596ad2319ad6c8c996ad172319ad6c8c996a5572000000000000000000000000000000c0000000000000000000000000000000000000000000000000000002323b2100844400482323b210084440c482b22b3224f24dab4a2b22b3224f24d2f4a00000000000000110000000000000045100000000000000840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000101b01361d0090000101b01361d1890121000001401400881210000014014608812b86568d2b33c9aa12b86568d2b3359aa00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a0002b8ad64a8996aa3782b8ad64a8996a9378000000000000000000000000000000000000000000000000000000000000000000001ab865ea86b277a380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000900000000000000000000000000000000000000000000725088a611000000072508806110000000000000000000000000000000000000000000000084000000008010db2d09100000000000000000000000000000000000000008010db2109100000000000000000000000000000000000001013722681020100010137226810e010000000004da601010000000004da63101 (jointIndex m)
  if t == 0 then [m] else [t, m ^^^ t]

private def row (i : Nat) : Coloring :=
  ⟨single (pick 6 0x6db6db6db38e4b14b138e4b14b138e4b14b148d48d34d34dc3049c712c3049c730c1271c82082082038e4a54a538e4a54a538e4a54a56db61c64e3996db6db64e64ea2864ea2864ea2834da284a64a671834d99234d99234da284a6a2834d34d9927df61c61c7df61c7df61c22869a82000e71c71ca0822822822869a69aa0871c00e820820380380a28380a28380a28a02820a026db6db04d7df69a26826869a69a6db268268268268a9ca28341a2804d04d04da283417df7dfa037dfa036e910469aa9c69a8202cb72a72a72a10410469aa9c2cb2cb2cb8200a80a80a80a84d382182182182179ea5ba5b69aa5b2cb7df69aa5b14569aa5b14514591a0e80e80e82cb2cba037df5142cb8da7e27e27e27e279e79e79e6a41041041107a46a46a46ae8602cb2ee2de79e79e1046a42cb2cbbae8604d34d34d34d375d75d75d79e6a36a31456a32cb2ed89f6a31456a3145bef5145145142cb2ed89f2ed5142ed4457ac79eb2cb2c3dd75d75d75d76cb2cb1e79e79eb2cb1011011329011328618619e9dd75d9de11074f78f78fbefbefbefb8bbefbd555e79e3c440a28bb934d34dd75d76f7469de78f5965acb153debd115115115430bb5115e445befbd451430bb543071ef50c1c71dd75d9deaebaebb1e7969e755578fb2cb2c75d75d75d75d76c3e73ec79e5965ac5461861864ca186186186186aebade9dd75d9de78f5d75d75575d7befbefbd555e3ca4dd75d9de5965ac5471c71c750c1c71c7bd43071c71ddaebade9d5b1d75d9de586186186add5d75d7bd57561c71c71eb7465c7 i),
   single (pick 6 0x38e4b14b1c5238ec524b1c5238e6db6db6db71c37049273034d34d35c712c12c1c4b04b038e4a54a595295238e4a538e9528208208203997186dba2864ea28399399399a2864e6db6db7df61c7df7df34d71834d7184a64a634d34d718a284a64a634d34d7184a6a284a6a2871c71c00e82069a22822869a69a71c228228228228a28380a2800e00e00ea283808208208200a80a826869a7df04d6db6dba0926826826869a69aa096db72a04d7df7df341341a28341a28341a287df0e80e8a5ba9ca9c69aa9c2cb82069aa9c10469aa9c1041040a80a88210a82cb2cba028208218604d32cb8606a414569aa5b69a7df2cb6e96e96e914514569aa5b79e2cb2cb7df0e80e80e80e87e27e279e89f2cb89f5148da1456a379e79e6a479ebda90411a90b2cbba181d75a90412f6a41044d34dd4dd4d32cb2ee86075d2ee4d32ee4041458da8da8dab627cb2cb79e79e1456a379e2cb2ed89f51451451475d75d75d79e1c715179e151794b4b30bb5450c50546cb0546775d7afbefbefbde79d75dbe778f1c7bef7af404adebef9ef4044044ca2ee75d79dbcf4047901137534ca2ee753293286beb7869c71eb9c71c71c73c546cb2cb2cb2d2de78715155e3cc2ed51451d75db1d75d9deac71eb1c77467477673de19eb1db2c31478f1ac56cb15acc51579eb0fb0f76779d75e3d7befbef56b78f75d9de5c77575d7bd55d71861ab7a7bdd9de1864ca7467461932861ab1861c7ac71de3d6b2cb2c56b78f54c51d7677875867565ac556b155967575ef55d5d7186add186187596b15756597196 i),
   single (pick 6 0x4b1c5238e4b1c5238e6db6db6db4b1c5238e352712c1cc1c712c12c3034d34d35271cc124a538e9524a538e9528208208204a538e95264e34d39964ea2864e6dba2864e6db6dba2864e4a634d34d99261c61c4a6a2834d99261c7df61c61c7df7df4a6a28a2834d34d99271869aa0838038022869a69a71ca08a0871ca0871ca08380a28380820a28380820820a283802cb2cb2cb69aa0934134126869a69a6dba09a096dba096dba0969a341a283417dfa283417df7dfa283412cb2cb2cb69a69a10472a72aa02a0210410469a72a72a72a72a820a024d3a02820a02820a022cb2cb2cb4d34d391a69a1456e96e9a03a0314514569a6e96e96e96e96a47dfa03a037dfa037dfa032cb5146a32cb5145142cb6a36a31451046a491abef10411a91e7938214e084bb8411a91079e79eba08532d3821ba084b8212eeb8b2ee4d3bef8da1456a379e51f8947e21456a379e79e110b5f88b7e2b5f88b7e2b4b2ed514b2cb15b2c15179eb2c2edb1450bb5431115115114750c1c441e78a4c442fbeb55ebef7ab4ca186bef1af3de18611079e29375d4ca1af18611019e7af4dd76f75d2afbca4d55575ef5ecac778f7ac7a71acb0545e78c51d74544f79e18f7ac75db1d76cb2b5553147ac5ac5565961d7196556b277961ec3de75d3dead5b1432f1d43071c71c71c7ac71c71e7beb3de75dbdd3debd55d719d5e77ab1861869efac69de76b1863de75d1af18f79d76f5575d79de75d767b2b3de75db1d3de75d76c5565961dd5a779d76b1c71c71e779d7577469de74675d5dd9de75d59d1dd75d i),
   single (pick 6 0xc5238ec526db6db6dbc5238ec52c5238ec52c30c1c73049249c73048d49c73048d34d34d95295238e82082082095295238e95295238ea28a28a286db399399a286db6db39939939939999271899234da28a287df61c7df7df71899234d71899234d99271834d99271834d34da08228a28a28a08a0871ca0871c69aa0871c69a69a82000e00ea2882082000e00e00e00e0a8a02820a09268a28a28a09a096dba096db69aa096db69a69a1047df04d04da287df7df04d04d04d04d0e8a037df14572a72a1041040a80a8a9c69aa9ca9c69aa9c69aa028208602cba028202cb2cb8604d38608602cb1046e96e91451450e80e8a5b69aa5ba5b69aa5b69a104a037df2cba037df2cb2cb89f89f14551489f2cb89f1458da8da91a91a79e40441e79e78411d4d37534d34e46a468491a91a76182e74b2cb76181d2cbb8b4d3b8bb8b11079e79e79e14575451d5148da8da8da8da4047627dd2cb7627dd2cb514b4bb4b1513dd4454454451cc51452d2ed2dd75e78546cb163143de78441d76fbca4d77573c65962935cf79e5c61865de79e11075d4d32933c676fbefbefbddbee2ddb8bbca4efbdd19d18f19e75d1de3ddb1679e79e78545d75452cb2cb2c74619db4b76d2cc516746b2c58f755b077a759d5dd1c71c75c77471c750c1c75c71cc5065acb1db1679e3ec1de9d5b1779d78f293757bef56f7a775618618656f7a75de75d1861867a778f29355dbefbefbd5bc67a77a71d5b1679d78f314756b2c1acb15b1e9eb7571c71c71c756c7a7ade9d5beb1ab7a71ab56faeb7a756cac7aebaeb i)⟩

private def parent : Nat → Nat := pick 10 0xabaaeab6adab2acaa2a8a9ea7a9aa6a92a4a8ea3a8aa2a82a0a7e9fa7a9ea328aa1e83a0681a02809f27b9ee7a9ea799da759d6749d2729c6719c2709465193e4f93a4e92e4b926499224891e47916459124490e4390641902408da368ce338be2f8a22889e2789a268962588e2388a22886218822087e1f87a1e8661985e1785e1785a16856158521484e1384a12846118421083e0f83e0f83a0e8360d8360d8320c82e0b82e0b82a0a826098260982208822087f9fe7e1f87d9f67d1f47cdf37bdef7b9ee7b5ed7b1ec7a9ea7a5e97a1e879de7799e6789e277ddf779de775dd76ddb769da765d9761d875dd7759d6749d2745d1741d0721c8709c2701c06f9be6f5bd6e5b96e1b86ddb76d9b66d1b46cdb36c9b26c5b16c1b06bdaf6a9aa6a5a96a1a869da7695a5691a468da3689a2685a1681a06619864d93649926459161986605815f97e5f57d5e97a5dd775d1745cd735c9725bd6f5b96e5b56d5b16c5a96a5a5695a16859164589625856157d5f5795e5755d5695a5655955d57559565555554952541505354d5314c5254951946515455114450d4350541501404fd3f4f93e4f13c4e93a4e5394d9364d1344cd334c5314c1304b52d4ad2b489224751d4691a4651946118449124411043d0f4110440d033d4f53c8f23c4ed3b4ec3b0eb3ace739ce7398e6398e4390df37cde378de370dc36cdb368d8360d835cd735cd7358d5354d4350d434cd3344d1340d033ccf328ca2f8be2f0bc2ecbb2e8ba2d8b62d8b52d4b52d0b42ccb32c4b12c0b02b8ae2b0ab2acaa2a8aa2a4a82a0a729ca7294a5284a1280a02789e260932449121c872188620c82204811f87e1f87d1f47c1f0781e0771dc761d8741c8721c86d1b46c1b06b1a86719c6519464190631885e1745c16c5b1645815856150531445113c4f1344d1304c12c4a1284a124491244811c47118461144511444110441104310c4310c421084110441100400fc3e0f83d0f03b0ec3a0e8390e4380dc370dc350d4340d0330c8320c82f0bc2f0b82e0b42d0b42c0b02c0ac2b0ac2a0a8290a4290a4290a02709c2609826098260942408c2308c230882208421080200802007c1f07c1f0781e0781d0741c0701c0701c0701b06c1b0681a0641906419064180601705816058160541505415050140501404c1304c1304c120481204812044110400f03c0f03c0e0380e0340d0340d0340c0300c0300c0300b02c0b02c0b0280a0280a028090240801c0701c070180601806018060180501405014050100401004010040100300c0300c0300c02008020080200802004010040100401004010000000000000000000000000
private def idx (f : Coloring) : Nat :=
  let h := f.a + 13*f.b + 113*f.c + 977*f.d
  let off := pick 10 0x2000010080503c000000400801010000080100000014000080002c00000120040105403008010140000003008020000000801000000000b01c000100300400000000000002800008000080000c0000c040080400401008000000600005000000000001c02004000040001410000040040003000000030000001802000030140000c000040200000000010000000c0200400008060040b00000004010000001802000010140000005000000240003800000010000a00000024050080000000000000000401800000010280101c000000100001000030000001800018000040300400008030080001c000200203001000020140100000000000000100800000000140704400028040180d00800000000000100005000040000000400000000000000004000010040100000004010081801c00000000040003c000080000406008030080200c010080001c010000200c0300006000000000f004040000e00c01000060100400001000000000000000000000000900000008030100100c00000000040000802008000000c000030000000000000010280100800000010080000000000020100100000000000000100c000000104400008000080001800000040280200400004000000000007000000100000001000030040601c0000000018000000000c000000100000000020180b004000000000c0000000000010000200800000000040100c0000001028020080000000004000080100400000000040000006000000000400000004000000000c00000020040200000000040000f000020000000000000000000000000000000000100001000010000a000030000000004004000000000400000000000100000000000040000000 (h % 503)
  pick 10 0x2715aad42195b449ae8bef564000b2c09812d956423000000000000000000cb72c24164a4af941206b300000b8de34d400002159a191acafc490105100094a4173400a7000979d39b1570654389c0000231000aa00198a3db916daf002934d10e06da2b9c0000114000d22f244612290b5b0175c7794e208aa31e117002941be8a82d46990000015e000a000000b321b41e6e0764b13816002630020f7c4f8001a80000018000000007f000052ab0028e000360028200000000ac000002bc9cbb6b70016e91400002a1001ff0c4000019e2e8000005f0029d8612c106aa936b68dc001f40009eb48fe540ed09108436518f0e84f84c5e40c84a04b49714712a144694a599ed0000076a1e002cf5d91e26add2e4000016c00000a958c000000000000000002ea12400001870a98a4b936002ad808006f8f90006c00296262f7b6ca12203290c52002babfe9871000001d748df80a207a44b634eb5001f98f80026e7f2083d3926f1b63a7d00c5de89002f919ca6789189f9d13343e000000000000008b62af082109f2bb802c8615384a5a9240c381800a9e475c4000000074000685d94c0003f800002050015c9c9cfb4c007de09002cea9a679b5a300000000c49667600092000d70004044d28b0029848d987ddf738004a92d3505aa1d654be3d5b5bf8ba3421d1523c00000500003900000001fb0ac0062d5db99ac318e5b58c7000003fd1b548e71440096830996c1001457a1bd2c1746a8bb0554eb69315eecd9f5f32d58d160fd42d81000003a1490000048221845016c4002240a8b5ad3dca253db807800000df2f50075400000003b50200000584e100000ac083332f300026bed26069a689ab19c0fb000000380000125a142e00057001966ed9c002fd359a4000c9000008a2038d692aa6690001f3817565d9f97c44002532340b2fc1c0017d0dcb34e40054c00000000000000000000387e81882000000e65caa8309d448af012c000005cb5def2aceb928a901568a2c00b28000011d9e800a543c00000001c00023bb42c7bdabd2b6fab5592bcac2120d557cc001c95806d285e251e96782800001ab7f93b5a63077193001602460d7140093094a7a801fa0e2000077ac4001e1001f52dc0000000998048da3262045909d85f03376d5052d3a00000a20008e000000cf04910228a76ce5d000765000d0006e25a2a0026a3a400000000000000000314000000000000728006c8008e5e7001fd1cde400000000009addd4ac003b91900a46374037050c8aeb84fa5b361e0982ecaf0345bc0000000a894c446e2a5c7c000009ecd1958690000004d99000c1556f8b449700290002e172079001ec0006a000350464e960dc03cf03f0006def1afc621d1b46ea8d1aee82e28332178001630025500179002861928c3cc4c9cef4858dbb78726d90a545a7875bc0022218400195043a91f1d54860e742c51686a9a15ac5119429413d135f2bf854a8063369c27241775982674688655a559e63d88b2664f9e085b7db52fac611c2588173a640000000b262c95c7b378e34854d279890bd957a59b470553b053682e923893b92ee28e9b58908946dc921eaa92611dd06342ac0feb929586bac9d5fdeb001325aec327dc3002e500000000009240019800000002c8014fd27b8000002845f90f000ef00277002ae000009e6331fc00001643c48c000000020c3d4fa639ee000ce001a54ccae3c9589021c1c180435f0a7c008900032800000009d623019708f1c63d2ef5ea627d9cc0b1d2414a80859a550714f137 ((h % 1031 + off) % 1024)

/-- The non-full starting coloring, with colors 0,1,2,3 in that order. -/
def seed : Coloring := ⟨4922576586274799749,38057985330043684162,85460889409228712456,166706453853805629488⟩
private theorem seed_eq : row 0 = seed := by decide +kernel

private def pairs : List Pair := [.ab,.ac,.ad,.bc,.bd,.cd]

private def neighbors (f : Coloring) : List Coloring :=
  pairs.flatMap (fun p => (pieces (both f p)).map fun s => swap f s p)

private def singleCheck (s : Nat) : Bool :=
  let i := singleIndex s
  decide (i < 50) && (single i == s)

private def jointCheck (m : Nat) : Bool :=
  let i := jointIndex m
  decide (i < 108) && (joint i == m)

private def properCheck (f : Coloring) : Bool :=
  ((f.a ||| f.b ||| f.c ||| f.d) == graph.verts) &&
  (f.a &&& f.b == 0) && (f.a &&& f.c == 0) && (f.a &&& f.d == 0) &&
  (f.b &&& f.c == 0) && (f.b &&& f.d == 0) && (f.c &&& f.d == 0) &&
  (classes f).all singleCheck

private def known (f : Coloring) : Bool :=
  decide (idx f < 768) && (row (idx f) == f)

private def distinct : List Coloring → Bool
  | [] => true
  | f :: fs => !(fs.contains f) && distinct fs

private def isFull (f : Coloring) : Bool :=
  (classes f).all (fun s => (s &&& vertices graph.ring) != 0)

private def exitList (f : Coloring) : List Coloring :=
  (neighbors f).filter (fun g => !(isFull g))

/-- The labelled colorings, in the order used by the certificate. -/
def members := (List.range 768).map row


private def label (f : Coloring) : Nat := if isFull f then (exitList f).length + 1 else 0

private def rowCheck (i : Nat) : Bool :=
  let f := row i
  let ns := neighbors f
  (idx f == i) && properCheck f && pairs.all (fun p => jointCheck (both f p)) &&
    ns.all known && distinct ns &&
    ((i == 0) || (decide (parent i < i) && (neighbors (row (parent i))).contains f)) &&
    (label f == tag i)

private def count (j : Nat) : Nat :=
  ((List.range 768).filter (fun i => tag i == j)).length

private def via : List (Nat × Nat) → Nat → Nat
  | [], _ => 0
  | (i,r)::t, s => (if s.testBit i then r else 0) ||| via t s

private def fast := via matrix

private theorem via_iff {t : List (Nat × Nat)} {s j : Nat} :
    (via t s).testBit j = true ↔ ∃ p ∈ t, s.testBit p.1 = true ∧ p.2.testBit j = true := by
  induction t with
  | nil => simp [via]
  | cons p t ih =>
    obtain ⟨i,r⟩ := p
    cases h : s.testBit i <;> simp [via, h, ih]

private theorem matrix_ok :
    matrix = (List.range 68).map (fun i => (i,touch graph.edges (2^i))) := by decide +kernel

private theorem graph_bound : graph.edges.all (fun p => decide (p.1 < 68 ∧ p.2 < 68)) = true :=
  by decide +kernel

private theorem fast_eq : fast = touch graph.edges := by
  funext s
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Bool.eq_iff_iff, fast, via_iff, matrix_ok, touch_iff]
  constructor
  · rintro ⟨p,hp,hs,hj⟩
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
    refine ⟨i,hs,?_⟩
    obtain ⟨w,hw,ha⟩ := touch_iff.mp hj
    rw [Nat.testBit_two_pow, decide_eq_true_eq] at hw
    exact hw.symm ▸ ha
  · rintro ⟨i,hi,ha⟩
    have bound : i < 68 := by
      rcases ha with ha | ha
      · exact (of_decide_eq_true (List.all_eq_true.mp graph_bound _ ha)).1
      · exact (of_decide_eq_true (List.all_eq_true.mp graph_bound _ ha)).2
    exact ⟨(i,touch graph.edges (2^i)), List.mem_map.mpr ⟨i,List.mem_range.mpr bound,rfl⟩,
      hi, touch_iff.mpr ⟨i,Nat.testBit_two_pow_self,ha⟩⟩

private theorem singleCert :
    (List.range 50).all (fun i => ((fast (single i)) &&& single i) == 0) = true := by
  decide +kernel

private theorem countsCert : count 0 = 192 ∧ count 1 = 384 ∧ count 3 = 192 ∧ count 5 = 0 := by
  decide +kernel

/- Each small kernel reduction discharges one block, keeping peak memory low. -/
private def Through (p : Nat → Bool) (n : Nat) := ∀ i, i < n → p i = true

private theorem throughZero (p : Nat → Bool) : Through p 0 := fun _ h => (Nat.not_lt_zero _ h).elim

private theorem extendThrough {p : Nat → Bool} {b k : Nat} (prev : Through p b)
    (next : (List.range k).all (fun j => p (b+j)) = true) : Through p (b+k) := by
  intro i hi
  by_cases h : i < b
  · exact prev i h
  have t := List.all_eq_true.mp next (i-b) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le (Nat.le_of_not_gt h)] using t

private def jointTest (i : Nat) := partsOK fast (joint i) (pieces (joint i))
private theorem joint6 : Through jointTest 6 :=
  extendThrough (b := 0) (k := 6) (throughZero _) (by decide +kernel)
private theorem joint12 : Through jointTest 12 :=
  extendThrough (b := 6) (k := 6) joint6 (by decide +kernel)
private theorem joint18 : Through jointTest 18 :=
  extendThrough (b := 12) (k := 6) joint12 (by decide +kernel)
private theorem joint24 : Through jointTest 24 :=
  extendThrough (b := 18) (k := 6) joint18 (by decide +kernel)
private theorem joint30 : Through jointTest 30 :=
  extendThrough (b := 24) (k := 6) joint24 (by decide +kernel)
private theorem joint36 : Through jointTest 36 :=
  extendThrough (b := 30) (k := 6) joint30 (by decide +kernel)
private theorem joint42 : Through jointTest 42 :=
  extendThrough (b := 36) (k := 6) joint36 (by decide +kernel)
private theorem joint48 : Through jointTest 48 :=
  extendThrough (b := 42) (k := 6) joint42 (by decide +kernel)
private theorem joint54 : Through jointTest 54 :=
  extendThrough (b := 48) (k := 6) joint48 (by decide +kernel)
private theorem joint60 : Through jointTest 60 :=
  extendThrough (b := 54) (k := 6) joint54 (by decide +kernel)
private theorem joint66 : Through jointTest 66 :=
  extendThrough (b := 60) (k := 6) joint60 (by decide +kernel)
private theorem joint72 : Through jointTest 72 :=
  extendThrough (b := 66) (k := 6) joint66 (by decide +kernel)
private theorem joint78 : Through jointTest 78 :=
  extendThrough (b := 72) (k := 6) joint72 (by decide +kernel)
private theorem joint84 : Through jointTest 84 :=
  extendThrough (b := 78) (k := 6) joint78 (by decide +kernel)
private theorem joint90 : Through jointTest 90 :=
  extendThrough (b := 84) (k := 6) joint84 (by decide +kernel)
private theorem joint96 : Through jointTest 96 :=
  extendThrough (b := 90) (k := 6) joint90 (by decide +kernel)
private theorem joint102 : Through jointTest 102 :=
  extendThrough (b := 96) (k := 6) joint96 (by decide +kernel)
private theorem joint108 : Through jointTest 108 :=
  extendThrough (b := 102) (k := 6) joint102 (by decide +kernel)
private def entryTest (i : Nat) := rowCheck i
private theorem entry24 : Through entryTest 24 :=
  extendThrough (b := 0) (k := 24) (throughZero _) (by decide +kernel)
private theorem entry48 : Through entryTest 48 :=
  extendThrough (b := 24) (k := 24) entry24 (by decide +kernel)
private theorem entry72 : Through entryTest 72 :=
  extendThrough (b := 48) (k := 24) entry48 (by decide +kernel)
private theorem entry96 : Through entryTest 96 :=
  extendThrough (b := 72) (k := 24) entry72 (by decide +kernel)
private theorem entry120 : Through entryTest 120 :=
  extendThrough (b := 96) (k := 24) entry96 (by decide +kernel)
private theorem entry144 : Through entryTest 144 :=
  extendThrough (b := 120) (k := 24) entry120 (by decide +kernel)
private theorem entry168 : Through entryTest 168 :=
  extendThrough (b := 144) (k := 24) entry144 (by decide +kernel)
private theorem entry192 : Through entryTest 192 :=
  extendThrough (b := 168) (k := 24) entry168 (by decide +kernel)
private theorem entry216 : Through entryTest 216 :=
  extendThrough (b := 192) (k := 24) entry192 (by decide +kernel)
private theorem entry240 : Through entryTest 240 :=
  extendThrough (b := 216) (k := 24) entry216 (by decide +kernel)
private theorem entry264 : Through entryTest 264 :=
  extendThrough (b := 240) (k := 24) entry240 (by decide +kernel)
private theorem entry288 : Through entryTest 288 :=
  extendThrough (b := 264) (k := 24) entry264 (by decide +kernel)
private theorem entry312 : Through entryTest 312 :=
  extendThrough (b := 288) (k := 24) entry288 (by decide +kernel)
private theorem entry336 : Through entryTest 336 :=
  extendThrough (b := 312) (k := 24) entry312 (by decide +kernel)
private theorem entry360 : Through entryTest 360 :=
  extendThrough (b := 336) (k := 24) entry336 (by decide +kernel)
private theorem entry384 : Through entryTest 384 :=
  extendThrough (b := 360) (k := 24) entry360 (by decide +kernel)
private theorem entry408 : Through entryTest 408 :=
  extendThrough (b := 384) (k := 24) entry384 (by decide +kernel)
private theorem entry432 : Through entryTest 432 :=
  extendThrough (b := 408) (k := 24) entry408 (by decide +kernel)
private theorem entry456 : Through entryTest 456 :=
  extendThrough (b := 432) (k := 24) entry432 (by decide +kernel)
private theorem entry480 : Through entryTest 480 :=
  extendThrough (b := 456) (k := 24) entry456 (by decide +kernel)
private theorem entry504 : Through entryTest 504 :=
  extendThrough (b := 480) (k := 24) entry480 (by decide +kernel)
private theorem entry528 : Through entryTest 528 :=
  extendThrough (b := 504) (k := 24) entry504 (by decide +kernel)
private theorem entry552 : Through entryTest 552 :=
  extendThrough (b := 528) (k := 24) entry528 (by decide +kernel)
private theorem entry576 : Through entryTest 576 :=
  extendThrough (b := 552) (k := 24) entry552 (by decide +kernel)
private theorem entry600 : Through entryTest 600 :=
  extendThrough (b := 576) (k := 24) entry576 (by decide +kernel)
private theorem entry624 : Through entryTest 624 :=
  extendThrough (b := 600) (k := 24) entry600 (by decide +kernel)
private theorem entry648 : Through entryTest 648 :=
  extendThrough (b := 624) (k := 24) entry624 (by decide +kernel)
private theorem entry672 : Through entryTest 672 :=
  extendThrough (b := 648) (k := 24) entry648 (by decide +kernel)
private theorem entry696 : Through entryTest 696 :=
  extendThrough (b := 672) (k := 24) entry672 (by decide +kernel)
private theorem entry720 : Through entryTest 720 :=
  extendThrough (b := 696) (k := 24) entry696 (by decide +kernel)
private theorem entry744 : Through entryTest 744 :=
  extendThrough (b := 720) (k := 24) entry720 (by decide +kernel)
private theorem entry768 : Through entryTest 768 :=
  extendThrough (b := 744) (k := 24) entry744 (by decide +kernel)

/- Transfer from the checked tables to the path and class definitions. -/

private theorem checkSingle {s} (h : singleCheck s = true) :
    ∀ i j, Adj graph.edges i j → s.testBit i = true → s.testBit j = false := by
  simp only [singleCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  have t := List.all_eq_true.mp singleCert _ (List.mem_range.mpr h.1)
  rw [fast_eq,h.2] at t
  exact independent_ok t

private theorem checkJoint {m} (h : jointCheck m = true) (s : Nat) :
    s ∈ pieces m ↔ Component graph.edges m s := by
  simp only [jointCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  have t : partsOK fast (joint (jointIndex m)) (pieces (joint (jointIndex m))) = true :=
    joint108 _ h.1
  rw [fast_eq,h.2] at t
  exact parts_iff t s

private theorem checkProper {f} (h : properCheck f = true) : Proper graph f := by
  simp only [properCheck, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,he⟩,hf⟩,hg⟩,hh⟩ := h
  exact ⟨ha,hb,hc,hd,he,hf,hg,fun _ hs => checkSingle (hh _ hs)⟩

private theorem checkDistinct {l} (h : distinct l = true) : l.Nodup := by
  induction l with
  | nil => exact .nil
  | cons a t ih =>
    simp only [distinct, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine .cons (fun hm => ?_) (ih h.2)
    exact Bool.false_ne_true (h.1.symm.trans (List.contains_iff_mem.mpr hm))

private theorem memPairs (p : Pair) : p ∈ pairs := by cases p <;> simp [pairs]

private structure Checked (i : Nat) : Prop where
  inverse : idx (row i) = i
  proper : Proper graph (row i)
  correct : ∀ p s, s ∈ pieces (both (row i) p) ↔ Component graph.edges (both (row i) p) s
  closed : ∀ g ∈ neighbors (row i), idx g < 768 ∧ row (idx g) = g
  unique : (neighbors (row i)).Nodup
  back : i = 0 ∨ (parent i < i ∧ row i ∈ neighbors (row (parent i)))
  bucket : label (row i) = tag i

private theorem checked {i : Nat} (hi : i < 768) : Checked i := by
  have h : rowCheck i = true := entry768 i hi
  simp only [rowCheck, known, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true,
    decide_eq_true_eq, List.contains_iff_mem] at h
  obtain ⟨⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,he⟩,hf⟩,hg⟩ := h
  exact ⟨ha,checkProper hb,fun p => checkJoint (hc p (memPairs p)),hd,checkDistinct he,hf,hg⟩

private theorem all_moves {i : Nat} (hi : i < 768) (g : Coloring) :
    g ∈ neighbors (row i) ↔ Move graph (row i) g := by
  have h := checked hi
  constructor
  · intro hg
    obtain ⟨hj,hgj⟩ := h.closed g hg
    have pg := (checked hj).proper
    rw [hgj] at pg
    refine ⟨h.proper,pg,?_⟩
    obtain ⟨p,_,hp⟩ := List.mem_flatMap.mp hg
    obtain ⟨s,hs,he⟩ := List.mem_map.mp hp
    exact ⟨p,s,(h.correct p s).mp hs,he.symm⟩
  · rintro ⟨_,_,p,s,hc,he⟩
    exact List.mem_flatMap.mpr ⟨p,memPairs p,List.mem_map.mpr ⟨s,(h.correct p s).mpr hc,he.symm⟩⟩

private theorem reaches (i : Nat) (hi : i < 768) :
    Relation.ReflTransGen (Move graph) seed (row i) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rcases (checked hi).back with hi0 | ⟨hlt,he⟩
    · rw [hi0,seed_eq]
    · have hp := Nat.lt_trans hlt hi
      exact (ih _ hlt hp).tail ((all_moves hp _).mp he)

private theorem in_class (f : Coloring) :
    f ∈ kempeClass graph seed ↔ ∃ i, i < 768 ∧ row i = f := by
  constructor
  · intro hf
    change Relation.ReflTransGen (Move graph) seed f at hf
    induction hf with
    | refl => exact ⟨0,by decide,seed_eq⟩
    | @tail g f _ step ih =>
      obtain ⟨i,hi,rfl⟩ := ih
      exact ⟨idx f,(checked hi).closed f ((all_moves hi _).mpr step)⟩
  · rintro ⟨i,hi,rfl⟩
    exact reaches i hi

private theorem row_inj (i : Nat) (hi : i < 768) (j : Nat) (hj : j < 768)
    (h : row i = row j) : i = j := by
  exact (checked hi).inverse.symm.trans ((congrArg idx h).trans (checked hj).inverse)

/-- Every listed coloring occurs precisely once. A coloring belongs to the list
if and only if it is reachable by Kempe exchanges from the stated seed. -/
theorem class_enumeration : members.Nodup ∧
    ∀ f, f ∈ kempeClass graph seed ↔ f ∈ members := by
  constructor
  · apply List.nodup_range.map_on
    intro i hi j hj
    exact row_inj i (List.mem_range.mp hi) j (List.mem_range.mp hj)
  · intro f
    simp only [in_class, members, List.mem_map, List.mem_range]

/-- For members of this class, the six pairs and all of their components
produce the following list of neighbors. -/
def certifiedNeighbors (f : Coloring) : List Coloring := neighbors f

/-- Every component exchange is counted, each gives a distinct proper neighbor,
and the entire list stays in the indicated Kempe class. -/
theorem all_exchanges {f : Coloring} (hf : f ∈ kempeClass graph seed) :
    (certifiedNeighbors f).Nodup ∧
    ∀ g, (g ∈ certifiedNeighbors f ↔ Exchange graph.edges f g) ∧
      (g ∈ certifiedNeighbors f ↔ Move graph f g) ∧
      (g ∈ certifiedNeighbors f → g ∈ kempeClass graph seed) := by
  obtain ⟨i,hi,rfl⟩ := (in_class f).mp hf
  refine ⟨(checked hi).unique, fun g => ⟨⟨?_,?_⟩,all_moves hi g,?_⟩⟩
  · exact fun hg => ((all_moves hi g).mp hg).2.2
  · rintro ⟨p,s,hs,he⟩
    exact List.mem_flatMap.mpr ⟨p,memPairs p,List.mem_map.mpr
      ⟨s,((checked hi).correct p s).mpr hs,he.symm⟩⟩
  · exact fun hg => (in_class g).mpr ⟨idx g,(checked hi).closed g hg⟩

private theorem card_list {l : List Coloring} {S : Set Coloring} (h : l.Nodup)
    (he : ∀ x, x ∈ S ↔ x ∈ l) : S.ncard = l.length := by
  have ht : S = ↑l.toFinset := by
    ext x
    rw [he]
    exact List.mem_toFinset.symm
  rw [ht,Set.ncard_coe_finset,List.toFinset_card_of_nodup h]

private theorem full_iff (f : Coloring) : isFull f = true ↔ Full graph f := by
  simp [isFull, Full]

private theorem exit_count {i : Nat} (hi : i < 768) :
    (exits graph (row i)).ncard = (exitList (row i)).length := by
  apply card_list ((checked hi).unique.filter _)
  intro g
  simp [exits, all_moves hi, ← full_iff]

private theorem bucket_count (P : Coloring → Prop) (j : Nat)
    (hp : ∀ i, i < 768 → (P (row i) ↔ label (row i) = j)) :
    {f ∈ kempeClass graph seed | P f}.ncard = count j := by
  let l := (List.range 768).filter (fun i => tag i == j)
  have hn : (l.map row).Nodup := by
    refine List.Nodup.map_on ?_ (List.nodup_range.filter _)
    intro a ha b hb
    exact row_inj a (List.mem_range.mp (List.mem_filter.mp ha).1)
      b (List.mem_range.mp (List.mem_filter.mp hb).1)
  have he : ∀ f, f ∈ {f ∈ kempeClass graph seed | P f} ↔ f ∈ l.map row := by
    intro f
    simp only [Set.mem_ofPred_eq, in_class, List.mem_map, l, List.mem_filter, List.mem_range,
      beq_iff_eq]
    constructor
    · rintro ⟨⟨i,hi,rfl⟩,ht⟩
      exact ⟨i,⟨hi,(checked hi).bucket.symm.trans ((hp i hi).mp ht)⟩,rfl⟩
    · rintro ⟨i,⟨hi,ht⟩,rfl⟩
      exact ⟨⟨i,hi,rfl⟩,(hp i hi).mpr ((checked hi).bucket.trans ht)⟩
  rw [card_list hn he, List.length_map]
  rfl

private theorem F_eq (j : Nat) : F graph (kempeClass graph seed) j = count (j+1) := by
  apply bucket_count
  intro i hi
  rw [← full_iff, exit_count hi]
  unfold label
  split <;> simp_all

/-- The exhibited seed is proper and is itself a witness of non-persistence. -/
theorem seed_properties : Proper graph seed ∧ ¬Full graph seed := by
  have h := (checked (i := 0) (by decide)).proper
  rw [seed_eq] at h
  refine ⟨h,?_⟩
  rw [← full_iff]
  decide +kernel

theorem exact_counts :
    (kempeClass graph seed).ncard = 768 ∧
    {f ∈ kempeClass graph seed | ¬ Full graph f}.ncard = 192 ∧
    F graph (kempeClass graph seed) 0 = 384 ∧
    F graph (kempeClass graph seed) 2 = 192 ∧
    F graph (kempeClass graph seed) 4 = 0 := by
  obtain ⟨hn,he⟩ := class_enumeration
  obtain ⟨h0,h1,h3,h5⟩ := countsCert
  refine ⟨?_,?_,(F_eq 0).trans h1,(F_eq 2).trans h3,(F_eq 4).trans h5⟩
  · rw [card_list hn he, members, List.length_map, List.length_range]
  · refine (bucket_count (fun f => ¬ Full graph f) 0 ?_).trans h0
    intro i _
    simp only [← full_iff, label]
    split <;> simp_all

/-- Ueno's CHARGE inequality fails on the whole non-persistent class. -/
theorem counterexample : ¬ Charge := by
  intro hc
  have bad := hc graph seed graph_triangulated (by decide) seed_properties.1
    ⟨seed,Relation.ReflTransGen.refl,seed_properties.2⟩
  obtain ⟨_,_,h0,h2,h4⟩ := exact_counts
  rw [h0,h2,h4] at bad
  exact (by decide : ¬ (2 * 384 ≤ 192 + 4 * 0)) bad

#print axioms move_symmetric
#print axioms graph_triangulated
#print axioms class_enumeration
#print axioms all_exchanges
#print axioms seed_properties
#print axioms exact_counts
#print axioms counterexample

end UenoCharge
