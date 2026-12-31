import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.Choose
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
/-!
# Odd spanning trees through a prescribed edge of a dominating clique extension
Chen, Zhang and Li, arXiv:2612.42630v1, Problem 6.3.

A tree is first oriented towards one end of the specified edge. Deleting
the unmarked clique arcs leaves a forest. The deleted arcs can be recovered
from local degree demands and one condition on the component of the root.
-/

open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace OddExtension

variable {V : Type*} [Fintype V]

/-- Number of arrows out of a set of vertices with given destination. -/
def load (S : Finset V) (p : V → V) (v : V) : ℕ :=
  ∑ x ∈ S, if p x = v then 1 else 0

private theorem total_load (S : Finset V) (p : V → V) :
    ∑ v, load S p v = S.card := by
  unfold load
  rw [sum_comm]
  simp

omit [Fintype V] in
private theorem load_insert {S : Finset V} {u : V} (hu : u ∉ S) (p : V → V) (v : V) :
    load (insert u S) p v = (if p u = v then 1 else 0) + load S p v := by
  exact sum_insert hu

omit [Fintype V] in
private theorem load_congr {S : Finset V} {p q : V → V} (h : ∀ x ∈ S, p x = q x)
    (v : V) : load S p v = load S q v := by
  exact sum_congr rfl fun x hx => by rw [h x hx]

private theorem load_split (S : Finset V) (p : V → V) (v : V) :
    load univ p v = load (univ \ S) p v + load S p v :=
  (sum_sdiff (subset_univ S)).symm

/-- The root points to itself. Other arrows decrease a natural rank. -/
structure Rooted (r : V) (p : V → V) (h : V → ℕ) : Prop where
  fixed : p r = r
  down : ∀ x, x ≠ r → h (p x) < h x

/-- The underlying undirected graph of a parent function. -/
def parentGraph (p : V → V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ (p x = y ∨ p y = x)
  symm := ⟨fun _ _ e => ⟨e.1.symm, e.2.symm⟩⟩
  loopless := by exact ⟨fun _ h => h.1 rfl⟩

variable {r : V} {p : V → V} {h : V → ℕ}

omit [Fintype V] in
private theorem Rooted.ne (t : Rooted r p h) {x : V} (hx : x ≠ r) : p x ≠ x :=
  fun he => (ne_of_lt (t.down x hx)) (congrArg h he)

omit [Fintype V] in
private theorem Rooted.connected (t : Rooted r p h) : (parentGraph p).Connected := by
  have go (v : V) : (parentGraph p).Reachable v r := by
    induction v using (measure h).wf.induction with
    | h v ih =>
      by_cases hv : v = r
      · subst v; exact .refl _
      · have a : (parentGraph p).Adj v (p v) := ⟨(t.ne hv).symm, Or.inl rfl⟩
        exact a.reachable.trans (ih (p v) (t.down v hv))
  let : Nonempty V := ⟨r⟩
  exact ⟨fun x y => (go x).trans (go y).symm⟩

private theorem Rooted.degree (t : Rooted r p h) (v : V) :
    (parentGraph p).degree v + (if r = v then 2 else 0) = load univ p v + 1 := by
  have point (x : V) :
      (if (parentGraph p).Adj v x then 1 else 0 : ℕ) +
        (if x = v ∧ r = v then 2 else 0) =
      (if p x = v then 1 else 0) + (if p v = x then 1 else 0) := by
    by_cases hx : x = v
    · subst x
      by_cases hv : r = v
      · subst v; simp [t.fixed]
      · simp [hv, t.ne (Ne.symm hv)]
    have hn : ¬ (p x = v ∧ p v = x) := by
      rintro ⟨a,b⟩
      have hxr : x ≠ r := by rintro rfl; exact hx (t.fixed.symm.trans a)
      have hvr : v ≠ r := by rintro rfl; exact hx (b.symm.trans t.fixed)
      have ha := t.down x hxr
      have hb := t.down v hvr
      rw [a] at ha
      rw [b] at hb
      exact (Nat.lt_asymm ha hb)
    simp only [parentGraph, hx, Ne.symm hx, ne_eq, false_and,
      if_false, add_zero]
    split_ifs <;> simp_all
  have m := sum_congr (s₁ := univ) rfl (fun x _ => point x)
  have hadj : (∑ x, if (parentGraph p).Adj v x then 1 else 0 : ℕ) =
      (parentGraph p).degree v := by
    rw [← sum_filter]
    have hn : univ.filter ((parentGraph p).Adj v) = (parentGraph p).neighborFinset v := by
      ext; simp
    simp [hn]
  rw [sum_add_distrib, sum_add_distrib, hadj] at m
  by_cases e : r = v <;> simpa [e, load] using m

private theorem Rooted.tree (t : Rooted r p h) : (parentGraph p).IsTree := by
  refine isTree_iff_connected_and_card.mpr ⟨t.connected, ?_⟩
  have m := sum_congr (s₁ := univ) rfl (fun v _ => t.degree v)
  rw [sum_add_distrib, sum_add_distrib, total_load, sum_degrees_eq_twice_card_edges] at m
  simp at m
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card, Nat.card_eq_fintype_card]
  omega

/-- Standard unrooted odd spanning tree through one edge. -/
def Through (G : SimpleGraph V) (r s : V) : Prop :=
  ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧ T.Adj r s ∧ ∀ v, Odd (T.degree v)

omit [Fintype V] in
private theorem rooted_of_tree (T : SimpleGraph V) (ht : T.IsTree) (r : V) :
    ∃ p h, Rooted r p h ∧ parentGraph p = T ∧ ∀ s, T.Adj r s → p s = r := by
  have aux (x : V) : ∃ y, (x = r → y = r) ∧ (T.Adj r x → y = r) ∧
      (x ≠ r → T.Adj x y ∧ T.dist y r < T.dist x r) := by
    by_cases hx : x = r
    · exact ⟨r, fun _ => rfl, fun _ => rfl, fun n => (n hx).elim⟩
    by_cases ha : T.Adj r x
    · exact ⟨r, fun _ => rfl, fun _ => rfl, fun _ => ⟨ha.symm, by
        simpa using ht.connected.pos_dist_of_ne hx⟩⟩
    obtain ⟨walk,hw⟩ := ht.connected.exists_walk_length_eq_dist x r
    cases walk with
    | nil => exact (hx rfl).elim
    | @cons _ y _ e w =>
      refine ⟨y, fun a => (hx a).elim, fun a => (ha a).elim, fun _ => ⟨e, ?_⟩⟩
      rw [← hw, Walk.length_cons]
      exact Nat.lt_succ_of_le (dist_le w)
  choose f hf using aux
  have rt : Rooted r f (fun x => T.dist x r) :=
    ⟨(hf r).1 rfl, fun x hx => ((hf x).2.2 hx).2⟩
  have le : parentGraph f ≤ T := by
    rintro x y ⟨ne, e|e⟩
    · subst y
      exact ((hf x).2.2 (fun a => ne (a.trans ((hf x).1 a).symm))).1
    · subst x
      exact ((hf y).2.2 (fun a => ne (((hf y).1 a).trans a.symm))).1.symm
  exact ⟨f, _, rt, le.antisymm ((isTree_iff_minimal_connected.mp ht).2 rt.connected le),
    fun s => (hf s).2.1⟩

omit [Fintype V] in
private theorem load_positive {S : Finset V} (f : V → V) {x : V} (hx : x ∈ S) :
    0 < load S f (f x) := by
  rw [← insert_erase hx, load_insert (notMem_erase _ _)]
  simp

/-- Allocate a multiset of parent destinations to the unattached components.
An available destination is spent on a component with a further destination,
if one is needed. The level witnesses acyclicity of all these choices. -/
private theorem place (b : V → V) (F : Finset V) (q : V → ℕ)
    (total : ∑ v, q v = F.card)
    (start : F.Nonempty → ∃ v, b v ∉ F ∧ 0 < q v) :
    ∃ (g : V → V) (l : V → ℕ), (∀ v, load F g v = q v) ∧
      (∀ x, x ∉ F → l x = (0 : ℕ)) ∧ ∀ x ∈ F, l (b (g x)) < l x := by
  induction F using Finset.strongInductionOn generalizing q with
  | _ F ih =>
    by_cases emp : F.Nonempty
    · obtain ⟨v,hv,hpos⟩ := start emp
      let q' : V → ℕ := fun w => q w - if v = w then 1 else 0
      have part (w : V) : (if v = w then 1 else 0) + q' w = q w := by
        unfold q'
        by_cases h : v = w
        · subst w; simp; omega
        · simp [h]
      have tot : 1 + ∑ w, q' w = F.card := by
        have h := sum_congr (s₁ := univ) rfl (fun w _ => part w)
        rw [sum_add_distrib, total] at h
        simpa using h
      obtain ⟨u,hu,hn⟩ : ∃ u ∈ F, (F.erase u).Nonempty →
          ∃ w, b w ∉ F.erase u ∧ 0 < q' w := by
        by_cases ex : ∃ w, 0 < q' w
        · obtain ⟨w,hw⟩ := ex
          by_cases hw' : b w ∈ F
          · exact ⟨b w, hw', fun _ => ⟨w, notMem_erase _ _, hw⟩⟩
          obtain ⟨u,hu⟩ := emp
          exact ⟨u,hu,fun _ => ⟨w, fun hm => hw' (mem_of_mem_erase hm), hw⟩⟩
        obtain ⟨u,hu⟩ := emp
        refine ⟨u,hu,fun hz => ?_⟩
        have hz' := card_pos.mpr hz
        rw [card_erase_of_mem hu] at hz'
        have z : ∑ w, q' w = 0 := sum_eq_zero fun w _ =>
          Nat.eq_zero_of_not_pos fun hw => ex ⟨w,hw⟩
        omega
      obtain ⟨g,l,hg,hl,lt⟩ := ih (F.erase u) (erase_ssubset hu) q'
        (by rw [card_erase_of_mem hu]; omega) hn
      let g' : V → V := fun x => if x = u then v else g x
      let l' : V → ℕ := fun x => if x ∈ F then l x + 1 else 0
      refine ⟨g', l', ?_, fun x hx => by simp [l',hx], ?_⟩
      · intro w
        have he : load (F.erase u) g' w = load (F.erase u) g w :=
          load_congr (fun x hx => if_neg (mem_erase.mp hx).1) w
        rw [← insert_erase hu, load_insert (notMem_erase _ _), he, hg]
        simpa [g'] using part w
      · intro x hx
        by_cases he : x = u
        · subst x; simp [l',g',hv,hu]
        have smaller := lt x (mem_erase.mpr ⟨he,hx⟩)
        by_cases hw : b (g x) ∈ F
        · simpa [l',g',he,hx,hw] using smaller
        · simp [l',g',he,hx,hw]
    · have e := not_nonempty_iff_eq_empty.mp emp
      subst F
      refine ⟨id, fun _ => 0, ?_, by simp, by simp⟩
      intro v
      have qv : q v ≤ ∑ w, q w :=
        single_le_sum (f := q) (fun _ _ => Nat.zero_le _) (mem_univ v)
      simp [total] at qv
      simp [load,qv]

/-- The terminal vertex of a descending sequence of arrows. -/
private def sink (p : V → V) (h : V → ℕ) (x : V) : V :=
  if _ : h (p x) < h x then sink p h (p x) else x
termination_by h x

omit [Fintype V] in
private theorem sink_le (p : V → V) (h : V → ℕ) (x : V) :
    h (sink p h x) ≤ h x := by
  induction x using (measure h).wf.induction with
  | h x ih =>
    rw [sink]
    split
    · next he => exact (ih (p x) he).trans he.le
    · exact le_rfl

omit [Fintype V] in
private theorem sink_fixed (p : V → V) (h : V → ℕ) {x : V} (hx : p x = x) :
    sink p h x = x := by
  rw [sink]
  simp [hx]

/-- A rooted forest with the marked arrow s → r. In addition to the genuine
root there is a set F of free roots, all in the clique D. The map b gives
the terminal root of each component. All unmarked clique edges are absent. -/
structure Skeleton (G : SimpleGraph V) (D : Finset V) (r s : V)
    (F : Finset V) (p : V → V) (h : V → ℕ) (b : V → V) : Prop where
  sub : F ⊆ D
  main : r ∉ F
  mark : s ∉ F
  edge : r ≠ s
  prescribed : p s = r
  self : p r = r
  free : ∀ u ∈ F, p u = u
  lower : ∀ x, x ∉ F → x ≠ r → h (p x) < h x
  allowed : ∀ x, x ∉ F → x ≠ r → G.Adj x (p x)
  thin : ∀ x, x ∉ F → x ≠ r → x ∈ D → p x ∈ D → x = s
  terminal : ∀ u ∈ F, b u = u
  anchor : b r = r
  same : ∀ x, b (p x) = b x

/-- Integer test on the contracted forest. It needs only the residual
parities, the number of free roots and the part reached from the root. -/
structure Budget (D F : Finset V) (p b : V → V) (q : V → ℕ) : Prop where
  support : ∀ v, 0 < q v → v ∈ D
  total : ∑ v, q v = F.card
  parity : ∀ v, Even (load (univ \ F) p v + q v)
  start : F.Nonempty → ∃ v, b v ∉ F ∧ 0 < q v


/-- The minimum number of children needed at each vertex of the clique. -/
def need (F : Finset V) (p : V → V) (v : V) : ℕ :=
  load (univ \ F) p v % 2

/-- The integer allocation can be checked without guessing its entries.
The slack is even, and can all be spent in the component of the root. -/
theorem budget_iff (D F : Finset V) (p b : V → V) :
    (∃ q, Budget D F p b q) ↔
    (∀ v, 0 < need F p v → v ∈ D) ∧
    (∑ v, need F p v) ≤ F.card ∧
    (∑ v, need F p v) % 2 = F.card % 2 ∧
    (F.Nonempty → ∃ v ∈ D, b v ∉ F ∧
      (0 < need F p v ∨ (∑ w, need F p w) < F.card)) := by
  let n := need F p
  constructor
  · rintro ⟨q,bd⟩
    have modq (x : V) : n x = q x % 2 := by
      have h := bd.parity x
      rw [Nat.even_iff] at h
      unfold n need
      omega
    have le (x : V) : n x ≤ q x := by rw [modq]; exact Nat.mod_le _ _
    refine ⟨fun x hx => bd.support x (lt_of_lt_of_le hx (le x)),
      (sum_le_sum (fun x _ => le x)).trans_eq bd.total, ?_, ?_⟩
    · change (∑ x, n x) % 2 = F.card % 2
      rw [← bd.total, sum_nat_mod univ 2 q]
      simp_rw [modq]
    · intro ne
      obtain ⟨v,hv,pos⟩ := bd.start ne
      refine ⟨v,bd.support v pos,hv,?_⟩
      by_cases h : 0 < n v
      · exact Or.inl h
      right
      rw [← bd.total]
      exact sum_lt_sum (fun x _ => le x) ⟨v,mem_univ v,by change n v < q v; omega⟩
  · rintro ⟨supp,cap,modn,first⟩
    by_cases ne : F.Nonempty
    · obtain ⟨a,ha,hb,pa⟩ := first ne
      let k := F.card - ∑ v, n v
      have ke : k % 2 = 0 := by
        unfold k n
        omega
      let q : V → ℕ := fun v => n v + if a = v then k else 0
      refine ⟨q, ?_, ?_, ?_, fun _ => ⟨a,hb,?_⟩⟩
      · intro v hv
        by_cases e : a = v
        · exact e ▸ ha
        exact supp v (by simpa [q,e,n] using hv)
      · unfold q
        rw [sum_add_distrib]
        simp only [sum_ite_eq,mem_univ,if_true]
        unfold k n
        omega
      · intro v
        rw [Nat.even_iff]
        unfold q n need
        split <;> omega
      · simp only [q,if_true,k,n]
        omega
    · have z := not_nonempty_iff_eq_empty.mp ne
      have l : ∀ x, need F p x = 0 := by
        intro x
        have a := (single_le_sum (f := need F p) (fun _ _ => Nat.zero_le _)
          (mem_univ x)).trans cap
        simpa [z] using a
      refine ⟨fun _ => 0,by simp,by simp [z],?_,fun e => (ne e).elim⟩
      intro v
      rw [add_zero,Nat.even_iff]
      exact l v

/-- Local certificate with no choice of clique completion edges. -/
def Viable (G : SimpleGraph V) (D : Finset V) (r s : V) : Prop :=
  ∃ F p h b q, Skeleton G D r s F p h b ∧ Budget D F p b q

private theorem extract {G : SimpleGraph V} {D : Finset V} {s : V}
    (good : Through G r s) : Viable G D r s := by
  obtain ⟨T,le,tree,edge,odd⟩ := good
  obtain ⟨a,h,t,eq,dir⟩ := rooted_of_tree T tree r
  let F := D.filter (fun u => u ≠ r ∧ u ≠ s ∧ a u ∈ D)
  let p : V → V := fun u => if u ∈ F then u else a u
  let b := sink p h
  have hr : r ∉ F := by simp [F]
  have hs : s ∉ F := by simp [F]
  have fix : p r = r := by simp [p,hr,t.fixed]
  have free : ∀ u ∈ F, p u = u := fun u hu => if_pos hu
  have down (x : V) (nf : x ∉ F) (nr : x ≠ r) : h (p x) < h x := by
    simpa only [p, if_neg nf] using t.down x nr
  refine ⟨F,p,h,b,load F a, ⟨filter_subset _ _,hr,hs,edge.ne,?_,fix,free,down,
    ?_,?_,fun u hu => sink_fixed p h (free u hu),sink_fixed p h fix,?_⟩,
    ⟨?_,total_load F a,?_,?_⟩⟩
  · simp [p,hs,dir s edge]
  · intro x nf nr
    rw [show p x = a x from if_neg nf]
    apply le
    rw [← eq]
    exact ⟨(t.ne nr).symm,Or.inl rfl⟩
  · intro x nf nr xd pd
    by_contra ns
    rw [show p x = a x from if_neg nf] at pd
    exact nf (mem_filter.mpr ⟨xd,nr,ns,pd⟩)
  · intro x
    by_cases xf : x ∈ F
    · rw [free x xf]
    by_cases xr : x = r
    · subst x; rw [fix]
    exact (show sink p h x = sink p h (p x) by
      rw [sink, dif_pos (down x xf xr)]).symm
  · intro v hv
    by_contra nv
    have z : load F a v = 0 := by
      apply sum_eq_zero
      intro x hx
      exact if_neg fun (e : a x = v) => nv (e ▸ (mem_filter.mp hx).2.2.2)
    omega
  · intro v
    have hp : load (univ \ F) p v = load (univ \ F) a v :=
      load_congr (fun x hx => if_neg (mem_sdiff.mp hx).2) v
    rw [hp, ← load_split]
    have d := t.degree v
    rw [eq] at d
    have od := odd v
    rw [Nat.even_iff]
    rw [Nat.odd_iff] at od
    split at d <;> omega
  · intro ne
    obtain ⟨u,hu,mini⟩ := exists_min_image F h ne
    refine ⟨a u, ?_, load_positive a hu⟩
    intro hb
    exact (t.down u (mem_filter.mp hu).2.1).not_ge
      ((mini _ hb).trans (sink_le p h (a u)))

private theorem complete {G : SimpleGraph V} {D : Finset V} {s : V}
    (cl : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → G.Adj x y)
    (good : Viable G D r s) : Through G r s := by
  obtain ⟨F,p,h,b,q,sk,bd⟩ := good
  obtain ⟨g,l,hg,hl,lt⟩ := place b F q bd.total bd.start
  let a : V → V := fun x => if x ∈ F then g x else p x
  let m := ∑ v, h v
  let rank : V → ℕ := fun x => l (b x) * (m+1) + h x
  have t : Rooted r a rank := by
    refine ⟨by simp [a,sk.main,sk.self], ?_⟩
    intro x nx
    by_cases hx : x ∈ F
    · have bound : h (g x) ≤ m :=
        single_le_sum (f := h) (fun _ _ => Nat.zero_le _) (mem_univ (g x))
      have inc := Nat.mul_le_mul_right (m+1) (lt x hx)
      rw [Nat.succ_mul] at inc
      simp only [rank,a,if_pos hx,sk.terminal x hx]
      omega
    · simp only [rank,a,if_neg hx,sk.same]
      exact Nat.add_lt_add_left (sk.lower x hx nx) _
  have sub (x : V) (nx : x ≠ r) : G.Adj x (a x) := by
    by_cases hx : x ∈ F
    · have pos := load_positive g hx
      rw [hg] at pos
      have gd : a x ∈ D := by simpa [a,hx] using bd.support _ pos
      exact cl x (sk.sub hx) _ gd (t.ne nx).symm
    · simpa only [a,if_neg hx] using sk.allowed x hx nx
  refine ⟨parentGraph a, ?_, t.tree, ⟨sk.edge, Or.inr ?_⟩, ?_⟩
  · rintro x y ⟨ne, e|e⟩
    · subst y; exact sub x (by rintro rfl; exact ne t.fixed.symm)
    · subst x; exact (sub y (by rintro rfl; exact ne t.fixed)).symm
  · simp [a,sk.mark,sk.prescribed]
  · intro v
    have ha : load (univ \ F) a v = load (univ \ F) p v :=
      load_congr (fun x hx => if_neg (mem_sdiff.mp hx).2) v
    have hb : load F a v = load F g v := load_congr (fun x hx => if_pos hx) v
    have d := t.degree v
    rw [load_split F, ha, hb, hg] at d
    have par := bd.parity v
    rw [Nat.even_iff] at par
    rw [Nat.odd_iff]
    split at d <;> omega

/-- Exact contraction criterion for a single edge, for any finite graph
with a distinguished clique. The underlying graph need not be connected. -/
theorem through_iff_viable {G : SimpleGraph V} (D : Finset V) (r s : V)
    (cl : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → G.Adj x y) :
    Through G r s ↔ Viable G D r s :=
  ⟨extract, complete cl⟩

/-! ## The graph family and the symbolic forest data -/

/-- H is used only on the complement of D. The first argument of A is the
outside vertex, the second is its neighbour in the clique. -/
def extension (H : SimpleGraph V) (D : Finset V) (A : V → V → Prop) :
    SimpleGraph V where
  Adj x y := x ≠ y ∧ (x ∉ D → y ∉ D → H.Adj x y) ∧
    (x ∉ D → y ∈ D → A x y) ∧ (y ∉ D → x ∈ D → A y x)
  symm := ⟨fun _ _ h => ⟨h.1.symm,fun y x => (h.2.1 x y).symm,h.2.2.2,h.2.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The family in Problem 6.3, with edges prescribed one at a time. -/
def AllEdges (H : SimpleGraph V) (D : Finset V) : Prop :=
  ∀ A : V → V → Prop, (∀ x ∉ D, ∃ d ∈ D, A x d) →
    ∀ r s, (extension H D A).Adj r s → Through (extension H D A) r s

/-- All choices allowed while keeping the marked edge. An edge in D or
outside D imposes no restriction. A crossing edge pins one choice. -/
def choices (D : Finset V) (r s x : V) : Set V :=
  {d | d ∈ D ∧ (r ∉ D → s ∈ D → r = x → d = s) ∧
    (s ∉ D → r ∈ D → s = x → d = r)}

def single (H : SimpleGraph V) (D : Finset V) (f : V → V) :=
  extension H D (fun x d => f x = d)

def potential (H : SimpleGraph V) (D : Finset V) (r s : V) : Prop :=
  r ≠ s ∧ (r ∉ D → s ∉ D → H.Adj r s)

private theorem reduce (H : SimpleGraph V) (D : Finset V) :
    AllEdges H D ↔ ∀ r s, potential H D r s →
      ∀ f : V → V, (∀ x, f x ∈ choices D r s x) → Through (single H D f) r s := by
  constructor
  · intro all r s e f df
    exact all (fun x d => f x = d) (fun x _ => ⟨f x,(df x).1,rfl⟩) r s
      ⟨e.1,e.2,fun hr hs => (df r).2.1 hr hs rfl,fun hs hr => (df s).2.2 hs hr rfl⟩
  · intro minimal A dom r s e
    have select (x : V) : ∃ d ∈ choices D r s x, (x ∉ D → A x d) := by
      by_cases hr : r ∉ D ∧ s ∈ D ∧ r = x
      · obtain ⟨a,b,rfl⟩ := hr
        exact ⟨s,⟨b,fun _ _ _ => rfl,fun z => (z b).elim⟩,fun _ => e.2.2.1 a b⟩
      by_cases hs : s ∉ D ∧ r ∈ D ∧ s = x
      · obtain ⟨a,b,rfl⟩ := hs
        exact ⟨r,⟨b,fun z => (z b).elim,fun _ _ _ => rfl⟩,fun _ => e.2.2.2 a b⟩
      obtain ⟨d,hd,ad⟩ : ∃ d ∈ D, x ∉ D → A x d := by
        by_cases hx : x ∈ D
        · exact ⟨x,hx,fun n => (n hx).elim⟩
        obtain ⟨d,hd,a⟩ := dom x hx
        exact ⟨d,hd,fun _ => a⟩
      exact ⟨d,⟨hd,fun a b c => (hr ⟨a,b,c⟩).elim,fun a b c => (hs ⟨a,b,c⟩).elim⟩,ad⟩
    choose f df af using select
    obtain ⟨T,le,t,a,o⟩ := minimal r s ⟨e.1,e.2.1⟩ f df
    refine ⟨T,?_,t,a,o⟩
    intro x y h
    have adj := le h
    exact ⟨adj.1,adj.2.1,fun nx dy => (adj.2.2.1 nx dy) ▸ af x nx,
      fun ny dx => (adj.2.2.2 ny dx) ▸ af y ny⟩

/-- Schema for the arrows before any outside-to-clique parent is chosen.
The vertices in O leave H towards their unspecified clique parent. At
the other vertices a is fixed. C certifies reachability of a destination
from the main root. -/
structure Plan (V : Type*) where
  F : Finset V
  O : Finset V
  a : V → V
  h : V → ℕ
  C : Finset V
  q : V → ℕ

/-- Allowed arrow before the cross-incidence test, including the rank
inequality and closure of the marked part C under taking parents. -/
def arrow (H : SimpleGraph V) (D : Finset V) (r s : V) (P : Plan V) (x y : V) : Prop :=
  (x = r → y = r) ∧ (x ∈ P.F → y = x) ∧ (x = s → y = r) ∧
  (x ∈ P.C → y ∈ P.C) ∧
  (x ∉ P.F → x ≠ r → P.h y < P.h x ∧
     (x ∉ D → y ∉ D → H.Adj x y) ∧ (x ∈ D → y ∈ D → x = s))

/-- Static conditions use no attachment function. -/
structure Static (H : SimpleGraph V) (D : Finset V) (r s : V) (P : Plan V) : Prop where
  sub : P.F ⊆ D
  main : r ∉ P.F
  mark : s ∉ P.F
  distinct : r ≠ s
  bounded : ∀ v, P.h v < Fintype.card V
  out : ∀ x ∈ P.O, x ∉ D
  fixed : ∀ x ∉ P.O, arrow H D r s P x (P.a x) ∧ (x ∉ D → P.a x ∉ D)
  clear : ∀ x ∈ P.C, x ∉ P.F
  support : ∀ v, 0 < P.q v → v ∈ D
  total : ∑ v, P.q v = P.F.card
  start : P.F.Nonempty → ∃ v ∈ P.C, 0 < P.q v

/-- One collection of lists, one subset of outside vertices, and one
bit per vertex. Different plans can have the same profile. -/
structure Profile (V : Type*) where
  list : V → Set V
  ports : Finset V
  bias : V → ZMod 2

def profile (H : SimpleGraph V) (D : Finset V) (r s : V) (P : Plan V) : Profile V where
  list x := {d | (x ∈ P.O → arrow H D r s P x d) ∧
    (x ∉ D → ∀ c ∈ D, c ∉ P.F → c ≠ r → P.a c = x → d = c)}
  ports := P.O
  bias v := ((load ((univ \ P.F) \ P.O) P.a v + P.q v : ℕ) : ZMod 2)

def Accept (B : Profile V) (f : V → V) : Prop :=
  (∀ x, f x ∈ B.list x) ∧ ∀ v, (load B.ports f v : ZMod 2) + B.bias v = 0

def Catalogue (H : SimpleGraph V) (D : Finset V) (r s : V) : Set (Profile V) :=
  {B | ∃ P, Static H D r s P ∧ profile H D r s P = B}

variable {H : SimpleGraph V} {D : Finset V} {s : V}

private theorem profile_parity {P : Plan V} (st : Static H D r s P)
    {f p : V → V} (eq : ∀ x, p x = if x ∈ P.O then f x else P.a x) (v : V) :
    ((load (profile H D r s P).ports f v : ZMod 2) + (profile H D r s P).bias v = 0) ↔
      Even (load (univ \ P.F) p v + P.q v) := by
  have sub : P.O ⊆ univ \ P.F := by
    intro x hx
    exact mem_sdiff.mpr ⟨mem_univ x, fun a => st.out x hx (st.sub a)⟩
  have split' : load ((univ \ P.F) \ P.O) p v + load P.O p v =
      load (univ \ P.F) p v := sum_sdiff sub
  have aa : load ((univ \ P.F) \ P.O) p v = load ((univ \ P.F) \ P.O) P.a v :=
    load_congr (fun x hx => by rw [eq, if_neg (mem_sdiff.mp hx).2]) v
  have ff : load P.O p v = load P.O f v :=
    load_congr (fun x hx => by rw [eq, if_pos hx]) v
  change ((load P.O f v : ZMod 2) + ((load ((univ \ P.F) \ P.O) P.a v + P.q v : ℕ) :
    ZMod 2) = 0) ↔ _
  rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff_even, ← split', aa, ff,
    add_comm (load _ P.a v) (load _ f v), add_assoc]

private def level (h : V → ℕ) (x : V) := (univ.filter (fun v => h v < h x)).card

private theorem level_bound (h : V → ℕ) (x : V) : level h x < Fintype.card V := by
  rw [← card_univ]
  apply card_lt_card
  exact ⟨subset_univ _,fun hle => (lt_irrefl (h x)) (mem_filter.mp (hle (mem_univ x))).2⟩

private theorem level_lt {h : V → ℕ} {x y : V} (e : h x < h y) :
    level h x < level h y := by
  apply card_lt_card
  refine ⟨?_, ?_⟩
  · intro v hv
    exact mem_filter.mpr ⟨mem_univ v, lt_trans (mem_filter.mp hv).2 e⟩
  intro sub
  exact (lt_irrefl (h x)) (mem_filter.mp (sub (mem_filter.mpr ⟨mem_univ x,e⟩))).2

private theorem from_tree {f : V → V} (good : Through (single H D f) r s) :
    ∃ B ∈ Catalogue H D r s, Accept B f := by
  obtain ⟨F,p,h,b,q,sk,bd⟩ := extract (D := D) good
  let P : Plan V := ⟨F,univ.filter (fun x => x ∉ D ∧ p x ∈ D),p,level h,
    univ.filter (fun v => b v ∉ F), q⟩
  have port (x : V) : x ∈ P.O ↔ x ∉ D ∧ p x ∈ D := by simp [P]
  have core (x : V) : x ∈ P.C ↔ b x ∉ F := by simp [P]
  have step (x : V) : arrow H D r s P x (p x) := by
    refine ⟨fun e => by rw [e,sk.self],sk.free x,fun e => by rw [e,sk.prescribed],?_,?_⟩
    · rw [core,core,sk.same]; exact id
    · intro nf nr
      exact ⟨level_lt (sk.lower x nf nr),(sk.allowed x nf nr).2.1,sk.thin x nf nr⟩
  have st : Static H D r s P := by
    refine ⟨sk.sub,sk.main,sk.mark,sk.edge,level_bound h,fun x hx => ((port x).mp hx).1,?_,?_,
      bd.support,bd.total,?_⟩
    · exact fun x hx => ⟨step x,fun nx px => hx ((port x).mpr ⟨nx,px⟩)⟩
    · intro x hx xf
      exact ((core x).mp hx) (by rw [sk.terminal x xf]; exact xf)
    · intro ne
      obtain ⟨v,hv,hq⟩ := bd.start ne
      exact ⟨v,(core v).mpr hv,hq⟩
  have exit_eq (x : V) (hx : x ∈ P.O) : f x = p x := by
    obtain ⟨nx,px⟩ := (port x).mp hx
    have nr : x ≠ r := by
      rintro rfl
      exact nx (sk.self ▸ px)
    exact (sk.allowed x (fun a => nx (sk.sub a)) nr).2.2.1 nx px
  have eq (x : V) : p x = if x ∈ P.O then f x else P.a x := by
    split
    · next hx => exact (exit_eq x hx).symm
    · rfl
  refine ⟨profile H D r s P, ⟨P,st,rfl⟩, ?_, fun v =>
    (profile_parity st eq v).mpr (bd.parity v)⟩
  intro x
  refine ⟨fun hx => (exit_eq x hx).symm ▸ step x, ?_⟩
  intro nx c hc nf nr e
  change p c = x at e
  subst x
  exact (sk.allowed c nf nr).2.2.2 nx hc

omit [Fintype V] in
private theorem sink_stays {C : Finset V} (t : ∀ x ∈ C, p x ∈ C)
    (h : V → ℕ) {x : V} (hx : x ∈ C) : sink p h x ∈ C := by
  induction x using (measure h).wf.induction with
  | h x ih =>
    rw [sink]
    split
    · next he => exact ih (p x) he (t x hx)
    · exact hx

private theorem to_tree {f : V → V} {B : Profile V}
    (cat : B ∈ Catalogue H D r s) (ok : Accept B f) :
    Through (single H D f) r s := by
  obtain ⟨P,st,rfl⟩ := cat
  let p := fun x => if x ∈ P.O then f x else P.a x
  have step (x : V) : arrow H D r s P x (p x) := by
    by_cases hx : x ∈ P.O
    · simp only [p,if_pos hx]
      exact (ok.1 x).1 hx
    · simp only [p,if_neg hx]
      exact (st.fixed x hx).1
  have fixed : p r = r := (step r).1 rfl
  have free : ∀ x ∈ P.F, p x = x := fun x => (step x).2.1
  have guard (x : V) := (step x).2.2.2.2
  have down (x : V) (nf : x ∉ P.F) (nr : x ≠ r) : P.h (p x) < P.h x :=
    (guard x nf nr).1
  have legal (x : V) (nf : x ∉ P.F) (nr : x ≠ r) : (single H D f).Adj x (p x) := by
    refine ⟨fun he => (ne_of_lt (down x nf nr)) (congrArg P.h he.symm),
      (guard x nf nr).2.1,?_,?_⟩
    · intro nx dx
      by_cases xo : x ∈ P.O
      · exact (if_pos xo).symm
      · exact ((st.fixed x xo).2 nx (by simpa only [p,if_neg xo] using dx)).elim
    · intro nx dx
      exact (ok.1 (p x)).2 nx x dx nf nr (if_neg (fun h => st.out x h dx)).symm
  apply complete (D := D)
  · intro x hx y hy ne
    exact ⟨ne,fun n => (n hx).elim,fun n => (n hx).elim,fun n => (n hy).elim⟩
  refine ⟨P.F,p,P.h,sink p P.h,P.q,
    ⟨st.sub,st.main,st.mark,st.distinct,(step s).2.2.1 rfl,fixed,free,down,legal,
     fun x nf nr => (guard x nf nr).2.2,fun u hu => sink_fixed _ _ (free u hu),
     sink_fixed _ _ fixed,?_⟩,
    ⟨st.support,st.total,fun v => (profile_parity st (p := p) (f := f)
      (fun _ => rfl) v).mp (ok.2 v),?_⟩⟩
  · intro x
    by_cases xf : x ∈ P.F
    · rw [free x xf]
    by_cases xr : x = r
    · subst x; rw [fixed]
    exact (show sink p P.h x = sink p P.h (p x) by
      rw [sink, dif_pos (down x xf xr)]).symm
  · intro ne
    obtain ⟨v,hv,hq⟩ := st.start ne
    have stay : ∀ x ∈ P.C, p x ∈ P.C := fun x => (step x).2.2.2.1
    exact ⟨v,st.clear _ (sink_stays stay P.h hv),hq⟩

/-- A fixed attachment admits the requested tree exactly when some symbolic
forest profile accepts its lists and colour parities. -/
theorem through_iff_profile (H : SimpleGraph V) (D : Finset V) (r s : V)
    (f : V → V) :
    Through (single H D f) r s ↔ ∃ B ∈ Catalogue H D r s, Accept B f :=
  ⟨from_tree,fun ⟨_,cat,ok⟩ => to_tree cat ok⟩

/-! ## Eliminating simultaneous attachment choices -/

open scoped Pointwise

/-- A row selects either a violated list at a vertex or a violated parity
equation at a vertex. The contribution is local to one vertex and colour. -/
def entry (B : Profile V) (j : V ⊕ V) (x d : V) : ZMod 2 :=
  match j with
  | .inl u => if x = u then (if d ∈ B.list x then 0 else 1) else 0
  | .inr v => if x ∈ B.ports then (if d = v then 1 else 0) else 0

def wanted (B : Profile V) (j : V ⊕ V) : ZMod 2 :=
  match j with
  | .inl _ => 1
  | .inr v => 1 - B.bias v

private theorem bad_row (B : Profile V) (f : V → V) :
    ¬ Accept B f ↔ ∃ j, ∑ x, entry B j x (f x) = wanted B j := by
  have uno (u : V) :
      (∑ x, entry B (.inl u) x (f x) = wanted B (.inl u)) ↔ f u ∉ B.list u := by
    by_cases h : f u ∈ B.list u <;> simp [entry,wanted,h]
  have two (v : V) :
      (∑ x, entry B (.inr v) x (f x) = wanted B (.inr v)) ↔
        (load B.ports f v : ZMod 2) + B.bias v ≠ 0 := by
    have sm : ∑ x, entry B (.inr v) x (f x) = (load B.ports f v : ZMod 2) := by
      simp only [entry,← sum_filter,filter_mem_eq_inter,univ_inter,load,Nat.cast_sum,
        Nat.cast_one]
    rw [sm, wanted, eq_sub_iff_add_eq]
    exact (show ∀ a : ZMod 2, a = 1 ↔ a ≠ 0 by decide) _
  constructor
  · intro bad
    by_cases h : ∀ x, f x ∈ B.list x
    · have hn : ¬ ∀ v, (load B.ports f v : ZMod 2) + B.bias v = 0 :=
        fun t => bad ⟨h,t⟩
      obtain ⟨v,hv⟩ := not_forall.mp hn
      exact ⟨.inr v,(two v).mpr hv⟩
    obtain ⟨u,hu⟩ := not_forall.mp h
    exact ⟨.inl u,(uno u).mpr hu⟩
  · rintro ⟨u|v,h⟩ ok
    · exact (uno u).mp h (ok.1 u)
    · exact (two v).mp h (ok.2 v)

/-- For every selection of one failed row in each profile, a prescribed
binary vector must be absent from a sum of sets of local columns. -/
def Excludes (C : Set (Profile V)) (L : V → Set V) : Prop :=
  ∀ j : C → V ⊕ V,
    (fun B : C => wanted B.val (j B)) ∉
      ∑ x : V, ((fun d => fun B : C => entry B.val (j B) x d) '' L x :
        Set (C → ZMod 2))

private theorem excludes_iff (C : Set (Profile V)) (L : V → Set V) :
    Excludes C L ↔ ∀ f : V → V, (∀ x, f x ∈ L x) → ∃ B ∈ C, Accept B f := by
  constructor
  · intro guard f hf
    by_contra fail
    have h (B : C) : ∃ j, ∑ x, entry B.val j x (f x) = wanted B.val j :=
      (bad_row B.val f).mp (fun ok => fail ⟨B.val,B.property,ok⟩)
    choose j hj using h
    apply guard j
    rw [Set.mem_fintype_sum]
    refine ⟨fun x B => entry B.val (j B) x (f x),fun x => ⟨f x,hf x,rfl⟩,?_⟩
    funext B
    rw [sum_apply]
    exact hj B
  · intro cov j hit
    rw [Set.mem_fintype_sum] at hit
    obtain ⟨g,hg,eq⟩ := hit
    have witness (x : V) : ∃ d ∈ L x, (fun B : C => entry B.val (j B) x d) = g x :=
      hg x
    choose f hf ef using witness
    obtain ⟨B,hB,ok⟩ := cov f hf
    let I : C := ⟨B,hB⟩
    apply (bad_row B f).mpr _ ok
    refine ⟨j I,?_⟩
    have e := congrFun eq I
    rw [sum_apply] at e
    simp_rw [← ef] at e
    exact e

/-- Structural test for the pair. It contains neither an attachment
function nor a spanning-tree predicate. -/
def Criterion (H : SimpleGraph V) (D : Finset V) : Prop :=
  ∀ r s, potential H D r s → Excludes (Catalogue H D r s) (choices D r s)

/-- Solution of Chen–Zhang–Li Problem 6.3. This equivalence works for
all finite orders. In the question the clique has at least two vertices
and the total order is even. -/
theorem problem_6_3 (H : SimpleGraph V) (D : Finset V) :
    AllEdges H D ↔ Criterion H D := by
  rw [reduce]
  unfold Criterion
  refine forall_congr' fun r => forall_congr' fun s => imp_congr_right fun _ => ?_
  rw [excludes_iff]
  exact forall_congr' fun f => imp_congr_right fun _ =>
    through_iff_profile H D r s f

#print axioms budget_iff
#print axioms through_iff_viable
#print axioms through_iff_profile
#print axioms problem_6_3

end OddExtension
