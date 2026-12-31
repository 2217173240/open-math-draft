import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Data.Set.Card

/-!
# An obstruction to Keller's Conjecture 8.1 (arXiv:2612.46338v1)
All graphs are Mathlib simple graphs. The types of the certificate, seed and
target may differ. Finite vertex types suffice and need no chosen ordering.
-/
namespace Keller
open SimpleGraph

variable {V U A : Type}

noncomputable def deg (G : SimpleGraph V) (x : V) := (G.neighborSet x).ncard

def TriangleFree (G : SimpleGraph V) : Prop :=
  ∀ ⦃x y z⦄, G.Adj x y → G.Adj x z → G.Adj y z → False

def Good (G : SimpleGraph V) : Prop := TriangleFree G ∧ G.Colorable 3

def MaximalGood (G : SimpleGraph V) : Prop :=
  Good G ∧ ∀ x z, x ≠ z → ¬G.Adj x z → ¬Good (G ⊔ edge x z)

/-- Definition 1.1, including the test on every edge of the prime graph. -/
def MPG (P : SimpleGraph V) : Prop :=
  Finite V ∧ Nontrivial V ∧ TriangleFree Pᶜ ∧ Pᶜ.Colorable 3 ∧ P.Connected ∧
    ∀ x z, P.Adj x z → ¬Good (P \ edge x z)ᶜ

def MPGC (G : SimpleGraph V) : Prop := MPG Gᶜ

private theorem mpgc_iff (G : SimpleGraph V) :
    MPGC G ↔ Finite V ∧ Nontrivial V ∧ Gᶜ.Connected ∧ MaximalGood G := by
  have d (x z : V) : (Gᶜ \ edge x z)ᶜ = G ⊔ edge x z := by
    rw [sdiff_eq, compl_inf, compl_compl, compl_compl]
  simp only [MPGC, MPG, compl_compl, d, compl_adj, MaximalGood, Good, and_imp]
  tauto

def Common (G : SimpleGraph V) (x z : V) : Prop := ∃ y, G.Adj x y ∧ G.Adj z y

def Far (G : SimpleGraph V) (x z : V) : Prop :=
  x ≠ z ∧ ¬G.Adj x z ∧ ¬Common G x z

def Admissible (G : SimpleGraph V) (x z : V) : Prop := deg G x = 3 ∧ Far G x z

def Forced (G : SimpleGraph V) (x z : V) : Prop :=
  ∀ f : G.Coloring (Fin 3), f z = f x

/-- The edge-deletion convention in section 2. Isolated vertices are allowed. -/
def Critical4 (K : SimpleGraph V) : Prop :=
  K.chromaticNumber = 4 ∧
    ∀ x z, K.Adj x z → (K \ edge x z).chromaticNumber < 4

private theorem critical_not (K : SimpleGraph V) (h : Critical4 K) : ¬K.Colorable 3 := by
  intro col
  have t := col.chromaticNumber_le
  rw [h.1] at t
  exact (by decide : ¬ (4 : ℕ∞) ≤ ((3 : ℕ) : ℕ∞)) t

private theorem critical_del {K : SimpleGraph V} (h : Critical4 K) {x z : V} (e : K.Adj x z) :
    (K \ edge x z).Colorable 3 := by
  apply chromaticNumber_le_iff_colorable.mp
  apply (ENat.lt_add_one_iff (ENat.natCast_ne_top 3)).mp
  exact h.2 x z e

/-- Definition 5.1, including (S1), (S2), (S3). -/
structure Seed (S : SimpleGraph U) (x z : U) : Prop where
  good : Good S
  pair : Admissible S x z
  s1 : ¬(S ⊔ edge x z).Colorable 3
  s2 : ∀ w, w ≠ x → ¬S.Adj x w → w ≠ z → Common S x w ∨ ¬(S ⊔ edge x w).Colorable 3
  s3 : ∀ y, S.Adj x y → Common S y z

/-- The same vertex type enforces the prohibition on adding vertices. -/
def Saturation (S T : SimpleGraph U) : Prop := S ≤ T ∧ MaximalGood T

private theorem edge_of_ne {x z : V} (h : x ≠ z) : (edge x z).Adj x z :=
  (edge_adj ..).mpr ⟨.inl ⟨rfl,rfl⟩, h⟩

private theorem preserve {S T : SimpleGraph U} {x z : U} (seed : Seed S x z)
    (sat : Saturation S T) : Admissible T x z := by
  obtain ⟨sub, ⟨tf, col⟩, _⟩ := sat
  have block (w : U) (h : T.Adj x w) : (S ⊔ edge x w).Colorable 3 :=
    col.mono_left (sup_le sub ((edge_le_iff T).mpr (.inr h)))
  have xz : ¬T.Adj x z := fun h => seed.s1 (block z h)
  have same (w : U) : T.Adj x w ↔ S.Adj x w := by
    refine ⟨fun h => ?_, fun h => sub h⟩
    by_contra hn
    rcases seed.s2 w h.ne.symm hn (by rintro rfl; exact xz h) with ⟨y,hy,hw⟩ | bad
    · exact tf h (sub hy) (sub hw)
    · exact bad (block w h)
  have eq : T.neighborSet x = S.neighborSet x := Set.ext same
  refine ⟨by rw [deg,eq]; exact seed.pair.1, seed.pair.2.1, xz, ?_⟩
  rintro ⟨y, hy, hz⟩
  obtain ⟨u,hu,hzu⟩ := seed.s3 y ((same y).mp hy)
  exact tf hz.symm (sub hu) (sub hzu)

private theorem forced_edge {G : SimpleGraph V} {x z : V} (h : Forced G x z) (e : x ≠ z) :
    ¬(G ⊔ edge x z).Colorable 3 := by
  rintro ⟨f⟩
  let g : G.Coloring (Fin 3) := Coloring.mk f (fun a => f.valid (.inl a))
  exact f.valid (.inr (edge_of_ne e)) (h g).symm

private theorem force_from_edge {G : SimpleGraph V} {x z : V}
    (h : ¬(G ⊔ edge x z).Colorable 3) : Forced G x z := by
  intro f
  by_contra ne
  apply h
  refine ⟨Coloring.mk f ?_⟩
  intro u v a
  rcases a with a | a
  · exact f.valid a
  rcases (edge_adj ..).mp a with ⟨(⟨rfl,rfl⟩|⟨rfl,rfl⟩),_⟩
  · exact Ne.symm ne
  · exact ne

/- The certificate must be a subgraph, not necessarily induced. The two
   neighborhood operations below take place BEFORE the optional new edges. -/
def Leaves (K : SimpleGraph V) (x z : V) : Set V := K.neighborSet x \ {z}

def Sees (K : SimpleGraph V) (L : Set V) (v : V) : Prop :=
  ∃ y ∈ L, K.Adj v y

def Outside (K : SimpleGraph V) (x v : V) : Prop := v ≠ x ∧ ¬K.Adj x v

def W (K : SimpleGraph V) (x z : V) : Set V :=
  {v | Outside K x v ∧ ¬Sees K (Leaves K x z) v ∧ ¬Forced (K \ edge x z) x v}

/-- Hypotheses shared by Theorems 5.3 and 5.5 before imposing the conjecture's
stronger criticality requirement. -/
structure Start (K : SimpleGraph V) (x z : V) : Prop where
  tf : TriangleFree K
  bad : ¬K.Colorable 3
  xz : K.Adj x z
  col : (K \ edge x z).Colorable 3

/-- Theorem 5.3's permitted additions, also used after adding a in 5.5.
    L is the set of leaves in seed coordinates and B is the set already
    present. Edges off x can be added freely subject to the listed tests. -/
structure Finish (S : SimpleGraph U) (x z : U) (B L : Set U) : Prop where
  star : S.neighborSet x = L
  new_adj : ∀ v, v ∉ B → Sees S L v
  avoid : ∀ y ∈ L, ¬S.Adj z y
  good : Good S
  meet : ∀ y ∈ L, Common S y z

def Retain (K : SimpleGraph V) (x z : V) (i : V ↪ U) (S : SimpleGraph U) : Prop :=
  ∀ ⦃u v⦄, (K \ edge x z).Adj u v → S.Adj (i u) (i v)

structure By53 (K : SimpleGraph V) (x z : V) (i : V ↪ U) (S : SimpleGraph U) : Prop where
  start : Start K x z
  degree : deg K x = 4
  H : ∀ w, Outside K x w → Sees K (Leaves K x z) w ∨ Forced (K \ edge x z) x w
  keep : Retain K x z i S
  finish : Finish S (i x) (i z) (Set.range i) (i '' Leaves K x z)

/-- N_K(x) minus z has exactly two elements here. All vertices in W are
    connected to the fresh a. Any further allowed edges may still be added. -/
structure By55 (K : SimpleGraph V) (x z : V) (i : V ↪ U) (S : SimpleGraph U)
    (a : U) : Prop where
  start : Start K x z
  degree : deg K x = 3
  independent : ∀ v ∈ W K x z, ∀ w ∈ W K x z, ¬K.Adj v w
  two : ∃ f : (K \ edge x z).Coloring (Fin 3), ∃ k : Fin 3,
    ∀ w ∈ insert x (W K x z), f w ≠ k
  fresh : a ∉ Set.range i
  keep : Retain K x z i S
  attach : ∀ w ∈ W K x z, S.Adj a (i w)
  finish : Finish S (i x) (i z) (insert a (Set.range i)) (insert a (i '' Leaves K x z))

def Built (K : SimpleGraph V) (x z : V) (i : V ↪ U) (S : SimpleGraph U) : Prop :=
  By53 K x z i S ∨ ∃ a, By55 K x z i S a

section Construction
variable {K : SimpleGraph V} {x z : V} {i : V ↪ U} {S : SimpleGraph U}

private theorem built_start (b : Built K x z i S) : Start K x z := by
  rcases b with b | ⟨_,b⟩ <;> exact b.start

private theorem built_keep (b : Built K x z i S) : Retain K x z i S := by
  rcases b with b | ⟨_,b⟩ <;> exact b.keep

private theorem retained_at (b : Built K x z i S) {w y : V} (wx : w ≠ x) (wz : w ≠ z)
    (h : K.Adj w y) : S.Adj (i w) (i y) :=
  built_keep b ⟨h, by simp [edge_adj,wx,wz]⟩

private theorem retained_leaf (b : Built K x z i S) {y : V} (hy : y ∈ Leaves K x z) :
    S.Adj (i x) (i y) := by
  have ny : y ≠ z := hy.2
  have nx := (built_start b).xz.ne
  exact built_keep b ⟨hy.1, by simp [edge_adj,ny,nx]⟩

private theorem force_pass (b : Built K x z i S) {w : V} (hf : Forced (K \ edge x z) x w) :
    Forced S (i x) (i w) :=
  fun f => hf (Coloring.mk (fun v => f (i v)) (fun e => f.valid (built_keep b e)))

private theorem far_old (b : Built K x z i S) {v : U} (far : Far S (i x) v) :
    ∃ w, i w = v := by
  have no (L : Set U) (eq : S.neighborSet (i x) = L) : ¬Sees S L v := by
    rintro ⟨y, hy, hv⟩
    exact far.2.2 ⟨y, (show y ∈ S.neighborSet (i x) from eq.symm ▸ hy), hv⟩
  by_contra miss
  rcases b with b | ⟨a,b⟩
  · exact no _ b.finish.star (b.finish.new_adj v miss)
  · have ha : S.Adj (i x) a := by
      change a ∈ S.neighborSet (i x)
      rw [b.finish.star]
      exact Set.mem_insert _ _
    apply no _ b.finish.star (b.finish.new_adj v ?_)
    rintro (eq | h)
    · exact far.2.1 (eq.symm ▸ ha)
    · exact miss h

/-- Even a certificate padded with isolated vertices must have a forced
    old vertex at each of the other far locations. -/
private theorem far_forced (b : Built K x z i S) {w : V} (wz : w ≠ z)
    (far : Far S (i x) (i w)) : Forced (K \ edge x z) x w := by
  have wx : w ≠ x := fun h => far.1 (congrArg i h.symm)
  have outside : Outside K x w :=
    ⟨wx, fun hx => far.2.1 (retained_leaf b (y := w) ⟨hx,wz⟩)⟩
  have no : ¬Sees K (Leaves K x z) w := by
    rintro ⟨y,hy,hw⟩
    exact far.2.2 ⟨i y,retained_leaf b hy,retained_at b wx wz hw⟩
  rcases b with b | ⟨a,b⟩
  · exact (b.H w outside).resolve_left no
  · by_contra nf
    have ha : S.Adj (i x) a := by
      change a ∈ S.neighborSet (i x)
      rw [b.finish.star]
      exact Set.mem_insert _ _
    exact far.2.2 ⟨a,ha,(b.attach w ⟨outside,no,nf⟩).symm⟩

private theorem finished_star {B L : Set U} (f : Finish S (i x) (i z) B L)
    (hx : x ≠ z) (hz : i z ∉ L) (size : L.ncard = 3) :
    Good S ∧ Admissible S (i x) (i z) ∧ ∀ y, S.Adj (i x) y → Common S y (i z) := by
  have toL {y} (h : S.Adj (i x) y) : y ∈ L := f.star ▸ (show y ∈ S.neighborSet (i x) from h)
  refine ⟨f.good, ⟨by rw [deg,f.star,size], i.injective.ne hx,
    fun h => hz (toL h), ?_⟩, fun y h => f.meet y (toL h)⟩
  rintro ⟨y, hy, hz'⟩
  exact f.avoid y (toL hy) hz'

private theorem built_star [Finite V] (b : Built K x z i S) :
    Good S ∧ Admissible S (i x) (i z) ∧ ∀ y, S.Adj (i x) y → Common S y (i z) := by
  have e := (built_start b).xz
  have hz : i z ∉ i '' Leaves K x z := by
    rintro ⟨w,hw,eq⟩
    exact hw.2 (i.injective eq)
  have size : (i '' Leaves K x z).ncard = deg K x - 1 := by
    rw [Set.ncard_image_of_injective _ i.injective, Leaves, Set.ncard_sdiff_singleton_of_mem
      (show z ∈ K.neighborSet x from e)]
    rfl
  rcases b with b | ⟨a,b⟩
  · exact finished_star b.finish e.ne hz (by rw [size,b.degree])
  · have ha : a ∉ i '' Leaves K x z :=
      fun ⟨w,_,h⟩ => b.fresh ⟨w,h⟩
    apply finished_star b.finish e.ne
    · rintro (he | he)
      · exact b.fresh ⟨z,he⟩
      · exact hz he
    · rw [Set.ncard_insert_of_notMem ha, size, b.degree]

/-- Derive all seed conditions from the two constructions, including the
    hypothesis on every old vertex outside the star. -/
theorem built_seed [Finite V] (b : Built K x z i S) : Seed S (i x) (i z) := by
  obtain ⟨good,pair,s3⟩ := built_star b
  obtain ⟨_,bad,e,_⟩ := built_start b
  refine ⟨good,pair,?_,?_,s3⟩
  · apply forced_edge _ (i.injective.ne e.ne)
    apply force_pass b
    apply force_from_edge
    intro col
    apply bad
    apply col.mono_left
    intro u v h
    by_cases a : (edge x z).Adj u v
    · exact .inr a
    · exact .inl ⟨h,a⟩
  · intro v vx nv vz
    by_cases co : Common S (i x) v
    · exact .inl co
    have far : Far S (i x) v := ⟨Ne.symm vx,nv,co⟩
    obtain ⟨w,rfl⟩ := far_old b far
    exact .inr (forced_edge (force_pass b (far_forced b (fun e => vz (congrArg i e)) far)) far.1)

end Construction

section Critical
variable {K : SimpleGraph V} {v w : V}

/-- Recoloring one vertex. The coloring prior to replacement need only
    be valid on edges avoiding the vertex. -/
private theorem recolor (K : SimpleGraph V) (v : V) (f : V → Fin 3) (k : Fin 3)
    (off : ∀ ⦃r s⦄, r ≠ v → s ≠ v → K.Adj r s → f r ≠ f s)
    (ok : ∀ y, K.Adj v y → k ≠ f y) :
    ∃ g : K.Coloring (Fin 3), g v = k ∧ ∀ s, s ≠ v → g s = f s := by
  classical
  let F (y : V) := if y = v then k else f y
  have valid : ∀ ⦃r s⦄, K.Adj r s → F r ≠ F s := by
    intro r s h
    by_cases rv : r = v
    · subst r
      simpa [F,h.ne.symm] using ok s h
    by_cases sv : s = v
    · subst s
      simpa [F,rv] using (ok r h.symm).symm
    simpa [F,rv,sv] using off rv sv h
  refine ⟨Coloring.mk F (fun e => valid e), ?_, ?_⟩
  · change F v = k
    simp [F]
  · intro s h
    change F s = f s
    simp [F,h]

private theorem forced_has_neighbor (col : K.Colorable 3) (ne : v ≠ w)
    (force : Forced K w v) : ∃ y, K.Adj v y := by
  obtain ⟨f⟩ := col
  by_contra none
  obtain ⟨k,hk⟩ := exists_ne (f w)
  obtain ⟨g,gv,gw⟩ := recolor K v f k (fun {_ _} _ _ e => f.valid e)
    (fun y e => (none ⟨y,e⟩).elim)
  exact hk (gv.symm.trans ((force g).trans (gw w ne.symm)))

private theorem recolor_deleted {v y : V} (f : (K \ edge v y).Coloring (Fin 3))
    (k : Fin 3) (ok : ∀ s, K.Adj v s → k ≠ f s) : K.Colorable 3 := by
  obtain ⟨g,_⟩ := recolor K v f k (fun {r s} rv sv e =>
    f.valid ⟨e,by simp [edge_adj,rv,sv]⟩) ok
  exact ⟨g⟩

private theorem critical_lower [Finite V] (h : Critical4 K) (pos : ∃ y, K.Adj v y) :
    3 ≤ deg K v := by
  obtain ⟨y,e⟩ := pos
  obtain ⟨f⟩ := critical_del h e
  have all : (⇑f '' K.neighborSet v) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro k
    by_contra none
    exact critical_not K h (recolor_deleted f k
      (fun s a eq => none ⟨s,a,eq.symm⟩))
  have le := Set.ncard_image_le (s := K.neighborSet v) (f := ⇑f)
  rw [all, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at le
  exact le

private theorem critical_twins (h : Critical4 K) (ne : v ≠ w) (pos : ∃ y, K.Adj v y)
    (sub : K.neighborSet v ⊆ K.neighborSet w) : False := by
  obtain ⟨y,e⟩ := pos
  obtain ⟨f⟩ := critical_del h e
  apply critical_not K h
  apply recolor_deleted f (f w)
  intro s a
  exact f.valid ⟨sub a, by simp [edge_adj,ne.symm,a.ne.symm]⟩

end Critical

/-- Isomorphism to the entire saturation. Both distinguished vertices are
    transported. The seed and saturation have the very same vertex type. -/
def GeneratedAt (G : SimpleGraph A) (p q : A) : Prop :=
  ∃ (V U : Type) (_ : Finite V) (_ : Finite U) (K : SimpleGraph V)
    (x z : V) (i : V ↪ U) (S T : SimpleGraph U) (e : T ≃g G),
    Critical4 K ∧ Built K x z i S ∧ Seed S (i x) (i z) ∧ Saturation S T ∧
      e (i x) = p ∧ e (i z) = q

/-- Weakest choice of quantifiers, allowing the generating pair to be
    selected independently of the pair in the premise. -/
def Conjecture81 : Prop :=
  ∀ (A : Type) (G : SimpleGraph A), MPGC G → (∃ p q, Admissible G p q) →
    ∃ x z, GeneratedAt G x z

private theorem image_pair {T : SimpleGraph U} {G : SimpleGraph A} (e : T ≃g G)
    {x z : U} (h : Admissible T x z) : Admissible G (e x) (e z) := by
  have hd : deg G (e x) = deg T x := (Nat.card_congr (e.mapNeighborSet x)).symm
  refine ⟨hd.trans h.1, e.injective.ne h.2.1,
    fun a => h.2.2.1 (e.map_adj_iff.mp a), ?_⟩
  rintro ⟨y,hy,hzy⟩
  obtain ⟨u,rfl⟩ := e.surjective y
  exact h.2.2.2 ⟨u,e.map_adj_iff.mp hy,e.map_adj_iff.mp hzy⟩

private theorem pull_far {S T : SimpleGraph U} {G : SimpleGraph A} (sub : S ≤ T)
    (e : T ≃g G) {x v : U} (far : Far G (e x) (e v)) : Far S x v := by
  refine ⟨fun h => far.1 (congrArg e h),
    fun h => far.2.1 (e.map_adj_iff.mpr (sub h)), ?_⟩
  rintro ⟨y,hy,hv⟩
  exact far.2.2 ⟨e y,e.map_adj_iff.mpr (sub hy),e.map_adj_iff.mpr (sub hv)⟩

/-- Every other far vertex of degree three uses all three ambient neighbors
    already in K. There is no assumption on edges in the reverse direction. -/
private theorem full_slots [Finite V] [Finite A] {K : SimpleGraph V} {x z : V}
    {i : V ↪ U} {S T : SimpleGraph U} {G : SimpleGraph A} (e : T ≃g G)
    (crit : Critical4 K) (b : Built K x z i S) (sub : S ≤ T)
    {v : A} (vf : Far G (e (i x)) v) (vz : v ≠ e (i z)) (d : deg G v = 3) :
    ∃ w, e (i w) = v ∧ (∃ y, K.Adj w y) ∧
      (fun u => e (i u)) '' K.neighborSet w = G.neighborSet v := by
  obtain ⟨s,rfl⟩ := e.surjective v
  have far := pull_far sub e vf
  obtain ⟨w,rfl⟩ := far_old b far
  have wx : w ≠ x := fun h => far.1 (congrArg i h.symm)
  have wz : w ≠ z := fun h => vz (congrArg (fun u => e (i u)) h)
  have hf := far_forced b wz far
  obtain ⟨y,hy⟩ := forced_has_neighbor (built_start b).col wx hf
  have pos : ∃ y, K.Adj w y := ⟨y,hy.1⟩
  refine ⟨w,rfl,pos,Set.eq_of_subset_of_ncard_le ?_ ?_⟩
  · rintro _ ⟨u,hu,rfl⟩
    exact e.map_adj_iff.mpr (sub (retained_at b wx wz hu))
  · have inj : Function.Injective (fun u => e (i u)) := e.injective.comp i.injective
    rw [Set.ncard_image_of_injective _ inj]
    exact le_trans (le_of_eq d) (critical_lower crit pos)

def Obstruction (G : SimpleGraph A) (x z : A) : Prop :=
  ∃ b d, b ≠ d ∧ b ≠ z ∧ d ≠ z ∧ Far G x b ∧ Far G x d ∧
    deg G b = 3 ∧ deg G d = 3 ∧ G.neighborSet b = G.neighborSet d

/-- A structural obstruction covering both constructions, up to isomorphism.
    In particular it does not assume that the generating pair was supplied. -/
theorem no_generation [Finite A] {G : SimpleGraph A}
    (all : ∀ p q, Admissible G p q → Obstruction G p q) (p q : A) :
    ¬GeneratedAt G p q := by
  rintro ⟨V,U,hV,_,K,x,z,i,S,T,e,crit,b,_,sat,rfl,rfl⟩
  have adm := image_pair e (preserve (built_seed b) sat)
  obtain ⟨r,s,rs,rz,sz,rf,sf,rd,sd,twin⟩ := all _ _ adm
  obtain ⟨v,ev,pos,nv⟩ := full_slots e crit b sat.1 rf rz rd
  obtain ⟨w,ew,_,nw⟩ := full_slots e crit b sat.1 sf sz sd
  apply critical_twins crit (v := v) (w := w) (by rintro rfl; exact rs (ev.symm.trans ew)) pos
  intro u hu
  have hu' : e (i u) ∈ (fun y => e (i y)) '' K.neighborSet v := ⟨u,hu,rfl⟩
  rw [nv,twin,← nw] at hu'
  obtain ⟨y,hy,eq⟩ := hu'
  exact (i.injective (e.injective eq)) ▸ hy

/-! A short proof of the 3-color obstruction in the Mycielskian of a pentagon.
    The heavy search over functions on the sixteen vertices is unnecessary. -/

private def liftColor (c u w : Fin 3) := if u = c then w else u

private theorem lift_away (c u w : Fin 3) (h : w ≠ c) : liftColor c u w ≠ c := by
  unfold liftColor
  split <;> assumption

private theorem lift_step {c u v w t : Fin 3} (a : u ≠ v) (b : w ≠ v) (d : u ≠ t) :
    liftColor c u w ≠ liftColor c v t := by
  unfold liftColor
  split <;> split <;> grind

private theorem two_steps : ∀ a b d c : Fin 3, a ≠ c → b ≠ c → d ≠ c →
    a ≠ b → b ≠ d → a = d := by decide

private theorem myc_forces {G : SimpleGraph A}
    {x a b d e r z p q h c : A} (f : G.Coloring (Fin 3))
    (xa : G.Adj x a) (ab : G.Adj a b) (bd : G.Adj b d) (de : G.Adj d e) (ex : G.Adj e x)
    (ra : G.Adj r a) (re : G.Adj r e) (zb : G.Adj z b)
    (pa : G.Adj p a) (pd : G.Adj p d) (qb : G.Adj q b) (qe : G.Adj q e)
    (hd : G.Adj h d) (hx : G.Adj h x)
    (rc : G.Adj r c) (zc : G.Adj z c) (pc : G.Adj p c) (qc : G.Adj q c) (hc : G.Adj h c) :
    f x = f z := by
  by_contra xz
  let F (u w : A) := liftColor (f c) (f u) (f w)
  have xa' : F x r ≠ F a z := lift_step (f.valid xa) (f.valid ra) xz
  have ab' : F a z ≠ F b p := lift_step (f.valid ab) (f.valid zb) (f.valid pa).symm
  have bd' : F b p ≠ F d q := lift_step (f.valid bd) (f.valid pd) (f.valid qb).symm
  have de' : F d q ≠ F e h := lift_step (f.valid de) (f.valid qe) (f.valid hd).symm
  have ex' : F e h ≠ F x r := lift_step (f.valid ex) (f.valid hx) (f.valid re).symm
  have away (u w : A) (hw : G.Adj w c) : F u w ≠ f c := lift_away _ _ _ (f.valid hw)
  have xb := two_steps _ _ _ _ (away x r rc) (away a z zc) (away b p pc) xa' ab'
  have be := two_steps _ _ _ _ (away b p pc) (away d q qc) (away e h hc) bd' de'
  exact ex' (xb.trans be).symm

/-! Vertex order: three copies of u₀, u₁,u₂,u₃,u₄,w₀, three copies of w₁,
    w₂,w₃,w₄,c,t. Bit j in row i means adjacency with vertex j. -/

abbrev I := Fin 16
def masks : List Nat := [8264, 8264, 8264, 34967, 5928, 10320, 37031, 16456,
  49168, 49168, 49168, 16424, 16464, 16423, 16256, 1864]
def bit (x y : I) : Bool := (masks.getD x.val 0).testBit y.val

def exampleGraph : SimpleGraph I where
  Adj x y := bit x y = true
  symm := ⟨by exact (by decide : ∀ x y : I, bit x y = true → bit y x = true)⟩
  loopless := ⟨by exact (by decide : ∀ x : I, ¬bit x x = true)⟩

abbrev B := exampleGraph

instance exampleAdj : DecidableRel B.Adj := fun x y => inferInstanceAs (Decidable (bit x y = true))

private def colors (v : I) : Fin 3 :=
  if v = 3 ∨ v = 6 ∨ v = 14 then 0 else
    if v = 4 ∨ v = 7 ∨ v = 11 ∨ v = 13 ∨ v = 15 then 1 else 2

private theorem example_good : Good B := by
  constructor
  · exact (by decide +kernel :
      ∀ x y z : I, B.Adj x y → B.Adj x z → B.Adj y z → False)
  · have valid : ∀ x y, B.Adj x y → colors x ≠ colors y := by decide +kernel
    exact ⟨Coloring.mk colors (fun e => valid _ _ e)⟩

private theorem example_connected : Bᶜ.Connected := by
  have two : ∀ x y : I, ∃ u, (x ≠ u ∧ ¬B.Adj x u) ∧ (y ≠ u ∧ ¬B.Adj y u) := by
    decide +kernel
  refine ⟨fun x y => ?_⟩
  obtain ⟨u,hx,hy⟩ := two x y
  have a : Bᶜ.Adj x u := hx
  have b : Bᶜ.Adj y u := hy
  exact a.reachable.trans b.symm.reachable

private def valence (x : I) : ℕ := (Finset.univ.filter fun y => B.Adj x y).card

private theorem valence_eq (x : I) : deg B x = valence x := by
  change (B.neighborSet x).ncard = _
  rw [Set.ncard_eq_toFinset_card']
  apply congrArg Finset.card
  ext y
  simp

def LeftCopy (x : I) : Prop := x = 0 ∨ x = 1 ∨ x = 2
def RightCopy (x : I) : Prop := x = 8 ∨ x = 9 ∨ x = 10
def Cross (x z : I) : Prop := (LeftCopy x ∧ RightCopy z) ∨ (RightCopy x ∧ LeftCopy z)
def Special (x z : I) : Prop := (x = 13 ∧ z = 15) ∨ (x = 15 ∧ z = 13)

private instance (x z : I) : Decidable (Far B x z) := by unfold Far Common; infer_instance
private instance (x : I) : Decidable (LeftCopy x) := by unfold LeftCopy; infer_instance
private instance (x : I) : Decidable (RightCopy x) := by unfold RightCopy; infer_instance
private instance (x z : I) : Decidable (Cross x z) := by unfold Cross; infer_instance
private instance (x z : I) : Decidable (Special x z) := by unfold Special; infer_instance

theorem far_pairs (x z : I) : Far B x z ↔ Cross x z ∨ Special x z := by
  exact (by decide +kernel : ∀ a b, Far B a b ↔ Cross a b ∨ Special a b) x z

theorem admissible_pairs (x z : I) : Admissible B x z ↔ Cross x z := by
  unfold Admissible
  rw [valence_eq,far_pairs]
  exact (by decide +kernel : ∀ a b, valence a = 3 ∧ (Cross a b ∨ Special a b) ↔ Cross a b) x z

theorem minimum_three : (∀ x, 3 ≤ deg B x) ∧ ∃ x, deg B x = 3 := by
  simp only [valence_eq]
  decide +kernel

private theorem across {x z : I} (hx : LeftCopy x) (hz : RightCopy z)
    (f : B.Coloring (Fin 3)) : f x = f z := by
  have L : ∀ v : I, LeftCopy v → B.Adj v 3 ∧ B.Adj 6 v ∧ B.Adj 13 v := by decide
  have R : ∀ v : I, RightCopy v → B.Adj v 4 ∧ B.Adj v 14 := by decide
  obtain ⟨xa,ex,hx'⟩ := L x hx
  obtain ⟨zb,zc⟩ := R z hz
  exact myc_forces (x:=x) (a:=3) (b:=4) (d:=5) (e:=6) (r:=7) (z:=z)
    (p:=11) (q:=12) (h:=13) (c:=14) f xa (by decide) (by decide) (by decide) ex
    (by decide) (by decide) zb (by decide) (by decide) (by decide) (by decide)
    (by decide) hx' (by decide) zc (by decide) (by decide) (by decide)

private theorem extra (f : B.Coloring (Fin 3)) : f 15 = f 13 :=
  myc_forces (x:=15) (a:=6) (b:=5) (d:=4) (e:=3) (r:=7) (z:=13)
    (p:=12) (q:=11) (h:=8) (c:=14) f (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

private theorem example_max : MaximalGood B := by
  refine ⟨example_good,?_⟩
  intro x z xz no good
  by_cases co : Common B x z
  · obtain ⟨y,xy,zy⟩ := co
    exact good.1 (.inr (edge_of_ne xz)) (.inl xy) (.inl zy)
  have far : Far B x z := ⟨xz,no,co⟩
  refine forced_edge (G:=B) ?_ xz good.2
  intro f
  rcases (far_pairs x z).mp far with ((⟨l,r⟩|⟨r,l⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩))
  · exact (across l r f).symm
  · exact across l r f
  · exact extra f
  · exact (extra f).symm

theorem example_mpgc : MPGC B :=
  (mpgc_iff B).mpr ⟨inferInstance, inferInstance, example_connected, example_max⟩

/-- Cycle within each triple to obtain the two siblings of the far vertex. -/
private def sib (z : I) : I :=
  if z = 0 then 1 else if z = 1 then 2 else if z = 2 then 0 else
  if z = 8 then 9 else if z = 9 then 10 else 8

private theorem siblings : ∀ x z, Cross x z →
    sib z ≠ sib (sib z) ∧ sib z ≠ z ∧ sib (sib z) ≠ z ∧
    Cross x (sib z) ∧ Cross x (sib (sib z)) ∧
    Cross (sib z) x ∧ Cross (sib (sib z)) x ∧
    ∀ y, B.Adj (sib z) y ↔ B.Adj (sib (sib z)) y := by decide +kernel

theorem obstructed (x z : I) (h : Admissible B x z) : Obstruction B x z := by
  obtain ⟨bd,bz,dz,xb,xd,bx,dx,same⟩ := siblings x z ((admissible_pairs x z).mp h)
  refine ⟨sib z,sib (sib z),bd,bz,dz,?_,?_,?_,?_,Set.ext same⟩
  · exact ((admissible_pairs _ _).mpr xb).2
  · exact ((admissible_pairs _ _).mpr xd).2
  · exact ((admissible_pairs _ _).mpr bx).1
  · exact ((admissible_pairs _ _).mpr dx).1

theorem no_pair (p q : I) : ¬GeneratedAt B p q := no_generation obstructed p q

theorem counterexample :
    MPGC B ∧ (∃ x z, Admissible B x z) ∧ ¬∃ p q, GeneratedAt B p q := by
  refine ⟨example_mpgc, ⟨0,8,(admissible_pairs 0 8).mpr (by decide)⟩, ?_⟩
  rintro ⟨p,q,g⟩
  exact no_pair p q g

theorem disproof : ¬Conjecture81 := by
  intro h
  exact counterexample.2.2 (h I B counterexample.1 counterexample.2.1)

/-- The pair-prescribed reading also fails. -/
theorem prescribed_disproof :
    ¬∀ (A : Type) (G : SimpleGraph A) (x z : A), MPGC G → Admissible G x z →
      GeneratedAt G x z := by
  intro h
  obtain ⟨x,z,hxz⟩ := counterexample.2.1
  exact no_pair x z (h I B x z example_mpgc hxz)

/-! The distinction between the conjecture and the theorem with no
    criticality restriction is substantive. In that reading every such graph
    works as its own seed, with K obtained just by adding back xz. -/
section Alternative
variable {G : SimpleGraph V} {x z : V}

private theorem new_triangle (tf : TriangleFree G) (far : Far G x z) :
    TriangleFree (G ⊔ edge x z) := by
  have old {a b c : V} (ab : (edge x z).Adj a b)
      (ac : (G ⊔ edge x z).Adj a c) (bc : (G ⊔ edge x z).Adj b c) : False := by
    have ca := ac.ne.symm
    have cb := bc.ne.symm
    rcases (edge_adj ..).mp ab with ⟨(⟨rfl,rfl⟩|⟨rfl,rfl⟩),_⟩
    · exact far.2.2 ⟨c, ac.resolve_right (by simp [edge_adj,ca,cb]),
        bc.resolve_right (by simp [edge_adj,ca,cb])⟩
    · exact far.2.2 ⟨c, bc.resolve_right (by simp [edge_adj,ca,cb]),
        ac.resolve_right (by simp [edge_adj,ca,cb])⟩
  intro a b c ab ac bc
  rcases ab with ab | ab
  · rcases ac with ac | ac
    · rcases bc with bc | bc
      · exact tf ab ac bc
      · exact old bc (.inl ab.symm) (.inl ac.symm)
    · exact old ac (.inl ab) bc.symm
  · exact old ab ac bc

private theorem blocked (m : MaximalGood G) (far : Far G x z) : ¬(G ⊔ edge x z).Colorable 3 :=
  fun col => m.2 x z far.1 far.2.1 ⟨new_triangle m.1.1 far,col⟩

theorem self_seed (mg : MPGC G) (adm : Admissible G x z) : Seed G x z := by
  have m := ((mpgc_iff G).mp mg).2.2.2
  have bad := blocked m adm.2
  refine ⟨m.1,adm,bad,?_,?_⟩
  · intro w wx nw _
    by_cases co : Common G x w
    · exact .inl co
    · exact .inr (blocked m ⟨wx.symm,nw,co⟩)
  · intro y xy
    by_contra no
    have yz : y ≠ z := fun h => adm.2.2.1 (h ▸ xy)
    have miss : ¬G.Adj y z := fun h => adm.2.2.2 ⟨y,xy,h.symm⟩
    have eq := force_from_edge (blocked m (show Far G y z from ⟨yz,miss,no⟩))
    obtain ⟨f⟩ := m.1.2
    exact f.valid xy ((force_from_edge bad f).symm.trans (eq f))

theorem without_criticality (mg : MPGC G) (adm : Admissible G x z) :
    By53 (G ⊔ edge x z) x z (Function.Embedding.refl V) G ∧
    Seed G x z ∧ Saturation G G := by
  have : Finite V := ((mpgc_iff G).mp mg).1
  have seed := self_seed mg adm
  have m := ((mpgc_iff G).mp mg).2.2.2
  have ne := adm.2.1
  have na := adm.2.2.1
  have sub : (G ⊔ edge x z) \ edge x z = G := by
    apply le_antisymm
    · intro u v h
      exact h.1.resolve_right h.2
    intro u v h
    refine ⟨.inl h,?_⟩
    intro e
    rcases (edge_adj ..).mp e with ⟨(⟨rfl,rfl⟩|⟨rfl,rfl⟩),_⟩
    · exact na h
    · exact na h.symm
  have star : (G ⊔ edge x z).neighborSet x = insert z (G.neighborSet x) := by
    ext y
    simp only [mem_neighborSet,Set.mem_insert_iff,sup_adj,edge_adj]
    grind
  have leaves : Leaves (G ⊔ edge x z) x z = G.neighborSet x := by
    rw [Leaves,star]
    ext y
    simp only [Set.mem_sdiff,Set.mem_insert_iff,Set.mem_singleton_iff,mem_neighborSet]
    grind
  have image : (Function.Embedding.refl V) '' Leaves (G ⊔ edge x z) x z =
      G.neighborSet x := by
    rw [leaves]
    exact Set.image_id _
  refine ⟨⟨⟨new_triangle m.1.1 adm.2,seed.s1,.inr (edge_of_ne ne),
    by rw [sub]; exact m.1.2⟩,?_,?_,?_,?_⟩,seed,le_rfl,m⟩
  · rw [deg,star,Set.ncard_insert_of_notMem (show z ∉ G.neighborSet x from na),
      (show (G.neighborSet x).ncard = 3 from adm.1)]
  · intro w out
    have wz : w ≠ z := by
      rintro rfl
      exact out.2 (.inr (edge_of_ne ne))
    have miss : ¬G.Adj x w := fun h => out.2 (.inl h)
    rcases seed.s2 w out.1 miss wz with ⟨y,xy,wy⟩ | bad
    · rw [leaves]
      exact .inl ⟨y,xy,.inl wy⟩
    · rw [sub]
      exact .inr (force_from_edge bad)
  · unfold Retain
    rw [sub]
    exact fun {_ _} h => h
  · rw [image]
    refine ⟨rfl,?_,?_,m.1,fun y h => seed.s3 y h⟩
    · exact fun v h => (h ⟨v,rfl⟩).elim
    · exact fun y hy a => adm.2.2.2 ⟨y,hy,a⟩
end Alternative

/-- Direct counts of vertices, edges counted once, ordered admissible pairs. -/
theorem counts :
    Fintype.card I = 16 ∧
    (Finset.univ.filter fun p : I × I => p.1 < p.2 ∧ B.Adj p.1 p.2).card = 34 ∧
    {p : I × I | Admissible B p.1 p.2}.ncard = 18 := by
  have eq : {p : I × I | Admissible B p.1 p.2} =
      ↑(Finset.univ.filter fun p : I × I => Cross p.1 p.2) := by
    ext p
    simp [admissible_pairs]
  rw [eq,Set.ncard_coe_finset]
  decide +kernel

/-- Even without requiring the conclusion "is a seed" in the hypotheses,
    neither set of construction instructions can produce this graph. -/
theorem no_construction {V U : Type} [Finite V] [Finite U] {K : SimpleGraph V}
    {x z : V} {i : V ↪ U} {S T : SimpleGraph U} (e : T ≃g B)
    (crit : Critical4 K) (sat : Saturation S T) :
    ¬(By53 K x z i S ∨ ∃ a, By55 K x z i S a) := by
  intro b
  exact no_pair (e (i x)) (e (i z))
    ⟨V,U,inferInstance,inferInstance,K,x,z,i,S,T,e,crit,b,built_seed b,sat,rfl,rfl⟩

#print axioms built_seed
#print axioms no_generation
#print axioms far_pairs
#print axioms admissible_pairs
#print axioms minimum_three
#print axioms example_mpgc
#print axioms obstructed
#print axioms no_pair
#print axioms counterexample
#print axioms disproof
#print axioms prescribed_disproof
#print axioms self_seed
#print axioms without_criticality
#print axioms counts
#print axioms no_construction

end Keller
