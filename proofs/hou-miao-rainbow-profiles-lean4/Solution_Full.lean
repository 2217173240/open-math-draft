import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Choose

open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace RainbowProfiles

/-!
Hou and Miao, Problem 3.1. The test removes a whole independent set, projects
all its choices to additive coordinates, and discharges residual demands by
a recurrence on capacities. The ambient graph is not a parameter of the test.
-/

variable {V : Type} {N m n k : ℕ}
abbrev Rows (V : Type) (N : ℕ) := Fin N → Finset V

def Stable (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y

def Good (G : SimpleGraph V) (R : Rows V N) (J : Finset (Fin N)) (f : Fin N → V) : Prop :=
  (∀ i ∈ J, f i ∈ R i) ∧ Set.InjOn f (J : Set (Fin N)) ∧ Stable G (J.image f)

def Rainbow (G : SimpleGraph V) (R : Rows V N) (m : ℕ) : Prop :=
  ∃ J : Finset (Fin N), ∃ f : Fin N → V, m ≤ J.card ∧ Good G R J f

def hits (R : Rows V N) (P : Finset (Fin N)) (v : V) : Prop := ∃ i ∈ P, v ∈ R i

def cut (R : Rows V N) (m : ℕ) (S : Finset V) : Prop :=
  ∃ P : Finset (Fin N), N + (S.filter (hits R P)).card < m + P.card

private theorem cut_forbids {G : SimpleGraph V} {R : Rows V N} {J : Finset (Fin N)}
    {f : Fin N → V} {S : Finset V} (hg : Good G R J f) (hs : J.image f ⊆ S)
    (hc : cut R m S) : J.card < m := by
  obtain ⟨P, hp⟩ := hc
  have h₁ : (J ∩ P).card ≤ (S.filter (hits R P)).card := by
    have hi : Set.InjOn f (↑(J ∩ P) : Set (Fin N)) :=
      hg.2.1.mono (by intro i h; exact (mem_inter.mp h).1)
    rw [← card_image_of_injOn hi]
    apply card_le_card
    intro v hv
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
    obtain ⟨ij, ip⟩ := mem_inter.mp hi
    exact mem_filter.mpr ⟨hs (mem_image_of_mem f ij), i, ip, hg.1 i ij⟩
  have h₂ := card_union_add_card_inter J P
  have h₃ := card_le_univ (J ∪ P)
  rw [Fintype.card_fin] at h₃
  omega

private theorem cut_from_bad [Nonempty V] {G : SimpleGraph V} {R : Rows V N}
    (hbad : ¬ Rainbow G R m) {S : Finset V} (hs : Stable G S) : cut R m S := by
  by_cases hnm : N < m
  · refine ⟨∅, ?_⟩
    have e : S.filter (hits R ∅) = ∅ := by ext v; simp [hits]
    simpa [e] using hnm
  by_contra hn
  unfold cut at hn
  push Not at hn
  let lists : Fin N → Finset (V ⊕ Fin (N-m)) := fun i => ((R i) ∩ S).disjSum univ
  have hh : ∀ P : Finset (Fin N), P.card ≤ (P.biUnion lists).card := by
    intro P
    rcases P.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
    · simp
    have he : P.biUnion lists = (S.filter (hits R P)).disjSum (univ : Finset (Fin (N-m))) := by
      ext v
      cases v with
      | inl v =>
        simp only [mem_biUnion, lists, inl_mem_disjSum, mem_inter, mem_filter, hits]
        exact ⟨fun ⟨i, hi, h, hv⟩ => ⟨hv, i, hi, h⟩,
          fun ⟨hv, i, hi, h⟩ => ⟨i, hi, h, hv⟩⟩
      | inr z => simp [lists]; exact ⟨j, hj⟩
    rw [he, card_disjSum, card_univ, Fintype.card_fin]
    have := hn P
    omega
  obtain ⟨g, gi, gm⟩ := (all_card_le_biUnion_card_iff_existsInjective' lists).mp hh
  let J := univ.filter fun i => ∃ v, g i = Sum.inl v
  let f : Fin N → V := fun i => Sum.elim id (fun _ => Classical.arbitrary V) (g i)
  have eq (i) (hi : i ∈ J) : g i = Sum.inl (f i) := by
    obtain ⟨v, hv⟩ := (mem_filter.mp hi).2
    simp [f, hv]
  have inS (i) (hi : i ∈ J) : f i ∈ R i ∧ f i ∈ S := by
    have h := gm i
    rw [eq i hi] at h
    exact mem_inter.mp (inl_mem_disjSum.mp h)
  have small : (univ \ J).card ≤ N - m := by
    have hsub : (univ \ J).image g ⊆ (∅ : Finset V).disjSum (univ : Finset (Fin (N-m))) := by
      intro u hu
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
      cases e : g i with
      | inl v => exact False.elim ((mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _, v, e⟩))
      | inr z => simp
    simpa [card_image_of_injective _ gi] using card_le_card hsub
  rw [card_sdiff_of_subset (subset_univ J), card_univ, Fintype.card_fin] at small
  apply hbad
  refine ⟨J, f, by omega, fun i hi => (inS i hi).1, ?_, ?_⟩
  · intro i hi j hj he
    exact gi ((eq i hi).trans ((congrArg Sum.inl he).trans (eq j hj).symm))
  · intro v hv w hw
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hw
    exact hs _ (inS i hi).2 _ (inS j hj).2

def support (R : Rows V N) : Finset V := univ.biUnion R

private theorem in_support {R : Rows V N} {i} {v} (h : v ∈ R i) : v ∈ support R :=
  mem_biUnion.mpr ⟨i, mem_univ _, h⟩

def nbr [Fintype V] (G : SimpleGraph V) (x : V) := univ.filter (G.Adj x)

def DegreeBound [Fintype V] (G : SimpleGraph V) (k : ℕ) := ∀ x, (nbr G x).card ≤ k

def Valid (G : SimpleGraph V) (R : Rows V N) (n : ℕ) :=
  ∀ i, (R i).card = n ∧ Stable G (R i)

def limit (k n m : ℕ) := (m-1) * (n+k)

private theorem cover_bound [DecidableEq V] {ι : Type} (S : Finset ι) (B : ι → Finset V) (b : ℕ)
    (h : ∀ i ∈ S, (B i).card ≤ b) : (S.biUnion B).card ≤ S.card * b := by
  exact card_biUnion_le.trans ((sum_le_sum h).trans_eq (sum_const_nat fun _ _ => rfl))

private theorem grow {G : SimpleGraph V} {R : Rows V N} {J : Finset (Fin N)}
    {f : Fin N → V} {i : Fin N} {x : V} (hg : Good G R J f) (hi : i ∉ J)
    (hx : x ∈ R i) (hf : ∀ j ∈ J, x ≠ f j ∧ ¬G.Adj (f j) x) :
    ∃ g, Good G R (insert i J) g := by
  let g := fun j => if j = i then x else f j
  have old (j) (hj : j ∈ J) : g j = f j := if_neg (by rintro rfl; exact hi hj)
  have new : g i = x := if_pos rfl
  refine ⟨g, ?_, ?_, ?_⟩
  · intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · rwa [new]
    · rw [old _ hj]
      exact hg.1 _ hj
  · intro a ha b hb e
    rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
    · rfl
    · rw [new, old b hb'] at e
      exact False.elim ((hf b hb').1 e)
    · rw [new, old a ha'] at e
      exact False.elim ((hf a ha').1 e.symm)
    · rw [old a ha', old b hb'] at e
      exact hg.2.1 ha' hb' e
  · intro u hu v hv
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hu
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hv
    rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
    · exact fun h => h.ne rfl
    · rw [new, old b hb']
      exact fun h => (hf b hb').2 h.symm
    · rw [new, old a ha']
      exact (hf a ha').2
    · rw [old a ha', old b hb']
      exact hg.2.2 _ (mem_image_of_mem f ha') _ (mem_image_of_mem f hb')

theorem support_bound [Fintype V] [Nonempty V] {G : SimpleGraph V} {R : Rows V N}
    (hd : DegreeBound G k) (hr : Valid G R n) (hb : ¬ Rainbow G R m) :
    (support R).card ≤ min (N*n) (limit k n m) := by
  refine le_min ?_ ?_
  · simpa only [support,card_univ, Fintype.card_fin] using
      cover_bound univ R n (fun i _ => (hr i).1.le)
  let F := univ.filter fun J : Finset (Fin N) => ∃ f, Good G R J f
  have e : (∅ : Finset (Fin N)) ∈ F := by
    refine mem_filter.mpr ⟨mem_univ _, fun _ => Classical.arbitrary V, ?_⟩
    simp [Good, Stable]
  obtain ⟨J, hJ, hmax⟩ := exists_max_image F card ⟨_, e⟩
  obtain ⟨f, hf⟩ := (mem_filter.mp hJ).2
  have hsize : J.card < m := lt_of_not_ge fun h => hb ⟨J, f, h, hf⟩
  let B := fun j => R j ∪ nbr G (f j)
  have hsub : support R ⊆ J.biUnion B := by
    intro x hx
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hx
    by_contra h
    have hiJ : i ∉ J := fun hij => h (mem_biUnion.mpr ⟨i, hij, mem_union_left _ hi⟩)
    have free (j) (hj : j ∈ J) : x ≠ f j ∧ ¬ G.Adj (f j) x := by
      have hnot : x ∉ R j ∪ nbr G (f j) := fun hjx => h (mem_biUnion.mpr ⟨j, hj, hjx⟩)
      exact ⟨fun eq => hnot (mem_union_left _ (eq.symm ▸ hf.1 j hj)),
        fun ha => hnot (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, ha⟩))⟩
    have hle := hmax (insert i J) (mem_filter.mpr ⟨mem_univ _, grow hf hiJ hi free⟩)
    rw [card_insert_of_notMem hiJ] at hle
    omega
  have cost (j) (_ : j ∈ J) : (B j).card ≤ n+k :=
    (card_union_le _ _).trans (Nat.add_le_add (hr j).1.le (hd _))
  exact (card_le_card hsub).trans ((cover_bound J B (n+k) cost).trans
    (Nat.mul_le_mul_right _ (by omega : J.card ≤ m-1)))

/-- Every nonempty subfamily of a bad instance expands by at least n-m+1 vertices. -/
theorem expansion [Nonempty V] {G : SimpleGraph V} {R : Rows V N}
    (hr : Valid G R n) (hb : ¬ Rainbow G R m) (hmn : m ≤ n)
    (S : Finset (Fin N)) (hs : S.Nonempty) :
    S.card + (n-m+1) ≤ (S.biUnion R).card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    obtain ⟨i,hi⟩ := hs
    obtain ⟨P,hP⟩ := cut_from_bad hb (hr i).2
    have ple := card_le_univ P
    rw [Fintype.card_fin] at ple
    let D := (R i).filter fun v => ¬ hits R P v
    have count : ((R i).filter (hits R P)).card + D.card = n :=
      (card_filter_add_card_filter_not (hits R P)).trans (hr i).1
    have pos : 0 < D.card := by omega
    have out : i ∉ P := by
      obtain ⟨v,hv⟩ := card_pos.mp pos
      obtain ⟨hvi,hno⟩ := mem_filter.mp hv
      exact fun h => hno ⟨i,h,hvi⟩
    have proper : S ∩ P ⊂ S :=
      ⟨inter_subset_left,fun h => out (mem_inter.mp (h hi)).2⟩
    have prior : (S ∩ P).card ≤ ((S ∩ P).biUnion R).card := by
      rcases (S ∩ P).eq_empty_or_nonempty with he | he
      · simp [he]
      · have := ih _ proper he
        omega
    have disj : Disjoint ((S ∩ P).biUnion R) D := by
      apply Finset.disjoint_left.mpr
      intro v hv hd
      obtain ⟨j,hj,hv⟩ := mem_biUnion.mp hv
      exact (mem_filter.mp hd).2 ⟨j,(mem_inter.mp hj).2,hv⟩
    have sub : ((S ∩ P).biUnion R) ∪ D ⊆ S.biUnion R := by
      intro v hv
      rcases mem_union.mp hv with hv | hv
      · obtain ⟨j,hj,hv⟩ := mem_biUnion.mp hv
        exact mem_biUnion.mpr ⟨j,(mem_inter.mp hj).1,hv⟩
      · exact mem_biUnion.mpr ⟨i,hi,(mem_filter.mp hv).1⟩
    have le := card_le_card sub
    rw [card_union_of_disjoint disj] at le
    have h₁ := card_union_add_card_inter S P
    have h₂ := card_le_univ (S ∪ P)
    rw [Fintype.card_fin] at h₂
    omega

/-- A simultaneous lower bound for the complement of any independent side. -/
theorem outside_bound [Nonempty V] {G : SimpleGraph V} {R : Rows V N}
    (hr : Valid G R n) (hb : ¬ Rainbow G R m) (hmn : m ≤ n) (hmN : m ≤ N)
    {A : Finset V} (ha : Stable G A) : N+n ≤ (support R \ A).card + 2*(m-1) := by
  obtain ⟨P,hP⟩ := cut_from_bad hb ha
  have hp : P.Nonempty := card_pos.mp (by omega)
  have inc := expansion hr hb hmn P hp
  have sub : P.biUnion R ⊆ (support R \ A) ∪ (A.filter (hits R P)) := by
    intro v hv
    obtain ⟨i,hi,hvi⟩ := mem_biUnion.mp hv
    by_cases h : v ∈ A
    · exact mem_union_right _ (mem_filter.mpr ⟨h,i,hi,hvi⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨in_support hvi,h⟩)
  have le := (card_le_card sub).trans (card_union_le _ _)
  omega

private theorem label_bound [Fintype V] [Nonempty V] {G : SimpleGraph V} {R : Rows V N}
    (hd : DegreeBound G k) (hr : Valid G R n) (hb : ¬ Rainbow G R m) (hmn : m ≤ n) :
    N ≤ (m-1)*(k+1) := by
  have hall (S : Finset (Fin N)) : S.card ≤ (S.biUnion R).card := by
    rcases S.eq_empty_or_nonempty with he | he
    · simp [he]
    · have := expansion hr hb hmn S he
      omega
  obtain ⟨f,hf,mem⟩ := (all_card_le_biUnion_card_iff_existsInjective' R).mp hall
  let F := univ.filter fun J : Finset (Fin N) => Stable G (J.image f)
  have e : (∅ : Finset (Fin N)) ∈ F := by simp [F,Stable]
  obtain ⟨J,hJ,hmx⟩ := exists_max_image F card ⟨_,e⟩
  have hst := (mem_filter.mp hJ).2
  have sz : J.card < m :=
    lt_of_not_ge fun h => hb ⟨J,f,h,fun i _ => mem i,hf.injOn,hst⟩
  let B (j : Fin N) := insert (f j) (nbr G (f j))
  have sub : univ.image f ⊆ J.biUnion B := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    by_contra h
    have hi : i ∉ J := fun hij => h (mem_biUnion.mpr ⟨i,hij,mem_insert_self _ _⟩)
    have free (j) (hj : j ∈ J) : ¬ G.Adj (f j) (f i) :=
      fun he => h (mem_biUnion.mpr ⟨j,hj,mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,he⟩)⟩)
    have new : Stable G ((insert i J).image f) := by
      rw [image_insert]
      have hfree (v) (hv : v ∈ J.image f) : ¬ G.Adj v (f i) := by
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
        exact free j hj
      intro v hv w hw
      rcases mem_insert.mp hv with he | hv' <;> rcases mem_insert.mp hw with he' | hw'
      · rw [he,he']; exact fun ha => ha.ne rfl
      · rw [he]; exact fun ha => hfree w hw' ha.symm
      · rw [he']; exact hfree v hv'
      · exact hst _ hv' _ hw'
    have le := hmx _ (mem_filter.mpr ⟨mem_univ _,new⟩)
    rw [card_insert_of_notMem hi] at le
    omega
  have cost (j) (_ : j ∈ J) : (B j).card ≤ k + 1 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right (hd _) _)
  have le := (card_le_card sub).trans (cover_bound J B (k+1) cost)
  rw [card_image_of_injective _ hf, card_univ,Fintype.card_fin] at le
  exact le.trans (Nat.mul_le_mul_right _ (by omega : J.card ≤ m-1))

private theorem stable_mono {G : SimpleGraph V} {S T : Finset V}
    (h : Stable G T) (hsub : S ⊆ T) : Stable G S :=
  fun _ hx _ hy => h _ (hsub hx) _ (hsub hy)

private theorem choose_side [Fintype V] {G : SimpleGraph V} {R : Rows V N}
    (hd : DegreeBound G k) (hr : Valid G R n) (hN : 0 < N) :
    ∃ A : Finset V, A ⊆ support R ∧ Stable G A ∧ n ≤ A.card ∧
      (support R \ A).card ≤ A.card*k := by
  let F := (support R).powerset.filter (Stable G)
  have enter (s) (h : s ⊆ support R) (hs : Stable G s) : s ∈ F :=
    mem_filter.mpr ⟨mem_powerset.mpr h, hs⟩
  let i : Fin N := ⟨0,hN⟩
  have hi := enter (R i) (fun _ hv => in_support hv) (hr i).2
  obtain ⟨A, hA, hmax⟩ := exists_max_image F card ⟨_, hi⟩
  obtain ⟨hs, ha⟩ := mem_filter.mp hA
  have sub := mem_powerset.mp hs
  refine ⟨A, sub, ha, (hr i).1.symm.le.trans (hmax _ hi), ?_⟩
  have cov : support R \ A ⊆ A.biUnion (nbr G) := by
    intro x hx
    obtain ⟨hxs, hxa⟩ := mem_sdiff.mp hx
    by_contra h
    have hn (v) (hv : v ∈ A) : ¬ G.Adj v x :=
      fun he => h (mem_biUnion.mpr ⟨v,hv,mem_filter.mpr ⟨mem_univ _,he⟩⟩)
    have hnew : Stable G (insert x A) := by
      intro v hv w hw
      rcases mem_insert.mp hv with rfl | hv' <;> rcases mem_insert.mp hw with rfl | hw'
      · exact fun e => e.ne rfl
      · exact fun e => hn _ hw' e.symm
      · exact hn _ hv'
      · exact ha _ hv' _ hw'
    have le := hmax _ (enter _ (insert_subset hxs sub) hnew)
    rw [card_insert_of_notMem hxa] at le
    omega
  exact (card_le_card cov).trans (cover_bound A (nbr G) k fun x _ => hd x)

/-- A presentation with the independent side on the right. -/
def SplitBad (k n m N h a : ℕ) : Prop :=
  ∃ (G : SimpleGraph (Fin h ⊕ Fin a)) (R : Rows (Fin h ⊕ Fin a) N),
    DegreeBound G k ∧ Valid G R n ∧ (∀ y z, ¬ G.Adj (.inr y) (.inr z)) ∧ ¬ Rainbow G R m

def SizeOK (k n m N h a : ℕ) : Prop :=
  h+a ≤ min (N*n) (limit k n m) ∧ n ≤ a ∧ h ≤ a*k ∧ N+n ≤ h+2*(m-1)

private theorem good_nadj {G : SimpleGraph V} {R : Rows V N} {J : Finset (Fin N)}
    {f : Fin N → V} (hg : Good G R J f) {i j} (hi : i ∈ J) (hj : j ∈ J) :
    ¬ G.Adj (f i) (f j) := hg.2.2 _ (mem_image_of_mem f hi) _ (mem_image_of_mem f hj)

private theorem split_bad [Fintype V] [Nonempty V] {G : SimpleGraph V} {R : Rows V N}
    (hd : DegreeBound G k) (hr : Valid G R n) (hN : 0 < N) (hb : ¬ Rainbow G R m)
    (hmn : m ≤ n) (hmN : m ≤ N) :
    ∃ h a, SizeOK k n m N h a ∧ SplitBad k n m N h a := by
  obtain ⟨A,hsub,ha,han,hak⟩ := choose_side hd hr hN
  let X := support R \ A
  have count : X.card + A.card = (support R).card := card_sdiff_add_card_eq_card hsub
  refine ⟨X.card,A.card,⟨count.le.trans (support_bound hd hr hb),han,hak,
    outside_bound hr hb hmn hmN ha⟩,?_⟩
  let e : Fin X.card ⊕ Fin A.card → V := Sum.elim
      (fun x => (X.equivFin.symm x).val) (fun y => (A.equivFin.symm y).val)
  have xout (x) : e (.inl x) ∉ A := (mem_sdiff.mp (X.equivFin.symm x).property).2
  have yin (y) : e (.inr y) ∈ A := (A.equivFin.symm y).property
  have he : Function.Injective e := by
    intro u v h
    cases u with
    | inl x =>
      cases v with
      | inl w => exact congrArg Sum.inl (X.equivFin.symm.injective (Subtype.ext h))
      | inr y => exact False.elim (xout x (h.symm ▸ yin y))
    | inr y =>
      cases v with
      | inl x => exact False.elim (xout x (h ▸ yin y))
      | inr z => exact congrArg Sum.inr (A.equivFin.symm.injective (Subtype.ext h))
  have onto (v) (hv : v ∈ support R) : ∃ u, e u = v := by
    by_cases h : v ∈ A
    · exact ⟨.inr (A.equivFin ⟨v,h⟩), by simp [e]⟩
    · exact ⟨.inl (X.equivFin ⟨v,mem_sdiff.mpr ⟨hv,h⟩⟩), by simp [e]⟩
  let R' : Rows (Fin X.card ⊕ Fin A.card) N := fun i => univ.filter fun u => e u ∈ R i
  refine ⟨G.comap e, R', ?_, ?_, (fun y z => ha _ (yin y) _ (yin z)), ?_⟩
  · intro v
    refine le_trans (card_le_card_of_injOn e ?_ he.injOn) (hd (e v))
    intro w hw
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw).2⟩
  · intro i
    have eq : (R' i).image e = R i := by
      ext v
      constructor
      · intro hv
        obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
        exact (mem_filter.mp hu).2
      · intro hv
        obtain ⟨u,rfl⟩ := onto v (in_support hv)
        exact mem_image.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,hv⟩,rfl⟩
    refine ⟨?_, fun _ hx _ hy => (hr i).2 _ (mem_filter.mp hx).2 _ (mem_filter.mp hy).2⟩
    rw [← card_image_of_injective _ he, eq, (hr i).1]
  · rintro ⟨J,f,hsize,hf⟩
    apply hb
    refine ⟨J,e ∘ f,hsize,fun j hj => (mem_filter.mp (hf.1 j hj)).2,
      fun _ hi _ hj h => hf.2.1 hi hj (he h), ?_⟩
    intro x hx y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact good_nadj hf hi hj

/- The core obstruction problem only keeps unhit demands and remaining capacities. -/
variable {X : Type}

def separate (L M : Finset (Fin N)) : Prop := ∀ i ∈ L, i ∉ M

private theorem sep_sym {L M : Finset (Fin N)} (h : separate L M) : separate M L :=
  fun i hi hj => h i hj hi

def remaining (D : Finset (Finset X)) (x y : X) :=
  D.filter fun T => ¬ (x ∈ T ∧ y ∈ T)

def spend (b : X → ℕ) (x y v : X) := if v = x ∨ v = y then b v - 1 else b v

def discharge (C : X → Finset (Fin N)) : ℕ → Finset (Finset X) → (X → ℕ) → Prop
  | 0, D, _ => D = ∅
  | q+1, D, b => D = ∅ ∨ ∃ T ∈ D, ∃ x ∈ T, ∃ y ∈ T,
      x ≠ y ∧ separate (C x) (C y) ∧ 0 < b x ∧ 0 < b y ∧
      discharge C q (remaining D x y) (spend b x y)

def respects (C : X → Finset (Fin N)) (H : SimpleGraph X) :=
  ∀ x y, H.Adj x y → separate (C x) (C y)

def serves [Fintype X] (C : X → Finset (Fin N)) (D : Finset (Finset X)) (b : X → ℕ) :=
  ∃ H : SimpleGraph X, respects C H ∧ (∀ x, (nbr H x).card ≤ b x) ∧
    ∀ T ∈ D, ¬ Stable H T

private def pairAt (x y u v : X) : Prop := (u=x ∧ v=y) ∨ (u=y ∧ v=x)

private theorem pair_sym {x y u v : X} (h : pairAt x y u v) : pairAt x y v u := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Or.inr ⟨rfl,rfl⟩
  · exact Or.inl ⟨rfl,rfl⟩

private def dropPair (H : SimpleGraph X) (x y : X) : SimpleGraph X where
  Adj u v := H.Adj u v ∧ ¬ pairAt x y u v
  symm := ⟨fun _ _ h => ⟨h.1.symm,fun e => h.2 (pair_sym e)⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

private def putPair (H : SimpleGraph X) (x y : X) (hne : x ≠ y) : SimpleGraph X where
  Adj u v := H.Adj u v ∨ pairAt x y u v
  symm := ⟨fun _ _ h => h.imp (fun e => e.symm) pair_sym⟩
  loopless := by
    constructor
    intro v h
    rcases h with e | ⟨e,f⟩ | ⟨e,f⟩
    · exact e.ne rfl
    · exact hne (e.symm.trans f)
    · exact hne (f.symm.trans e)

private theorem trim_degree [Fintype X] {H : SimpleGraph X} {b : X → ℕ} {x y : X}
    (he : H.Adj x y) (hb : ∀ v, (nbr H v).card ≤ b v) (v : X) :
    (nbr (dropPair H x y) v).card ≤ spend b x y v := by
  have sub : nbr (dropPair H x y) v ⊆ nbr H v :=
    fun _ hv => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2.1⟩
  unfold spend
  split
  next h =>
    have lt : (nbr (dropPair H x y) v).card < (nbr H v).card := by
      apply card_lt_card
      refine ⟨sub, ?_⟩
      intro back
      rcases h with rfl | rfl
      · exact (mem_filter.mp (back (mem_filter.mpr ⟨mem_univ _,he⟩))).2.2 (Or.inl ⟨rfl,rfl⟩)
      · exact (mem_filter.mp (back (mem_filter.mpr ⟨mem_univ _,he.symm⟩))).2.2 (Or.inr ⟨rfl,rfl⟩)
    have := hb v
    omega
  next => exact (card_le_card sub).trans (hb v)

private theorem restore_degree [Fintype X] {H : SimpleGraph X} {b : X → ℕ} {x y : X}
    (hne : x ≠ y) (hx : 0 < b x) (hy : 0 < b y)
    (hb : ∀ v, (nbr H v).card ≤ spend b x y v) (v : X) :
    (nbr (putPair H x y hne) v).card ≤ b v := by
  have h := hb v
  unfold spend at h
  split at h
  next hit =>
    have pos : 0 < b v := hit.elim (fun e => e.symm ▸ hx) (fun e => e.symm ▸ hy)
    let other := if v = x then y else x
    have sub : nbr (putPair H x y hne) v ⊆ insert other (nbr H v) := by
      intro w hw
      rcases (mem_filter.mp hw).2 with e | ⟨e,f⟩ | ⟨e,f⟩
      · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,e⟩)
      · exact mem_insert.mpr (Or.inl (by simp [other,e,f]))
      · exact mem_insert.mpr (Or.inl (by simp [other,e,f,hne.symm]))
    exact (card_le_card sub).trans ((card_insert_le _ _).trans (by omega))
  next miss =>
    refine (card_le_card ?_).trans h
    intro w hw
    rcases (mem_filter.mp hw).2 with e | ⟨e,_⟩ | ⟨e,_⟩
    · exact mem_filter.mpr ⟨mem_univ _,e⟩
    · exact False.elim (miss (Or.inl e))
    · exact False.elim (miss (Or.inr e))

private theorem no_edge {H : SimpleGraph X} {T : Finset X} (h : ¬ Stable H T) :
    ∃ x ∈ T, ∃ y ∈ T, H.Adj x y := by
  unfold Stable at h
  push Not at h
  exact h

theorem discharge_iff [Fintype X] {C : X → Finset (Fin N)} {D : Finset (Finset X)}
    {b : X → ℕ} {q : ℕ} (hq : D.card ≤ q) :
    discharge C q D b ↔ serves C D b := by
  induction q generalizing D b with
  | zero =>
    have e : D = ∅ := card_eq_zero.mp (by omega)
    subst D
    refine ⟨fun _ => ⟨⊥, ?_, ?_, ?_⟩, fun _ => rfl⟩
    · simp [respects]
    · simp [nbr]
    · simp
  | succ q ih =>
    have smaller (T) (ht : T ∈ D) (x) (hx : x ∈ T) (y) (hy : y ∈ T) :
        (remaining D x y).card ≤ q := by
      have h : (remaining D x y).card < D.card :=
        card_lt_card ⟨filter_subset _ _, fun sub => (mem_filter.mp (sub ht)).2 ⟨hx,hy⟩⟩
      omega
    constructor
    · rw [discharge]
      rintro (rfl | ⟨T,ht,x,hx,y,hy,ne,sep,bx,byy,h⟩)
      · refine ⟨⊥, ?_, ?_, ?_⟩
        · simp [respects]
        · simp [nbr]
        · simp
      obtain ⟨H,hr,hb,hblock⟩ := (ih (smaller _ ht _ hx _ hy)).mp h
      refine ⟨putPair H x y ne, ?_, restore_degree ne bx byy hb, ?_⟩
      · intro u v e
        rcases e with e | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact hr _ _ e
        · exact sep
        · exact sep_sym sep
      · intro U hu hs
        by_cases hit : x ∈ U ∧ y ∈ U
        · exact hs _ hit.1 _ hit.2 (Or.inr (Or.inl ⟨rfl,rfl⟩))
        · exact hblock _ (mem_filter.mpr ⟨hu,hit⟩)
            (fun u h₁ v h₂ e => hs u h₁ v h₂ (Or.inl e))
    · rintro ⟨H,hr,hb,hblock⟩
      rw [discharge]
      rcases D.eq_empty_or_nonempty with e | ⟨T,ht⟩
      · exact Or.inl e
      obtain ⟨x,hx,y,hy,he⟩ := no_edge (hblock T ht)
      have pos {u v} (e : H.Adj u v) : 0 < b u :=
        (card_pos.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,e⟩⟩).trans_le (hb u)
      refine Or.inr ⟨T,ht,x,hx,y,hy,he.ne,hr _ _ he,pos he,pos he.symm,
        (ih (smaller _ ht _ hx _ hy)).mpr ⟨dropPair H x y,fun u v e => hr u v e.1,
          trim_degree he hb,?_⟩⟩
      intro U hu hs
      obtain ⟨hu,miss⟩ := mem_filter.mp hu
      obtain ⟨u,h₁,v,h₂,e⟩ := no_edge (hblock U hu)
      apply hs _ h₁ _ h₂
      refine ⟨e, ?_⟩
      rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
      · exact miss ⟨h₁,h₂⟩
      · exact miss ⟨h₂,h₁⟩

/- The additive extension profile. -/
abbrev Column (X : Type) (N : ℕ) := Finset (Fin N) × Finset X
abbrev VectorData (X : Type) (N : ℕ) :=
  (Fin N → ℕ) × (X → ℕ) × (Finset X → Finset (Fin N) → ℕ)

def legal (k : ℕ) (C : X → Finset (Fin N)) (w : Column X N) : Prop :=
  w.2.card ≤ k ∧ ∀ x ∈ w.2, separate (C x) w.1

def available (w : Column X N) (T : Finset X) : Prop := ∀ x ∈ T, x ∉ w.2

def touches (L P : Finset (Fin N)) : Prop := ∃ i ∈ P, i ∈ L

def atom (w : Column X N) : VectorData X N :=
  (fun i => if i ∈ w.1 then 1 else 0,
   fun x => if x ∈ w.2 then 1 else 0,
   fun T P => if available w T ∧ touches w.1 P then 1 else 0)

def profiles [Fintype X] (k : ℕ) (C : X → Finset (Fin N)) : ℕ → Finset (VectorData X N)
  | 0 => {0}
  | a+1 => (univ.filter (legal k C)).biUnion fun w =>
      (profiles k C a).image fun z => atom w + z

theorem profiles_iff [Fintype X] {C : X → Finset (Fin N)} {a : ℕ} {z : VectorData X N} :
    z ∈ profiles k C a ↔ ∃ F : Fin a → Column X N, (∀ y, legal k C (F y)) ∧
      z = ∑ y, atom (F y) := by
  induction a generalizing z with
  | zero =>
    simp only [profiles, mem_singleton]
    constructor
    · intro hz
      exact ⟨Fin.elim0,fun y => Fin.elim0 y,by simpa using hz⟩
    · rintro ⟨_,_,h⟩
      simpa using h
  | succ a ih =>
    rw [profiles,mem_biUnion]
    constructor
    · rintro ⟨w,hw,hz⟩
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
      obtain ⟨F,hF,rfl⟩ := ih.mp hv
      refine ⟨Fin.cons w F, ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact (mem_filter.mp hw).2
        · simpa using hF j
      · simp [Fin.sum_univ_succ]
    · rintro ⟨F,hF,rfl⟩
      refine ⟨F 0,mem_filter.mpr ⟨mem_univ _,hF _⟩,mem_image.mpr
        ⟨_,ih.mpr ⟨fun j => F j.succ, fun j => hF _, rfl⟩,?_⟩⟩
      exact (Fin.sum_univ_succ (fun y => atom (F y))).symm

variable {Y : Type}

def assemble (H : SimpleGraph X) (F : Y → Column X N) : SimpleGraph (X ⊕ Y) where
  Adj
    | .inl x, .inl z => H.Adj x z
    | .inl x, .inr y => x ∈ (F y).2
    | .inr y, .inl x => x ∈ (F y).2
    | .inr _, .inr _ => False
  symm := by
    constructor
    intro u v e
    cases u <;> cases v
    · exact SimpleGraph.Adj.symm (G := H) e
    · exact e
    · exact e
    · exact e
  loopless := by
    constructor
    rintro (x | y) h
    · exact (show H.Adj x x from h).ne rfl
    · exact h

def readRows [Fintype X] [Fintype Y] (C : X → Finset (Fin N)) (F : Y → Column X N) :
    Rows (X ⊕ Y) N :=
  fun i => (univ.filter fun x => i ∈ C x).disjSum (univ.filter fun y => i ∈ (F y).1)

@[simp] private theorem left_row [Fintype X] [Fintype Y] (C : X → Finset (Fin N))
    (F : Y → Column X N) (i) (x) : Sum.inl x ∈ readRows C F i ↔ i ∈ C x := by
  simp [readRows]

@[simp] private theorem right_row [Fintype X] [Fintype Y] (C : X → Finset (Fin N))
    (F : Y → Column X N) (i) (y) : Sum.inr y ∈ readRows C F i ↔ i ∈ (F y).1 := by
  simp [readRows]

def total [Fintype Y] (F : Y → Column X N) := ∑ y, atom (F y)

private theorem row_count [Fintype X] [Fintype Y] (C : X → Finset (Fin N))
    (F : Y → Column X N) (i) :
    (readRows C F i).card = (univ.filter fun x => i ∈ C x).card + (total F).1 i := by
  rw [readRows,card_disjSum]
  simp only [total,Prod.fst_sum,sum_apply,atom,card_filter]

private theorem left_degree [Fintype X] [Fintype Y] (H : SimpleGraph X)
    (F : Y → Column X N) (x) :
    (nbr (assemble H F) (.inl x)).card = (nbr H x).card + (total F).2.1 x := by
  have eq : nbr (assemble H F) (.inl x) =
      (nbr H x).disjSum (univ.filter fun y => x ∈ (F y).2) := by
    ext v
    cases v <;> simp only [nbr,mem_filter,mem_univ,true_and,inl_mem_disjSum,inr_mem_disjSum]
      <;> rfl
  rw [eq,card_disjSum]
  simp only [total,Prod.snd_sum,Prod.fst_sum,sum_apply,atom,card_filter]

private theorem right_degree [Fintype X] [Fintype Y] (H : SimpleGraph X)
    (F : Y → Column X N) (y) :
    (nbr (assemble H F) (.inr y)).card = (F y).2.card := by
  have eq : nbr (assemble H F) (.inr y) = (F y).2.disjSum (∅ : Finset Y) := by
    ext v
    cases v <;> simp only [nbr,mem_filter,mem_univ,true_and,inl_mem_disjSum,inr_mem_disjSum]
      <;> first | rfl | simp [assemble]
  rw [eq,card_disjSum,card_empty,add_zero]

def extend [Fintype Y] (F : Y → Column X N) (T : Finset X) : Finset (X ⊕ Y) :=
  T.disjSum (univ.filter fun y => available (F y) T)

private theorem extend_stable [Fintype Y] {H : SimpleGraph X} {T : Finset X}
    (F : Y → Column X N) (ht : Stable H T) : Stable (assemble H F) (extend F T) := by
  rintro (x | y) hx (z | w) hz <;> simp only [extend,inl_mem_disjSum,inr_mem_disjSum,
    mem_filter,mem_univ,true_and] at hx hz
  · exact ht _ hx _ hz
  · exact hz _ hx
  · exact hx _ hz
  · exact id

private theorem extend_all [Fintype Y] {H : SimpleGraph X} {F : Y → Column X N}
    {S : Finset (X ⊕ Y)} (hs : Stable (assemble H F) S) :
    Stable H S.toLeft ∧ S ⊆ extend F S.toLeft := by
  refine ⟨fun x hx z hz => hs _ (mem_toLeft.mp hx) _ (mem_toLeft.mp hz), ?_⟩
  rintro (x | y) h
  · exact inl_mem_disjSum.mpr (mem_toLeft.mpr h)
  · exact inr_mem_disjSum.mpr (mem_filter.mpr ⟨mem_univ _, fun _ hx => hs _ (mem_toLeft.mp hx) _ h⟩)

def smallCut (C : X → Finset (Fin N)) (m : ℕ) (z : VectorData X N) (T : Finset X) : Prop :=
  ∃ P : Finset (Fin N), N + ((T.filter fun x => touches (C x) P).card + z.2.2 T P) < m + P.card

private theorem cut_iff [Fintype X] [Fintype Y] (C : X → Finset (Fin N))
    (F : Y → Column X N) (T : Finset X) :
    cut (readRows C F) m (extend F T) ↔ smallCut C m (total F) T := by
  unfold cut smallCut
  refine exists_congr fun P => ?_
  have he : (extend F T).filter (hits (readRows C F) P) =
      (T.filter fun x => touches (C x) P).disjSum
        (univ.filter fun y => available (F y) T ∧ touches (F y).1 P) := by
    ext v
    cases v <;> simp only [extend,inl_mem_disjSum,inr_mem_disjSum,mem_filter,mem_univ,true_and]
      <;> simp [hits,touches]
  rw [he,card_disjSum]
  simp only [total,Prod.snd_sum,sum_apply,atom,card_filter]

def demands [Fintype X] (C : X → Finset (Fin N)) (m : ℕ) (z : VectorData X N) :=
  univ.filter fun T : Finset X => T.card ≤ m ∧ ¬smallCut C m z T

private theorem restrict_good {G : SimpleGraph V} {R : Rows V N}
    {J I : Finset (Fin N)} {f : Fin N → V} (hg : Good G R J f) (hi : I ⊆ J) :
    Good G R I f :=
  ⟨fun i h => hg.1 i (hi h),hg.2.1.mono (by intro i h; exact hi h),
    stable_mono hg.2.2 (image_mono f hi)⟩

private def occupied {U : Type} (I : Finset (Fin N)) (f : Fin N → U) := I.image f

private theorem occupied_size {U : Type} (I : Finset (Fin N)) (f : Fin N → U) :
    (occupied I f).card ≤ I.card := card_image_le

theorem demand_iff [Fintype X] [Fintype Y] [Nonempty (X ⊕ Y)]
    (H : SimpleGraph X) (C : X → Finset (Fin N)) (F : Y → Column X N) :
    ¬ Rainbow (assemble H F) (readRows C F) m ↔
      ∀ T ∈ demands C m (total F), ¬ Stable H T := by
  constructor
  · intro bad T ht st
    exact (mem_filter.mp ht).2.2 ((cut_iff C F T).mp (cut_from_bad bad (extend_stable F st)))
  · rintro cover ⟨J,f,hle,hg⟩
    obtain ⟨I,hI,hi⟩ := exists_subset_card_eq hle
    have gi := restrict_good hg hI
    obtain ⟨st,sub⟩ := extend_all gi.2.2
    have hl : (occupied I f).toLeft.card ≤ m :=
      card_toLeft_le.trans ((occupied_size I f).trans hi.le)
    have hc : smallCut C m (total F) (occupied I f).toLeft := by
      by_contra h
      exact cover _ (mem_filter.mpr ⟨mem_univ _,hl,h⟩) st
    have small := cut_forbids gi sub ((cut_iff _ _ _).mpr hc)
    omega

def sizes [Fintype X] (C : X → Finset (Fin N)) (z : VectorData X N) (n : ℕ) :=
  ∀ i, (univ.filter fun x => i ∈ C x).card + z.1 i = n

def budget (k : ℕ) (z : VectorData X N) := fun x => k - z.2.1 x

private theorem read_iff [Fintype X] [Fintype Y] (H : SimpleGraph X)
    (C : X → Finset (Fin N)) (F : Y → Column X N) :
    DegreeBound (assemble H F) k ∧ Valid (assemble H F) (readRows C F) n ↔
    (∀ y, legal k C (F y)) ∧ sizes C (total F) n ∧ (∀ x, (total F).2.1 x ≤ k) ∧
      respects C H ∧ ∀ x, (nbr H x).card ≤ budget k (total F) x := by
  constructor
  · rintro ⟨hd,hr⟩
    have cap (x) := hd (.inl x)
    simp_rw [left_degree] at cap
    refine ⟨?_,?_,fun x => by have := cap x; omega,?_,?_⟩
    · intro y
      refine ⟨(right_degree H F y).symm.le.trans (hd _), ?_⟩
      intro x hx i hi hj
      exact (hr i).2 _ ((left_row _ _ _ _).mpr hi) _ ((right_row _ _ _ _).mpr hj) hx
    · intro i
      exact (row_count C F i).symm.trans (hr i).1
    · intro x u he i hi hj
      exact (hr i).2 _ ((left_row _ _ _ _).mpr hi) _ ((left_row _ _ _ _).mpr hj) he
    · intro x
      unfold budget
      have := cap x
      omega
  · rintro ⟨laws,sz,hk,sep,b⟩
    constructor
    · rintro (x | y)
      · rw [left_degree]
        have hb := b x
        unfold budget at hb
        have := hk x
        omega
      · rw [right_degree]
        exact (laws y).1
    · intro i
      refine ⟨(row_count _ _ _).trans (sz i), ?_⟩
      rintro (x | y) hx (u | w) hu e
      · exact sep x u e i ((left_row _ _ _ _).mp hx) ((left_row _ _ _ _).mp hu)
      · exact (laws w).2 x e i ((left_row _ _ _ _).mp hx) ((right_row _ _ _ _).mp hu)
      · exact (laws y).2 u e i ((left_row _ _ _ _).mp hu) ((right_row _ _ _ _).mp hx)
      · exact e

private theorem encode [Fintype X] [Fintype Y] (G : SimpleGraph (X ⊕ Y))
    (R : Rows (X ⊕ Y) N) (ha : ∀ y z, ¬ G.Adj (.inr y) (.inr z)) :
    ∃ (H : SimpleGraph X) (C : X → Finset (Fin N)) (F : Y → Column X N),
      G = assemble H F ∧ R = readRows C F := by
  let H := G.comap (Sum.inl : X → X ⊕ Y)
  let C := fun x => univ.filter fun i => Sum.inl x ∈ R i
  let F : Y → Column X N := fun y => (univ.filter fun i => Sum.inr y ∈ R i,
    univ.filter fun x => G.Adj (.inl x) (.inr y))
  refine ⟨H,C,F,?_,?_⟩
  · ext u v
    cases u with
    | inl x =>
      cases v with
      | inl z => rfl
      | inr y => simp [assemble,F]
    | inr y =>
      cases v with
      | inl x => simpa [assemble,F] using (G.adj_comm (Sum.inr y) (Sum.inl x))
      | inr z => simp [assemble,ha]
  · funext i
    ext v
    cases v <;> simp [C,F]

/-- The finite obstruction test. It quantifies over no graph. -/
def Certificate (k n m N : ℕ) : Prop :=
  ∃ h a, SizeOK k n m N h a ∧
    ∃ (C : Fin h → Finset (Fin N)) (z : VectorData (Fin h) N), z ∈ profiles k C a ∧
      sizes C z n ∧ (∀ x, z.2.1 x ≤ k) ∧
      discharge C (demands C m z).card (demands C m z) (budget k z)

private theorem encode_test {h a} [Nonempty (Fin h ⊕ Fin a)] (bounds : SizeOK k n m N h a)
    (s : SplitBad k n m N h a) : Certificate k n m N := by
  obtain ⟨G,R,hd,hr,ha,hb⟩ := s
  obtain ⟨H,C,F,rfl,rfl⟩ := encode G R ha
  obtain ⟨laws,sz,hk,sep,b⟩ := (read_iff H C F).mp ⟨hd,hr⟩
  exact ⟨h,a,bounds,C,total F,profiles_iff.mpr ⟨F,laws,rfl⟩,sz,hk,
    (discharge_iff le_rfl).mpr ⟨H,sep,b,(demand_iff H C F).mp hb⟩⟩

theorem lift_test (hn : 0 < n) (cert : Certificate k n m N) :
    ∃ h a, SizeOK k n m N h a ∧ SplitBad k n m N h a := by
  obtain ⟨h,a,bd,C,z,hz,sz,hk,test⟩ := cert
  let : Nonempty (Fin h ⊕ Fin a) := ⟨Sum.inr ⟨0,hn.trans_le bd.2.1⟩⟩
  obtain ⟨F,laws,rfl⟩ := profiles_iff.mp hz
  obtain ⟨H,sep,b,cover⟩ := (discharge_iff le_rfl).mp test
  obtain ⟨hd,hr⟩ := (read_iff H C F).mpr ⟨laws,sz,hk,sep,b⟩
  exact ⟨h,a,bd,assemble H F,readRows C F,hd,hr,fun _ _ e => e,
    (demand_iff H C F).mpr cover⟩

/- Translation back to explicit embeddings of both the vertices and the indices. -/
def DistinctRainbow (G : SimpleGraph V) (R : Rows V N) (m : ℕ) : Prop :=
  ∃ (c : Fin m ↪ Fin N) (f : Fin m ↪ V),
    (∀ j, f j ∈ R (c j)) ∧ G.IsIndepSet (Set.range f)

private theorem distinct_iff {G : SimpleGraph V} {R : Rows V N} (hm : 0 < m) :
    DistinctRainbow G R m ↔ Rainbow G R m := by
  constructor
  · rintro ⟨c,g,hg,hs⟩
    let : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
    let f : Fin N → V := g ∘ Function.invFun c
    have eq (i) : f (c i) = g i := by simp [f,Function.leftInverse_invFun c.injective i]
    refine ⟨univ.image c,f,by simp [card_image_of_injective _ c.injective], ?_,?_,?_⟩
    · intro j hj
      obtain ⟨i,_,rfl⟩ := mem_image.mp hj
      rw [eq]
      exact hg _
    · intro i hi j hj he
      obtain ⟨u,_,rfl⟩ := mem_image.mp hi
      obtain ⟨v,_,rfl⟩ := mem_image.mp hj
      rw [eq,eq] at he
      exact congrArg c (g.injective he)
    · intro u hu v hv e
      obtain ⟨i,_,rfl⟩ := mem_image.mp hu
      obtain ⟨j,_,rfl⟩ := mem_image.mp hv
      exact (G.isIndepSet_iff.mp hs) (show f i ∈ Set.range g from ⟨_,rfl⟩)
        (show f j ∈ Set.range g from ⟨_,rfl⟩) e.ne e
  · rintro ⟨J,f,hsize,hg⟩
    obtain ⟨I,hI,hi⟩ := exists_subset_card_eq hsize
    let e := (equivFinOfCardEq hi).symm
    let c : Fin m ↪ Fin N := ⟨fun i => (e i).val,fun _ _ h => e.injective (Subtype.ext h)⟩
    have cm (i) : c i ∈ J := hI (e i).property
    let g : Fin m ↪ V := ⟨fun i => f (c i),fun i j h => c.injective (hg.2.1 (cm i) (cm j) h)⟩
    refine ⟨c,g,fun i => hg.1 _ (cm i),G.isIndepSet_iff.mpr ?_⟩
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ _
    exact good_nadj hg (cm i) (cm j)

private theorem valid_iff (G : SimpleGraph V) (R : Rows V N) :
    Valid G R n ↔ ∀ i, (R i).card = n ∧ G.IsIndepSet ↑(R i) := by
  refine forall_congr' fun i => and_congr_right fun _ => ?_
  rw [G.isIndepSet_iff]
  exact ⟨fun hs _ hu _ hv _ => hs _ hu _ hv, fun hs _ hu _ hv e => hs hu hv e.ne e⟩

private theorem degree_iff [Fintype V] (G : SimpleGraph V) :
    DegreeBound G k ↔ ∀ x, (G.neighborSet x).ncard ≤ k := by
  apply forall_congr'
  intro x
  have eq : G.neighborSet x = (nbr G x : Set V) := by ext v; simp [nbr]
  rw [eq,Set.ncard_coe_finset]

/-- The required guarantee on all finite simple graphs, with sets indexed separately. -/
def Guarantees (k n m N : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    (∀ x, (G.neighborSet x).ncard ≤ k) →
    ∀ R : Fin N → Finset V, (∀ i, (R i).card = n ∧ G.IsIndepSet ↑(R i)) →
      ∃ (c : Fin m ↪ Fin N) (f : Fin m ↪ V),
        (∀ i, f i ∈ R (c i)) ∧ G.IsIndepSet (Set.range f)

private theorem nonempty_of_rows {G : SimpleGraph V} {R : Rows V N} (hr : Valid G R n)
    (hN : 0 < N) (hn : 0 < n) : Nonempty V := by
  let i : Fin N := ⟨0,hN⟩
  have hp : 0 < (R i).card := by rw [(hr i).1]; exact hn
  obtain ⟨v,_⟩ := card_pos.mp hp
  exact ⟨v⟩

theorem criterion (hm : 0 < m) (hmn : m ≤ n) :
    Guarantees k n m N ↔ m ≤ N ∧ ¬ Certificate k n m N := by
  constructor
  · intro h
    constructor
    · let R : Rows (Fin n) N := fun _ => univ
      have hr : Valid (⊥ : SimpleGraph (Fin n)) R n := by simp [Valid,R,Stable]
      have hd : DegreeBound (⊥ : SimpleGraph (Fin n)) k := by simp [DegreeBound,nbr]
      obtain ⟨c,_⟩ := h (Fin n) ⊥ ((degree_iff _).mp hd) R ((valid_iff _ _).mp hr)
      simpa using Fintype.card_le_of_injective c c.injective
    · intro cert
      obtain ⟨_,_,_,G,R,hd,hr,_,hb⟩ := lift_test (hm.trans_le hmn) cert
      exact hb ((distinct_iff hm).mp (h _ G ((degree_iff _).mp hd) R ((valid_iff _ _).mp hr)))
  · rintro ⟨hN,hno⟩ W inst G hd R hr
    have valid := (valid_iff G R).mpr hr
    let : Nonempty W := nonempty_of_rows valid (hm.trans_le hN) (hm.trans_le hmn)
    apply (distinct_iff hm).mpr
    by_contra hbad
    obtain ⟨a,b,bd,s⟩ := split_bad ((degree_iff G).mpr hd) valid (hm.trans_le hN) hbad hmn hN
    let : Nonempty (Fin a ⊕ Fin b) := ⟨Sum.inr ⟨0,(hm.trans_le hmn).trans_le bd.2.1⟩⟩
    exact hno (encode_test bd s)

/-- An elementary finite stop using Hall cuts and an ordinary system of representatives. -/
def stop (k _n m : ℕ) := (m-1)*(k+1)+1

private theorem at_stop (k : ℕ) (hm : 0 < m) (hmn : m ≤ n) :
    Guarantees k n m (stop k n m) := by
  intro W inst G hd R hr
  apply (distinct_iff hm).mpr
  by_contra bad
  have valid := (valid_iff G R).mpr hr
  let : Nonempty W := nonempty_of_rows valid (by unfold stop; omega) (hm.trans_le hmn)
  have b := label_bound ((degree_iff _).mpr hd) valid bad hmn
  unfold stop at b
  omega

def tests (k n m : ℕ) : Set ℕ :=
  {N | m ≤ N ∧ N ≤ stop k n m ∧ ¬ Certificate k n m N}

def answer (k n m : ℕ) := sInf (tests k n m)

/-- Hou and Miao, Problem 3.1, including arbitrary repeated and overlapping rows. -/
theorem problem_3_1 (k n m : ℕ) (_hk : 3 ≤ k) (hm : 1 ≤ m) (hmn : m ≤ n) :
    IsLeast {N : ℕ | Guarantees k n m N} (answer k n m) := by
  have stopok := (criterion hm hmn).mp (at_stop k hm hmn)
  have ne : (tests k n m).Nonempty := ⟨_,stopok.1,le_rfl,stopok.2⟩
  have least : answer k n m ∈ tests k n m := Nat.sInf_mem ne
  refine ⟨(criterion hm hmn).mpr ⟨least.1,least.2.2⟩,?_⟩
  intro N hN
  by_cases h : N ≤ stop k n m
  · have t := (criterion hm hmn).mp hN
    exact Nat.sInf_le (s := tests k n m) ⟨t.1,h,t.2⟩
  · exact least.2.1.trans (le_of_not_ge h)

/-- The same threshold when the finite vertex type is explicitly numbered. -/
theorem problem_3_1_fin (k n m : ℕ) (hk : 3 ≤ k) (hm : 1 ≤ m) (hmn : m ≤ n) :
    IsLeast {N : ℕ | ∀ (v : ℕ) (G : SimpleGraph (Fin v)),
        (∀ x, (G.neighborSet x).ncard ≤ k) →
        ∀ I : Fin N → Finset (Fin v), (∀ i, (I i).card = n ∧ G.IsIndepSet ↑(I i)) →
        ∃ (c : Fin m ↪ Fin N) (f : Fin m ↪ Fin v),
          (∀ i, f i ∈ I (c i)) ∧ G.IsIndepSet (Set.range f)} (answer k n m) := by
  have least := problem_3_1 k n m hk hm hmn
  refine ⟨fun v => least.1 (Fin v), ?_⟩
  intro N hN
  apply least.2
  intro W inst G hd R hr
  let e := (Fintype.equivFin W).symm
  let H := G.comap e
  let I : Rows (Fin (Fintype.card W)) N := fun i => (R i).map e.symm.toEmbedding
  have hi (i) (v) : v ∈ I i ↔ e v ∈ R i := by simp [I]
  have hdeg : DegreeBound H k := by
    intro x
    refine le_trans (card_le_card_of_injOn e ?_ e.injective.injOn) ((degree_iff _).mpr hd (e x))
    intro v hv
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2⟩
  have valid := (valid_iff G R).mpr hr
  have hv : Valid H I n := by
    intro i
    exact ⟨(card_map _).trans (valid i).1,
      fun x hx y hy => (valid i).2 _ ((hi i x).mp hx) _ ((hi i y).mp hy)⟩
  obtain ⟨c,f,hf,hs⟩ := hN _ H ((degree_iff _).mp hdeg) I ((valid_iff _ _).mp hv)
  refine ⟨c,f.trans e.toEmbedding,fun i => (hi _ _).mp (hf i),G.isIndepSet_iff.mpr ?_⟩
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ _ adj
  have h : H.Adj (f i) (f j) := adj
  exact (H.isIndepSet_iff.mp hs) ⟨i,rfl⟩ ⟨j,rfl⟩ h.ne h

#print axioms support_bound
#print axioms expansion
#print axioms outside_bound
#print axioms discharge_iff
#print axioms profiles_iff
#print axioms demand_iff
#print axioms lift_test
#print axioms criterion
#print axioms problem_3_1
#print axioms problem_3_1_fin
end RainbowProfiles
