import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.WithTopBot
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Order.Lattice
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Bounds.Basic

/-!
A counterexample to q:cm-supports in R. Sanyal, Unconditional Lattices,
arXiv:2612.45590v1. We use augmented simplicial chains over the rational field.
The chain grading counts vertices, including degree zero for the empty face.
-/

noncomputable section
open Set
namespace Sanyal

section Chains
variable {V : Type}

abbrev Chains (V : Type) := List V →₀ ℚ

def gen (l : List V) : Chains V := Finsupp.single l 1

private def push (v : V) : Chains V →ₗ[ℚ] Chains V :=
  Finsupp.linearCombination ℚ (fun l => gen (v :: l))

@[simp] private lemma push_gen (v : V) (l : List V) :
    push v (gen l) = gen (v :: l) := by
  simp [push, gen, Finsupp.linearCombination_single]

/-- The alternating deletion sum, including augmentation on a singleton. -/
def del : List V → Chains V
  | [] => 0
  | v :: l => gen l - push v (del l)

def boundary : Chains V →ₗ[ℚ] Chains V := Finsupp.linearCombination ℚ del

@[simp] private lemma bd_gen (l : List V) : boundary (gen l) = del l := by
  simp [boundary, gen, Finsupp.linearCombination_single]

private lemma extend {S : Set (List V)} {P : Chains V → Prop}
    (zero : P 0) (add : ∀ x y, P x → P y → P (x + y))
    (smul : ∀ (c : ℚ) x, P x → P (c • x))
    (unit : ∀ l ∈ S, P (gen l)) {z : Chains V}
    (hz : z ∈ Finsupp.supported ℚ ℚ S) : P z := by
  rw [Finsupp.supported_eq_span_single] at hz
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, hl, rfl⟩ := hx
    exact unit l hl
  | zero => exact zero
  | add x y _ _ hx hy => exact add x y hx hy
  | smul c x _ hx => exact smul c x hx

private lemma extend_all {P : Chains V → Prop}
    (zero : P 0) (add : ∀ x y, P x → P y → P (x + y))
    (smul : ∀ (c : ℚ) x, P x → P (c • x))
    (unit : ∀ l, P (gen l)) (z : Chains V) : P z := by
  apply extend zero add smul (S := Set.univ) (fun l _ => unit l)
  simp

private lemma bd_push (v : V) (z : Chains V) :
    boundary (push v z) = z - push v (boundary z) := by
  induction z using extend_all with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]; abel
  | smul c x hx => simp only [map_smul, hx, smul_sub]
  | unit l => simp [del]

private lemma bd_bd_gen (l : List V) : boundary (del l) = 0 := by
  induction l with
  | nil => simp [del]
  | cons v l ih => simp [del, bd_push, ih]

theorem boundary_squared (z : Chains V) : boundary (boundary z) = 0 := by
  induction z using extend_all with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]
  | smul c x hx => simp only [map_smul, hx, smul_zero]
  | unit l => simp [bd_bd_gen]

variable [PartialOrder V]

def flags (S : Set V) (n : ℕ) : Set (List V) :=
  {l | l.length = n ∧ l.Pairwise (· < ·) ∧ ∀ v ∈ l, v ∈ S}

def C (S : Set V) (n : ℕ) : Submodule ℚ (Chains V) :=
  Finsupp.supported ℚ ℚ (flags S n)

private lemma gen_mem {l : List V} {S : Set V} {n : ℕ} (hl : l ∈ flags S n) :
    gen l ∈ C S n := Finsupp.single_mem_supported ℚ 1 hl

private lemma Cmono {S T : Set V} (h : S ⊆ T) (n : ℕ) : C S n ≤ C T n :=
  Finsupp.supported_mono fun _ hl => ⟨hl.1, hl.2.1, fun v hv => h (hl.2.2 v hv)⟩

private lemma onC {S : Set V} {n : ℕ} {P : Chains V → Prop}
    (zero : P 0) (add : ∀ x y, P x → P y → P (x + y))
    (smul : ∀ (c : ℚ) x, P x → P (c • x))
    (unit : ∀ l ∈ flags S n, P (gen l)) {z : Chains V} (hz : z ∈ C S n) : P z :=
  extend zero add smul unit hz

private lemma push_mem {S T : Set V} {n : ℕ} {v : V} (hv : v ∈ T)
    (h : ∀ u ∈ S, v < u ∧ u ∈ T) {z : Chains V} (hz : z ∈ C S n) :
    push v z ∈ C T (n+1) := by
  refine onC (P := fun z => push v z ∈ C T (n+1)) ?_ ?_ ?_ ?_ hz
  · simp
  · intro x y hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
  · intro c x hx; rw [map_smul]; exact Submodule.smul_mem _ c hx
  · intro l hl
    rw [push_gen]
    apply gen_mem
    refine ⟨by simp [hl.1], List.pairwise_cons.mpr ⟨fun u hu =>
      (h u (hl.2.2 u hu)).1, hl.2.1⟩, ?_⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact hv
    · exact (h u (hl.2.2 u hu)).2

private lemma del_mem {S : Set V} {l : List V} (hp : l.Pairwise (· < ·))
    (hs : ∀ v ∈ l, v ∈ S) : del l ∈ C S (l.length - 1) := by
  induction l generalizing S with
  | nil => simp [del]
  | cons v l ih =>
    obtain ⟨hlt, hp'⟩ := List.pairwise_cons.mp hp
    have hs' : ∀ w ∈ l, w ∈ S := fun w hw => hs w (List.mem_cons_of_mem _ hw)
    rw [del, List.length_cons, Nat.add_sub_cancel]
    refine Submodule.sub_mem _ (gen_mem ⟨rfl, hp', hs'⟩) ?_
    cases l with
    | nil => simp [del]
    | cons u l =>
      exact push_mem (S := {w | v < w ∧ w ∈ S}) (n := l.length)
        (hs v List.mem_cons_self) (fun _ h => h)
        (ih hp' (fun w hw => ⟨hlt w hw, hs' w hw⟩))

private lemma bd_mem {S : Set V} {n : ℕ} {z : Chains V} (hz : z ∈ C S n) :
    boundary z ∈ C S (n-1) := by
  refine onC (P := fun z => boundary z ∈ C S (n-1)) ?_ ?_ ?_ ?_ hz
  · simp
  · intro x y hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
  · intro c x hx; rw [map_smul]; exact Submodule.smul_mem _ c hx
  · intro l hl; rw [bd_gen, ← hl.1]; exact del_mem hl.2.1 hl.2.2

/-- Reduced homology vanishes in dimensions strictly below t - 1. -/
def ExactBelow (S : Set V) (t : ℕ) : Prop :=
  ∀ n : ℕ, n < t → ∀ z ∈ C S n, boundary z = 0 →
    ∃ w ∈ C S (n+1), boundary w = z


open scoped Classical in
private def coneOp (v : V) : Chains V →ₗ[ℚ] Chains V :=
  Finsupp.linearCombination ℚ (fun l => if v ∈ l then 0 else gen (v :: l))

omit [PartialOrder V] in
private lemma cone_skip {v : V} {l : List V} (h : v ∈ l) :
    coneOp v (gen l) = 0 := by
  simp [coneOp, gen, Finsupp.linearCombination_single, h]

omit [PartialOrder V] in
private lemma cone_add {v : V} {l : List V} (h : v ∉ l) :
    coneOp v (gen l) = push v (gen l) := by
  rw [push_gen]
  simp [coneOp, gen, Finsupp.linearCombination_single, h]

omit [PartialOrder V] in
private lemma cone_push (v : V) (z : Chains V) : coneOp v (push v z) = 0 := by
  induction z using extend_all with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]
  | smul c x hx => simp only [map_smul, hx, smul_zero]
  | unit l => rw [push_gen]; exact cone_skip List.mem_cons_self

private lemma cone_above {v : V} {z : Chains V} {n : ℕ}
    (hz : z ∈ C (Ioi v) n) : coneOp v z = push v z := by
  refine onC (P := fun z => coneOp v z = push v z) ?_ ?_ ?_ ?_ hz
  · simp
  · intro x y hx hy; simp only [map_add, hx, hy]
  · intro c x hx; simp only [map_smul, hx]
  · intro l hl; exact cone_add (fun h => lt_irrefl _ (hl.2.2 v h))

private lemma cone_contract {S : Set V} {v : V} (hv : IsLeast S v)
    {n : ℕ} {z : Chains V} (hz : z ∈ C S n) :
    coneOp v z ∈ C S (n+1) ∧ boundary (coneOp v z) + coneOp v (boundary z) = z := by
  refine onC (P := fun z => coneOp v z ∈ C S (n+1) ∧
    boundary (coneOp v z) + coneOp v (boundary z) = z) ?_ ?_ ?_ ?_ hz
  · simp
  · intro x y hx hy
    simp only [map_add]
    refine ⟨Submodule.add_mem _ hx.1 hy.1, ?_⟩
    rw [add_add_add_comm, hx.2, hy.2]
  · intro c x hx
    simp only [map_smul]
    exact ⟨Submodule.smul_mem _ c hx.1, by rw [← smul_add, hx.2]⟩
  · intro l hl
    by_cases h : v ∈ l
    · rw [cone_skip h, map_zero, zero_add]
      refine ⟨Submodule.zero_mem _, ?_⟩
      cases l with
      | nil => simp at h
      | cons u l =>
        have lt := (List.pairwise_cons.mp hl.2.1).1
        have he : v = u := by
          rcases List.mem_cons.mp h with he | hin
          · exact he
          · exact (not_lt_of_ge (hv.2 (hl.2.2 u List.mem_cons_self)) (lt v hin)).elim
        subst u
        rw [bd_gen, del, map_sub, cone_push, sub_zero,
          cone_add (fun h' => lt_irrefl _ (lt v h')), push_gen]
    · have above : ∀ w ∈ l, v < w := fun w hw =>
        lt_of_le_of_ne (hv.2 (hl.2.2 w hw)) (fun e => h (e.symm ▸ hw))
      have ht : gen l ∈ C (Ioi v) n := gen_mem ⟨hl.1, hl.2.1, above⟩
      rw [cone_add h, bd_push, cone_above (bd_mem ht), sub_add_cancel]
      exact ⟨push_mem (S := S ∩ Ioi v) hv.1 (fun _ he => ⟨he.2, he.1⟩)
        (gen_mem ⟨hl.1, hl.2.1, fun w hw => ⟨hl.2.2 w hw, above w hw⟩⟩), rfl⟩

private lemma cone_exact {S : Set V} {v : V} (hv : IsLeast S v) (n : ℕ) :
    ExactBelow S n := by
  intro k _ z hz h
  obtain ⟨hc, he⟩ := cone_contract hv hz
  exact ⟨_, hc, by simpa [h] using he⟩

private lemma bd_empty {S : Set V} {z : Chains V} (hz : z ∈ C S 0) : boundary z = 0 := by
  refine onC (P := fun z => boundary z = 0) ?_ ?_ ?_ ?_ hz
  · simp
  · intro x y hx hy; simp [hx, hy]
  · intro c x hx; simp [hx]
  · intro l hl; have he := List.length_eq_zero_iff.mp hl.1; simp [he, del]

private lemma glue {A B : Set V} {t : ℕ}
    (hsep : ∀ a ∈ A, ∀ b ∈ B, a ≤ b ∨ b ≤ a → a ∈ B ∨ b ∈ A)
    (ha : ExactBelow A t) (hb : ExactBelow B t) (hi : ExactBelow (A ∩ B) (t-1)) :
    ExactBelow (A ∪ B) t := by
  intro n hn z hz hd
  have split : flags (A ∪ B) n ⊆ flags A n ∪ flags B n := by
    intro l hl
    by_cases h : ∀ v ∈ l, v ∈ A
    · exact Or.inl ⟨hl.1, hl.2.1, h⟩
    push Not at h
    obtain ⟨b, hbl, hbA⟩ := h
    have hbB := (hl.2.2 b hbl).resolve_left hbA
    right
    refine ⟨hl.1, hl.2.1, fun a hal => ?_⟩
    rcases hl.2.2 a hal with haA | haB
    · have cmp : a ≤ b ∨ b ≤ a := by
        obtain ⟨i, hi', rfl⟩ := List.mem_iff_getElem.mp hal
        obtain ⟨j, hj', rfl⟩ := List.mem_iff_getElem.mp hbl
        rcases lt_trichotomy i j with h | rfl | h
        · exact Or.inl (List.pairwise_iff_getElem.mp hl.2.1 i j hi' hj' h).le
        · exact Or.inl le_rfl
        · exact Or.inr (List.pairwise_iff_getElem.mp hl.2.1 j i hj' hi' h).le
      exact (hsep a haA b hbB cmp).resolve_right hbA
    · exact haB
  have hz' : z ∈ C A n ⊔ C B n := by
    unfold C
    rw [← Finsupp.supported_union]
    exact Finsupp.supported_mono split hz
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hz'
  rw [map_add] at hd
  have correct : ∃ w ∈ C (A ∩ B) n, boundary w = boundary x := by
    cases n with
    | zero => exact ⟨0, Submodule.zero_mem _, by rw [map_zero, bd_empty hx]⟩
    | succ k =>
      have hm : boundary x ∈ C (A ∩ B) k := by
        have h1 : boundary x ∈ C A k := bd_mem hx
        have h2 : boundary x ∈ C B k := by
          rw [eq_neg_of_add_eq_zero_left hd]
          exact Submodule.neg_mem _ (bd_mem hy)
        have hsub : flags A k ∩ flags B k ⊆ flags (A ∩ B) k :=
          fun _ h => ⟨h.1.1, h.1.2.1, fun v hv => ⟨h.1.2.2 v hv, h.2.2.2 v hv⟩⟩
        apply Finsupp.supported_mono hsub
        rw [Finsupp.supported_inter]
        exact ⟨h1, h2⟩
      exact hi k (by omega) _ hm (boundary_squared x)
  obtain ⟨w, hw, he⟩ := correct
  obtain ⟨u, hu, heu⟩ := ha n hn (x - w)
    (Submodule.sub_mem _ hx (Cmono inter_subset_left _ hw)) (by rw [map_sub, he, sub_self])
  obtain ⟨v, hv, hev⟩ := hb n hn (w + y)
    (Submodule.add_mem _ (Cmono inter_subset_right _ hw) hy) (by rw [map_add, he, hd])
  refine ⟨u+v, Submodule.add_mem _ (Cmono subset_union_left _ hu)
    (Cmono subset_union_right _ hv), ?_⟩
  rw [map_add, heu, hev]
  abel

end Chains
#print axioms boundary_squared


section Cover
variable {V E : Type} [PartialOrder V] [DecidableEq E]

/-- A cover of an ordered vertex set by principal upward sets.
The marked generators form an initially compatible family. -/
private structure Cover (V E : Type) [PartialOrder V] [DecidableEq E] where
  U : Set V
  tags : V → Finset E
  all : Finset E
  marked : Finset E
  feasible : Finset E → Prop
  mono : ∀ x ∈ U, ∀ y ∈ U, x ≤ y → tags x ⊆ tags y
  covers : ∀ x ∈ U, ∃ a ∈ all, a ∈ tags x
  downward : ∀ D D', D' ⊆ D → feasible D → feasible D'
  witness : ∀ D, D ⊆ all → ∀ x ∈ U, D ⊆ tags x → feasible D
  principal : ∀ D, D ⊆ all → D.Nonempty → feasible D →
    ∃ v, IsLeast {x | x ∈ U ∧ D ⊆ tags x} v
  marked_sub : marked ⊆ all
  initial : feasible marked
  exchange : ∀ D, D ⊆ all → ∀ B, B ⊆ marked → ∀ a ∈ all, a ∉ D →
    feasible (D ∪ B) → feasible (insert a D) →
    ∃ B' ⊆ B, B.card ≤ B'.card + 1 ∧ feasible (insert a D ∪ B')

private def region (c : Cover V E) (Y : Set V) (D F : Finset E) : Set V :=
  {v | v ∈ Y ∨ (v ∈ c.U ∧ D ⊆ c.tags v ∧ ∃ a ∈ F, a ∈ c.tags v)}

private lemma region_union (c : Cover V E) (Y : Set V) (D F : Finset E) (a : E) :
    region c Y D (insert a F) = region c Y D F ∪ region c Y D {a} := by
  ext v
  simp only [region, Set.mem_ofPred_eq, Set.mem_union, Finset.mem_insert,
    Finset.mem_singleton]
  grind

private lemma region_inter (c : Cover V E) (Y : Set V) (D F : Finset E) (a : E) :
    region c Y D F ∩ region c Y D {a} = region c Y (insert a D) F := by
  ext v
  simp only [region, Set.mem_ofPred_eq, Set.mem_inter_iff, Finset.insert_subset_iff,
    Finset.mem_singleton]
  grind

private lemma region_sep (c : Cover V E) (Y : Set V) (D F G : Finset E) :
    ∀ x ∈ region c Y D F, ∀ y ∈ region c Y D G,
      x ≤ y ∨ y ≤ x → x ∈ region c Y D G ∨ y ∈ region c Y D F := by
  rintro x (hx | ⟨hx, hDx, a, ha, hax⟩) y hy hxy
  · exact Or.inl (Or.inl hx)
  rcases hy with hy | ⟨hy, hDy, b, hb, hby⟩
  · exact Or.inr (Or.inl hy)
  rcases hxy with h | h
  · exact Or.inr (Or.inr ⟨hy, hDy, a, ha, c.mono x hx y hy h hax⟩)
  · exact Or.inl (Or.inr ⟨hx, hDx, b, hb, c.mono y hy x hx h hby⟩)

private lemma region_single (c : Cover V E) (Y : Set V)
    (above : ∀ x ∈ c.U, ∀ y ∈ Y, x ≤ y)
    {D : Finset E} {a : E} (hD : D ⊆ c.all) (ha : a ∈ c.all)
    (h : c.feasible (insert a D)) (t : ℕ) :
    ExactBelow (region c Y D {a}) t := by
  obtain ⟨v, ⟨hU, hs⟩, hl⟩ := c.principal _ (Finset.insert_subset ha hD)
    (Finset.insert_nonempty ..) h
  refine cone_exact (v := v) ⟨Or.inr ⟨hU, (Finset.insert_subset_iff.mp hs).2, a,
      Finset.mem_singleton_self _, (Finset.insert_subset_iff.mp hs).1⟩, ?_⟩ _
  rintro y (hy | ⟨hy, hd, b, hb, hb'⟩)
  · exact above v hU y hy
  · obtain rfl := Finset.mem_singleton.mp hb
    exact hl ⟨hy, Finset.insert_subset hb' hd⟩

private lemma region_omit (c : Cover V E) (Y : Set V) (D F : Finset E)
    {a : E} (hD : D ⊆ c.all) (ha : a ∈ c.all) (hne : ¬c.feasible (insert a D)) :
    region c Y D (insert a F) = region c Y D F := by
  rw [region_union]
  apply Set.union_eq_self_of_subset_right
  rintro x (hx | ⟨hx, hd, b, hb, hb'⟩)
  · exact Or.inl hx
  · obtain rfl := Finset.mem_singleton.mp hb
    exact (hne (c.witness _ (Finset.insert_subset ha hD) x hx
      (Finset.insert_subset hb' hd))).elim

private lemma exact_weaken {S : Set V} {m n : ℕ} (h : ExactBelow S n) (hle : m ≤ n) :
    ExactBelow S m := fun i hi => h i (lt_of_lt_of_le hi hle)

-- Delete an unmarked generator whenever possible. Its intersection with the
-- old family has the same description after the prefix D is enlarged. If
-- all generators are marked, a common feasible join suffices in every degree.
private lemma region_exact (c : Cover V E) (Y : Set V)
    (above : ∀ x ∈ c.U, ∀ y ∈ Y, x ≤ y) {k : ℕ} (hY : ExactBelow Y k)
    (F : Finset E) (hF : F ⊆ c.all) (D : Finset E) (hD : D ⊆ c.all)
    (hd : Disjoint F D) (B : Finset E) (hB : B ⊆ F) (hm : B ⊆ c.marked)
    (hf : c.feasible (D ∪ B)) (n : ℕ)
    (hsize : n ≤ B.card ∨ (B = F ∧ B.Nonempty)) :
    ExactBelow (region c Y D F) (k+n) := by
  induction F using Finset.strongInductionOn generalizing D B n with
  | _ F ih =>
    by_cases heq : B = F
    · subst B
      rcases F.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
      · have hn : n = 0 := by simpa using hsize
        simpa [region, hn] using hY
      let G := F.erase a
      have hg : G ⊂ F := Finset.erase_ssubset ha
      have hu : insert a G = F := Finset.insert_erase ha
      have hnew : c.feasible (insert a D) := c.downward _ _
        (Finset.insert_subset (Finset.mem_union_right D ha) Finset.subset_union_left) hf
      have hs := region_single c Y above hD (hF ha) hnew (k+n)
      rcases G.eq_empty_or_nonempty with h0 | h1
      · rw [← hu, h0]
        exact hs
      have hdis : Disjoint G (insert a D) := by
        refine Finset.disjoint_left.mpr fun x hx hxin => ?_
        rcases Finset.mem_insert.mp hxin with rfl | h
        · exact (Finset.mem_erase.mp hx).1 rfl
        · exact Finset.disjoint_left.mp hd (hg.1 hx) h
      have hsu : insert a D ∪ G ⊆ D ∪ F := Finset.union_subset
        (Finset.insert_subset (Finset.mem_union_right D ha) Finset.subset_union_left)
        (hg.1.trans Finset.subset_union_right)
      have hleft := ih G hg (hg.1.trans hF) D hD (hd.mono_left hg.1)
        G (Finset.Subset.refl _) (hg.1.trans hm)
        (c.downward _ _ (Finset.union_subset_union (Finset.Subset.refl _) hg.1) hf)
        n (Or.inr ⟨rfl, h1⟩)
      have hinter := ih G hg (hg.1.trans hF) (insert a D)
        (Finset.insert_subset (hF ha) hD) hdis G (Finset.Subset.refl _) (hg.1.trans hm)
        (c.downward _ _ hsu hf) n (Or.inr ⟨rfl, h1⟩)
      rw [← hu, region_union]
      apply glue (region_sep c Y D G {a}) hleft hs
      rw [region_inter]
      exact exact_weaken hinter (by omega)
    · have hn := hsize.resolve_right (fun h => heq h.1)
      obtain ⟨a, ha, hab⟩ := Finset.not_subset.mp (show ¬ F ⊆ B from
        fun h => heq (Finset.Subset.antisymm hB h))
      let G := F.erase a
      have hg : G ⊂ F := Finset.erase_ssubset ha
      have hu : insert a G = F := Finset.insert_erase ha
      have hbg : B ⊆ G := Finset.subset_erase.mpr ⟨hB, hab⟩
      have hleft := ih G hg (hg.1.trans hF) D hD (hd.mono_left hg.1) B hbg hm hf
        n (Or.inl hn)
      by_cases hnew : c.feasible (insert a D)
      · obtain ⟨B', hb', hs', hf'⟩ := c.exchange D hD B hm a (hF ha)
          (Finset.disjoint_left.mp hd ha) hf hnew
        have hdis : Disjoint G (insert a D) := by
          refine Finset.disjoint_left.mpr fun x hx hxin => ?_
          rcases Finset.mem_insert.mp hxin with rfl | h
          · exact (Finset.mem_erase.mp hx).1 rfl
          · exact Finset.disjoint_left.mp hd (hg.1 hx) h
        have hinter := ih G hg (hg.1.trans hF) (insert a D)
          (Finset.insert_subset (hF ha) hD) hdis B' (hb'.trans hbg) (hb'.trans hm)
          hf' (n-1) (Or.inl (by omega))
        rw [← hu, region_union]
        apply glue (region_sep c Y D G {a}) hleft (region_single c Y above hD (hF ha) hnew _)
        rw [region_inter]
        exact exact_weaken hinter (by omega)
      · rw [← hu, region_omit c Y D G hD (hF ha) hnew]
        exact hleft

/-- Extra vertices strictly above the entire interval may be retained.
This lets us concatenate interval calculations for arbitrary links. -/
def Strong (S : Set V) (n : ℕ) : Prop :=
  ∀ Y : Set V, ∀ k : ℕ, (∀ x ∈ S, ∀ y ∈ Y, x ≤ y) → ExactBelow Y k →
    ExactBelow (S ∪ Y) (k+n)

private lemma cover_strong (c : Cover V E) (n : ℕ)
    (hsize : n ≤ c.marked.card ∨ (c.marked = c.all ∧ c.marked.Nonempty)) :
    Strong c.U n := by
  intro Y k above hY
  have he : region c Y ∅ c.all = c.U ∪ Y := by
    ext x
    constructor
    · rintro (h | ⟨h, _⟩)
      · exact Or.inr h
      · exact Or.inl h
    · rintro (hx | hx)
      · exact Or.inr ⟨hx, Finset.empty_subset _, c.covers x hx⟩
      · exact Or.inl hx
  rw [← he]
  exact region_exact c Y above hY c.all (Finset.Subset.refl _) ∅ (Finset.empty_subset _)
    (by simp) c.marked c.marked_sub (Finset.Subset.refl _) (by simpa using c.initial)
    n hsize

end Cover


/-! The finite meet-semilattice, with one new maximum. -/

abbrev I := Fin 4
abbrev Mask := Finset I

def j (i : I) : I := if i = 0 then 1 else 0

private lemma j_ne (i : I) : j i ≠ i := by
  unfold j
  split <;> grind

inductive Tag where
  | pin (i : I) (s b : Bool)
  | wing (i : I) (s : Bool) (k : I) (t : Bool)
  | free (c : I) (g : Mask)
  deriving DecidableEq, Fintype

open Tag
abbrev Bag := Finset Tag

def agree : Tag → Tag → Prop
  | free c g, free d h => c = d → g = h
  | free .., _ => True
  | _, free .. => True
  | pin i s _, pin i' s' _ => i = i' ∧ s = s'
  | pin i s _, wing i' s' _ _ => i = i' ∧ s = s'
  | wing i s _ _, pin i' s' _ => i = i' ∧ s = s'
  | wing i s k t, wing i' s' k' t' => i = i' ∧ s = s' ∧ (k = k' → t = t')

def ready (x : Bag) : Tag → Prop
  | wing i s k _ => k ≠ i ∧ k ≠ j i ∧ ∀ b, pin i s b ∈ x
  | _ => True

structure Valid (x : Bag) : Prop where
  ready_mem : ∀ e ∈ x, ready x e
  pair : ∀ e ∈ x, ∀ f ∈ x, agree e f
  bound : x.card ≤ 4

abbrev Face := {x : Bag // Valid x}
abbrev L := WithTop Face

private lemma ready_mono {x y : Bag} (h : x ⊆ y) {e : Tag} (hr : ready x e) :
    ready y e := by
  cases e with
  | wing _ _ _ _ => exact ⟨hr.1, hr.2.1, fun b => h (hr.2.2 b)⟩
  | _ => trivial

private lemma agree_symm {e f : Tag} (h : agree e f) : agree f e := by
  cases e <;> cases f <;> simp only [agree] at * <;> grind

private lemma agree_refl (e : Tag) : agree e e := by cases e <;> simp [agree]

private lemma valid_add {x : Bag} (hx : Valid x) (e : Tag) (hr : ready x e)
    (ha : ∀ f ∈ x, agree e f) (hn : x.card < 4) : Valid (insert e x) := by
  constructor
  · intro t ht
    apply ready_mono (Finset.subset_insert _ _)
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact hr
    · exact hx.ready_mem _ ht
  · intro a h b g
    rcases Finset.mem_insert.mp h with rfl | h₁ <;> rcases Finset.mem_insert.mp g with rfl | g₁
    · exact agree_refl _
    · exact ha _ g₁
    · exact agree_symm (ha _ h₁)
    · exact hx.pair _ h₁ _ g₁
  · exact (Finset.card_insert_le ..).trans hn

private lemma valid_in {x y : Bag} (hx : Valid x) (hy : Valid y) (h : x ⊆ y)
    {e : Tag} (he : e ∈ y) (hr : ready x e) (he' : e ∉ x) :
    Valid (insert e x) := by
  have hs : x ⊂ y := ⟨h, fun h' => he' (h' he)⟩
  exact valid_add hx e hr (fun _ hf => hy.pair e he _ (h hf))
    (lt_of_lt_of_le (Finset.card_lt_card hs) hy.bound)

private lemma valid_empty : Valid ∅ := by
  constructor <;> simp

def base : Face := ⟨∅, valid_empty⟩
def lo : L := ↑base
def hi : L := ⊤

def tags : L → Bag := WithTop.recTopCoe ∅ (fun x : Face => x.val)

@[simp] private lemma tags_coe (x : Face) : tags (x : L) = x.val := rfl

private lemma coe_le {x y : Face} : (x : L) ≤ (y : L) ↔ x.val ⊆ y.val :=
  WithTop.coe_le_coe

private lemma coe_lt {x y : Face} : (x : L) < (y : L) ↔ x.val ⊂ y.val :=
  WithTop.coe_lt_coe

private lemma lo_le (u : L) : lo ≤ u := by
  induction u using WithTop.recTopCoe with
  | top => exact le_top
  | coe x => exact coe_le.mpr (Finset.empty_subset _)

private lemma inter_valid (x y : Face) : Valid (x.val ∩ y.val) := by
  constructor
  · intro e he
    obtain ⟨hx, hy⟩ := Finset.mem_inter.mp he
    have hr := x.property.ready_mem e hx
    have hs := y.property.ready_mem e hy
    cases e with
    | wing _ _ _ _ => exact ⟨hr.1, hr.2.1, fun b =>
        Finset.mem_inter.mpr ⟨hr.2.2 b, hs.2.2 b⟩⟩
    | _ => trivial
  · exact fun _ ha _ hb => x.property.pair _ (Finset.mem_inter.mp ha).1 _
      (Finset.mem_inter.mp hb).1
  · exact (Finset.card_le_card Finset.inter_subset_left).trans x.property.bound

private lemma union_valid (x y z : Face) (hx : x.val ⊆ z.val) (hy : y.val ⊆ z.val) :
    Valid (x.val ∪ y.val) := by
  have hu := Finset.union_subset hx hy
  constructor
  · intro e he
    rcases Finset.mem_union.mp he with h | h
    · exact ready_mono Finset.subset_union_left (x.property.ready_mem _ h)
    · exact ready_mono Finset.subset_union_right (y.property.ready_mem _ h)
  · exact fun _ ha _ hb => z.property.pair _ (hu ha) _ (hu hb)
  · exact (Finset.card_le_card hu).trans z.property.bound

/-- Meets and joins in a specified subset, taken with the ambient order.
The lower and upper bounds are tested even against points outside the subset. -/
def Sublattice {V : Type} [PartialOrder V] (S : Set V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S,
    (∃ m ∈ S, m ≤ x ∧ m ≤ y ∧ ∀ z, z ≤ x → z ≤ y → z ≤ m) ∧
    (∃ w ∈ S, x ≤ w ∧ y ≤ w ∧ ∀ z, x ≤ z → y ≤ z → w ≤ z)

private lemma lattice_all : Sublattice (Set.univ : Set L) := by
  intro x _ y _
  induction x using WithTop.recTopCoe with
  | top =>
    exact ⟨⟨y, trivial, le_top, le_rfl, fun _ _ h => h⟩,
      ⟨⊤, trivial, le_rfl, le_top, fun _ h _ => h⟩⟩
  | coe x =>
    induction y using WithTop.recTopCoe with
    | top =>
      exact ⟨⟨x, trivial, le_rfl, le_top, fun _ h _ => h⟩,
        ⟨⊤, trivial, le_top, le_rfl, fun _ _ h => h⟩⟩
    | coe y =>
      constructor
      · let m : Face := ⟨_, inter_valid x y⟩
        refine ⟨m, trivial, coe_le.mpr Finset.inter_subset_left,
          coe_le.mpr Finset.inter_subset_right, ?_⟩
        intro z
        induction z using WithTop.recTopCoe with
        | top => intro h; exact (not_le_of_gt (WithTop.coe_lt_top x) h).elim
        | coe z =>
          exact fun h g => coe_le.mpr (Finset.subset_inter (coe_le.mp h) (coe_le.mp g))
      · by_cases h : Valid (x.val ∪ y.val)
        · let w : Face := ⟨_, h⟩
          refine ⟨w, trivial, coe_le.mpr Finset.subset_union_left,
            coe_le.mpr Finset.subset_union_right, ?_⟩
          intro z
          induction z using WithTop.recTopCoe with
          | top => exact fun _ _ => le_top
          | coe z =>
            exact fun h g => coe_le.mpr (Finset.union_subset (coe_le.mp h) (coe_le.mp g))
        · refine ⟨⊤, trivial, le_top, le_top, ?_⟩
          intro z
          induction z using WithTop.recTopCoe with
          | top => exact fun _ _ => le_rfl
          | coe z => exact fun a b => (h (union_valid x y z (coe_le.mp a) (coe_le.mp b))).elim


/-! The sign action. A mask represents the product indexed by a subset. -/
open scoped symmDiff

def turn (g : Mask) (i : I) (b : Bool) : Bool := if i ∈ g then !b else b

def move (g : Mask) : Tag → Tag
  | pin i s b => pin i (turn g i s) (turn g (j i) b)
  | wing i s k t => wing i (turn g i s) k (turn g k t)
  | free c h => free c (g ∆ h)

private lemma turn_mul (g h : Mask) (i : I) (b : Bool) :
    turn g i (turn h i b) = turn (g ∆ h) i b := by
  by_cases hg : i ∈ g <;> by_cases hh : i ∈ h <;> simp [turn, Finset.mem_symmDiff, hg, hh]

private lemma move_mul (g h : Mask) (e : Tag) :
    move g (move h e) = move (g ∆ h) e := by
  cases e <;> simp [move, turn_mul, symmDiff_assoc]

@[simp] private lemma move_id (e : Tag) : move ∅ e = e := by
  cases e <;> simp [move, turn]

private lemma move_inv (g : Mask) : Function.Involutive (move g) := by
  intro e
  rw [move_mul, symmDiff_self]
  exact move_id _

private lemma move_agree (g : Mask) {e f : Tag} (h : agree e f) :
    agree (move g e) (move g f) := by
  cases e <;> cases f <;> simp only [agree, move] at * <;> grind

private lemma move_valid (g : Mask) (x : Face) : Valid (x.val.image (move g)) := by
  constructor
  · intro e he
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
    have hr := x.property.ready_mem a ha
    cases a with
    | wing i s k t =>
      refine ⟨hr.1, hr.2.1, fun b => ?_⟩
      exact Finset.mem_image.mpr ⟨pin i s (turn g (j i) b), hr.2.2 _,
        by simp [move, turn]; split <;> simp_all⟩
    | _ => trivial
  · intro e he f hf
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hf
    exact move_agree g (x.property.pair a ha b hb)
  · exact Finset.card_image_le.trans x.property.bound

def rotate (g : Mask) (x : Face) : Face := ⟨_, move_valid g x⟩

def action (g : Mask) : L → L :=
  WithTop.recTopCoe ⊤ (fun x : Face => ↑(rotate g x))

@[simp] private lemma act_coe (g : Mask) (x : Face) :
    action g x = (rotate g x : L) := rfl

@[simp] private lemma act_top (g : Mask) : action g ⊤ = ⊤ := rfl

private lemma action_mul (g h : Mask) (x : L) :
    action g (action h x) = action (g ∆ h) x := by
  induction x using WithTop.recTopCoe with
  | top => rfl
  | coe x =>
    simp only [act_coe, WithTop.coe_inj]
    apply Subtype.ext
    change (x.val.image (move h)).image (move g) = _
    simp [Finset.image_image, Function.comp_def, move_mul, rotate]

private lemma action_id (x : L) : action ∅ x = x := by
  induction x using WithTop.recTopCoe with
  | top => rfl
  | coe x =>
    simp only [act_coe, WithTop.coe_inj]
    apply Subtype.ext
    simp [rotate, show move ∅ = id from funext move_id]

private lemma action_inv (g : Mask) : Function.Involutive (action g) := by
  intro x
  rw [action_mul, symmDiff_self]
  exact action_id _

private lemma action_mono (g : Mask) : Monotone (action g) := by
  intro x y h
  induction y using WithTop.recTopCoe with
  | top => exact le_top
  | coe y =>
    induction x using WithTop.recTopCoe with
    | top => exact (not_le_of_gt (WithTop.coe_lt_top y) h).elim
    | coe x => exact coe_le.mpr (Finset.image_mono (move g) (coe_le.mp h))

def allowed (D : Mask) (x : Bag) : Tag → Prop
  | free .. => D = ∅
  | pin i s _ => i ∉ D ∧ (j i ∈ D → ∀ b, pin i s b ∈ x)
  | wing i _ k _ => i ∉ D ∧ k ∉ D

def Stable (D : Mask) (x : Bag) := ∀ e ∈ x, allowed D x e

private lemma allowed_mono {D : Mask} {x y : Bag} (h : x ⊆ y) {e : Tag}
    (ha : allowed D x e) : allowed D y e := by
  cases e with
  | pin _ _ _ => exact ⟨ha.1, fun hj b => h (ha.2 hj b)⟩
  | _ => exact ha

private lemma turn_eq (g : Mask) (i : I) (s : Bool) :
    turn g i s = s ↔ i ∉ g := by
  by_cases h : i ∈ g <;> cases s <;> simp [turn, h]

private lemma stable_iff (D : Mask) (x : Face) :
    Stable D x.val ↔ ∀ e ∈ x.val, move D e ∈ x.val := by
  constructor
  · intro hs e he
    have ha := hs e he
    cases e with
    | free c g =>
      change D = ∅ at ha
      simpa [ha] using he
    | pin i s b =>
      simp only [move, (turn_eq D i s).mpr ha.1]
      by_cases hj : j i ∈ D
      · exact ha.2 hj _
      · rwa [(turn_eq D (j i) b).mpr hj]
    | wing i s k t => rwa [move, (turn_eq D i s).mpr ha.1, (turn_eq D k t).mpr ha.2]
  · intro h e he
    have ha := x.property.pair _ (h e he) e he
    cases e with
    | free c g =>
      change D = ∅
      have heq : D ∆ g = g := ha rfl
      exact (symmDiff_left_inj (b := g)).mp (heq.trans (show g = (∅ : Mask) ∆ g by ext; simp [Finset.mem_symmDiff]))
    | pin i s b =>
      have hi := (turn_eq D i s).mp ha.2
      refine ⟨hi, ?_⟩
      intro hj b'
      have ht := h (pin i s b) he
      simp only [move, turn, if_neg hi, if_pos hj] at ht
      cases b <;> cases b' <;> first | exact he | exact ht
    | wing i s k t =>
      exact ⟨(turn_eq D i s).mp ha.2.1, (turn_eq D k t).mp (ha.2.2 rfl)⟩

private lemma fixed_face (g : Mask) (x : Face) :
    action g x = (x : L) ↔ Stable g x.val := by
  rw [stable_iff, act_coe, WithTop.coe_inj, Subtype.ext_iff]
  change x.val.image (move g) = x.val ↔ _
  constructor
  · intro h e he
    exact h ▸ Finset.mem_image_of_mem (move g) he
  · intro h
    apply Finset.Subset.antisymm
    · exact Finset.image_subset_iff.mpr h
    · exact fun e he => Finset.mem_image.mpr ⟨move g e, h e he, move_inv g e⟩

private lemma stable_single (g : Mask) (x : Bag) :
    Stable g x ↔ ∀ i ∈ g, Stable {i} x := by
  constructor
  · intro h i hi e he
    have ha := h e he
    cases e <;> simp only [allowed, Finset.mem_singleton] at * <;> grind
  · intro h e he
    have ha : ∀ i ∈ g, allowed {i} x e := fun i hi => h i hi e he
    cases e with
    | free c t =>
      change g = ∅
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      exact Finset.singleton_ne_empty i (ha i hi)
    | pin i s b =>
      exact ⟨fun hi => (ha i hi).1 (Finset.mem_singleton_self _),
        fun hj => (ha (j i) hj).2 (Finset.mem_singleton_self _)⟩
    | wing i s k t =>
      exact ⟨fun hi => (ha i hi).1 (Finset.mem_singleton_self _),
        fun hk => (ha k hk).2 (Finset.mem_singleton_self _)⟩

def fixed {V : Type} {d : ℕ} (a : Finset (Fin d) → V → V) (D : Finset (Fin d)) : Set V := {x | ∀ i ∈ D, a {i} x = x}

private lemma product_fixed (g : Mask) (x : L) :
    action g x = x ↔ x ∈ fixed action g := by
  induction x using WithTop.recTopCoe with
  | top => simp [fixed]
  | coe x => simp only [fixed, Set.mem_ofPred_eq, fixed_face, stable_single g]

private lemma fixed_coe (g : Mask) (x : Face) :
    (x : L) ∈ fixed action g ↔ Stable g x.val := (product_fixed _ _).symm.trans (fixed_face _ _)

private lemma fixed_lattice (D : Mask) : Sublattice (fixed action D) := by
  intro x hx y hy
  have ax := (product_fixed D x).mpr hx
  have ay := (product_fixed D y).mpr hy
  obtain ⟨⟨m, _, hmx, hmy, hm⟩, ⟨w, _, hxw, hyw, hw⟩⟩ := lattice_all x trivial y trivial
  have lm : action D m ≤ m := hm _ (by simpa [ax] using action_mono D hmx)
    (by simpa [ay] using action_mono D hmy)
  have lw : w ≤ action D w := hw _ (by simpa [ax] using action_mono D hxw)
    (by simpa [ay] using action_mono D hyw)
  exact ⟨⟨m, (product_fixed _ _).mp (le_antisymm lm
      (by simpa [action_inv D m] using action_mono D lm)), hmx, hmy, hm⟩,
    ⟨w, (product_fixed _ _).mp (le_antisymm
      (by simpa [action_inv D w] using action_mono D lw) lw), hxw, hyw, hw⟩⟩


/-! Ranks in fixed sections. The double pin is one step if j is disabled. -/

open scoped Classical in
def loss (D : Mask) (x : Bag) : ℕ :=
  if ∃ i s b, pin i s b ∈ x ∧ j i ∈ D then 1 else 0

def weight (D : Mask) (x : Bag) : ℕ := x.card - loss D x
def active (D : Mask) : Mask := Finset.univ \ D

def rank (D : Mask) : L → ℕ :=
  WithTop.recTopCoe ((active D).card + 1) (fun x : Face => weight D x.val)

@[simp] private lemma active_mem {i : I} {D : Mask} : i ∈ active D ↔ i ∉ D := by
  simp [active]

private lemma active_size (D : Mask) : (active D).card = 4 - D.card := by
  rw [active, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  simp [I]

private lemma active_lt {D : Mask} (hD : D ≠ ∅) : (active D).card < 4 := by
  rw [active_size]
  have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hD)
  omega

private lemma pin_in {D : Mask} (hD : D ≠ ∅) {x : Bag} (hx : Valid x)
    (hs : Stable D x) (hp : x.Nonempty) : ∃ i s b, pin i s b ∈ x := by
  obtain ⟨e, he⟩ := hp
  cases e with
  | free _ _ => exact (hD (hs _ he)).elim
  | pin i s b => exact ⟨i, s, b, he⟩
  | wing i s k t => exact ⟨i, s, false, (hx.ready_mem _ he).2.2 false⟩

private lemma loss_pin {D : Mask} {x : Bag} (hx : Valid x)
    {i : I} {s b : Bool} (ha : pin i s b ∈ x) :
    loss D x = if j i ∈ D then 1 else 0 := by
  unfold loss
  have he : (∃ k t c, pin k t c ∈ x ∧ j k ∈ D) ↔ j i ∈ D := by
    constructor
    · rintro ⟨k, t, c, h, hk⟩
      rwa [← (show k = i from (hx.pair _ h _ ha).1)]
    · exact fun h => ⟨i, s, b, ha, h⟩
  simp only [he]

@[simp] private lemma loss_none (x : Bag) : loss ∅ x = 0 := by simp [loss]
@[simp] private lemma weight_none (x : Bag) : weight ∅ x = x.card := by simp [weight]
@[simp] private lemma weight_zero (D : Mask) : weight D ∅ = 0 := by simp [weight]

private lemma loss_sub {D : Mask} {x y : Bag} (hx : Valid x) (hy : Valid y)
    (hs : Stable D x) (hp : x.Nonempty) (h : x ⊆ y) : loss D x = loss D y := by
  by_cases hD : D = ∅
  · simp [hD]
  obtain ⟨i, s, b, ha⟩ := pin_in hD hx hs hp
  rw [loss_pin hx ha, loss_pin hy (h ha)]

private lemma weight_pos {D : Mask} {x : Bag} (hx : Valid x) (hs : Stable D x)
    (hp : x.Nonempty) : 0 < weight D x := by
  have h := Finset.card_pos.mpr hp
  by_cases hD : D = ∅
  · simpa [hD] using h
  obtain ⟨i, s, b, ha⟩ := pin_in hD hx hs hp
  rw [weight, loss_pin hx ha]
  split
  · rename_i hj
    have hs2 : {pin i s false, pin i s true} ⊆ x := by
      exact Finset.insert_subset ((hs _ ha).2 hj false)
        (Finset.singleton_subset_iff.mpr ((hs _ ha).2 hj true))
    have hc : 2 ≤ x.card := by simpa using Finset.card_le_card hs2
    omega
  · omega

private lemma weight_strict {D : Mask} {x y : Bag} (hx : Valid x) (hy : Valid y)
    (hs : Stable D x) (ht : Stable D y) (h : x ⊂ y) : weight D x < weight D y := by
  rcases x.eq_empty_or_nonempty with rfl | hp
  · rw [weight_zero]
    obtain ⟨e, he, _⟩ := Finset.not_subset.mp h.2
    exact weight_pos hy ht ⟨e, he⟩
  have hp' := weight_pos hx hs hp
  have hc := Finset.card_lt_card h
  unfold weight at *
  rw [← loss_sub hx hy hs hp h.1]
  omega

def slot : Tag → I
  | pin i _ false => i
  | pin i _ true => j i
  | wing _ _ k _ => k
  | free c _ => c

private lemma slots_inj {D : Mask} (hd : D ≠ ∅) {x : Bag} (hx : Valid x)
    (hs : Stable D x) : Set.InjOn slot ↑x := by
  intro e he f hf h
  have h1 := hx.ready_mem _ he
  have h2 := hx.ready_mem _ hf
  have h3 := hx.pair _ he _ hf
  have h4 := hs _ he
  have h5 := hs _ hf
  cases e with
  | free _ _ => exact (hd h4).elim
  | pin i s b =>
    cases f with
    | free _ _ => exact (hd h5).elim
    | pin u t c =>
      obtain ⟨rfl, rfl⟩ := (show i = u ∧ s = t from h3)
      cases b <;> cases c <;> simp only [slot] at h <;> grind [j_ne]
    | wing u t k _ =>
      obtain ⟨rfl, rfl⟩ := (show i = u ∧ s = t from h3)
      cases b
      · exact (h2.1 h.symm).elim
      · exact (h2.2.1 h.symm).elim
  | wing i s k b =>
    cases f with
    | free _ _ => exact (hd h5).elim
    | pin u t c =>
      obtain ⟨rfl, rfl⟩ := (show i = u ∧ s = t from h3)
      cases c
      · exact (h1.1 h).elim
      · exact (h1.2.1 h).elim
    | wing u t l c =>
      exact (Tag.wing.injEq ..).mpr ⟨h3.1, h3.2.1, h, h3.2.2 h⟩

private lemma slot_card {D : Mask} (hd : D ≠ ∅) {x : Bag} (hx : Valid x)
    (hs : Stable D x) : (x.image slot).card = x.card :=
  Finset.card_image_of_injOn (slots_inj hd hx hs)

private lemma slot_bound {D : Mask} {x : Bag} (hx : Valid x) (hs : Stable D x)
    {i : I} {s b : Bool} (hp : pin i s b ∈ x) (hd : D ≠ ∅) :
    x.image slot ⊆ insert (j i) (active D) := by
  intro k hk
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hk
  have ha := hs _ he
  cases e with
  | free _ _ => exact (hd ha).elim
  | wing _ _ _ _ => exact Finset.mem_insert_of_mem (active_mem.mpr ha.2)
  | pin a _ b' =>
    have e : a = i := (hx.pair _ he _ hp).1
    cases b'
    · exact Finset.mem_insert_of_mem (active_mem.mpr ha.1)
    · exact Finset.mem_insert.mpr (Or.inl (congrArg j e))

private lemma weight_bound {D : Mask} {x : Bag} (hx : Valid x) (hs : Stable D x) :
    weight D x ≤ (active D).card := by
  by_cases hD : D = ∅
  · rw [hD, weight_none, active_size]; simpa using hx.bound
  rcases x.eq_empty_or_nonempty with rfl | hp
  · simp
  obtain ⟨i, s, b, ha⟩ := pin_in hD hx hs hp
  have h := Finset.card_le_card (slot_bound hx hs ha hD)
  rw [slot_card hD hx hs] at h
  rw [weight, loss_pin hx ha]
  split
  · have := Finset.card_insert_le (j i) (active D)
    omega
  · rename_i hj
    rw [Finset.insert_eq_of_mem (active_mem.mpr hj)] at h
    exact h

private lemma find_step {x y : Bag} (hy : Valid y) (h : x ⊂ y) :
    ∃ e ∈ y, e ∉ x ∧ ready x e := by
  obtain ⟨e, he, hn⟩ := Finset.not_subset.mp h.2
  cases e with
  | pin _ _ _ => exact ⟨_, he, hn, trivial⟩
  | free _ _ => exact ⟨_, he, hn, trivial⟩
  | wing i s k t =>
    have hr := hy.ready_mem _ he
    by_cases hq : ∀ b, pin i s b ∈ x
    · exact ⟨_, he, hn, hr.1, hr.2.1, hq⟩
    push Not at hq
    obtain ⟨b, hb⟩ := hq
    exact ⟨_, hr.2.2 b, hb, trivial⟩

private lemma stable_add {D : Mask} {x : Bag} (hs : Stable D x) {e : Tag}
    (he : allowed D (insert e x) e) : Stable D (insert e x) := by
  intro a ha
  rcases Finset.mem_insert.mp ha with rfl | ha'
  · exact he
  · exact allowed_mono (Finset.subset_insert _ _) (hs a ha')

private lemma first_block {D : Mask} {i : I} {s b : Bool} (hi : i ∉ D) :
    ∃ z : Face, Stable D z.val ∧ weight D z.val = 1 ∧
      ∀ y : Bag, Stable D y → pin i s b ∈ y → z.val ⊆ y := by
  have hv : Valid {pin i s b} := valid_add valid_empty _ trivial (by simp) (by simp)
  by_cases hj : j i ∈ D
  · let z : Bag := {pin i s (!b), pin i s b}
    have hv' : Valid z := valid_add hv _ trivial (by simp [agree]) (by simp)
    have hz : ∀ c, pin i s c ∈ z := by
      intro c
      cases c <;> cases b <;> simp [z]
    refine ⟨⟨z, hv'⟩, ?_, ?_, ?_⟩
    · intro e he
      rcases Finset.mem_insert.mp he with rfl | he'
      · exact ⟨hi, fun _ => hz⟩
      · obtain rfl := Finset.mem_singleton.mp he'
        exact ⟨hi, fun _ => hz⟩
    · change weight D z = 1
      rw [weight, loss_pin hv' (hz b), if_pos hj]
      cases b <;> simp [z]
    · intro y hy h
      exact Finset.insert_subset ((hy _ h).2 hj _) (Finset.singleton_subset_iff.mpr h)
  · refine ⟨⟨_, hv⟩, ?_, ?_, fun y _ h => Finset.singleton_subset_iff.mpr h⟩
    · intro e he
      obtain rfl := Finset.mem_singleton.mp he
      exact ⟨hi, fun h => (hj h).elim⟩
    · change weight D {pin i s b} = 1
      rw [weight, loss_pin hv (Finset.mem_singleton_self _), if_neg hj]
      simp


private lemma stable_none (x : Bag) : Stable ∅ x := by
  intro e _
  cases e <;> simp [allowed]

private lemma loss_le (D : Mask) (x : Bag) : loss D x ≤ 1 := by
  unfold loss
  split <;> omega

private lemma step_weight {D : Mask} {x : Bag} {e : Tag} (hx : Valid x)
    (hs : Stable D x) (he : e ∉ x) (hv : Valid (insert e x)) :
    weight D (insert e x) ≤ weight D x + 1 := by
  rcases x.eq_empty_or_nonempty with rfl | hp
  · simp [weight]
  rw [weight, weight, loss_sub hx hv hs hp (Finset.subset_insert _ _),
    Finset.card_insert_of_notMem he]
  omega

private lemma step_to_face {D : Mask} {x y : Face} (h : x.val ⊂ y.val)
    (hs : Stable D x.val) (ht : Stable D y.val) :
    ∃ z : Face, Stable D z.val ∧ x.val ⊂ z.val ∧ z.val ⊆ y.val ∧
      weight D z.val ≤ weight D x.val + 1 := by
  obtain ⟨e, he, hn, hr⟩ := find_step y.property h
  have hv := valid_in x.property y.property h.1 he hr hn
  by_cases ha : allowed D (insert e x.val) e
  · exact ⟨⟨_, hv⟩, stable_add hs ha, Finset.ssubset_insert hn, Finset.insert_subset he h.1,
      step_weight x.property hs hn hv⟩
  have he' := ht _ he
  cases e with
  | free _ _ => exact (ha he').elim
  | wing _ _ _ _ => exact (ha he').elim
  | pin i s b =>
    have hj : j i ∈ D := by
      by_contra hnot
      exact ha ⟨he'.1, fun h' => (hnot h').elim⟩
    have hzero : x.val = ∅ := by
      by_contra hne
      obtain ⟨k, t, c, hp⟩ := pin_in (D := D) (Finset.ne_empty_of_mem hj) x.property hs
        (Finset.nonempty_iff_ne_empty.mpr hne)
      obtain ⟨rfl, rfl⟩ := (show k = i ∧ t = s from y.property.pair _ (h.1 hp) _ he)
      exact hn ((hs _ hp).2 hj b)
    obtain ⟨z, hz, hw, hz'⟩ := first_block (s := s) (b := b) he'.1
    refine ⟨z, hz, ?_, hz' y.val ht he, by rw [hw]; omega⟩
    rw [hzero]
    exact ⟨Finset.empty_subset _, fun h' => by
      have h0 := Finset.Subset.antisymm h' (Finset.empty_subset _)
      rw [h0, weight_zero] at hw
      omega⟩

def unused (x : Bag) : Mask := Finset.univ \ x.image slot

private lemma unused_size (x : Bag) : 4 - x.card ≤ (unused x).card := by
  rw [unused, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  have h : (x.image slot).card ≤ x.card := Finset.card_image_le
  have hc : (Finset.univ : Mask).card = 4 := by decide
  omega

private lemma unused_free {x : Bag} {c : I} (hc : c ∈ unused x) :
    free c ∅ ∉ x ∧ ∀ f ∈ x, agree (free c ∅) f := by
  have h := (Finset.mem_sdiff.mp hc).2
  constructor
  · exact fun hf => h (Finset.mem_image.mpr ⟨_, hf, rfl⟩)
  · intro f hf
    cases f with
    | free d g =>
      intro he
      exact (h (Finset.mem_image.mpr ⟨_, hf, he.symm⟩)).elim
    | _ => trivial

private lemma pin_compatible {x : Bag} (hx : Valid x) {i : I} {s b : Bool}
    (hp : pin i s b ∈ x) (b' : Bool) : ∀ f ∈ x, agree (pin i s b') f := by
  intro f hf
  have h := hx.pair _ hp _ hf
  cases f <;> exact h

private lemma wing_compatible {x : Bag} (hx : Valid x) {i : I} {s b : Bool}
    (hp : pin i s b ∈ x) {k : I} (hk : k ∉ x.image slot) :
    ∀ f ∈ x, agree (wing i s k false) f := by
  intro f hf
  have h := hx.pair _ hp _ hf
  cases f with
  | wing i' s' l t =>
    exact ⟨h.1, h.2, fun h' => (hk (Finset.mem_image.mpr ⟨_, hf, h'.symm⟩)).elim⟩
  | pin _ _ _ => exact h
  | free _ _ => trivial

private lemma next_special {D : Mask} {x : Bag} (hd : D ≠ ∅) (hx : Valid x)
    (hs : Stable D x) (hp : x.Nonempty) (hlt : weight D x < (active D).card) :
    ∃ e ∉ x, ready x e ∧ (∀ f ∈ x, agree e f) ∧ allowed D (insert e x) e := by
  obtain ⟨i, s, b, ha⟩ := pin_in hd hx hs hp
  by_cases hboth : ∀ b, pin i s b ∈ x
  · have hi : i ∈ x.image slot := Finset.mem_image.mpr ⟨_, hboth false, rfl⟩
    have hj : j i ∈ x.image slot := Finset.mem_image.mpr ⟨_, hboth true, rfl⟩
    have hns : ¬ active D ⊆ x.image slot := by
      intro h
      have hb := Finset.card_le_card (Finset.insert_subset hj h)
      rw [slot_card hd hx hs] at hb
      rw [weight, loss_pin hx ha] at hlt
      by_cases hj' : j i ∈ D
      · rw [Finset.card_insert_of_notMem (by simpa using hj')] at hb
        rw [if_pos hj'] at hlt
        omega
      · rw [Finset.insert_eq_of_mem (active_mem.mpr hj')] at hb
        rw [if_neg hj'] at hlt
        omega
    obtain ⟨k, hk, hk'⟩ := Finset.not_subset.mp hns
    exact ⟨wing i s k false, fun h => hk' (Finset.mem_image.mpr ⟨_, h, rfl⟩),
      ⟨fun e => hk' (e.symm ▸ hi), fun e => hk' (e.symm ▸ hj), hboth⟩,
      wing_compatible hx ha hk', (hs _ ha).1, active_mem.mp hk⟩
  · push Not at hboth
    obtain ⟨b', hb'⟩ := hboth
    exact ⟨pin i s b', hb', trivial, pin_compatible hx ha b',
      (hs _ ha).1, fun hj => (hb' ((hs _ ha).2 hj b')).elim⟩

private lemma step_to_top {D : Mask} {x : Face} (hs : Stable D x.val)
    (hlt : weight D x.val < (active D).card) :
    ∃ z : Face, Stable D z.val ∧ x.val ⊂ z.val ∧ weight D z.val ≤ weight D x.val + 1 := by
  by_cases hd : D = ∅
  · subst D
    rw [weight_none, active_size] at hlt
    have hn : 0 < (unused x.val).card := by
      have := unused_size x.val
      simp at hlt
      omega
    obtain ⟨c, hc⟩ := Finset.card_pos.mp hn
    obtain ⟨h1, h2⟩ := unused_free hc
    have hv := valid_add x.property _ (show ready x.val (free c ∅) from trivial) h2 hlt
    exact ⟨⟨_, hv⟩, stable_none _, Finset.ssubset_insert h1, step_weight x.property hs h1 hv⟩
  rcases x.val.eq_empty_or_nonempty with hx | hp
  · obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < (active D).card by omega)
    obtain ⟨z, hz, hw, _⟩ := first_block (s := false) (b := false) (active_mem.mp hi)
    refine ⟨z, hz, ?_, by rw [hw]; omega⟩
    rw [hx]
    exact ⟨Finset.empty_subset _, fun h' => by
      have h0 := Finset.Subset.antisymm h' (Finset.empty_subset _)
      rw [h0, weight_zero] at hw
      omega⟩
  obtain ⟨e, hn, hr, ha, he⟩ := next_special hd x.property hs hp hlt
  have hc : x.val.card < 4 := by
    have := active_lt hd
    have := loss_le D x.val
    unfold weight at hlt
    omega
  have hv := valid_add x.property e hr ha hc
  exact ⟨⟨_, hv⟩, stable_add hs he, Finset.ssubset_insert hn, step_weight x.property hs hn hv⟩

/-- A rank function on an induced bounded poset. Strict increase and
interpolation say exactly that every cover raises rank by one. -/
def GradedOn {V : Type} [PartialOrder V] (S : Set V) (a b : V)
    (r : V → ℕ) (n : ℕ) : Prop :=
  IsLeast S a ∧ IsGreatest S b ∧ r a = 0 ∧ r b = n ∧
  (∀ x ∈ S, ∀ y ∈ S, x < y → r x < r y) ∧
  ∀ x ∈ S, ∀ y ∈ S, x < y → r x + 1 < r y → ∃ z ∈ S, x < z ∧ z < y

private lemma graded (D : Mask) : GradedOn (fixed action D) lo hi (rank D) (5 - D.card) := by
  have hc : D.card ≤ 4 := by simpa [I] using Finset.card_le_univ D
  refine ⟨⟨(fixed_coe _ base).mpr (by simp [Stable, base]), fun x _ => lo_le x⟩,
    ⟨fun _ _ => rfl, fun _ _ => le_top⟩, weight_zero D, ?_, ?_, ?_⟩
  · change (active D).card + 1 = 5 - D.card
    rw [active_size]; omega
  · intro x hx y hy h
    induction x using WithTop.recTopCoe with
    | top => exact (not_lt_of_ge le_top h).elim
    | coe x =>
      have hs := (fixed_coe _ _).mp hx
      induction y using WithTop.recTopCoe with
      | top => exact Nat.lt_succ_of_le (weight_bound x.property hs)
      | coe y => exact weight_strict x.property y.property hs ((fixed_coe _ _).mp hy) (coe_lt.mp h)
  · intro x hx y hy h hh
    induction x using WithTop.recTopCoe with
    | top => exact (not_lt_of_ge le_top h).elim
    | coe x =>
      have hs := (fixed_coe _ _).mp hx
      induction y using WithTop.recTopCoe with
      | top =>
        change weight D x.val + 1 < (active D).card + 1 at hh
        obtain ⟨z, hz, hxz, _⟩ := step_to_top hs (by omega)
        exact ⟨z, (fixed_coe _ _).mpr hz, coe_lt.mpr hxz, WithTop.coe_lt_top _⟩
      | coe y =>
        change weight D x.val + 1 < weight D y.val at hh
        obtain ⟨z, hz, hxz, hzy, hw⟩ := step_to_face (coe_lt.mp h) hs ((fixed_coe _ _).mp hy)
        refine ⟨z, (fixed_coe _ _).mpr hz, coe_lt.mpr hxz, coe_lt.mpr ⟨hzy, ?_⟩⟩
        intro h'
        rw [Finset.Subset.antisymm h' hzy] at hh
        omega


/-! The interval covers. The possible intersections are exactly the compatible
sets of available tags of size at most the remaining proper rank. -/

private def Fit (n : ℕ) (D : Bag) : Prop :=
  D.card ≤ n ∧ ∀ e ∈ D, ∀ f ∈ D, agree e f

private lemma fit_down {D A : Bag} {n : ℕ} (h : A ⊆ D) (hf : Fit n D) : Fit n A :=
  ⟨(Finset.card_le_card h).trans hf.1, fun _ he _ hf' => hf.2 _ (h he) _ (h hf')⟩

private lemma fit_add {D : Bag} {n : ℕ} (hd : Fit n D) {a : Tag}
    (h : ∀ b ∈ D, agree a b) (hc : (insert a D).card ≤ n) : Fit n (insert a D) := by
  refine ⟨hc, ?_⟩
  intro e he f hf
  rcases Finset.mem_insert.mp he with rfl | h1 <;> rcases Finset.mem_insert.mp hf with rfl | h2
  · exact agree_refl _
  · exact h _ h2
  · exact agree_symm (h _ h1)
  · exact hd.2 _ h1 _ h2

private def OneConflict (F M : Bag) : Prop :=
  ∀ a ∈ F, ∀ b ∈ M, ∀ c ∈ M, ¬ agree a b → ¬ agree a c → b = c

-- If a conflict exists, erase that tag. Otherwise erase any tag outside D
-- to make room. No more than one marked tag is ever lost.
private lemma fit_exchange {F M D B : Bag} {a : Tag} {n : ℕ}
    (h : OneConflict F M) (ha : a ∈ F) (hb : B ⊆ M)
    (hold : Fit n (D ∪ B)) (hnew : Fit n (insert a D)) :
    ∃ B' ⊆ B, B.card ≤ B'.card + 1 ∧ Fit n (insert a D ∪ B') := by
  by_cases hsub : B ⊆ D
  · exact ⟨B, Finset.Subset.refl _, by omega, fit_down
      (Finset.union_subset (Finset.Subset.refl _) (hsub.trans (Finset.subset_insert _ _))) hnew⟩
  have ex : ∃ b ∈ B, b ∉ D ∧ ∀ c ∈ B, c ≠ b → agree a c := by
    by_cases hg : ∀ c ∈ B, agree a c
    · obtain ⟨b, h1, h2⟩ := Finset.not_subset.mp hsub
      exact ⟨b, h1, h2, fun c hc _ => hg c hc⟩
    push Not at hg
    obtain ⟨b, h1, h2⟩ := hg
    refine ⟨b, h1, fun hd => h2 (hnew.2 _ (Finset.mem_insert_self ..) _
      (Finset.mem_insert_of_mem hd)), ?_⟩
    intro c hc hne
    by_contra hbad
    exact hne (h a ha c (hb hc) b (hb h1) hbad h2)
  obtain ⟨b, h1, h2, h3⟩ := ex
  refine ⟨B.erase b, Finset.erase_subset _ _, (Finset.card_erase_add_one h1).symm.le, ?_⟩
  rw [Finset.insert_union]
  have hlt : D ∪ B.erase b ⊂ D ∪ B := by
    refine ⟨Finset.union_subset_union (Finset.Subset.refl _) (Finset.erase_subset _ _), ?_⟩
    intro he
    exact (Finset.mem_union.mp (he (Finset.mem_union_right D h1))).elim h2
      (Finset.notMem_erase _ _)
  apply fit_add (fit_down hlt.1 hold)
  · intro e he
    rcases Finset.mem_union.mp he with hd | hb'
    · exact hnew.2 _ (Finset.mem_insert_self ..) _ (Finset.mem_insert_of_mem hd)
    · exact h3 _ (Finset.mem_erase.mp hb').2 (Finset.mem_erase.mp hb').1
  · exact (Finset.card_insert_le ..).trans ((Finset.card_lt_card hlt).trans_le hold.1)

private def room (x : Face) (y : L) : ℕ := rank ∅ y - x.val.card - 1

private def limitTags : L → Bag := WithTop.recTopCoe Finset.univ (fun y : Face => y.val)

open scoped Classical in
private def generators (x : Face) (y : L) : Bag :=
  (limitTags y).filter fun a => a ∉ x.val ∧ ready x.val a ∧ ∀ b ∈ x.val, agree a b

private lemma gen_iff {x : Face} {y : L} {e : Tag} : e ∈ generators x y ↔
    e ∈ limitTags y ∧ e ∉ x.val ∧ ready x.val e ∧ ∀ b ∈ x.val, agree e b := by
  classical
  exact Finset.mem_filter

@[simp] private lemma rank_coe (x : Face) : rank ∅ x = x.val.card := weight_none _
@[simp] private lemma rank_hi : rank ∅ ⊤ = 5 := by
  change (active ∅).card + 1 = 5
  rw [active_size]
  rfl

private lemma rank_inc {u v : L} (h : u < v) : rank ∅ u < rank ∅ v :=
  (graded ∅).2.2.2.2.1 u (by simp [fixed]) v (by simp [fixed]) h

private lemma below_limit {x : Face} {y : L} (h : (x : L) ≤ y) : x.val ⊆ limitTags y := by
  induction y using WithTop.recTopCoe with
  | top => exact Finset.subset_univ _
  | coe y => exact coe_le.mp h

private lemma gen_card {x : Face} {y : L} {D : Bag} (hd : D ⊆ generators x y) :
    (x.val ∪ D).card = x.val.card + D.card := by
  exact Finset.card_union_of_disjoint (Finset.disjoint_left.mpr
    fun _ he hd' => (gen_iff.mp (hd hd')).2.1 he)

private lemma built_valid {x : Face} {y : L} {D : Bag}
    (hd : D ⊆ generators x y) (hf : Fit (room x y) D) : Valid (x.val ∪ D) := by
  constructor
  · intro e he
    apply ready_mono Finset.subset_union_left
    rcases Finset.mem_union.mp he with h | h
    · exact x.property.ready_mem _ h
    · exact (gen_iff.mp (hd h)).2.2.1
  · intro e he f hq
    rcases Finset.mem_union.mp he with h1 | h1 <;> rcases Finset.mem_union.mp hq with h2 | h2
    · exact x.property.pair _ h1 _ h2
    · exact agree_symm ((gen_iff.mp (hd h2)).2.2.2 _ h1)
    · exact (gen_iff.mp (hd h1)).2.2.2 _ h2
    · exact hf.2 _ h1 _ h2
  · have hbound : rank ∅ y ≤ 5 := by
      rcases lt_or_eq_of_le (show y ≤ ⊤ from le_top) with h | rfl
      · exact (rank_inc h).le.trans rank_hi.le
      · exact rank_hi.le
    have hx := x.property.bound
    have hr := hf.1
    unfold room at hr
    rw [gen_card hd]
    omega

private lemma exists_face {v y : L} (h : v < y) : ∃ x : Face, (x : L) = v :=
  WithTop.ne_top_iff_exists.mp (ne_of_lt (lt_of_lt_of_le h le_top))

private lemma gen_witness {x : Face} {y : L} {D : Bag} (hd : D ⊆ generators x y)
    {v : L} (hv : v ∈ Ioo (x : L) y) (hs : D ⊆ tags v) : Fit (room x y) D := by
  obtain ⟨w, rfl⟩ := exists_face hv.2
  have hc := Finset.card_le_card (Finset.union_subset (coe_le.mp hv.1.le) hs)
  rw [gen_card hd] at hc
  have hr := rank_inc hv.2
  rw [rank_coe] at hr
  exact ⟨by unfold room; omega, fun _ ha _ hb => w.property.pair _ (hs ha) _ (hs hb)⟩

private lemma gen_least {x : Face} {y : L} (hxy : (x : L) < y) {D : Bag}
    (hd : D ⊆ generators x y) (hne : D.Nonempty) (hf : Fit (room x y) D) :
    ∃ v, IsLeast {w | w ∈ Ioo (x : L) y ∧ D ⊆ tags w} v := by
  let z : Face := ⟨_, built_valid hd hf⟩
  have hxz : (x : L) < z := by
    obtain ⟨a, ha⟩ := hne
    exact coe_lt.mpr ⟨Finset.subset_union_left, fun h =>
      (gen_iff.mp (hd ha)).2.1 (h (Finset.mem_union_right _ ha))⟩
  have hzy : (z : L) < y := by
    have hs : z.val ⊆ limitTags y := Finset.union_subset (below_limit hxy.le)
      (fun _ he => (gen_iff.mp (hd he)).1)
    have hr := rank_inc hxy
    have hc : z.val.card = x.val.card + D.card := gen_card hd
    have hn := hf.1
    unfold room at hn
    rw [rank_coe] at hr
    have hb : z.val.card < rank ∅ y := by omega
    clear hn hr hxy
    induction y using WithTop.recTopCoe with
    | top => exact WithTop.coe_lt_top _
    | coe y =>
      rw [rank_coe] at hb
      exact coe_lt.mpr ⟨hs, fun h => (not_le_of_gt hb) (Finset.card_le_card h)⟩
  refine ⟨z, ⟨⟨hxz, hzy⟩, Finset.subset_union_right⟩, ?_⟩
  rintro w ⟨hw, hw'⟩
  obtain ⟨u, rfl⟩ := exists_face hw.2
  exact coe_le.mpr (Finset.union_subset (coe_le.mp hw.1.le) hw')

private lemma gen_cover {x : Face} {y v : L} (hv : v ∈ Ioo (x : L) y) :
    ∃ a ∈ generators x y, a ∈ tags v := by
  obtain ⟨w, rfl⟩ := exists_face hv.2
  obtain ⟨a, ha, hn, hr⟩ := find_step w.property (coe_lt.mp hv.1)
  exact ⟨a, gen_iff.mpr ⟨below_limit hv.2.le ha, hn, hr,
    fun _ hb => w.property.pair a ha _ (coe_le.mp hv.1.le hb)⟩, ha⟩

private lemma by_generators {x : Face} {y : L} (hxy : (x : L) < y)
    (M : Bag) (hm : M ⊆ generators x y) (hf : Fit (room x y) M)
    (hs : room x y ≤ M.card ∨ (M = generators x y ∧ M.Nonempty))
    (hc : OneConflict (generators x y) M) : Strong (Ioo (x : L) y) (room x y) := by
  let cv : Cover L Tag := {
    U := Ioo (x : L) y
    tags := tags
    all := generators x y
    marked := M
    feasible := Fit (room x y)
    mono := by
      intro u hu v hv h
      obtain ⟨a, rfl⟩ := exists_face hu.2
      obtain ⟨b, rfl⟩ := exists_face hv.2
      exact coe_le.mp h
    covers := fun _ hv => gen_cover hv
    downward := fun _ _ h f => fit_down h f
    witness := fun _ hd _ hv hu => gen_witness hd hv hu
    principal := fun _ hd hn h => gen_least hxy hd hn h
    marked_sub := hm
    initial := hf
    exchange := fun _ _ _ hb _ ha _ ho hn => fit_exchange hc ha hb ho hn
  }
  exact cover_strong cv _ hs


private lemma lower_interval {x y : Face} (h : (x : L) < y) :
    Strong (Ioo (x : L) y) (room x y) := by
  let F := generators x y
  have he : F.Nonempty := by
    obtain ⟨e, he, hn, hr⟩ := find_step y.property (coe_lt.mp h)
    exact ⟨e, gen_iff.mpr ⟨he, hn, hr,
      fun _ hb => y.property.pair _ he _ (coe_le.mp h.le hb)⟩⟩
  have hp : ∀ a ∈ F, ∀ b ∈ F, agree a b :=
    fun _ ha _ hb => y.property.pair _ (gen_iff.mp ha).1 _ (gen_iff.mp hb).1
  have hc : ∀ M ⊆ F, OneConflict F M :=
    fun _ hm a ha b hb _ _ hbad _ => (hbad (hp a ha b (hm hb))).elim
  by_cases hs : room x y ≤ F.card
  · obtain ⟨M, hm, hcard⟩ := Finset.exists_subset_card_eq hs
    exact by_generators h M hm ⟨hcard.le, fun _ ha _ hb => hp _ (hm ha) _ (hm hb)⟩
      (Or.inl hcard.ge) (hc _ hm)
  · exact by_generators h F (Finset.Subset.refl _) ⟨by omega, hp⟩
      (Or.inr ⟨rfl, he⟩) (hc _ (Finset.Subset.refl _))

-- Use one regular vertex from each of 4 - |x| distinct unused colors.
-- Every other generator can conflict with at most one of these.
private lemma upper_interval (x : Face) : Strong (Ioo (x : L) ⊤) (room x ⊤) := by
  have hr : room x ⊤ = 4 - x.val.card := by unfold room; rw [rank_hi]; omega
  obtain ⟨colors, hu, hsz⟩ := Finset.exists_subset_card_eq (unused_size x.val)
  let M := colors.image fun c => free c ∅
  have hcard : M.card = room x ⊤ := by
    have hinj : Function.Injective (fun c => free c ∅) := fun _ _ h => (Tag.free.inj h).1
    exact (Finset.card_image_of_injective _ hinj).trans (hsz.trans hr.symm)
  apply by_generators (WithTop.coe_lt_top x) M
  · intro e he
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp he
    have hf := unused_free (hu hc)
    exact gen_iff.mpr ⟨Finset.mem_univ _, hf.1, trivial, hf.2⟩
  · refine ⟨hcard.le, ?_⟩
    intro a ha b hb
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hb
    exact fun _ => rfl
  · exact Or.inl hcard.ge
  · intro a _ b hb c hc hab hac
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hc
    cases a <;> simp only [agree] at hab hac <;> grind

private lemma interval_strong (x y : L) (h : x < y) :
    Strong (Ioo x y) (rank ∅ y - rank ∅ x - 1) := by
  obtain ⟨z, rfl⟩ := exists_face h
  rw [rank_coe]
  induction y using WithTop.recTopCoe with
  | top => exact upper_interval z
  | coe w => exact lower_interval h

/-! All links, including the empty face. -/

section Links
variable {V : Type} [PartialOrder V]

/-- The vertex set of the link of a chain inside an open interval.
Every increasing list in this set is a simplex of the link, and conversely. -/
def link (x y : V) (l : List V) : Set V :=
  {v | v ∈ Ioo x y ∧ ∀ w ∈ l, v < w ∨ w < v}

@[simp] private lemma link_nil (x y : V) : link x y [] = Ioo x y := by
  ext z
  simp [link]

def Concentrated (S : Set V) (t : ℕ) : Prop :=
  ∀ n : ℕ, n ≠ t → ∀ z ∈ C S n, boundary z = 0 →
    ∃ w ∈ C S (n+1), boundary w = z

/-- Sanyal's interval definition, in the grading by number of vertices. -/
def CohenMacaulay (r : V → ℕ) : Prop :=
  ∀ x y, x < y → Concentrated (Ioo x y) (r y - r x - 1)

def AllLinks (r : V → ℕ) : Prop :=
  ∀ x y, x < y → ∀ l : List V, l.Pairwise (· < ·) → (∀ z ∈ l, z ∈ Ioo x y) →
    Concentrated (link x y l) (r y - r x - 1 - l.length)

private lemma split_link {x y v : V} {l : List V}
    (hv : v ∈ Ioo x y) (hl : ∀ w ∈ l, v < w) :
    link x y (v :: l) = Ioo x v ∪ link v y l := by
  ext z
  constructor
  · rintro ⟨hz, hf⟩
    rcases hf _ List.mem_cons_self with h | h
    · exact Or.inl ⟨hz.1, h⟩
    · exact Or.inr ⟨⟨h, hz.2⟩, fun w hw => hf w (List.mem_cons_of_mem v hw)⟩
  · rintro (hz | ⟨hz, hf⟩)
    · refine ⟨⟨hz.1, hz.2.trans hv.2⟩, ?_⟩
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact Or.inl hz.2
      · exact Or.inl (hz.2.trans (hl w hw'))
    · refine ⟨⟨hv.1.trans hz.1, hz.2⟩, ?_⟩
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact Or.inr hz.1
      · exact hf w hw'

private def LengthBound (S : Set V) (n : ℕ) : Prop :=
  ∀ l : List V, l.Pairwise (· < ·) → (∀ z ∈ l, z ∈ S) → l.length ≤ n

private lemma length_interval (r : V → ℕ) (hr : StrictMono r) (x y : V) :
    LengthBound (Ioo x y) (r y - r x - 1) := by
  intro l hp hm
  induction l generalizing x with
  | nil => simp
  | cons v l ih =>
    have hv := hm v List.mem_cons_self
    have hx := hr hv.1
    have hy := hr hv.2
    obtain ⟨hl, ht⟩ := List.pairwise_cons.mp hp
    have hb := ih v ht (fun z hz => ⟨hl z hz, (hm z (List.mem_cons_of_mem v hz)).2⟩)
    rw [List.length_cons]
    omega

private lemma length_union {A B : Set V} {m n : ℕ}
    (ha : LengthBound A m) (hb : LengthBound B n) : LengthBound (A ∪ B) (m+n) := by
  classical
  intro l hp hl
  have ha' := ha (l.filter (fun v => decide (v ∈ A))) (hp.filter _) (by
    intro z hz; exact of_decide_eq_true (List.mem_filter.mp hz).2)
  have hb' := hb (l.filter (fun v => !decide (v ∈ A))) (hp.filter _) (by
    intro z hz
    obtain ⟨hz', h⟩ := List.mem_filter.mp hz
    exact (hl z hz').resolve_left (by simpa using h))
  have split : ∀ xs : List V, (xs.filter (fun v => decide (v ∈ A))).length +
      (xs.filter (fun v => !decide (v ∈ A))).length = xs.length := by
    intro xs
    induction xs with
    | nil => rfl
    | cons v xs ih =>
      by_cases hv : v ∈ A <;> simp only [List.filter_cons, hv, decide_true, decide_false,
        Bool.not_true, Bool.not_false, Bool.false_eq_true, if_false, if_true,
        List.length_cons] <;> omega
  have hs := split l
  omega

private lemma concentrated_of_exact {S : Set V} {t : ℕ} (h : ExactBelow S t)
    (hl : LengthBound S t) : Concentrated S t := by
  intro n hn z hz hd
  rcases lt_or_gt_of_ne hn with hlt | hgt
  · exact h n hlt z hz hd
  · have hs : flags S n = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro l he
      have := hl l he.2.1 he.2.2
      rw [he.1] at this
      omega
    have he : z = 0 := by
      simpa only [C, hs, Finsupp.supported_empty, Submodule.mem_bot] using hz
    exact ⟨0, Submodule.zero_mem _, by rw [he, map_zero]⟩

private lemma all_links_from_strong (r : V → ℕ) (hr : StrictMono r)
    (h : ∀ x y, x < y → Strong (Ioo x y) (r y - r x - 1)) : AllLinks r := by
  intro x y hxy l hp hm
  suffices he : ExactBelow (link x y l) (r y - r x - 1 - l.length) ∧
      LengthBound (link x y l) (r y - r x - 1 - l.length) from
    concentrated_of_exact he.1 he.2
  induction l generalizing x with
  | nil =>
    have he := h x y hxy ∅ 0 (by simp) (by intro n hn; omega)
    simpa using And.intro he (length_interval r hr x y)
  | cons v l ih =>
    have hv := hm v List.mem_cons_self
    obtain ⟨hl, ht⟩ := List.pairwise_cons.mp hp
    have hlt : ∀ w ∈ l, w ∈ Ioo v y :=
      fun w hw => ⟨hl w hw, (hm w (List.mem_cons_of_mem v hw)).2⟩
    obtain ⟨he, hb⟩ := ih v hv.2 ht hlt
    have hc := length_interval r hr v y l ht hlt
    have hx := hr hv.1
    have hy := hr hv.2
    have hs := h x v hv.1 (link v y l) _ (fun _ hz _ hu => (hz.2.trans hu.1.1).le) he
    have hb' := length_union (length_interval r hr x v) hb
    rw [split_link hv hl, List.length_cons]
    constructor
    · convert hs using 1
      omega
    · convert hb' using 1
      omega

end Links

theorem links_verified : AllLinks (rank ∅) :=
  all_links_from_strong _ (fun _ _ h => rank_inc h) interval_strong

theorem ambient_CM : CohenMacaulay (rank ∅) := by
  intro x y h
  simpa using links_verified x y h [] (by simp) (by simp)

#print axioms links_verified
#print axioms ambient_CM


/-! The omitted support and the statement refuted. -/

open scoped Classical in
def support {V : Type} {d : ℕ} (a : Finset (Fin d) → V → V) (x : V) : Finset (Fin d) :=
  Finset.univ.filter (fun i => a {i} x ≠ x)

private lemma support_mem {V : Type} {d : ℕ} (a : Finset (Fin d) → V → V)
    (x : V) (i : Fin d) : i ∈ support a x ↔ a {i} x ≠ x := by
  classical
  simp [support]

def triple : Mask := {0, 1, 2}

private lemma fixes_in_triple (x : Face) (hs : Stable {3} x.val) :
    ∃ k ∈ triple, Stable {k} x.val := by
  rcases x.val.eq_empty_or_nonempty with h0 | hne
  · exact ⟨0, by decide, by simp [Stable, h0]⟩
  obtain ⟨i, s, b, hp⟩ := pin_in (by decide : ({3} : Mask) ≠ ∅) x.property hs hne
  by_cases hb : ∀ t, pin i s t ∈ x.val
  · have hj : ∀ u, j u ∈ triple := by decide
    refine ⟨j i, hj i, ?_⟩
    intro e he
    have ha := x.property.pair _ hp _ he
    have hi : i ∉ ({j i} : Mask) := by simp [Ne.symm (j_ne i)]
    cases e with
    | free _ _ => exact (Finset.singleton_ne_empty _ (hs _ he)).elim
    | pin i' s' b' =>
      obtain ⟨rfl, rfl⟩ := (show i = i' ∧ s = s' from ha)
      exact ⟨hi, fun _ => hb⟩
    | wing i' s' k t =>
      obtain ⟨rfl, rfl⟩ := (show i = i' ∧ s = s' from ha)
      exact ⟨hi, fun h => (x.property.ready_mem _ he).2.1 (Finset.mem_singleton.mp h)⟩
  · have hex : ∀ u, ∃ k ∈ triple, k ≠ u ∧ k ≠ j u := by decide
    obtain ⟨k, hk, h1, h2⟩ := hex i
    refine ⟨k, hk, ?_⟩
    intro e he
    have ha := x.property.pair _ hp _ he
    cases e with
    | free _ _ => exact (Finset.singleton_ne_empty _ (hs _ he)).elim
    | pin i' s' b' =>
      obtain ⟨rfl, rfl⟩ := (show i = i' ∧ s = s' from ha)
      exact ⟨by simp [Ne.symm h1], fun h => (h2 (Finset.mem_singleton.mp h).symm).elim⟩
    | wing i' s' l t =>
      obtain ⟨rfl, rfl⟩ := (show i = i' ∧ s = s' from ha)
      exact (hb (x.property.ready_mem _ he).2.2).elim

theorem missing_triple (x : L) : support action x ≠ triple := by
  intro heq
  have h3 : action {3} x = x := by
    by_contra h
    have hmem := (support_mem action x 3).mpr h
    rw [heq] at hmem
    exact (by decide : (3 : I) ∉ triple) hmem
  induction x using WithTop.recTopCoe with
  | top =>
    have hmem : (0 : I) ∈ support action ⊤ := heq.symm ▸ (by decide : (0 : I) ∈ triple)
    exact (support_mem action ⊤ 0).mp hmem rfl
  | coe x =>
    obtain ⟨k, hk, hs⟩ := fixes_in_triple x ((fixed_face _ _).mp h3)
    rw [← heq] at hk
    exact (support_mem action x k).mp hk ((fixed_face _ _).mpr hs)

/-- Source hypotheses with the products tabulated as a function of their
index sets. Monotonicity plus involutivity gives an order automorphism.
The recursion for insert identifies the product in any order. -/
structure Unconditional {d : ℕ} {V : Type} [PartialOrder V]
    (a : Finset (Fin d) → V → V) (bot top : V) (r : Finset (Fin d) → V → ℕ) : Prop where
  finite : Finite V
  lattice : Sublattice (Set.univ : Set V)
  graded : GradedOn Set.univ bot top (r ∅) (d+1)
  identity : ∀ x, a ∅ x = x
  product : ∀ i D, i ∉ D → ∀ x, a (insert i D) x = a {i} (a D x)
  involutions : ∀ i, Function.Involutive (a {i})
  preserving : ∀ i, Monotone (a {i})
  commuting : ∀ i j, Function.Commute (a {i}) (a {j})
  compatibility : ∀ D x, a D x = x ↔ x ∈ fixed a D
  fixed_lattices : ∀ D, Sublattice (fixed a D)
  fixed_ranks : ∀ D, GradedOn (fixed a D) bot top (r D) (d+1-D.card)

theorem example_unconditional : Unconditional action lo hi rank := by
  refine ⟨inferInstance, lattice_all, ?_, action_id, ?_, fun i => action_inv {i},
    fun i => action_mono {i}, ?_, product_fixed, fixed_lattice, graded⟩
  · have hu : fixed action ∅ = Set.univ := by ext; simp [fixed]
    simpa only [hu, Finset.card_empty, Nat.sub_zero] using graded ∅
  · intro i D hi' x
    rw [action_mul]
    have he : ({i} : Mask) ∆ D = insert i D := by
      ext k
      simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
      grind
    rw [he]
  · intro i k x
    rw [action_mul, action_mul, symmDiff_comm]

/-- A rank-five example over ℚ, with homology checked on all intervals and links. -/
theorem counterexample :
    Unconditional action lo hi rank ∧ CohenMacaulay (rank ∅) ∧ AllLinks (rank ∅) ∧
      triple.Nonempty ∧ ∀ x : L, support action x ≠ triple :=
  ⟨example_unconditional, ambient_CM, links_verified, by decide, missing_triple⟩

/-- Even the rational-field specialization of q:cm-supports is false. -/
theorem disproof :
    ¬ (∀ (d : ℕ) (V : Type) [PartialOrder V] (a : Finset (Fin d) → V → V)
      (bot top : V) (r : Finset (Fin d) → V → ℕ),
      Unconditional a bot top r → CohenMacaulay (r ∅) →
      ∀ J : Finset (Fin d), J.Nonempty → ∃ x : V, support a x = J) := by
  intro claim
  obtain ⟨x, hx⟩ := claim 4 L action lo hi rank example_unconditional ambient_CM triple
    (by decide)
  exact missing_triple x hx

#print axioms missing_triple
#print axioms example_unconditional
#print axioms counterexample
#print axioms disproof

end Sanyal

