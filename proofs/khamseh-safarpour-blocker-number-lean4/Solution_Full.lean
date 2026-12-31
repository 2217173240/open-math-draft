import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The exact blocker threshold for a clique joined to three independent vertices

All palettes use natural-number labels. Only finitely many labels occur in an
instance. Clique colours are an injective list selection. A blocker must be
contained in the used set. The two minimum theorems quantify over all assignments and all finite
supports, for integral covers and for nonnegative real weights.
-/

namespace Khamseh
open Finset
abbrev F := Finset ℕ
abbrev Rows (t : ℕ) := Fin t → F
variable {t : ℕ} {C : Rows t} {X Y Z S T J : F} {D : Finset F}

def Exact (C : Rows t) (X Y Z : F) : Prop :=
  (∀ i, (C i).card = t+2) ∧ X.card = t+2 ∧ Y.card = t+2 ∧ Z.card = t+2

def Basis (C : Rows t) (S : F) : Prop :=
  ∃ f : Fin t → ℕ, Function.Injective f ∧ (∀ i, f i ∈ C i) ∧ univ.image f = S

def Meets (X Y Z T : F) : Prop :=
  (∃ a ∈ X, a ∈ T) ∧ (∃ b ∈ Y, b ∈ T) ∧ (∃ c ∈ Z, c ∈ T)

def Covers (C : Rows t) (X Y Z : F) (D : Finset F) : Prop :=
  ∀ S, Basis C S → ∀ x ∈ X, ∀ y ∈ Y, ∀ z ∈ Z, x ∉ S → y ∉ S → z ∉ S →
    ∃ H ∈ D, H ⊆ S ∪ {x,y,z}

def Flat (t : ℕ) (D : Finset F) : Prop := ∀ H ∈ D, H.card = t+2

def threshold (t : ℕ) := (t+2) * ((t+3)/2) + 1

private theorem Basis.size (b : Basis C S) : S.card = t := by
  obtain ⟨f, hf, _, rfl⟩ := b
  simp [card_image_of_injective _ hf]

private theorem Basis.change (b : Basis C S) {s : ℕ} (hs : s ∈ S)
    (hC : ∀ i, (C i).card = t+2) (a : ℕ) :
    ∃ x ∉ S, x ≠ a ∧ Basis C (insert x (S.erase s)) := by
  have cs := b.size
  obtain ⟨f, hf, fc, rfl⟩ := b
  obtain ⟨i, _, rfl⟩ := mem_image.mp hs
  obtain ⟨x, hx, hn⟩ := exists_mem_notMem_of_card_lt_card
    (show (insert a (univ.image f)).card < (C i).card by
      have := card_insert_le a (univ.image f)
      rw [hC]; omega)
  simp only [mem_insert, not_or] at hn
  have hne : ∀ j, x ≠ f j := fun j h => hn.2 (mem_image.mpr ⟨j, mem_univ _, h.symm⟩)
  refine ⟨x, hn.2, hn.1, fun j => if j = i then x else f j, ?_, ?_, ?_⟩
  · intro j l he
    dsimp at he
    split_ifs at he <;> grind [Function.Injective]
  · intro j
    dsimp
    split <;> grind
  · ext z
    simp only [mem_image, mem_univ, true_and, mem_insert, mem_erase]
    constructor
    · rintro ⟨j, rfl⟩
      split
      · exact .inl rfl
      · exact .inr ⟨by grind [Function.Injective], j, rfl⟩
    · rintro (rfl | ⟨hnz,j,rfl⟩)
      · exact ⟨i, by simp⟩
      · exact ⟨j, by split <;> grind⟩

/- After deleting three anchors, only the full set of rows can violate Hall.
   In that event all reduced rows, and therefore all original rows, agree. -/
private theorem avoiding_or_uniform (hC : ∀ i, (C i).card = t+2)
    (hT : T.card ≤ 3) :
    (∃ S, Basis C S ∧ Disjoint S T) ∨
    (T.card = 3 ∧ ∃ J, J.card = t+2 ∧ T ⊆ J ∧ ∀ i, C i = J) := by
  let A := fun i => C i \ T
  by_cases h : ∀ I : Finset (Fin t), I.card ≤ (I.biUnion A).card
  · obtain ⟨f,hf,ha⟩ := (all_card_le_biUnion_card_iff_existsInjective' A).mp h
    left
    refine ⟨_, ⟨f,hf,fun i => (mem_sdiff.mp (ha i)).1,rfl⟩, disjoint_left.mpr ?_⟩
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact (mem_sdiff.mp (ha i)).2
  · right
    push Not at h
    obtain ⟨I,hI⟩ := h
    have hi : I.card ≤ t := by simpa using card_le_univ I
    obtain ⟨i,hix⟩ := card_pos.mp (show 0 < I.card by omega)
    let J := (I.biUnion A) ∪ T
    have sub (j) (hj : j ∈ I) : C j ⊆ J := by
      intro x hx
      by_cases he : x ∈ T
      · exact mem_union_right _ he
      · exact mem_union_left _ (mem_biUnion.mpr ⟨j,hj,mem_sdiff.mpr ⟨hx,he⟩⟩)
    have lo := card_le_card (sub i hix)
    have up : J.card ≤ (I.biUnion A).card + T.card := card_union_le _ _
    rw [hC] at lo
    have hiu : I = univ := eq_of_subset_of_card_le (subset_univ _) (by rw [card_fin]; omega)
    refine ⟨by omega,J,by omega,subset_union_right,fun j => ?_⟩
    exact eq_of_subset_of_card_le (sub j (by rw [hiu]; simp)) (by rw [hC]; omega)

private theorem avoiding (hC : ∀ i, (C i).card = t+2) (hT : T.card ≤ 2) :
    ∃ S, Basis C S ∧ Disjoint S T := by
  rcases avoiding_or_uniform hC (show T.card ≤ 3 by omega) with h | ⟨h,_⟩
  · exact h
  · omega

variable {w : F → ℝ}

/-- A nonnegative weighting on the support D that covers every proper range. -/
def Fractional (C : Rows t) (X Y Z : F) (D : Finset F) (w : F → ℝ) : Prop :=
  (∀ H ∈ D, 0 ≤ w H) ∧
  ∀ S, Basis C S → ∀ x ∈ X, ∀ y ∈ Y, ∀ z ∈ Z, x ∉ S → y ∉ S → z ∉ S →
    1 ≤ ∑ H ∈ D with H ⊆ S ∪ {x,y,z}, w H

private noncomputable def Heavy (D : Finset F) (w : F → ℝ) : Finset F := D.filter fun H => 1 ≤ w H

private def SmallCover (C : Rows t) (X Y Z : F) (D : Finset F) : Prop :=
  ∀ S, Basis C S → ∀ T, Meets X Y Z T → Disjoint S T → T.card ≤ 2 →
    ∃ H ∈ D, H ⊆ S ∪ T

private theorem Fractional.rot (cov : Fractional C X Y Z D w) : Fractional C Y Z X D w := by
  refine ⟨cov.1,?_⟩
  intro S b y hy z hz x hx ny nz nx
  rw [show ({y,z,x} : F) = {x,y,z} by ext; grind]
  exact cov.2 S b x hx y hy z hz nx ny nz

private theorem SmallCover.rot (cov : SmallCover C X Y Z D) : SmallCover C Y Z X D := by
  intro S b T h
  exact cov S b T ⟨h.2.2,h.1,h.2.1⟩

private theorem Fractional.small (cov : Fractional C X Y Z D w) (flat : Flat t D) :
    SmallCover C X Y Z (Heavy D w) := by
  intro S bs T met hd ct
  obtain ⟨⟨x,hx,xt⟩,⟨y,hy,yt⟩,⟨z,hz,zt⟩⟩ := met
  have h := cov.2 S bs x hx y hy z hz (disjoint_right.mp hd xt)
    (disjoint_right.mp hd yt) (disjoint_right.mp hd zt)
  let E := D.filter (fun H => H ⊆ S ∪ {x,y,z})
  change 1 ≤ ∑ H ∈ E, w H at h
  have he (H) (hh : H ∈ E) : H = S ∪ T := by
    obtain ⟨hD,hs⟩ := mem_filter.mp hh
    apply eq_of_subset_of_card_le (hs.trans (by grind))
    rw [flat H hD,card_union_of_disjoint hd,bs.size]
    omega
  have hn : E.Nonempty := by
    by_contra hh
    rw [not_nonempty_iff_eq_empty.mp hh,sum_empty] at h
    exact (not_le.mpr zero_lt_one) h
  obtain ⟨H,hh⟩ := hn
  have eq : E = {H} := by
    ext L
    simpa only [mem_singleton] using
      (show L ∈ E ↔ L = H from ⟨fun hl => (he L hl).trans (he H hh).symm,fun e => e.symm ▸ hh⟩)
  rw [eq,sum_singleton] at h
  exact ⟨H,mem_filter.mpr ⟨(mem_filter.mp hh).1,h⟩,(he H hh).le⟩

private theorem heavy_mass (nn : ∀ H ∈ D, 0 ≤ w H) :
    ((Heavy D w).card : ℝ) ≤ ∑ H ∈ D, w H := by
  calc
    _ = ∑ _H ∈ Heavy D w, (1 : ℝ) := by simp
    _ ≤ ∑ H ∈ Heavy D w, w H := sum_le_sum fun _ hh => (mem_filter.mp hh).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun H hh _ => nn H hh)

private theorem SmallCover.force (cov : SmallCover C X Y Z D) (flat : Flat t D)
    (b : Basis C S) (ht : Meets X Y Z T) (hd : Disjoint S T) (ct : T.card ≤ 2) :
    S ∪ T ∈ D := by
  obtain ⟨H,hh,hs⟩ := cov S b T ht hd ct
  have e := eq_of_subset_of_card_le hs (by
    rw [flat H hh, card_union_of_disjoint hd, b.size]; omega)
  exact e ▸ hh

private theorem pair_le (a b : ℕ) : ({a,b} : F).card ≤ 2 := by
  simpa using card_insert_le a ({b} : F)

private theorem Exact.rot (e : Exact C X Y Z) : Exact C Y Z X :=
  ⟨e.1,e.2.2.1,e.2.2.2,e.2.1⟩

/- A counting device. Keep the empty fibre and any singleton fibres. -/
private def cut (D : Finset F) (g : F → F) (u : F) := D.filter fun H => g H = u

private theorem slices (D : Finset F) (g : F → F) (W : F) {n m : ℕ}
    (he : n ≤ (cut D g ∅).card)
    (hw : ∀ z ∈ W, m ≤ (cut D g {z}).card) :
    n + W.card * m ≤ D.card := by
  let L : ℕ → Finset F := fun z => cut D g {z}
  have hd : (W : Set ℕ).PairwiseDisjoint L := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro H hi hj
    have := (mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2
    exact hij (singleton_injective this)
  have h0 : Disjoint (cut D g ∅) (W.biUnion L) := by
    apply disjoint_left.mpr
    intro H hi hj
    obtain ⟨j, _, hj⟩ := mem_biUnion.mp hj
    have := (mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2
    simp at this
  have hs : cut D g ∅ ∪ W.biUnion L ⊆ D := by
    intro H h
    rcases mem_union.mp h with h|h
    · exact (mem_filter.mp h).1
    · obtain ⟨j,_,hj⟩ := mem_biUnion.mp h
      exact (mem_filter.mp hj).1
  have h := card_le_card hs
  rw [card_union_of_disjoint h0, card_biUnion hd] at h
  exact le_trans (Nat.add_le_add he (by simpa using
    (sum_le_sum hw : ∑ _z ∈ W, m ≤ ∑ z ∈ W, (L z).card))) h

private theorem two {D : Finset F} {A B : F} (a : A ∈ D) (b : B ∈ D) (h : A ≠ B) :
    2 ≤ D.card := one_lt_card.mpr ⟨A,a,B,b,h⟩

private theorem three {D : Finset F} {A B L : F} (a : A ∈ D) (b : B ∈ D)
    (l : L ∈ D) (ab : A ≠ B) (al : A ≠ L) (bl : B ≠ L) : 3 ≤ D.card := by
  have := two (mem_erase.mpr ⟨al,a⟩) (mem_erase.mpr ⟨bl,b⟩) ab
  rw [card_erase_of_mem l] at this
  omega

private def Anchors (X Y Z T : F) : Prop :=
  2 ≤ T.card ∧ T.card ≤ 3 ∧
  ∀ a ∈ T, ∀ b ∈ T, a ≠ b → Meets X Y Z {a,b}

private theorem Anchors.center (anc : Anchors X Y Z T) (hd : Disjoint S T)
    (h : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → S ∪ {a,b} ∈ D) :
    2*T.card - 3 ≤ D.card := by
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp anc.1
  have h1 := h a ha b hb hab
  by_cases hc : T.card ≤ 2
  · have := card_pos.mpr ⟨_,h1⟩
    omega
  have ht := anc.2.1
  obtain ⟨c,hc',hne⟩ := exists_mem_notMem_of_card_lt_card ((pair_le a b).trans_lt (by omega : 2 < T.card))
  simp only [mem_insert,mem_singleton,not_or] at hne
  have ns := disjoint_right.mp hd ha
  have nt := disjoint_right.mp hd hb
  have nu := disjoint_right.mp hd hc'
  have v := three h1 (h a ha c hc' (Ne.symm hne.1)) (h b hb c hc' (Ne.symm hne.2))
    (by intro eq; have hbc : b ∈ S ∪ {a,c} := eq ▸ (by simp : b ∈ S ∪ {a,b}); grind)
    (by intro eq; have hac : a ∈ S ∪ {b,c} := eq ▸ (by simp : a ∈ S ∪ {a,b}); grind)
    (by intro eq; have hac : a ∈ S ∪ {b,c} := eq ▸ (by simp : a ∈ S ∪ {a,c}); grind)
  omega

private def Reach (X Y Z T : F) (z : ℕ) := ∃ a ∈ T, Meets X Y Z {a,z}

/- Count changed ranges with exactly s missing from S. An alternative
   outside the anchors permits all central pairs. With only anchor
   alternatives, keep a different anchor for the terminal pair. -/
private theorem row_count (ex : Exact C X Y Z) (flat : Flat t D)
    (cov : SmallCover C X Y Z D) (b : Basis C S) (anc : Anchors X Y Z T)
    (hd : Disjoint S T) (W : F) (hw : ∀ z ∈ W, z ∉ S ∧ z ∉ T ∧ Reach X Y Z T z)
    (s : ℕ) (hs : s ∈ S) :
    W.card + (T.card - 2) ≤ (cut D (fun H => S \ H) {s}).card := by
  let E := cut D (fun H => S \ H) {s}
  have hei : ∀ (x : ℕ), x ∉ S → Basis C (insert x (S.erase s)) →
      ∀ a ∈ T, ∀ z, z ∉ S → x ≠ a → x ≠ z → Meets X Y Z {a,z} →
      insert x (S.erase s) ∪ {a,z} ∈ E := by
    intro x nx bx a ha z nz xa xz met
    have na := disjoint_right.mp hd ha
    refine mem_filter.mpr ⟨cov.force flat bx met (by rw [disjoint_left]; grind) (pair_le a z), ?_⟩
    change S \ _ = {s}
    ext
    grind
  obtain ⟨x,hx,_,bx⟩ := b.change hs ex.1 s
  by_cases ho : ∃ x ∉ S, x ∉ T ∧ Basis C (insert x (S.erase s))
  · obtain ⟨v,nv,vt,bv⟩ := ho
    let B := insert v (S.erase s)
    let g := fun H : F => H \ (B ∪ T)
    have h0 : 2*T.card - 3 ≤ (cut E g ∅).card := by
      apply anc.center (S := B) (by unfold B; rw [disjoint_left] at *; grind)
      intro a ha c hc ne
      refine mem_filter.mpr ⟨hei v nv bv a ha c (disjoint_right.mp hd hc)
        (by grind) (by grind) (anc.2.2 a ha c hc ne), ?_⟩
      unfold g
      ext
      grind
    have h1 (z) (hz : z ∈ W.erase v) : 1 ≤ (cut E g {z}).card := by
      obtain ⟨ne,hz⟩ := mem_erase.mp hz
      obtain ⟨nz,zt,a,ha,met⟩ := hw z hz
      apply card_pos.mpr
      refine ⟨_, mem_filter.mpr ⟨hei v nv bv a ha z nz (by grind) ne.symm met, ?_⟩⟩
      unfold g B
      ext
      grind
    have hh := slices E g (W.erase v) h0 h1
    have he : W.card ≤ (W.erase v).card + 1 := by
      by_cases hv : v ∈ W
      · rw [card_erase_of_mem hv]; omega
      · rw [erase_eq_of_notMem hv]; omega
    have ht := anc.1
    change _ ≤ E.card
    omega
  · have xt : x ∈ T := by by_contra h; exact ho ⟨x,hx,h,bx⟩
    obtain ⟨y,hy,ne,by'⟩ := b.change hs ex.1 x
    have yt : y ∈ T := by by_contra h; exact ho ⟨y,hy,h,by'⟩
    let g := fun H : F => H \ (S ∪ T)
    have h0 : T.card - 2 ≤ (cut E g ∅).card := by
      by_cases h : T.card ≤ 2
      · omega
      have h3 := anc.2.1
      obtain ⟨z,hz,zn⟩ := exists_mem_notMem_of_card_lt_card
        ((pair_le x y).trans_lt (by omega : 2 < T.card))
      simp only [mem_insert,mem_singleton,not_or] at zn
      have hu : 1 ≤ (cut E g ∅).card := by
        apply card_pos.mpr
        refine ⟨_,mem_filter.mpr ⟨hei x hx bx y yt z (disjoint_right.mp hd hz)
          ne.symm (Ne.symm zn.1) (anc.2.2 y yt z hz (Ne.symm zn.2)), ?_⟩⟩
        unfold g
        ext
        grind
      omega
    have h1 (z) (hz : z ∈ W) : 1 ≤ (cut E g {z}).card := by
      obtain ⟨nz,zt,a,ha,met⟩ := hw z hz
      apply card_pos.mpr
      by_cases eq : x = a
      · refine ⟨_,mem_filter.mpr ⟨hei y hy by' a ha z nz (by grind) (by grind) met, ?_⟩⟩
        unfold g
        ext
        grind
      · refine ⟨_,mem_filter.mpr ⟨hei x hx bx a ha z nz eq (by grind) met, ?_⟩⟩
        unfold g
        ext
        grind
    simpa [Nat.add_comm] using slices E g W h0 h1

/- The optional exceptional colour p gets its own fibre, even if the
   second partner for p lies outside the anchor set. -/
private theorem anchored_bound (ex : Exact C X Y Z) (flat : Flat t D)
    (cov : SmallCover C X Y Z D) (b : Basis C S) (anc : Anchors X Y Z T)
    (hd : Disjoint S T) (W : F) (hw : ∀ z ∈ W, z ∉ S ∧ z ∉ T ∧ Reach X Y Z T z)
    (p : ℕ) (m : ℕ) (hm : m = 1 ∨ m = 2)
    (rich : m = 2 → ∀ z ∈ W, ∃ a ∈ T, Meets X Y Z {a,z} ∧
      ∃ q ∉ S, q ≠ z ∧ q ≠ a ∧ (q ∈ T ∨ z = p) ∧ S ∪ {q,z} ∈ D) :
    2*T.card - 3 + W.card * m + t * (W.card + (T.card - 2)) ≤ D.card := by
  let E := cut D (fun H => S \ H) ∅
  let tag := fun H : F => if p ∈ H \ (S ∪ T) then ({p} : F) else H \ (S ∪ T)
  have h0 : 2*T.card - 3 ≤ (cut E tag ∅).card := by
    apply anc.center hd
    intro a ha c hc ne
    have h := cov.force flat b (anc.2.2 a ha c hc ne) (by rw [disjoint_left] at *; grind)
      (pair_le a c)
    have he : S ∪ {a,c} ∈ E := mem_filter.mpr ⟨h,by ext; grind⟩
    have hs : (S ∪ {a,c}) \ (S ∪ T) = ∅ := by ext; grind
    exact mem_filter.mpr ⟨he,by unfold tag; rw [hs]; simp⟩
  have h1 (z) (hz : z ∈ W) : m ≤ (cut E tag {z}).card := by
    obtain ⟨nz,zt,hr⟩ := hw z hz
    have hx (v : ℕ) (hv : v ∈ T ∨ z = p) (h : S ∪ {v,z} ∈ D) :
        S ∪ {v,z} ∈ cut E tag {z} := by
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨h,by ext; grind⟩, ?_⟩
      unfold tag
      split
      · grind
      · ext; grind
    have hy (a : ℕ) (ha : a ∈ T) (ma : Meets X Y Z {a,z}) :=
      hx a (.inl ha) (cov.force flat b ma (by rw [disjoint_left] at *; grind) (pair_le a z))
    rcases hm with h | h
    · obtain ⟨a,ha,ma⟩ := hr
      rw [h]
      exact card_pos.mpr ⟨_,hy a ha ma⟩
    · obtain ⟨a,ha,ma,q,nq,qz,qa,hv,hq⟩ := rich h z hz
      rw [h]
      apply two (hy a ha ma) (hx q hv hq)
      intro eq
      have : q ∈ S ∪ {a,z} := eq.symm ▸ (by simp : q ∈ S ∪ {q,z})
      grind
  have hbase := slices E tag W h0 h1
  have h := slices D (fun H => S \ H) S hbase (row_count ex flat cov b anc hd W hw)
  rwa [b.size] at h

private theorem two_overlap (ex : Exact C X Y Z) (flat : Flat t D) (cov : SmallCover C X Y Z D)
    (xy : (X ∩ Y).Nonempty) (yz : (Y ∩ Z).Nonempty) (xz : Disjoint X Z) :
    threshold t ≤ D.card := by
  obtain ⟨a,ha⟩ := xy
  obtain ⟨b,hb⟩ := yz
  obtain ⟨ax,ay⟩ := mem_inter.mp ha
  obtain ⟨by',bz⟩ := mem_inter.mp hb
  have ne : a ≠ b := by rw [disjoint_left] at xz; grind
  let T : F := {a,b}
  have ct : T.card = 2 := by simp [T,ne]
  have anc : Anchors X Y Z T := by
    refine ⟨ct.ge,by omega,?_⟩
    intro i hi j hj ij
    exact ⟨⟨a,ax,by unfold T at *; grind⟩,⟨a,ay,by unfold T at *; grind⟩,
      ⟨b,bz,by unfold T at *; grind⟩⟩
  obtain ⟨S,bs,hd⟩ := avoiding ex.1 ct.le
  let W := (X ∪ Z) \ (S ∪ T)
  have hw (z) (hz : z ∈ W) : z ∉ S ∧ z ∉ T ∧ Reach X Y Z T z := by
    obtain ⟨hz,hn⟩ := mem_sdiff.mp hz
    refine ⟨by grind,by grind,?_⟩
    rcases mem_union.mp hz with hx|hz'
    · exact ⟨b,by simp [T],⟨z,hx,by simp⟩,⟨b,by',by simp⟩,⟨b,bz,by simp⟩⟩
    · exact ⟨a,by simp [T],⟨a,ax,by simp⟩,⟨a,ay,by simp⟩,⟨z,hz',by simp⟩⟩
  have h := anchored_bound ex flat cov bs anc hd W hw 0 1 (.inl rfl) (by simp)
  have hwc : t+2 ≤ W.card := by
    have p := le_card_sdiff (S ∪ T) (X ∪ Z)
    rw [card_union_of_disjoint xz,card_union_of_disjoint hd,ct,bs.size,ex.2.1,ex.2.2.2] at p
    apply le_trans _ p
    omega
  rw [ct] at h
  unfold threshold
  have he : (t+3)/2 ≤ t+1 := by omega
  nlinarith [Nat.mul_le_mul_left (t+2) he, Nat.mul_le_mul_left t hwc]

private def Over (X Y Z : F) := X ∩ Y ∪ Y ∩ Z ∪ Z ∩ X

private theorem count_atoms (ex : Exact C X Y Z) (no : ∀ x ∈ X, x ∈ Y → x ∉ Z) :
    (X ∪ Y ∪ Z).card + (Over X Y Z).card = 3 * (t+2) := by
  have he : Over X Y Z = (X ∩ Y) ∪ ((X ∪ Y) ∩ Z) := by unfold Over; ext; grind
  have hd : Disjoint (X ∩ Y) ((X ∪ Y) ∩ Z) := by rw [disjoint_left]; grind
  rw [he,card_union_of_disjoint hd]
  have h := card_union_add_card_inter X Y
  have g := card_union_add_card_inter (X ∪ Y) Z
  rw [ex.2.1,ex.2.2.1] at h
  rw [ex.2.2.2] at g
  omega

private theorem meets1 {a z : ℕ} (ha : a ∈ Y ∩ Z) (hz : z ∈ X) : Meets X Y Z {a,z} :=
  ⟨⟨z,hz,by simp⟩,⟨a,(mem_inter.mp ha).1,by simp⟩,⟨a,(mem_inter.mp ha).2,by simp⟩⟩

private theorem Meets.rot (h : Meets X Y Z T) : Meets Y Z X T := ⟨h.2.1,h.2.2,h.1⟩

/- At minimum union size a private colour has a second possible partner.
   If that partner already represents a row, free it by changing the row. -/
private theorem extra (ex : Exact C X Y Z) (flat : Flat t D) (cov : SmallCover C X Y Z D)
    (bs : Basis C S) {a z : ℕ} (ax : a ∉ X) (hz : z ∈ X) (nz : z ∉ S)
    (many : 1 < (Y ∩ Z).card) :
    ∃ q ∉ S, q ≠ z ∧ q ≠ a ∧ S ∪ {q,z} ∈ D := by
  obtain ⟨s,hs,sa⟩ := exists_mem_ne many a
  have sx : s ∉ X := by
    intro h
    obtain ⟨V,bv,hd⟩ := avoiding ex.1 (show ({s} : F).card ≤ 2 by simp)
    have met : Meets X Y Z {s} := ⟨⟨s,h,by simp⟩,⟨s,(mem_inter.mp hs).1,by simp⟩,
      ⟨s,(mem_inter.mp hs).2,by simp⟩⟩
    have hf := cov.force flat bv met hd (by simp)
    have hc := flat _ hf
    rw [card_union_of_disjoint hd, bv.size,card_singleton] at hc
    omega
  by_cases si : s ∈ S
  · obtain ⟨x,nx,xa,bx⟩ := bs.change si ex.1 a
    by_cases xz : x = z
    · subst x
      have hc := le_card_sdiff S X
      rw [ex.2.1,bs.size] at hc
      obtain ⟨q,hq,qz⟩ := exists_mem_ne (show 1 < (X \ S).card by omega) z
      obtain ⟨qx,nq⟩ := mem_sdiff.mp hq
      have hh := cov.force flat bx (meets1 hs qx) (by rw [disjoint_left]; grind) (pair_le s q)
      have e : insert z (S.erase s) ∪ {s,q} = S ∪ {q,z} := by ext; grind
      exact ⟨q,nq,qz,by grind,e ▸ hh⟩
    · have hh := cov.force flat bx (meets1 hs hz) (by rw [disjoint_left]; grind) (pair_le s z)
      have e : insert x (S.erase s) ∪ {s,z} = S ∪ {x,z} := by ext; grind
      exact ⟨x,nx,xz,xa,e ▸ hh⟩
  · exact ⟨s,si,by grind,sa,cov.force flat bs (meets1 hs hz)
      (by rw [disjoint_left]; grind) (pair_le s z)⟩

private theorem uniform_bound (ex : Exact C X Y Z) (flat : Flat t D) (cov : SmallCover C X Y Z D)
    (jc : J.card = t+2) (rows : ∀ i, C i = J)
    (anc : Anchors X Y Z T) (tj : T ⊆ J)
    (reach : ∀ z ∈ X ∪ Y ∪ Z, Reach X Y Z T z)
    (big : t+2+(t+3)/2+1 ≤ (X ∪ Y ∪ Z).card) : threshold t ≤ D.card := by
  have choosePair (a l : ℕ) (aj : a ∈ J) (lj : l ∈ J) (ne : l ≠ a) :
      Basis C ((J.erase l).erase a) := by
    obtain ⟨B,hb,hd⟩ := avoiding ex.1 (pair_le a l)
    have hc := hb.size
    have sub : B ⊆ (J.erase l).erase a := by
      obtain ⟨f,_,hf,rfl⟩ := hb
      intro z hz
      obtain ⟨i,_,rfl⟩ := mem_image.mp hz
      have hi := hf i
      rw [rows i] at hi
      rw [disjoint_left] at hd
      grind
    have eq := eq_of_subset_of_card_le sub (by
      rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,aj⟩),card_erase_of_mem lj,jc,hc]; omega)
    exact eq ▸ hb
  let W := (X ∪ Y ∪ Z) \ J
  let g := fun H : F => H \ J
  have h0 : 1 ≤ (cut D g ∅).card := by
    obtain ⟨a,ha,l,hl,ne⟩ := one_lt_card.mp anc.1
    have aj := tj ha
    have lj := tj hl
    have hh := cov.force flat (choosePair a l aj lj ne.symm) (anc.2.2 a ha l hl ne)
      (by rw [disjoint_left]; grind) (pair_le a l)
    apply card_pos.mpr
    refine ⟨_,mem_filter.mpr ⟨hh,?_⟩⟩
    unfold g
    ext
    grind
  have h1 (z) (hz : z ∈ W) : t+1 ≤ (cut D g {z}).card := by
    obtain ⟨ho,nz⟩ := mem_sdiff.mp hz
    obtain ⟨a,ha,met⟩ := reach z ho
    have aj := tj ha
    have hi : (J.erase a).card ≤ (cut D g {z}).card := by
      apply card_le_card_of_injOn (fun l => insert z (J.erase l))
      · intro l hl
        obtain ⟨ne,lj⟩ := mem_erase.mp hl
        have hh := cov.force flat (choosePair a l aj lj ne) met
          (by rw [disjoint_left]; grind) (pair_le a z)
        have eq : (J.erase l).erase a ∪ {a,z} = insert z (J.erase l) := by ext; grind
        rw [eq] at hh
        refine mem_filter.mpr ⟨hh,?_⟩
        unfold g
        ext
        grind
      · intro l hl i hi eq
        have lj := (mem_erase.mp hl).2
        have hn : l ∉ insert z (J.erase l) := by grind
        change insert z (J.erase l) = insert z (J.erase i) at eq
        rw [eq] at hn
        grind
    rw [card_erase_of_mem aj,jc] at hi
    omega
  have lo := slices D g W h0 h1
  have hw : (t+3)/2+1 ≤ W.card := by
    apply le_trans _ (le_card_sdiff _ _)
    rw [jc]
    omega
  unfold threshold
  nlinarith [Nat.mul_le_mul_left (t+1) hw,show (t+3)/2 ≤ t+1 by omega]

private theorem many_opp (ex : Exact C X Y Z) {z : ℕ} (zx : z ∈ X)
    (ny : z ∉ Y) (nz : z ∉ Z) (small : (X ∪ Y ∪ Z).card ≤ t+2+(t+3)/2) :
    1 < (Y ∩ Z).card := by
  have h := card_union_add_card_inter Y Z
  rw [ex.2.2.1,ex.2.2.2] at h
  have l := card_le_card (show insert z (Y ∪ Z) ⊆ X ∪ Y ∪ Z by grind)
  rw [card_insert_of_notMem (by grind : z ∉ Y ∪ Z)] at l
  omega

private theorem triangle_sdr (ex : Exact C X Y Z) (flat : Flat t D)
    (cov : SmallCover C X Y Z D) (no : ∀ x ∈ X, x ∈ Y → x ∉ Z)
    {a b c : ℕ} (ha : a ∈ Y ∩ Z) (hb : b ∈ Z ∩ X) (hc : c ∈ X ∩ Y)
    (bs : Basis C S) (hd : Disjoint S {a,b,c}) (ct : ({a,b,c} : F).card = 3)
    (anc : Anchors X Y Z {a,b,c}) (reach : ∀ z ∈ X ∪ Y ∪ Z, Reach X Y Z {a,b,c} z) :
    threshold t ≤ D.card := by
  let T : F := {a,b,c}
  let O := X ∪ Y ∪ Z
  let W := O \ (S ∪ T)
  have hw (z) (hz : z ∈ W) : z ∉ S ∧ z ∉ T ∧ Reach X Y Z T z :=
    ⟨by unfold W at hz; grind,by unfold W at hz; grind,reach z (mem_sdiff.mp hz).1⟩
  change T.card = 3 at ct
  have cw : O.card ≤ W.card + (t+3) := by
    have h := le_card_sdiff (S ∪ T) O
    rw [card_union_of_disjoint hd,bs.size,ct] at h
    unfold W
    omega
  have atom : O.card + (Over X Y Z).card = 3*(t+2) := count_atoms ex no
  have sub : Over X Y Z ⊆ O := by unfold Over O; grind
  have sp := card_le_card sub
  by_cases large : t+2+(t+3)/2+1 ≤ O.card
  · have h := anchored_bound ex flat cov bs anc hd W hw 0 1 (.inl rfl) (by simp)
    change 2*T.card - 3 + W.card * 1 + t * (W.card + (T.card - 2)) ≤ D.card at h
    rw [ct] at h
    unfold threshold
    have hi : (t+3)/2 ≤ W.card := by omega
    nlinarith [Nat.mul_le_mul_left t hi,show (t+3)/2 ≤ t+1 by omega]
  have priv : (O \ Over X Y Z).card ≤ 1 := by
    have := card_sdiff_add_card_eq_card sub
    omega
  obtain ⟨p,hp⟩ : ∃ p, ∀ z ∈ O, z ∉ Over X Y Z → z = p := by
    by_cases h : (O \ Over X Y Z).Nonempty
    · obtain ⟨p,hp⟩ := h
      exact ⟨p,fun z hz hn => card_le_one.mp priv z (mem_sdiff.mpr ⟨hz,hn⟩) p hp⟩
    · exact ⟨0,fun z hz hn => False.elim (h ⟨z,mem_sdiff.mpr ⟨hz,hn⟩⟩)⟩
  have ax : a ∉ X := by grind
  have by' : b ∉ Y := by grind
  have cz : c ∉ Z := by grind
  have ab : a ≠ b := by grind
  have ac : a ≠ c := by grind
  have bc : b ≠ c := by grind
  have small : O.card ≤ t+2+(t+3)/2 := by omega
  have rich : ∀ z ∈ W, ∃ v ∈ T, Meets X Y Z {v,z} ∧
      ∃ q ∉ S, q ≠ z ∧ q ≠ v ∧ (q ∈ T ∨ z = p) ∧ S ∪ {q,z} ∈ D := by
    intro z hz
    have zo := (mem_sdiff.mp hz).1
    have nz := (hw z hz).1
    have nt := (hw z hz).2.1
    have good {v q : ℕ} (hv : v ∈ T) (hq : q ∈ T) (ne : v ≠ q)
        (mv : Meets X Y Z {v,z}) (mq : Meets X Y Z {q,z}) :
        ∃ v ∈ T, Meets X Y Z {v,z} ∧
          ∃ q ∉ S, q ≠ z ∧ q ≠ v ∧ (q ∈ T ∨ z = p) ∧ S ∪ {q,z} ∈ D := by
      have nq := disjoint_right.mp hd hq
      exact ⟨v,hv,mv,q,nq,by grind,ne.symm,.inl hq,
        cov.force flat bs mq (by rw [disjoint_left]; grind) (pair_le q z)⟩
    have at' : a ∈ T := by simp [T]
    have bt : b ∈ T := by simp [T]
    have cT : c ∈ T := by simp [T]
    by_cases hov : z ∈ Over X Y Z
    · unfold Over at hov
      simp only [mem_union,mem_inter] at hov
      rcases hov with (⟨xx,yy⟩|⟨yy,zz⟩)|⟨zz,xx⟩
      · exact good at' bt ab (meets1 ha xx) (meets1 hb yy).rot.rot
      · exact good bt cT bc (meets1 hb yy).rot.rot (meets1 hc zz).rot
      · exact good at' cT ac (meets1 ha xx) (meets1 hc zz).rot
    have zp := hp z zo hov
    unfold Over at hov
    unfold O at zo small
    rcases mem_union.mp zo with h|zz
    · rcases mem_union.mp h with xx|yy
      · obtain ⟨q,nq,qz,qa,hq⟩ := extra ex flat cov bs ax xx nz
          (many_opp ex xx (by grind) (by grind) small)
        exact ⟨a,at',meets1 ha xx,q,nq,qz,qa,.inr zp,hq⟩
      · have le : (Y ∪ Z ∪ X).card ≤ t+2+(t+3)/2 := by
          rwa [show Y ∪ Z ∪ X = X ∪ Y ∪ Z by ext; grind]
        obtain ⟨q,nq,qz,qb,hq⟩ := extra ex.rot flat cov.rot bs by' yy nz
          (many_opp ex.rot yy (by grind) (by grind) le)
        exact ⟨b,bt,(meets1 hb yy).rot.rot,q,nq,qz,qb,.inr zp,hq⟩
    · have le : (Z ∪ X ∪ Y).card ≤ t+2+(t+3)/2 := by
        rwa [show Z ∪ X ∪ Y = X ∪ Y ∪ Z by ext; grind]
      obtain ⟨q,nq,qz,qc,hq⟩ := extra ex.rot.rot flat cov.rot.rot bs cz zz nz
        (many_opp ex.rot.rot zz (by grind) (by grind) le)
      exact ⟨c,cT,(meets1 hc zz).rot,q,nq,qz,qc,.inr zp,hq⟩
  have h := anchored_bound ex flat cov bs anc hd W hw p 2 (.inr rfl) (fun _ => rich)
  change 2*T.card - 3 + W.card * 2 + t * (W.card + (T.card - 2)) ≤ D.card at h
  rw [ct] at h
  unfold threshold
  have hi : (t+3)/2 ≤ W.card+1 := by omega
  nlinarith [Nat.mul_le_mul_left t hi]

private theorem triangle (ht : 1 ≤ t) (ex : Exact C X Y Z) (flat : Flat t D)
    (cov : SmallCover C X Y Z D) (no : ∀ x ∈ X, x ∈ Y → x ∉ Z)
    (xy : (X ∩ Y).Nonempty) (yz : (Y ∩ Z).Nonempty) (zx : (Z ∩ X).Nonempty) :
    threshold t ≤ D.card := by
  by_contra bad
  have data (a b c : ℕ) (ha : a ∈ Y ∩ Z) (hb : b ∈ Z ∩ X) (hc : c ∈ X ∩ Y) :
      ({a,b,c} : F).card = 3 ∧ Anchors X Y Z {a,b,c} ∧
      ∀ z ∈ X ∪ Y ∪ Z, Reach X Y Z {a,b,c} z := by
    have ab : a ≠ b := by grind
    have ac : a ≠ c := by grind
    have bc : b ≠ c := by grind
    have ct : ({a,b,c} : F).card = 3 := by simp [ab,ac,bc]
    refine ⟨ct,⟨by omega,ct.le,?_⟩,?_⟩
    · intro i hi j hj ne
      unfold Meets
      refine ⟨?_,?_,?_⟩
      · by_cases h : i ∈ X
        · exact ⟨i,h,by simp⟩
        · exact ⟨j,by grind,by simp⟩
      · by_cases h : i ∈ Y
        · exact ⟨i,h,by simp⟩
        · exact ⟨j,by grind,by simp⟩
      · by_cases h : i ∈ Z
        · exact ⟨i,h,by simp⟩
        · exact ⟨j,by grind,by simp⟩
    · intro z hz
      simp only [mem_union] at hz
      rcases hz with (hx | hy) | hz
      · exact ⟨a,by simp,meets1 ha hx⟩
      · exact ⟨b,by simp,(meets1 hb hy).rot.rot⟩
      · exact ⟨c,by simp,(meets1 hc hz).rot⟩
  have uniform (a b c : ℕ) (ha : a ∈ Y ∩ Z) (hb : b ∈ Z ∩ X) (hc : c ∈ X ∩ Y) :
      ∃ J : F, J.card = t+2 ∧ ({a,b,c} : F) ⊆ J ∧ ∀ i, C i = J := by
    obtain ⟨ct,anc,reach⟩ := data a b c ha hb hc
    rcases avoiding_or_uniform ex.1 ct.le with ⟨S,bs,hd⟩ | ⟨_,u⟩
    · exact (bad (triangle_sdr ex flat cov no ha hb hc bs hd ct anc reach)).elim
    · exact u
  obtain ⟨a,ha⟩ := yz
  obtain ⟨b,hb⟩ := zx
  obtain ⟨c,hc⟩ := xy
  obtain ⟨J,jc,tj,rows⟩ := uniform a b c ha hb hc
  have sub (x y z : ℕ) (hx : x ∈ Y ∩ Z) (hy : y ∈ Z ∩ X) (hz : z ∈ X ∩ Y) :
      ({x,y,z} : F) ⊆ J := by
    obtain ⟨L,_,hl,rl⟩ := uniform x y z hx hy hz
    have eq : L = J := (rl ⟨0,ht⟩).symm.trans (rows ⟨0,ht⟩)
    exact eq ▸ hl
  have os : Over X Y Z ⊆ J := by
    intro x h
    rcases mem_union.mp h with h|h
    · rcases mem_union.mp h with h|h
      · exact sub a b x ha hb h (by simp)
      · exact sub x b c h hb hc (by simp)
    · exact sub a x c ha h hc (by simp)
  have lo := card_le_card os
  have ho := count_atoms ex no
  obtain ⟨_,anc,reach⟩ := data a b c ha hb hc
  exact bad (uniform_bound ex flat cov jc rows anc tj reach (by omega))

/- With one or zero intersections we use two sorts of tests at each
   representative set. A merged pair costs k units, a private triple one. -/
private def pairs (B A W : F) : Finset F :=
  (A ×ˢ W).image fun r => B ∪ {r.1,r.2}

private def triples (B U V W : F) : Finset F :=
  (U ×ˢ (V ×ˢ W)).image fun r => B ∪ {r.1,r.2.1,r.2.2}

private theorem pair_mem {B A W H : F} :
    H ∈ pairs B A W ↔ ∃ x ∈ A, ∃ z ∈ W, B ∪ {x,z} = H := by
  simp [pairs,and_assoc]

private theorem tri_mem {B U V W H : F} :
    H ∈ triples B U V W ↔ ∃ x ∈ U, ∃ y ∈ V, ∃ z ∈ W, B ∪ {x,y,z} = H := by
  simp [triples,and_assoc]

private theorem pair_count {B A W : F} (ba : Disjoint B A) (bw : Disjoint B W)
    (aw : Disjoint A W) : (pairs B A W).card = A.card * W.card := by
  unfold pairs
  rw [card_image_of_injOn,card_product]
  rintro ⟨x,z⟩ h ⟨a,c⟩ h' eq
  simp only [mem_coe,mem_product] at h h'
  change B ∪ {x,z} = B ∪ {a,c} at eq
  have hx : x ∈ B ∪ {a,c} := eq ▸ (by simp : x ∈ B ∪ {x,z})
  have hz : z ∈ B ∪ {a,c} := eq ▸ (by simp : z ∈ B ∪ {x,z})
  rw [disjoint_left] at ba bw aw
  grind

private theorem tri_count {B U V W : F} (bu : Disjoint B U) (bv : Disjoint B V)
    (bw : Disjoint B W) (uv : Disjoint U V) (uw : Disjoint U W) (vw : Disjoint V W) :
    (triples B U V W).card = U.card * (V.card * W.card) := by
  unfold triples
  rw [card_image_of_injOn,card_product,card_product]
  rintro ⟨x,y,z⟩ h ⟨a,b,c⟩ h' eq
  simp only [mem_coe,mem_product] at h h'
  change B ∪ {x,y,z} = B ∪ {a,b,c} at eq
  have hx : x ∈ B ∪ {a,b,c} := eq ▸ (by simp : x ∈ B ∪ {x,y,z})
  have hy : y ∈ B ∪ {a,b,c} := eq ▸ (by simp : y ∈ B ∪ {x,y,z})
  have hz : z ∈ B ∪ {a,b,c} := eq ▸ (by simp : z ∈ B ∪ {x,y,z})
  rw [disjoint_left] at bu bv bw uv uw vw
  grind

private def through (P : Finset F) (H : F) : Finset F := P.filter (fun R => H ⊆ R)

private theorem through_mem {P : Finset F} {H R : F} :
    R ∈ through P H ↔ R ∈ P ∧ H ⊆ R := mem_filter

private theorem tri_size {B U V W R : F} (hb : B.card = t)
    (bu : Disjoint B U) (bv : Disjoint B V) (bw : Disjoint B W)
    (uv : Disjoint U V) (uw : Disjoint U W) (vw : Disjoint V W)
    (hr : R ∈ triples B U V W) : R.card = t+3 := by
  obtain ⟨x,hx,y,hy,z,hz,rfl⟩ := tri_mem.mp hr
  rw [disjoint_left] at bu bv bw uv uw vw
  have h : Disjoint B {x,y,z} := by rw [disjoint_left]; grind
  have xy : x ≠ y := by grind
  have xz : x ≠ z := by grind
  have yz : y ≠ z := by grind
  rw [card_union_of_disjoint h,hb]
  simp [xy,xz,yz]

private theorem outside_one {R H : F} (hr : R.card = t+3) (hh : H.card = t+2)
    (hs : H ⊆ R) {x : ℕ} (hx : x ∈ R) (hn : x ∉ H) : R = insert x H := by
  symm
  exact eq_of_subset_of_card_le (insert_subset hx hs) (by rw [card_insert_of_notMem hn]; omega)

private theorem through_le {P : Finset F} {H L : F} (hh : H.card = t+2)
    (sz : ∀ R ∈ P, R.card = t+3) (hit : ∀ R ∈ P, ∃ z ∈ L, z ∈ R)
    (hd : Disjoint H L) : (through P H).card ≤ L.card := by
  have sub : through P H ⊆ L.image (fun x => insert x H) := by
    intro R h
    obtain ⟨hr,hs⟩ := through_mem.mp h
    obtain ⟨x,hx,xr⟩ := hit R hr
    exact mem_image.mpr ⟨x,hx,(outside_one (sz R hr) hh hs xr (disjoint_right.mp hd hx)).symm⟩
  exact (card_le_card sub).trans card_image_le

private theorem through_unique {B H : F} {P : Finset F} (hh : H.card = t+2)
    (sz : ∀ R ∈ P, R.card = t+3) (sub : ∀ R ∈ P, B ⊆ R)
    (nh : ¬ B ⊆ H) : (through P H).card ≤ 1 := by
  obtain ⟨x,hx,nx⟩ := not_subset.mp nh
  have he (R) (h : R ∈ through P H) : R = insert x H := by
    obtain ⟨hr,hs⟩ := through_mem.mp h
    exact outside_one (sz R hr) hh hs (sub R hr hx) nx
  exact card_le_one.mpr fun R h Q g => (he R h).trans (he Q g).symm

private theorem through_box {B H U V W : F} (hh : H.card = t+2) (hb : B.card = t)
    (bu : Disjoint B U) (bv : Disjoint B V) (bw : Disjoint B W)
    (uv : Disjoint U V) (uw : Disjoint U W) (vw : Disjoint V W)
    (sub : B ⊆ H) (l : ℕ)
    (u : Disjoint H U → U.card ≤ l) (v : Disjoint H V → V.card ≤ l)
    (w : Disjoint H W → W.card ≤ l) :
    (through (triples B U V W) H).card ≤ l := by
  have sz (R) (hr : R ∈ triples B U V W) := tri_size hb bu bv bw uv uw vw hr
  by_cases du : Disjoint H U
  · apply le_trans (through_le hh sz _ du) (u du)
    intro R hr
    obtain ⟨x,hx,_,_,_,_,rfl⟩ := tri_mem.mp hr
    exact ⟨x,hx,by simp⟩
  by_cases dv : Disjoint H V
  · apply le_trans (through_le hh sz _ dv) (v dv)
    intro R hr
    obtain ⟨_,_,y,hy,_,_,rfl⟩ := tri_mem.mp hr
    exact ⟨y,hy,by simp⟩
  by_cases dw : Disjoint H W
  · apply le_trans (through_le hh sz _ dw) (w dw)
    intro R hr
    obtain ⟨_,_,_,_,z,hz,rfl⟩ := tri_mem.mp hr
    exact ⟨z,hz,by simp⟩
  obtain ⟨x,hx,ux⟩ := not_disjoint_iff.mp du
  obtain ⟨y,hy,vy⟩ := not_disjoint_iff.mp dv
  obtain ⟨z,hz,wz⟩ := not_disjoint_iff.mp dw
  have sz' : (B ∪ {x,y,z}).card = t+3 := sz _ (tri_mem.mpr ⟨x,ux,y,vy,z,wz,rfl⟩)
  have := card_le_card (show B ∪ {x,y,z} ⊆ H by grind)
  omega

private structure Group (C : Rows t) (X Y Z S : F) where
  B : F
  base : Basis C B
  ex : Exact C X Y Z
  xz : Disjoint X Z
  yz : Disjoint Y Z

namespace Group
variable (g : Group C X Y Z S)
private def K := S ∪ g.B
private def A := (X ∩ Y) \ g.K
private def U := (X \ Y) \ g.K
private def V := (Y \ X) \ g.K
private def W := Z \ g.K
private def P := pairs g.B g.A g.W
private def Q := triples g.B g.U g.V g.W
private def fee (H : F) := (if H ∈ g.P then t+2 else 0) + (through g.Q H).card
private def Mass := (t+2) * (g.A.card * g.W.card) + g.U.card * (g.V.card * g.W.card)

private theorem ba : Disjoint g.B g.A := by unfold A K; rw [disjoint_left]; grind
private theorem bu : Disjoint g.B g.U := by unfold U K; rw [disjoint_left]; grind
private theorem bv : Disjoint g.B g.V := by unfold V K; rw [disjoint_left]; grind
private theorem bw : Disjoint g.B g.W := by unfold W K; rw [disjoint_left]; grind
private theorem uv : Disjoint g.U g.V := by unfold U V; rw [disjoint_left]; grind
private theorem aw : Disjoint g.A g.W := by
  have h := disjoint_left.mp g.xz
  unfold A W; rw [disjoint_left]; grind
private theorem uw : Disjoint g.U g.W := by
  have h := disjoint_left.mp g.xz
  unfold U W; rw [disjoint_left]; grind
private theorem vw : Disjoint g.V g.W := by
  have h := disjoint_left.mp g.yz
  unfold V W; rw [disjoint_left]; grind

private theorem sizeQ (R : F) (hr : R ∈ g.Q) : R.card = t+3 :=
  tri_size g.base.size g.bu g.bv g.bw g.uv g.uw g.vw hr

private theorem subQ (R : F) (hr : R ∈ g.Q) : g.B ⊆ R := by
  obtain ⟨x,_,y,_,z,_,rfl⟩ := tri_mem.mp hr
  exact subset_union_left

private theorem subP (R : F) (hr : R ∈ g.P) : g.B ⊆ R := by
  obtain ⟨x,_,z,_,rfl⟩ := pair_mem.mp hr
  exact subset_union_left

private theorem total (flat : Flat t D) (cov : Fractional C X Y Z D w) :
    (g.Mass : ℝ) ≤ ∑ H ∈ D, (g.fee H : ℝ) * w H := by
  have sub : g.P ⊆ Heavy D w := by
    intro H hh
    obtain ⟨a,ha,z,hz,rfl⟩ := pair_mem.mp hh
    obtain ⟨h1,h2⟩ := mem_inter.mp (mem_sdiff.mp ha).1
    have na := disjoint_right.mp g.ba ha
    have nz := disjoint_right.mp g.bw hz
    exact (cov.small flat).force (fun H h => flat H (mem_filter.mp h).1) g.base
      ⟨⟨a,h1,by simp⟩,⟨a,h2,by simp⟩,⟨z,(mem_sdiff.mp hz).1,by simp⟩⟩
      (by rw [disjoint_left]; grind) (pair_le a z)
  have hP : (g.P.card : ℝ) ≤ ∑ H ∈ D with H ∈ g.P, w H := by
    have eq : D.filter (fun H => H ∈ g.P) = g.P := by
      ext H
      simp only [mem_filter]
      exact ⟨And.right,fun h => ⟨(mem_filter.mp (sub h)).1,h⟩⟩
    rw [eq]
    simpa using (sum_le_sum (s := g.P) (f := fun _ => (1:ℝ)) (g := w)
      (fun _ h => (mem_filter.mp (sub h)).2))
  have hQ : (g.Q.card : ℝ) ≤ ∑ H ∈ D, ((through g.Q H).card : ℝ) * w H := by
    calc
      _ = ∑ _R ∈ g.Q, (1:ℝ) := by simp
      _ ≤ ∑ R ∈ g.Q, ∑ H ∈ D, if H ⊆ R then w H else 0 := by
        apply sum_le_sum
        intro R hr
        obtain ⟨x,hx,y,hy,z,hz,rfl⟩ := tri_mem.mp hr
        rw [← sum_filter]
        exact cov.2 _ g.base x (mem_sdiff.mp (mem_sdiff.mp hx).1).1
          y (mem_sdiff.mp (mem_sdiff.mp hy).1).1 z (mem_sdiff.mp hz).1
          (disjoint_right.mp g.bu hx) (disjoint_right.mp g.bv hy) (disjoint_right.mp g.bw hz)
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro H _
        rw [← sum_filter,sum_const,nsmul_eq_mul]
        rfl
  have pc : g.P.card = g.A.card * g.W.card := pair_count g.ba g.bw g.aw
  have qc : g.Q.card = g.U.card * (g.V.card*g.W.card) :=
    tri_count g.bu g.bv g.bw g.uv g.uw g.vw
  unfold Mass
  rw [← pc,← qc,Nat.cast_add,Nat.cast_mul]
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left hP (Nat.cast_nonneg (t+2))) hQ)
  rw [mul_sum,sum_filter,← sum_add_distrib]
  apply le_of_eq
  apply sum_congr rfl
  intro H _
  unfold fee
  split <;> simp [add_mul]

private theorem trace {H : F} (pos : 0 < g.fee H) : S \ g.B ⊆ S \ H := by
  unfold fee at pos
  by_cases h : H ∈ g.P
  · obtain ⟨a,ha,z,hz,rfl⟩ := pair_mem.mp h
    simp only [A,W,K] at ha hz
    grind
  rw [if_neg h,zero_add] at pos
  obtain ⟨R,hr⟩ := card_pos.mp pos
  obtain ⟨hr,hs⟩ := through_mem.mp hr
  obtain ⟨x,hx,y,hy,z,hz,rfl⟩ := tri_mem.mp hr
  simp only [U,V,W,K] at hx hy hz
  grind

private theorem light {H : F} (hh : H.card = t+2) (hn : ¬ g.B ⊆ H) : g.fee H ≤ 1 := by
  have np : H ∉ g.P := fun h => hn (g.subP _ h)
  unfold fee
  rw [if_neg np,zero_add]
  exact through_unique hh g.sizeQ g.subQ hn

private theorem no_both {H : F} (h : H ∈ g.P) : through g.Q H = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro R hR
  obtain ⟨hr,hs⟩ := through_mem.mp hR
  obtain ⟨a,ha,w,_,rfl⟩ := pair_mem.mp h
  obtain ⟨x,hx,y,hy,z,hz,rfl⟩ := tri_mem.mp hr
  have has := hs (by simp : a ∈ g.B ∪ {a,w})
  have na := disjoint_right.mp g.ba ha
  have az := disjoint_left.mp g.aw ha
  simp only [A,U,V] at ha hx hy
  grind

private theorem at_most {H : F} (hh : H.card = t+2) : g.fee H ≤ t+2 := by
  by_cases hn : g.B ⊆ H
  · unfold fee
    split
    · rename_i h
      rw [g.no_both h,card_empty,add_zero]
    · rw [zero_add]
      apply through_box hh g.base.size g.bu g.bv g.bw g.uv g.uw g.vw hn
      · exact fun _ => (card_le_card (show g.U ⊆ X by unfold U; grind)).trans g.ex.2.1.le
      · exact fun _ => (card_le_card (show g.V ⊆ Y by unfold V; grind)).trans g.ex.2.2.1.le
      · exact fun _ => (card_le_card (show g.W ⊆ Z by unfold W; grind)).trans g.ex.2.2.2.le
  · exact (g.light hh hn).trans (by omega)

/- A changed group and the original group may both contribute to H.
   Then the varying private block loses a colour to the changed basis. -/
private theorem save {H : F} (hh : H.card = t+2) (sub : g.B ⊆ H)
    (g₀ : Group C X Y Z S) (root : g₀.B = S) (nh : ¬ S ⊆ H) (pos : 0 < g₀.fee H) :
    g.fee H ≤ t+1 := by
  have np : H ∉ g₀.P := fun h => nh (root ▸ g₀.subP _ h)
  unfold fee at pos
  rw [if_neg np,zero_add] at pos
  obtain ⟨R,hr⟩ := card_pos.mp pos
  obtain ⟨hr,hs⟩ := through_mem.mp hr
  have sz := g₀.sizeQ R hr
  obtain ⟨x,hx,y,hy,z,hz,rfl⟩ := tri_mem.mp hr
  rw [root] at hs sz
  have x' := (mem_sdiff.mp hx).1
  have y' := (mem_sdiff.mp hy).1
  have z' := (mem_sdiff.mp hz).1
  have extH : ∀ a ∈ ({x,y,z} : F), a ∈ H := by
    obtain ⟨l,hl,nl⟩ := not_subset.mp nh
    have eq := outside_one sz hh hs (mem_union_left _ hl) nl
    intro a ha
    have ah := mem_union_right S ha
    rw [eq] at ah
    simp only [U,V,W,K] at hx hy hz
    grind
  have notp : H ∉ g.P := by
    intro h
    obtain ⟨a,ha,w,_,rfl⟩ := pair_mem.mp h
    have am := hs (by simp : a ∈ g.B ∪ {a,w})
    have az := disjoint_left.mp g.xz
    unfold A K at ha
    grind
  unfold fee
  rw [if_neg notp,zero_add]
  have strict (L M : F) (lm : L ⊆ M) (mc : M.card = t+2) {r : ℕ}
      (rm : r ∈ M) (rh : r ∈ H) (dis : Disjoint H L) : L.card ≤ t+1 := by
    have ne : ¬ M ⊆ L := fun h => disjoint_left.mp dis rh (h rm)
    have := card_lt_card (show L ⊂ M from ⟨lm,ne⟩)
    omega
  apply through_box hh g.base.size g.bu g.bv g.bw g.uv g.uw g.vw sub
  · exact strict g.U X (by unfold U; grind) g.ex.2.1 (mem_sdiff.mp x').1 (extH x (by simp))
  · exact strict g.V Y (by unfold V; grind) g.ex.2.2.1 (mem_sdiff.mp y').1 (extH y (by simp))
  · exact strict g.W Z (by unfold W; grind) g.ex.2.2.2 z' (extH z (by simp))

end Group

/- Index each group by the empty or singleton subset missing from S.
   A blocker that contains a contributing basis fixes this index, except
   that the original group can contribute one more unit. -/
private theorem budget {I : Finset F} (g : F → Group C X Y Z S)
    (root : (g ∅).B = S) (sz : I.card = t+1) (small : ∀ i ∈ I, i.card ≤ 1)
    (tag : ∀ i ∈ I, S \ (g i).B = i) {H : F} (hh : H.card = t+2) :
    ∑ i ∈ I, (g i).fee H ≤ t+2 := by
  by_cases active : ∃ i ∈ I, (g i).B ⊆ H ∧ 0 < (g i).fee H
  · obtain ⟨i,hi,sub,pos⟩ := active
    have hit : S \ H = i := by
      rw [← tag i hi]
      exact Subset.antisymm (by grind) ((g i).trace pos)
    have off (j : F) (hj : j ∈ I.erase i) (hn : j ≠ ∅) : (g j).fee H = 0 := by
      obtain ⟨ne,hj⟩ := mem_erase.mp hj
      by_contra! hp
      have ss := (g j).trace (Nat.pos_of_ne_zero hp)
      rw [hit,tag j hj] at ss
      have c := card_pos.mpr (nonempty_iff_ne_empty.mpr hn)
      exact ne (eq_of_subset_of_card_le ss (by have := small i hi; omega))
    rw [← sum_erase_add _ _ hi]
    by_cases hem : ∅ ∈ I.erase i
    · have hsum : ∑ j ∈ I.erase i, (g j).fee H = (g ∅).fee H :=
        sum_eq_single_of_mem ∅ hem (fun j hj hn => off j hj hn)
      rw [hsum]
      have nh : ¬ S ⊆ H := by
        intro h
        have hi0 : i = ∅ := by rw [← hit]; ext; grind
        exact (mem_erase.mp hem).1 hi0.symm
      have lo := (g ∅).light hh (by rwa [root])
      by_cases hp : 0 < (g ∅).fee H
      · have := (g i).save hh sub (g ∅) root nh hp
        omega
      · have := (g i).at_most hh
        omega
    · have he : ∑ j ∈ I.erase i, (g j).fee H = 0 :=
        sum_eq_zero (fun j hj => off j hj (by rintro rfl; contradiction))
      rw [he,zero_add]
      exact (g i).at_most hh
  · have one (i) (hi : i ∈ I) : (g i).fee H ≤ 1 := by
      by_cases h : (g i).B ⊆ H
      · have : ¬ 0 < (g i).fee H := fun p => active ⟨i,hi,h,p⟩
        omega
      · exact (g i).light hh h
    have := sum_le_sum one
    simpa [sz] using le_trans this (show ∑ _i ∈ I, 1 ≤ t+2 by simp [sz])

private theorem packed (flat : Flat t D) (cov : Fractional C X Y Z D w) {I : Finset F}
    (g : F → Group C X Y Z S) (root : (g ∅).B = S) (sz : I.card = t+1)
    (small : ∀ i ∈ I, i.card ≤ 1) (tag : ∀ i ∈ I, S \ (g i).B = i) :
    ((∑ i ∈ I, (g i).Mass : ℕ) : ℝ) ≤ ((t+2 : ℕ) : ℝ) * ∑ H ∈ D, w H := by
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ i ∈ I, ∑ H ∈ D, ((g i).fee H : ℝ) * w H := sum_le_sum fun i _ => (g i).total flat cov
    _ = ∑ H ∈ D, ∑ i ∈ I, ((g i).fee H : ℝ) * w H := sum_comm
    _ ≤ ∑ H ∈ D, ((t+2 : ℕ) : ℝ) * w H := by
      apply sum_le_sum
      intro H h
      rw [← sum_mul,← Nat.cast_sum]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (budget g root sz small tag (flat H h)))
        (cov.1 H h)
    _ = _ := (mul_sum _ _ _).symm

/- The flag e is 1 on the original group and 0 after a change. The
   last hypothesis sharpens the original group when k = 3. -/
private theorem volume {k d u v w e : ℕ} (hk : 3 ≤ k) (he : e ≤ 1)
    (hw : 1+e ≤ w) (u0 : u ≤ k) (v0 : v ≤ k) (w0 : w ≤ k)
    (lu : k+1+e ≤ d+u+w) (lv : k+1+e ≤ d+v+w)
    (all : d = 0 → 2*k+1+e ≤ u+v+w)
    (tiny : k = 3 → e = 1 → d = 1 → 3 ≤ u+v) :
    3*k*k + 4*k*e ≤ 4*(k*(d*w) + u*(v*w)) ∧
    (k = 3 → e = 1 → 14 ≤ k*(d*w) + u*(v*w)) := by
  by_cases dz : d = 0
  · have big := all dz
    have h1 : k*(k+1+e) ≤ u*v + k*w := by
      nlinarith [Nat.mul_le_mul_left k big]
    have h2 : k*(1+e) + w*w ≤ (k+1+e)*w := by nlinarith
    have h3 : k*k*(1+e) ≤ u*(v*w) := by
      nlinarith only [Nat.mul_le_mul_left w h1, Nat.mul_le_mul_left k h2]
    constructor
    · subst d
      rw [zero_mul,mul_zero,zero_add]
      nlinarith [Nat.mul_le_mul_right e (show k ≤ k*k by nlinarith)]
    · intro eq ep
      subst k e
      nlinarith
  have pos : 1 ≤ d := by omega
  have ho : d+w ≤ d*w+1 := by nlinarith
  constructor
  · have mul := Nat.mul_le_mul_left (u*v) (show 1 ≤ w by omega)
    rcases le_total u v with h|h
    · have hu : k+e ≤ d*w+u := by omega
      nlinarith [Nat.mul_le_mul_left k hu, Nat.mul_le_mul_left u h,
        sq_nonneg ((k : ℤ) - 2*u)]
    · have hv : k+e ≤ d*w+v := by omega
      nlinarith [Nat.mul_le_mul_left k hv, Nat.mul_le_mul_left v h,
        sq_nonneg ((k : ℤ) - 2*v)]
  · intro eq ep
    subst k e
    by_cases lg : 5 ≤ d*w
    · omega
    by_cases dd : d = 1
    · have h := tiny rfl rfl dd
      subst d
      rcases (show w = 2 ∨ w = 3 by omega) with rfl | rfl
      · nlinarith
      · rcases (show 2 ≤ u ∨ 2 ≤ v by omega) with h | h <;> nlinarith
    · have d2 : 2 ≤ d := by omega
      have eq : d = 2 := by nlinarith
      have ep : w = 2 := by nlinarith
      subst d w
      nlinarith

set_option maxHeartbeats 500000 in
private theorem Group.mass_lower (ht : 1 ≤ t) (g : Group C X Y Z S)
    (keep : g.A.card = 0 → Disjoint X Y) {e : ℕ} (he : e ≤ 1)
    (room : g.K.card + e ≤ t+1)
    (twice : e = 1 → g.A.card = 1 → (X ∩ Y).card ≤ 1) :
    3*(t+2)*(t+2) + 4*(t+2)*e ≤ 4*g.Mass ∧
    (t+2 = 3 → e = 1 → 14 ≤ g.Mass) := by
  have cx := g.ex.2.1
  have cy := g.ex.2.2.1
  have cz := g.ex.2.2.2
  have xu : (X \ g.K).card = g.A.card + g.U.card := by
    rw [show X \ g.K = g.A ∪ g.U by unfold A U; ext; grind,
      card_union_of_disjoint (by unfold A U; rw [disjoint_left]; grind)]
  have yv : (Y \ g.K).card = g.A.card + g.V.card := by
    rw [show Y \ g.K = g.A ∪ g.V by unfold A V; ext; grind,
      card_union_of_disjoint (by unfold A V; rw [disjoint_left]; grind)]
  have sep (L : F) (h : Disjoint L Z) :
      ((L ∪ Z) \ g.K).card = (L \ g.K).card + g.W.card := by
    rw [show (L ∪ Z) \ g.K = (L \ g.K) ∪ g.W by unfold W; ext; grind,
      card_union_of_disjoint (by unfold W; rw [disjoint_left] at *; grind)]
  apply volume (by omega) he
  · have := le_card_sdiff g.K Z
    unfold W
    omega
  · exact (card_le_card (show g.U ⊆ X by unfold U; grind)).trans cx.le
  · exact (card_le_card (show g.V ⊆ Y by unfold V; grind)).trans cy.le
  · exact (card_le_card (show g.W ⊆ Z by unfold W; grind)).trans cz.le
  · have h := le_card_sdiff g.K (X ∪ Z)
    rw [sep X g.xz,card_union_of_disjoint g.xz,xu,cx,cz] at h
    omega
  · have h := le_card_sdiff g.K (Y ∪ Z)
    rw [sep Y g.yz,card_union_of_disjoint g.yz,yv,cy,cz] at h
    omega
  · intro hz
    have xy := keep hz
    have xz := g.xz
    have yz := g.yz
    have un : Disjoint (X ∪ Y) Z := by rw [disjoint_left] at *; grind
    have h := le_card_sdiff g.K (X ∪ Y ∪ Z)
    rw [sep _ un, card_union_of_disjoint un,card_union_of_disjoint xy,cx,cy,cz,
      show (X ∪ Y) \ g.K = (X \ g.K) ∪ (Y \ g.K) by ext; grind,
      card_union_of_disjoint (by rw [disjoint_left] at *; grind),xu,yv] at h
    omega

  · intro ht' he' ha
    have c := twice he' ha
    have tot := card_union_add_card_inter X Y
    have lo := le_card_sdiff g.K (X ∪ Y)
    have hi : (X ∪ Y) \ g.K ⊆ g.A ∪ g.U ∪ g.V := by
      intro x hx
      simp only [A,U,V,mem_sdiff,mem_union,mem_inter] at hx ⊢
      grind only
    have le := (card_le_card hi).trans (card_union_le _ _)
    have le' := card_union_le g.A g.U
    omega

private theorem strict_total {k n b : ℕ} (hk : 3 ≤ k)
    (sum : b + (k-2)*(3*k*k) ≤ 4*n) (base : 3*k*k+4*k ≤ b)
    (small : k = 3 → 56 ≤ b) : (k*((k+1)/2)+1)*k ≤ n := by
  by_cases h3 : k = 3
  · have := small h3
    subst k
    omega
  by_cases h4 : k = 4
  · subst k
    omega
  have e : k-2+2 = k := by omega
  have hl := Nat.mul_le_mul_right (k*k) (show 5 ≤ k by omega)
  have hu := Nat.mul_le_mul_right (k*k) (show 2*((k+1)/2) ≤ k+1 by omega)
  have hc := congrArg (fun i => i * (3*k*k)) e
  nlinarith only [hl,hu,hc,hk,sum,base]

private theorem sparse (ht : 1 ≤ t) (ex : Exact C X Y Z) (flat : Flat t D)
    (cov : Fractional C X Y Z D w) (xz : Disjoint X Z) (yz : Disjoint Y Z) :
    (threshold t : ℝ) ≤ ∑ H ∈ D, w H := by
  classical
  obtain ⟨a,ha⟩ : ∃ a : ℕ, ¬ Disjoint X Y → a ∈ X ∩ Y := by
    by_cases d : Disjoint X Y
    · exact ⟨0,fun h => (h d).elim⟩
    obtain ⟨a,hx,hy⟩ := not_disjoint_iff.mp d
    exact ⟨a,fun _ => mem_inter.mpr ⟨hx,hy⟩⟩
  obtain ⟨b,hb⟩ : ∃ b, 1 < (X ∩ Y).card → b ∈ X ∩ Y ∧ b ≠ a := by
    by_cases big : 1 < (X ∩ Y).card
    · obtain ⟨b,hb,ne⟩ := exists_mem_ne big a
      exact ⟨b,fun _ => ⟨hb,ne⟩⟩
    · exact ⟨a,fun h => (big h).elim⟩
  obtain ⟨S,bs,ds⟩ := avoiding ex.1 (pair_le a b)
  have na : a ∉ S := disjoint_right.mp ds (by simp)
  have nb : b ∉ S := disjoint_right.mp ds (by simp)
  let I : Finset F := insert ∅ (S.image (fun s => ({s} : F)))
  have h0 : ∅ ∈ I := by simp [I]
  have cI : I.card = t+1 := by
    unfold I
    rw [card_insert_of_notMem (by simp),card_image_of_injective _ singleton_injective,bs.size]
  have small (i) (hi : i ∈ I) : i.card ≤ 1 := by
    rcases mem_insert.mp hi with rfl|hi
    · simp
    obtain ⟨s,_,rfl⟩ := mem_image.mp hi
    simp
  have mk (i : F) : ∃ g : Group C X Y Z S, i ∈ I →
      S \ g.B = i ∧ a ∉ g.K ∧ g.K.card ≤ t+1 ∧ (i = ∅ → g.B = S) := by
    by_cases h : i ∈ S.image (fun s => ({s} : F))
    · obtain ⟨s,hs,rfl⟩ := mem_image.mp h
      obtain ⟨x,nx,ne,bx⟩ := bs.change hs ex.1 a
      let g : Group C X Y Z S := ⟨_,bx,ex,xz,yz⟩
      have eq : g.K = insert x S := by unfold Group.K g; dsimp; ext; grind
      refine ⟨g,fun _ => ⟨?_,?_,?_,by simp⟩⟩
      · change S \ insert x (S.erase s) = {s}
        ext
        grind
      · rw [eq]; grind
      · rw [eq,card_insert_of_notMem nx,bs.size]
    · let g : Group C X Y Z S := ⟨S,bs,ex,xz,yz⟩
      refine ⟨g,fun hi => ?_⟩
      have eq := (mem_insert.mp hi).resolve_right h
      subst i
      simp [Group.K,g,na,bs.size]
  choose g hg using mk
  have root : (g ∅).B = S := (hg ∅ h0).2.2.2 rfl
  have hsum := packed flat cov g root cI small (fun i hi => (hg i hi).1)
  have keep (i) (hi : i ∈ I) : (g i).A.card = 0 → Disjoint X Y := by
    intro h
    by_contra n
    have : a ∈ (g i).A := mem_sdiff.mpr ⟨ha n,(hg i hi).2.1⟩
    have := card_pos.mpr ⟨a,this⟩
    omega
  have hr : (g ∅).K.card + 1 ≤ t+1 := by simp [Group.K,root,bs.size]
  have twice : (g ∅).A.card = 1 → (X ∩ Y).card ≤ 1 := by
    intro ce
    by_contra! big
    obtain ⟨hy,ne⟩ := hb big
    have hx := ha (fun h => disjoint_left.mp h (mem_inter.mp hy).1 (mem_inter.mp hy).2)
    have ee : (g ∅).K = S := by simp [Group.K,root]
    have hh : 1 < (g ∅).A.card := by
      unfold Group.A
      rw [ee]
      exact one_lt_card.mpr ⟨b,mem_sdiff.mpr ⟨hy,nb⟩,a,mem_sdiff.mpr ⟨hx,na⟩,ne⟩
    omega
  have base := (g ∅).mass_lower ht (keep ∅ h0) le_rfl hr (fun _ => twice)
  have rem (i) (hi : i ∈ I.erase ∅) : 3*(t+2)*(t+2) ≤ 4*(g i).Mass := by
    have hi' := (mem_erase.mp hi).2
    simpa using ((g i).mass_lower ht (keep i hi') (show 0 ≤ 1 by decide)
      (by simpa using (hg i hi').2.2.1) (by simp)).1
  have lo := sum_le_sum rem
  rw [sum_const,Nat.nsmul_eq_mul,card_erase_of_mem h0,cI,Nat.add_sub_cancel,← mul_sum] at lo
  have nlo : threshold t * (t+2) ≤ ∑ i ∈ I, (g i).Mass := by
    unfold threshold
    apply strict_total (b := 4*(g ∅).Mass) (k := t+2) (by omega)
    · rw [Nat.add_sub_cancel,← sum_erase_add _ _ h0]
      nlinarith only [lo]
    · simpa using base.1
    · intro h
      have := base.2 h rfl
      omega
  have cmp := (Nat.cast_le (α := ℝ)).mpr nlo
  rw [Nat.cast_mul,mul_comm] at cmp
  exact le_of_mul_le_mul_left (cmp.trans hsum) (by positivity)

/-- Even a fractional cover has mass at least one above the proposed lower endpoint. -/
theorem fractional_lower (ht : 1 ≤ t) (ex : Exact C X Y Z) (flat : Flat t D)
    (frac : Fractional C X Y Z D w) : (threshold t : ℝ) ≤ ∑ H ∈ D, w H := by
  have cov := frac.small flat
  have hf : Flat t (Heavy D w) := fun H h => flat H (mem_filter.mp h).1
  have transfer (h : threshold t ≤ (Heavy D w).card) : (threshold t : ℝ) ≤ ∑ H ∈ D, w H :=
    le_trans (Nat.cast_le.mpr h) (heavy_mass frac.1)
  have no : ∀ x ∈ X, x ∈ Y → x ∉ Z := by
    intro x hx hy hz
    obtain ⟨B,b,hd⟩ := avoiding ex.1 (show ({x} : F).card ≤ 2 by simp)
    have met : Meets X Y Z {x} := ⟨⟨x,hx,by simp⟩,⟨x,hy,by simp⟩,⟨x,hz,by simp⟩⟩
    have h := hf _ (cov.force hf b met hd (by simp))
    rw [card_union_of_disjoint hd,b.size,card_singleton] at h
    omega
  have either (A B : F) : Disjoint A B ∨ (A ∩ B).Nonempty := by
    by_cases h : Disjoint A B
    · exact .inl h
    obtain ⟨x,hx,hy⟩ := not_disjoint_iff.mp h
    exact .inr ⟨x,mem_inter.mpr ⟨hx,hy⟩⟩
  rcases either X Y with xy | xy <;> rcases either Y Z with yz | yz <;>
    rcases either Z X with zx | zx
  · exact sparse ht ex flat frac zx.symm yz
  · exact sparse ht ex.rot.rot flat frac.rot.rot yz.symm xy
  · exact sparse ht ex.rot flat frac.rot xy.symm zx
  · exact transfer (two_overlap ex.rot hf cov.rot yz zx xy.symm)
  · exact sparse ht ex flat frac zx.symm yz
  · exact transfer (two_overlap ex.rot.rot hf cov.rot.rot zx xy yz.symm)
  · exact transfer (two_overlap ex hf cov xy yz zx.symm)
  · exact transfer (triangle ht ex hf cov no xy yz zx)

private theorem Covers.unit (cov : Covers C X Y Z D) : Fractional C X Y Z D (fun _ => 1) := by
  refine ⟨fun _ _ => zero_le_one,?_⟩
  intro S b x hx y hy z hz nx ny nz
  obtain ⟨H,hh,hs⟩ := cov S b x hx y hy z hz nx ny nz
  have hp : 1 ≤ (D.filter (fun A => A ⊆ S ∪ {x,y,z})).card :=
    card_pos.mpr ⟨H,mem_filter.mpr ⟨hh,hs⟩⟩
  simpa using (Nat.cast_le (α := ℝ)).mpr hp

/-- The lower endpoint cannot be attained by a blocker cover. -/
theorem blocker_lower (ht : 1 ≤ t) (ex : Exact C X Y Z) (flat : Flat t D)
    (cov : Covers C X Y Z D) : threshold t ≤ D.card := by
  have h := fractional_lower ht ex flat cov.unit
  simpa using h

def palette (C : Rows t) (X Y Z : F) : F := univ.biUnion C ∪ X ∪ Y ∪ Z

def Attainable (t n : ℕ) : Prop :=
  ∃ (C : Rows t) (X Y Z : F) (D : Finset F), Exact C X Y Z ∧ Flat t D ∧
    (∀ H ∈ D, H ⊆ palette C X Y Z) ∧ Covers C X Y Z D ∧ D.card = n

/-- The upper example uses the balanced split in the Cano et al. construction. -/
theorem blocker_upper (ht : 1 ≤ t) : Attainable t (threshold t) := by
  let k := t+2
  let m := k/2
  let h := (t+3)/2
  let J := range k
  let W := Ico k (k+h)
  let Y := range m ∪ W
  let Z := Ico m (k+m)
  let C : Rows t := fun _ => J
  let f : ℕ × ℕ → F := fun r => insert r.2 (J.erase r.1)
  let D := insert J ((J ×ˢ W).image f)
  have split : m+h = k := by unfold m h k; omega
  have mh : m ≤ h := by unfold m h k; omega
  have jc : J.card = t+2 := card_range k
  have wc : W.card = h := by simp [W]
  have sep : Disjoint J W := by
    rw [disjoint_left]
    simp only [J,W,mem_range,mem_Ico]
    omega
  have ex : Exact C J Y Z := by
    refine ⟨fun _ => jc,jc,?_,?_⟩
    · have hd : Disjoint (range m) W := by
        rw [disjoint_left]
        simp only [W,mem_range,mem_Ico]
        omega
      unfold Y
      rw [card_union_of_disjoint hd,card_range,wc,split]
    · simp [Z,k]
  have flat : Flat t D := by
    intro H hH
    rcases mem_insert.mp hH with rfl | hm
    · exact jc
    obtain ⟨⟨l,u⟩,hlu,rfl⟩ := mem_image.mp hm
    obtain ⟨hl,hu⟩ := mem_product.mp hlu
    have nu := disjoint_right.mp sep hu
    change (insert u (J.erase l)).card = _
    rw [card_insert_of_notMem (by grind : u ∉ J.erase l),card_erase_of_mem hl,jc]
    omega
  have pal : ∀ H ∈ D, H ⊆ palette C J Y Z := by
    intro H hH
    unfold palette Y
    rcases mem_insert.mp hH with rfl | hm
    · grind
    obtain ⟨⟨l,u⟩,hlu,rfl⟩ := mem_image.mp hm
    have hu : u ∈ W := (mem_product.mp hlu).2
    change insert u (J.erase l) ⊆ _
    grind
  have cov : Covers C J Y Z D := by
    intro S bs x hx y hy z hz nx ny nz
    have cs := bs.size
    have sj : S ⊆ J := by
      obtain ⟨b,_,hb,rfl⟩ := bs
      intro v hv
      obtain ⟨i,_,rfl⟩ := mem_image.mp hv
      exact hb i
    have out (u : ℕ) (hu : u ∈ W) (mem : u ∈ S ∪ {x,y,z}) :
        ∃ H ∈ D, H ⊆ S ∪ {x,y,z} := by
      have c : (insert x S).card = t+1 := by rw [card_insert_of_notMem nx,cs]
      obtain ⟨l,hl,nl⟩ := exists_mem_notMem_of_card_lt_card
        (show (insert x S).card < J.card by omega)
      have eq : insert x S = J.erase l := by
        apply eq_of_subset_of_card_le (by grind)
        rw [card_erase_of_mem hl]
        omega
      refine ⟨insert u (J.erase l),mem_insert_of_mem (mem_image.mpr
        ⟨(l,u),mem_product.mpr ⟨hl,hu⟩,rfl⟩),?_⟩
      rw [← eq]
      grind
    by_cases yout : y ∈ W
    · exact out y yout (by simp)
    by_cases zout : z ∈ W
    · exact out z zout (by simp)
    have ym : y < m := mem_range.mp ((mem_union.mp hy).resolve_right yout)
    have zm : m ≤ z ∧ z < k+m := mem_Ico.mp hz
    have yj : y ∈ J := mem_range.mpr (by omega)
    have zj : z ∈ J := by
      simp only [W,mem_Ico] at zout
      exact mem_range.mpr (by omega)
    have ne : y ≠ z := by omega
    have eq : insert y (insert z S) = J := by
      apply eq_of_subset_of_card_le (by grind)
      rw [card_insert_of_notMem (by grind : y ∉ insert z S),card_insert_of_notMem nz,cs,jc]
    refine ⟨J,mem_insert_self _ _,?_⟩
    rw [← eq]
    grind
  have bound : D.card ≤ threshold t := by
    have h1 := card_insert_le J ((J ×ˢ W).image f)
    have h2 := card_image_le (s := J ×ˢ W) (f := f)
    rw [card_product,jc,wc] at h2
    exact h1.trans (Nat.add_le_add_right h2 1)
  exact ⟨C,J,Y,Z,D,ex,flat,pal,cov,Nat.le_antisymm bound (blocker_lower ht ex flat cov)⟩

/-- For each positive t, the least cover size is one above the lower
    endpoint in arXiv 2612.46422v1. -/
theorem exact_blocker_number (t : ℕ) (ht : 1 ≤ t) :
    IsLeast {n : ℕ | Attainable t n} ((t+2)*((t+3)/2)+1) := by
  refine ⟨blocker_upper ht,?_⟩
  rintro n ⟨C,X,Y,Z,D,ex,flat,_,cov,rfl⟩
  exact blocker_lower ht ex flat cov

/-- The least fractional value over all assignments is attained by the
same assignment, with a unit weight on each of its prescribed blockers. -/
theorem exact_fractional_number (t : ℕ) (ht : 1 ≤ t) :
    IsLeast {v : ℝ | ∃ (C : Rows t) (X Y Z : F) (D : Finset F) (w : F → ℝ),
      Exact C X Y Z ∧ Flat t D ∧ (∀ H ∈ D, H ⊆ palette C X Y Z) ∧
      Fractional C X Y Z D w ∧ ∑ H ∈ D, w H = v} (threshold t : ℝ) := by
  constructor
  · obtain ⟨C,X,Y,Z,D,e,f,p,c,n⟩ := blocker_upper ht
    exact ⟨C,X,Y,Z,D,fun _ => 1,e,f,p,c.unit,by simp [n]⟩
  · rintro v ⟨C,X,Y,Z,D,w,e,f,_,c,rfl⟩
    exact fractional_lower ht e f c

#print axioms fractional_lower
#print axioms exact_fractional_number
#print axioms blocker_lower
#print axioms blocker_upper
#print axioms exact_blocker_number

end Khamseh
