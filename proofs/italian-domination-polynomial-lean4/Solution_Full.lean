import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! Shao and Zhao, arXiv:2610.00108v1, §9, last item.
The graph is arbitrary. All functions on the actual vertex set count separately. -/
noncomputable section
open Finset Polynomial
open scoped Classical

namespace Italian
variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- Open neighbourhood restricted to a subset. -/
def hit (G : SimpleGraph α) (S : Finset α) (v : α) := S.filter (G.Adj v)

/-- Direct condition from Definition 2.1. -/
def Valid (G : SimpleGraph α) (f : α → Fin 3) : Prop :=
  ∀ v, f v = 0 → 2 ≤ ∑ u ∈ hit G univ v, (f u).val

def weight (f : α → Fin 3) : ℕ := ∑ v, (f v).val

def validMaps (G : SimpleGraph α) := univ.filter (Valid G)

/-- Cardinality in Definition 1.1, including zero coefficients. -/
def count (G : SimpleGraph α) (k : ℕ) : ℕ :=
  ((validMaps G).filter fun f => k = weight f).card

def poly (G : SimpleGraph α) : ℤ[X] := ∑ f ∈ validMaps G, X ^ weight f

theorem coeff_poly (G : SimpleGraph α) (k : ℕ) :
    (poly G).coeff k = (count G k : ℤ) := by
  simp only [poly, finsetSum_coeff, coeff_X_pow, sum_boole, count]

def Dominates (G : SimpleGraph α) (S : Finset α) : Prop :=
  ∀ v, v ∉ S → (hit G S v).Nonempty

def supports (G : SimpleGraph α) := univ.filter (Dominates G)

/-- A member with an external private neighbour. A self-witness is excluded. -/
def marked (G : SimpleGraph α) (S : Finset α) :=
  S.filter fun u => ∃ v, v ∉ S ∧ hit G S v = {u}

def free (G : SimpleGraph α) (S : Finset α) := S \ marked G S

private def supp (f : α → Fin 3) := univ.filter fun u => f u ≠ 0

private def ones (f : α → Fin 3) := univ.filter fun u => f u = 1

private def lab (S T : Finset α) (v : α) : Fin 3 :=
  if v ∈ T then 1 else if v ∈ S then 2 else 0

omit [DecidableEq α] in
@[simp] private lemma mem_supp (f : α → Fin 3) (v : α) : v ∈ supp f ↔ f v ≠ 0 := by
  simp [supp]

omit [DecidableEq α] in
private lemma hit_sum (G : SimpleGraph α) (f : α → Fin 3) (v : α) :
    ∑ u ∈ hit G univ v, (f u).val = ∑ u ∈ hit G (supp f) v, (f u).val := by
  symm
  refine sum_subset (fun u hu => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2⟩) ?_
  intro u hu h
  have : f u = 0 := by
    by_contra ne
    exact h (mem_filter.mpr ⟨(mem_supp f u).mpr ne, (mem_filter.mp hu).2⟩)
  simp [this]

/-- Exactly the external private witnesses force twos on a dominating support. -/
private lemma valid_iff (G : SimpleGraph α) (f : α → Fin 3) :
    Valid G f ↔ Dominates G (supp f) ∧ ∀ u ∈ marked G (supp f), f u = 2 := by
  constructor
  · intro h
    constructor
    · intro v hv
      have hy := h v (by simpa using hv)
      rw [hit_sum] at hy
      by_contra hn
      rw [not_nonempty_iff_eq_empty.mp hn, sum_empty] at hy
      omega
    · intro u hu
      obtain ⟨v,hv,e⟩ := (mem_filter.mp hu).2
      have hy := h v (by simpa using hv)
      rw [hit_sum, e, sum_singleton] at hy
      omega
  · rintro ⟨hd,hm⟩ v hv
    have hn : v ∉ supp f := by simp [hv]
    rw [hit_sum]
    by_cases h : (hit G (supp f) v).card = 1
    · obtain ⟨u,hu⟩ := card_eq_one.mp h
      have hin : u ∈ hit G (supp f) v := by simp [hu]
      have htwo := hm u (mem_filter.mpr ⟨(mem_filter.mp hin).1, v, hn, hu⟩)
      simp [hu, htwo]
    · have hp := card_pos.mpr (hd v hn)
      calc
        2 ≤ (hit G (supp f) v).card := by omega
        _ = ∑ _u ∈ hit G (supp f) v, (1 : ℕ) := by simp
        _ ≤ _ := sum_le_sum fun u hu => by
          have hne := (mem_supp f u).mp (mem_filter.mp hu).1
          omega

private lemma fill_supp {S T : Finset α} (ht : T ⊆ S) : supp (lab S T) = S := by
  ext u
  by_cases h : u ∈ T
  · simp [lab, h, ht h]
  · by_cases hs : u ∈ S <;> simp [lab, h, hs]

private lemma fill_ones (S T : Finset α) : ones (lab S T) = T := by
  ext u
  by_cases h : u ∈ T <;> by_cases hs : u ∈ S <;> simp [ones, lab, h, hs]

private lemma fill_weight {S T : Finset α} (ht : T ⊆ S) :
    weight (lab S T) + T.card = 2 * S.card := by
  have hp (u : α) :
      (lab S T u).val + (if u ∈ T then 1 else 0) = if u ∈ S then 2 else 0 := by
    by_cases h : u ∈ T
    · simp [lab, h, ht h]
    · by_cases hs : u ∈ S <;> simp [lab, h, hs]
  have hh := congrArg (fun f : α → ℕ => ∑ v, f v) (funext hp)
  simpa [weight, sum_add_distrib, ← sum_filter, mul_comm] using hh

private lemma mark_size (G : SimpleGraph α) (S : Finset α) :
    (free G S).card + (marked G S).card = S.card :=
  card_sdiff_add_card_eq_card (filter_subset _ _)

private lemma fibre (G : SimpleGraph α) (S : Finset α) (hd : Dominates G S) :
    ∑ f ∈ (validMaps G).filter (fun f => supp f = S), (X : ℤ[X]) ^ weight f =
      (X + X ^ 2) ^ (free G S).card * (X ^ 2) ^ (marked G S).card := by
  have hprod := Finset.prod_add (fun _ : α => (X : ℤ[X])) (fun _ => X ^ 2) (free G S)
  simp only [prod_const] at hprod
  rw [hprod, Finset.sum_mul]
  refine Finset.sum_bij' (fun f _ => ones f) (fun T _ => lab S T) ?_ ?_ ?_ ?_ ?_
  · intro f hf
    obtain ⟨hv,rfl⟩ := mem_filter.mp hf
    have hm := ((valid_iff G f).mp (mem_filter.mp hv).2).2
    refine mem_powerset.mpr fun u hu => ?_
    have ho := (mem_filter.mp hu).2
    exact mem_sdiff.mpr ⟨(mem_supp f u).mpr (by omega), fun h => by have := hm u h; omega⟩
  · intro T ht
    have sub := mem_powerset.mp ht
    have hs : T ⊆ S := fun _ hu => (mem_sdiff.mp (sub hu)).1
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, fill_supp hs⟩
    rw [valid_iff, fill_supp hs]
    refine ⟨hd, fun u hu => ?_⟩
    have hnt : u ∉ T := fun h => (mem_sdiff.mp (sub h)).2 hu
    simp [lab, hnt, (mem_filter.mp hu).1]
  · intro f hf
    obtain ⟨_,rfl⟩ := mem_filter.mp hf
    funext u
    simp only [lab, ones, mem_filter, mem_univ, true_and, mem_supp]
    split_ifs <;> omega
  · intro T _
    exact fill_ones _ _
  · intro f hf
    obtain ⟨hv,rfl⟩ := mem_filter.mp hf
    have ht : ones f ⊆ free G (supp f) := by
      intro u hu
      have ho := (mem_filter.mp hu).2
      have hm := ((valid_iff G f).mp (mem_filter.mp hv).2).2
      exact mem_sdiff.mpr ⟨(mem_supp f u).mpr (by omega), fun h => by have := hm u h; omega⟩
    have hw := fill_weight (S := supp f) (T := ones f) (fun _ h => (mem_sdiff.mp (ht h)).1)
    have inv : lab (supp f) (ones f) = f := by
      funext u
      simp only [lab, ones, mem_filter, mem_univ, true_and, mem_supp]
      split_ifs <;> omega
    rw [inv] at hw
    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
    congr 1
    have := mark_size G (supp f)
    have := card_sdiff_add_card_eq_card ht
    omega

/-- The all-weight source count, grouped solely by ordinary subsets. -/
theorem support_expansion (G : SimpleGraph α) :
    poly G = ∑ S ∈ supports G, (X + X ^ 2) ^ (free G S).card * (X ^ 2) ^ (marked G S).card := by
  have hh : ∀ f ∈ validMaps G, supp f ∈ supports G := fun f hf =>
    mem_filter.mpr ⟨mem_univ _, ((valid_iff G f).mp (mem_filter.mp hf).2).1⟩
  unfold poly
  rw [← sum_fiberwise_of_maps_to hh]
  exact sum_congr rfl fun S hS => fibre G S (mem_filter.mp hS).2

/-- U records a free member, W a marked member. -/
abbrev Table := Polynomial (Polynomial ℤ)
def U : Table := C X
def W : Table := X

def pack {R : Type*} [CommSemiring R] (G : SimpleGraph α) (u w : R) :=
  ∑ S ∈ supports G, u ^ (free G S).card * w ^ (marked G S).card

def profile (G : SimpleGraph α) : Table := pack G U W

private lemma map_pack {R T : Type*} [CommSemiring R] [CommSemiring T]
    (g : R →+* T) (G : SimpleGraph α) (u w : R) :
    g (pack G u w) = pack G (g u) (g w) := by
  simp only [pack, map_sum, map_mul, map_pow]

private def put {R : Type*} [CommRing R] (u w : R) : Table →+* R :=
  eval₂RingHom (eval₂RingHom (Int.castRingHom R) u) w

private lemma put_U {R : Type*} [CommRing R] (u w : R) : put u w U = u := by
  simp [put, U]

private lemma put_W {R : Type*} [CommRing R] (u w : R) : put u w W = w := by
  simp [put, W]

private lemma put_profile {R : Type*} [CommRing R] (G : SimpleGraph α) (u w : R) :
    put u w (profile G) = pack G u w := by
  rw [profile, map_pack, put_U, put_W]

private lemma ppoly (G : SimpleGraph α) :
    pack G (X + X ^ 2 : ℤ[X]) (X ^ 2) = poly G :=
  (support_expansion G).symm

private lemma counts_eq (G : SimpleGraph α) (H : SimpleGraph β) :
    (∀ k, count G k = count H k) ↔ poly G = poly H := by
  constructor
  · intro h
    exact Polynomial.ext fun k => by rw [coeff_poly, coeff_poly, h]
  · intro h k
    have hh := congrArg (fun p : ℤ[X] => p.coeff k) h
    simpa only [coeff_poly, Nat.cast_inj] using hh

/-- One integer move exchanges two free members plus two marked members
for two mixed pairs plus one marked member, after any common translation. -/
def relation : Table := (U - W) ^ 2 - W

private def aux (G : SimpleGraph α) := pack G (U + W) W

private lemma ev (K : SimpleGraph α) :
    evalRingHom (X ^ 2 : ℤ[X]) (aux K) = poly K := by
  unfold aux
  rw [map_pack, map_add]
  simpa [U, W] using ppoly K

private lemma re (K : SimpleGraph α) :
    put (U - W) W (aux K) = profile K := by
  unfold aux
  rw [map_pack, map_add, put_U, put_W, sub_add_cancel, profile]

/-- Exact collision criterion, including graphs on different vertex types. -/
theorem collision_iff (G : SimpleGraph α) (H : SimpleGraph β) :
    (∀ k, count G k = count H k) ↔ relation ∣ profile G - profile H := by
  rw [counts_eq]
  constructor
  · intro eq
    have dv : (X - C (X ^ 2 : ℤ[X])) ∣ aux G - aux H := by
      rw [dvd_iff_isRoot]
      change evalRingHom (X ^ 2 : ℤ[X]) (aux G - aux H) = 0
      rw [map_sub, ev, ev, eq, sub_self]
    obtain ⟨q,hq⟩ := dv
    let φ := put (U - W) W
    have hr : φ (X - C (X ^ 2 : ℤ[X])) = -relation := by
      rw [map_sub, map_pow C]
      change φ W - φ (U ^ 2) = -relation
      rw [map_pow, show φ U = U - W from put_U _ _, show φ W = W from put_W _ _]
      exact (neg_sub _ _).symm
    refine ⟨-φ q, ?_⟩
    have hk := congrArg φ hq
    rw [map_sub, map_mul, hr] at hk
    unfold φ at hk
    rw [re, re] at hk
    rw [hk]
    unfold φ
    ring
  · rintro ⟨q,hq⟩
    let ψ := put (X + X ^ 2 : ℤ[X]) (X ^ 2)
    have vanish : ψ relation = 0 := by
      unfold ψ relation
      rw [map_sub, map_pow, map_sub, put_U, put_W, add_sub_cancel_right, sub_self]
    have hk := congrArg ψ hq
    rw [map_sub, map_mul, vanish, zero_mul] at hk
    unfold ψ at hk
    rwa [put_profile, put_profile, ppoly, ppoly, sub_eq_zero] at hk

/-- A finite table with no negative entries. -/
def Nonnegative (p : Table) : Prop := ∀ b a, 0 ≤ (p.coeff b).coeff a

private lemma split_table (p : Table) :
    ∃ a b : Table, Nonnegative a ∧ Nonnegative b ∧ p = a - b := by
  have add {p q : Table} (hp : Nonnegative p) (hq : Nonnegative q) :
      Nonnegative (p + q) := by
    intro i j
    rw [coeff_add, coeff_add]
    exact add_nonneg (hp _ _) (hq _ _)
  have combine {p q : Table}
      (hp : ∃ a b : Table, Nonnegative a ∧ Nonnegative b ∧ p = a - b)
      (hq : ∃ a b : Table, Nonnegative a ∧ Nonnegative b ∧ q = a - b) :
      ∃ a b : Table, Nonnegative a ∧ Nonnegative b ∧ p + q = a - b := by
    obtain ⟨a,b,ha,hb,rfl⟩ := hp
    obtain ⟨c,d,hc,hd,rfl⟩ := hq
    exact ⟨a+c,b+d,add ha hc,add hb hd,by ring⟩
  induction p using Polynomial.induction_on' with
  | add p q hp hq => exact combine hp hq
  | monomial n r =>
    induction r using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact combine hp hq
    | monomial m z =>
      have hm (t : ℤ) (ht : 0 ≤ t) : Nonnegative (monomial n (monomial m t)) := by
        intro i j
        by_cases hi : n = i
        · subst i
          by_cases hj : m = j <;> simp [coeff_monomial, hj, ht]
        · simp [coeff_monomial, hi]
      refine ⟨_, _, hm z.toNat (by omega), hm (-z).toNat (by omega), ?_⟩
      rw [← map_sub, ← map_sub]
      congr 2
      omega

/-- Nonnegative witnesses for both sides of a balanced packet exchange. -/
theorem nonnegative_iff (G : SimpleGraph α) (H : SimpleGraph β) :
    (∀ k, count G k = count H k) ↔
      ∃ a b : Table, Nonnegative a ∧ Nonnegative b ∧
        profile G + (2 * U * W + W) * a + (U ^ 2 + W ^ 2) * b =
        profile H + (U ^ 2 + W ^ 2) * a + (2 * U * W + W) * b := by
  rw [collision_iff]
  constructor
  · rintro ⟨q,hq⟩
    obtain ⟨a,b,ha,hb,rfl⟩ := split_table q
    refine ⟨a,b,ha,hb,?_⟩
    rw [sub_eq_iff_eq_add.mp hq]
    unfold relation
    ring
  · rintro ⟨a,b,_,_,h⟩
    refine ⟨a-b, ?_⟩
    have h' := eq_sub_of_add_eq (eq_sub_of_add_eq h)
    rw [h']
    unfold relation
    ring

/-- Ordinary dominating subsets counted by size. -/
def ordinary (G : SimpleGraph α) : ℤ[X] := ∑ S ∈ supports G, X ^ S.card

private lemma diagonal (G : SimpleGraph α) :
    put (X : ℤ[X]) X (profile G) = ordinary G := by
  rw [put_profile, pack, ordinary]
  exact sum_congr rfl fun S _ => by rw [← pow_add, mark_size]

omit [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] in
private lemma dom_map {G : SimpleGraph α} {H : SimpleGraph β} (e : G ≃g H)
    {S : Finset α} (hd : Dominates G S) : Dominates H (S.map e.toEquiv.toEmbedding) := by
  intro v hv
  obtain ⟨x,rfl⟩ := e.surjective v
  have hn : x ∉ S := by
    intro hx
    exact hv (mem_map.mpr ⟨x,hx,rfl⟩)
  obtain ⟨y,hy⟩ := hd x hn
  obtain ⟨hs,ha⟩ := mem_filter.mp hy
  exact ⟨e y, mem_filter.mpr ⟨mem_map.mpr ⟨y,hs,rfl⟩, e.map_adj_iff.mpr ha⟩⟩

omit [DecidableEq α] [DecidableEq β] in
private lemma ordinary_iso {G : SimpleGraph α} {H : SimpleGraph β} (e : G ≃g H) :
    ordinary G = ordinary H := by
  unfold ordinary
  refine sum_bij' (fun S _ => S.map e.toEquiv.toEmbedding)
    (fun T _ => T.map e.symm.toEquiv.toEmbedding) ?_ ?_ ?_ ?_ ?_
  · exact fun _ h => mem_filter.mpr ⟨mem_univ _, dom_map e (mem_filter.mp h).2⟩
  · exact fun _ h => mem_filter.mpr ⟨mem_univ _, dom_map e.symm (mem_filter.mp h).2⟩
  · intro S _
    ext u
    rw [mem_map_equiv, mem_map_equiv]
    change e.symm (e u) ∈ S ↔ u ∈ S
    rw [RelIso.symm_apply_apply]
  · intro S _
    ext u
    rw [mem_map_equiv, mem_map_equiv]
    change e (e.symm u) ∈ S ↔ u ∈ S
    rw [RelIso.apply_symm_apply]
  · intro S _
    rw [card_map]

namespace Nine

abbrev Vertex := Fin 9

/-- The low nine bits describe a subset. -/
private def decode (m : ℕ) : Finset Vertex := univ.filter fun i => m.testBit i.val

@[simp] private lemma mem_decode (m : ℕ) (v : Vertex) :
    v ∈ decode m ↔ m.testBit v.val = true := by simp [decode]

private lemma all_masks : Function.Bijective (fun i : Fin 512 => decode i.val) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by simp [Vertex]⟩
  intro a b h
  change decode a.val = decode b.val at h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 9
  · have hm : (⟨k,hk⟩ : Vertex) ∈ decode a.val ↔ (⟨k,hk⟩ : Vertex) ∈ decode b.val := by rw [h]
    apply Bool.eq_iff_iff.mpr
    simpa only [mem_decode] using hm
  · have hpow : 512 ≤ 2^k := Nat.pow_le_pow_right (n := 2) (by decide) (show 9 ≤ k by omega)
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le a.isLt hpow),
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le b.isLt hpow)]

private def pop (m : ℕ) :=
  ((List.finRange 9).map fun i => if m.testBit i.val then (1 : ℕ) else 0).sum

private lemma pop_eq (m : ℕ) : pop m = (decode m).card := by
  rw [pop, ← Fin.sum_univ_def, sum_boole]
  rfl

private def unionRows (r : Vertex → ℕ) (l : List Vertex) : ℕ :=
  l.foldr (fun v z => r v ||| z) 0

private lemma union_spec (r : Vertex → ℕ) (l : List Vertex) (u : Vertex) :
    u ∈ decode (unionRows r l) ↔ ∃ v ∈ l, u ∈ decode (r v) := by
  induction l with
  | nil => simp [unionRows]
  | cons v l ih =>
    change u ∈ decode (r v ||| unionRows r l) ↔ _
    simp only [mem_decode, Nat.testBit_or, Bool.or_eq_true] at *
    rw [ih]
    simp

private def uniqueRow (r : Vertex → ℕ) (m : ℕ) (v : Vertex) : ℕ :=
  if m.testBit v.val then 0 else
  let t := m &&& r v
  if pop t = 1 then t else 0

private def marks (r : Vertex → ℕ) (m : ℕ) := unionRows (uniqueRow r m) (List.finRange 9)

private def good (r : Vertex → ℕ) (m : ℕ) :=
  (List.finRange 9).all fun v => m.testBit v.val || decide (0 < pop (m &&& r v))

private def cell (r : Vertex → ℕ) (m : ℕ) :=
  if good r m then
    let b := pop (marks r m)
    1 + 10 * (pop m - b) + b
  else 0

private def word (r : Vertex → ℕ) := (List.range 512).map (cell r)

private def mono (i : ℕ) : Table :=
  if i = 0 then 0 else U ^ ((i-1)/10) * W ^ ((i-1)%10)

private def encodes (G : SimpleGraph Vertex) (r : Vertex → ℕ) : Prop :=
  ∀ v u, G.Adj v u ↔ (r v).testBit u.val = true

private lemma hit_eq {G : SimpleGraph Vertex} {r : Vertex → ℕ} (hr : encodes G r)
    (m : ℕ) (v : Vertex) : decode (m &&& r v) = hit G (decode m) v := by
  ext u
  simp [hit, hr v u]

private lemma good_eq {G : SimpleGraph Vertex} {r : Vertex → ℕ} (hr : encodes G r)
    (m : ℕ) : good r m = true ↔ Dominates G (decode m) := by
  simp only [good, List.all_eq_true, List.mem_finRange, forall_const, Bool.or_eq_true,
    decide_eq_true_eq, pop_eq, hit_eq hr, card_pos, Dominates, mem_decode]
  exact forall_congr' fun v => or_iff_not_imp_left

private lemma row_eq {G : SimpleGraph Vertex} {r : Vertex → ℕ} (hr : encodes G r)
    (m : ℕ) (v u : Vertex) :
    u ∈ decode (uniqueRow r m v) ↔ v ∉ decode m ∧ hit G (decode m) v = {u} := by
  by_cases hv : m.testBit v.val = true
  · simp [uniqueRow, hv]
  have hv' : v ∉ decode m := by simpa using hv
  simp only [uniqueRow, if_neg hv, pop_eq, hit_eq hr, hv', not_false_eq_true, true_and]
  by_cases hn : (hit G (decode m) v).card = 1
  · rw [if_pos hn, hit_eq hr]
    obtain ⟨y,hy⟩ := card_eq_one.mp hn
    simp [hy, eq_comm]
  · rw [if_neg hn]
    have hne : hit G (decode m) v ≠ {u} := fun e => hn (by simp [e])
    simp [hne]

private lemma mark_mem (G : SimpleGraph α) (S : Finset α) (u : α) :
    u ∈ marked G S ↔ u ∈ S ∧ ∃ v, v ∉ S ∧ hit G S v = {u} := mem_filter

private lemma marks_eq {G : SimpleGraph Vertex} {r : Vertex → ℕ} (hr : encodes G r)
    (m : ℕ) : decode (marks r m) = marked G (decode m) := by
  ext u
  rw [marks, union_spec, mark_mem]
  simp only [List.mem_finRange, true_and, row_eq hr]
  constructor
  · rintro ⟨v,hv,h⟩
    have hu : u ∈ hit G (decode m) v := by simp [h]
    exact ⟨(mem_filter.mp hu).1,v,hv,h⟩
  · exact And.right

private lemma mono_eq {G : SimpleGraph Vertex} {r : Vertex → ℕ} (hr : encodes G r)
    (m : ℕ) : mono (cell r m) =
    if Dominates G (decode m) then
      U ^ (free G (decode m)).card * W ^ (marked G (decode m)).card else 0 := by
  by_cases h : Dominates G (decode m)
  · have hg := (good_eq hr m).mpr h
    have hb : (marked G (decode m)).card < 10 := by
      have := card_le_univ (marked G (decode m))
      simp [Vertex] at this
      omega
    have hs := mark_size G (decode m)
    generalize ha : (free G (decode m)).card = a at *
    generalize ht : (marked G (decode m)).card = b at *
    simp only [mono, cell, if_pos h, if_pos hg, pop_eq, marks_eq hr, ht]
    rw [if_neg (by omega)]
    congr 2 <;> omega
  · have hg := (good_eq hr m).not.mpr h
    simp [cell, hg, mono, h]

private lemma tabulate {G : SimpleGraph Vertex} {r : Vertex → ℕ} (hr : encodes G r) :
    ((word r).map mono).sum = profile G := by
  unfold profile pack supports
  rw [sum_filter]
  let e := Equiv.ofBijective _ all_masks
  rw [← Equiv.sum_comp e]
  unfold word
  rw [List.map_map, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range, Finset.sum_range]
  exact sum_congr rfl fun i _ => mono_eq hr i.val

/- The list below has fewer than 1024 terms. Its base-1024 sum is an
exact certificate of its multiplicities. The proof bounds every digit. -/
private def mass (k : ℕ) (l : List ℕ) : ℕ :=
  (l.map fun i => if k ≤ i then 1024 ^ (i - k) else 0).sum

private lemma split_mass (k : ℕ) (l : List ℕ) :
    mass k l = l.count k + 1024 * mass (k+1) l := by
  induction l with
  | nil => simp [mass]
  | cons i l ih =>
    have step : (if k ≤ i then 1024 ^ (i-k) else 0 : ℕ) =
        (if i = k then 1 else 0) + 1024 * (if k+1 ≤ i then 1024 ^ (i-(k+1)) else 0) := by
      rcases lt_trichotomy i k with h | h | h
      · simp [h.ne, not_le.mpr h, show ¬ k+1 ≤ i by omega]
      · subst i; simp
      · rw [if_pos h.le, if_neg (Ne.symm h.ne), if_pos (show k+1 ≤ i by omega),
          show i-k = i-(k+1)+1 by omega, pow_succ]
        omega
    unfold mass at *
    simp only [List.map_cons, List.sum_cons, List.count_cons, beq_iff_eq, step, ih]
    omega

private lemma mass_perm {l r : List ℕ} (hl : l.length < 1024) (hr : r.length < 1024)
    (eq : mass 0 l = mass 0 r) : l.Perm r := by
  have aux (k : ℕ) : mass k l = mass k r := by
    induction k with
    | zero => exact eq
    | succ k ih =>
      rw [split_mass k l, split_mass k r] at ih
      have h₁ : l.count k ≤ l.length := List.count_le_length
      have h₂ : r.count k ≤ r.length := List.count_le_length
      omega
  apply List.perm_iff_count.mpr
  intro k
  have h := aux k
  rw [split_mass k l, split_mass k r, aux (k+1)] at h
  omega

private def rowA (v : Vertex) : ℕ :=
  match v.val with
  | 0 => 336 | 1 => 416 | 2 => 160 | 3 => 192 | 4 => 257
  | 5 => 70 | 6 => 297 | 7 => 270 | _ => 211

private def rowB (v : Vertex) : ℕ :=
  match v.val with
  | 0 => 336 | 1 => 224 | 2 => 288 | 3 => 192 | 4 => 129
  | 5 => 262 | 6 => 267 | 7 => 282 | _ => 229

/-- Row i has bit j set exactly at the neighbours of i. -/
def A : SimpleGraph Vertex where
  Adj i j := (rowA i).testBit j.val
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩

def B : SimpleGraph Vertex where
  Adj i j := (rowB i).testBit j.val
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩

-- The compensating cells have indices 1 + 10a + b. Code 0 contributes nothing.
private def lhs := [3,13,13,32,32] ++ word rowA
private def rhs := [4,23,41,0,0] ++ word rowB

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private lemma certified_mass : mass 0 lhs = mass 0 rhs := by decide +kernel

private lemma padded {G : SimpleGraph Vertex} {r : Vertex → ℕ}
    (hr : encodes G r) (l : List ℕ) :
    ((l ++ word r).map mono).sum = (l.map mono).sum + profile G := by
  rw [List.map_append, List.sum_append]
  exact congrArg ((l.map mono).sum + ·) (tabulate hr)

/-- The exact table relation isolates the two vanishing packets. -/
theorem profile_difference : profile A - profile B = relation * (U ^ 2 + W) := by
  have hp : lhs.Perm rhs :=
    mass_perm (by simp [lhs, word]) (by simp [rhs, word]) certified_mass
  have hs := (hp.map mono).sum_eq
  have ha : encodes A rowA := fun _ _ => Iff.rfl
  have hb : encodes B rowB := fun _ _ => Iff.rfl
  have ht := (padded ha [3,13,13,32,32]).symm.trans
    (hs.trans (padded hb [4,23,41,0,0]))
  simp [mono] at ht
  have he := eq_sub_of_add_eq' ht
  rw [he]
  unfold relation
  ring

/-- Every coefficient agrees, without a weight cutoff. -/
theorem same_italian (k : ℕ) : count A k = count B k :=
  (collision_iff A B).mpr ⟨_, profile_difference⟩ k

/-- A different invariant on these same graphs. -/
theorem different_ordinary : ordinary A - ordinary B = -(X ^ 2 + X ^ 3) := by
  have h := congrArg (put (X : ℤ[X]) X) profile_difference
  rw [map_sub, diagonal, diagonal, map_mul, relation, map_sub, map_pow, map_sub, map_add,
      map_pow, put_U, put_W] at h
  rw [h]
  ring

theorem nonisomorphic : ¬ Nonempty (A ≃g B) := by
  rintro ⟨e⟩
  have h := different_ordinary
  rw [ordinary_iso e, sub_self] at h
  have he := congrArg (eval (1 : ℤ)) h
  simp at he

end Nine

#print axioms coeff_poly
#print axioms support_expansion
#print axioms collision_iff
#print axioms nonnegative_iff
#print axioms Nine.profile_difference
#print axioms Nine.same_italian
#print axioms Nine.different_ordinary
#print axioms Nine.nonisomorphic

end Italian
