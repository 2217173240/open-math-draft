/-
The specialization Φ(P;1,1,x,y,z) determines every finite series-parallel poset.
Question after Corollary 3.6 of George and Yeats, arXiv:2610.23399v1.
The final theorem is ConvexSP.source_distinguishes.
-/
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Order.Preorder.Finite
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

noncomputable section
open scoped Classical
open Finset MvPolynomial
namespace ConvexSP

/-! ## Polynomial coordinates, reindexing, and the face of z-degree zero -/
section Poly

abbrev Ex := Fin 3 →₀ ℕ
abbrev Pol := MvPolynomial (Fin 3) ℚ

def exp3 (i j k : ℕ) : Ex :=
  Finsupp.single 0 i + Finsupp.single 1 j + Finsupp.single 2 k

@[simp] private lemma x_exp (i j k : ℕ) : exp3 i j k 0 = i := by
  simp [exp3]
@[simp] private lemma y_exp (i j k : ℕ) : exp3 i j k 1 = j := by
  simp [exp3]
@[simp] private lemma z_exp (i j k : ℕ) : exp3 i j k 2 = k := by
  simp [exp3]

private lemma ex_ext {m n : Ex} (a : m 0 = n 0) (b : m 1 = n 1) (c : m 2 = n 2) : m = n := by
  ext i
  fin_cases i
  · exact a
  · exact b
  · exact c

def wt (m : Ex) := m 0 + m 1 + m 2

private lemma wt_sum (m : Ex) : (m.sum fun _ i => i) = wt m := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three]
  rfl

private lemma wt_le {p : Pol} {m : Ex} (h : coeff m p ≠ 0) : wt m ≤ p.totalDegree := by
  rw [← wt_sum]
  exact le_totalDegree (MvPolynomial.mem_support_iff.mpr h)

private lemma wt_add (m n : Ex) : wt (m + n) = wt m + wt n := by
  simp only [wt, Finsupp.add_apply]
  omega

def recode (f : Ex → Pol) : Pol →+ Pol :=
  (Finsupp.liftAddHom (fun d => (AddMonoidHom.mulRight (f d)).comp
    (MvPolynomial.C : ℚ →+* Pol).toAddMonoidHom)).comp
    AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom

@[simp] private lemma recode_mono (f : Ex → Pol) (m : Ex) :
    recode f (monomial m 1) = f m := by
  change (Finsupp.liftAddHom _) (Finsupp.single m (1 : ℚ)) = _
  rw [Finsupp.liftAddHom_apply, Finsupp.sum_single_index (by simp)]
  simp

def face (p : Pol) : Pol :=
  AddMonoidAlgebra.ofCoeff ((AddMonoidAlgebra.coeff p).filter (fun d => d 2 = 0))

private lemma face_coeff (p : Pol) (m : Ex) :
    coeff m (face p) = if m 2 = 0 then coeff m p else 0 :=
  Finsupp.filter_apply (fun d : Ex => d 2 = 0) (AddMonoidAlgebra.coeff p) m

private lemma face_mul (p q : Pol) : face (p * q) = face p * face q := by
  ext m
  rw [face_coeff, coeff_mul, coeff_mul]
  split_ifs with hz
  · apply sum_congr rfl
    rintro ⟨u,v⟩ h
    have h' : u 2 + v 2 = m 2 := congrArg (fun d : Ex => d 2) (mem_antidiagonal.mp h)
    dsimp only
    rw [face_coeff, face_coeff, if_pos (show u 2 = 0 by omega), if_pos (show v 2 = 0 by omega)]
  · symm
    apply sum_eq_zero
    rintro ⟨u,v⟩ h
    have h' : u 2 + v 2 = m 2 := congrArg (fun d : Ex => d 2) (mem_antidiagonal.mp h)
    dsimp only
    rw [face_coeff, face_coeff]
    by_cases hu : u 2 = 0
    · rw [if_neg (show v 2 ≠ 0 by omega), mul_zero]
    · rw [if_neg hu, zero_mul]

private lemma deg_unit {p : Pol} (h : IsUnit p) : p.totalDegree = 0 := by
  obtain ⟨q,hq⟩ := h.exists_right_inv
  have hz : q ≠ 0 := by rintro rfl; simp at hq
  have e := totalDegree_mul_of_isDomain h.ne_zero hz
  rw [hq, totalDegree_one] at e
  omega

private lemma deg_pos {p : Pol} (hp : p ≠ 0) (h : ¬IsUnit p) : 0 < p.totalDegree := by
  by_contra! h0
  have e := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h0)
  have hc : coeff 0 p ≠ 0 := by
    intro ht
    rw [ht, map_zero] at e
    exact hp e
  exact h (e.symm ▸ ((isUnit_iff_ne_zero.mpr hc).map (C : ℚ →+* Pol)) : IsUnit p)

private lemma const_mul (p q : Pol) : coeff 0 (p*q) = coeff 0 p * coeff 0 q := by
  simp only [← constantCoeff_eq, map_mul]

def Clean (p : Pol) : Prop := ∀ m : Ex, coeff m p ≠ 0 → m 2 = 0 → m = 0

private lemma face_clean {p : Pol} (h : IsUnit (face p)) : Clean p := by
  intro m hm hz
  have he := totalDegree_eq_zero_iff_eq_C.mp (deg_unit h)
  have e := congrArg (coeff m) he
  rw [face_coeff, if_pos hz, coeff_C] at e
  by_contra hne
  rw [if_neg (Ne.symm hne)] at e
  exact hm e

private lemma singleton_coeff {p q : Pol} (hp : Clean p) (hq : Clean q) {m : Ex} (hz : m 2 = 1) :
    coeff m (p*q) = coeff m p * coeff 0 q + coeff 0 p * coeff m q := by
  have hn : m ≠ 0 := by rintro rfl; simp at hz
  have hsub : ({(m,0),(0,m)} : Finset (Ex × Ex)) ⊆ antidiagonal m := by
    intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl <;> simp
  rw [coeff_mul, ← sum_subset hsub]
  · simp [hn]
  · rintro ⟨u,v⟩ huv hne
    have e : u + v = m := mem_antidiagonal.mp huv
    have ez : u 2 + v 2 = m 2 := congrArg (fun d : Ex => d 2) e
    dsimp only
    by_contra h
    obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp h
    apply hne
    by_cases hu : u 2 = 0
    · have he := hp _ ha hu
      subst u
      simp at e
      simp [e]
    · have he := hq _ hb (by omega)
      subst v
      simp at e
      simp [e]

private lemma top_decomp {p q : Pol} {m u v : Ex}
    (hp : Clean p) (hq : Clean q) (pr : 0 < p.totalDegree) (qr : 0 < q.totalDegree)
    (hd : wt m = p.totalDegree + q.totalDegree) (hz : m 2 = 2)
    (he : u + v = m) (ha : coeff u p ≠ 0) (hb : coeff v q ≠ 0) :
    wt u = p.totalDegree ∧ wt v = q.totalDegree ∧ u 2 = 1 ∧ v 2 = 1 := by
  have hw := wt_add u v
  rw [he, hd] at hw
  have hu := wt_le ha
  have hv := wt_le hb
  have ez : u 2 + v 2 = m 2 := congrArg (fun d : Ex => d 2) he
  have hn : u 2 ≠ 0 := by
    intro h
    have e : wt u = 0 := by simp [hp _ ha h, wt]
    omega
  have hn' : v 2 ≠ 0 := by
    intro h
    have e : wt v = 0 := by simp [hq _ hb h, wt]
    omega
  omega

end Poly

/-! ## The signed factor obstruction on the face of maximum total degree -/
section Factor

def Inside (a b : ℕ) (m : Ex) := m 0 < a ∧ m 1 < b ∧ m 2 = 1

/-- A signed cancellation at a forbidden singleton forces the product of
the corresponding factor coefficients to be strictly negative. -/
private lemma cancel_sign {g h A B : ℚ} (hc : A * B = 1)
    (he : g * B + A * h = 0) (hg : g ≠ 0) : g*h < 0 := by
  have hb := right_ne_zero_of_mul (hc ▸ one_ne_zero : A*B ≠ 0)
  calc
    g * h = (g * B) * (A * h) := by
      rw [show (g * B) * (A * h) = (A*B)*(g*h) by ring, hc, one_mul]
    _ = -((g*B)^2) := by rw [show A*h = -(g*B) by linarith]; ring
    _ < 0 := neg_neg_of_pos (sq_pos_of_ne_zero (mul_ne_zero hg hb))

private lemma forbidden_diag {a b r : ℕ} (hs : r + r = a + b)
    {m u v : Ex} (hm : Inside a b m) (hd : wt m = r)
    (hu : wt u = r) (hv : wt v = r) (huz : u 2 = 1) (hvz : v 2 = 1)
    (he : u + v = m + m)
    (hmin : ∀ d, (d = u ∨ d = v) → Inside a b d →
      (if r ≤ b then m 0 else m 1) ≤ (if r ≤ b then d 0 else d 1)) :
    u = m ∧ v = m := by
  have hx : u 0 + v 0 = m 0 + m 0 := congrArg (fun d : Ex => d 0) he
  have hy : u 1 + v 1 = m 1 + m 1 := congrArg (fun d : Ex => d 1) he
  have hmu := hmin u (.inl rfl)
  have hmv := hmin v (.inr rfl)
  unfold Inside at hm hmu hmv
  unfold wt at hd hu hv
  by_cases h : r ≤ b
  · simp only [if_pos h] at hmu hmv
    have eu : m 0 ≤ u 0 := by by_contra! hn; exact (hmu (by omega)).not_gt hn
    have ev : m 0 ≤ v 0 := by by_contra! hn; exact (hmv (by omega)).not_gt hn
    exact ⟨ex_ext (by omega) (by omega) (by omega), ex_ext (by omega) (by omega) (by omega)⟩
  · simp only [if_neg h] at hmu hmv
    have eu : m 1 ≤ u 1 := by by_contra! hn; exact (hmu (by omega)).not_gt hn
    have ev : m 1 ≤ v 1 := by by_contra! hn; exact (hmv (by omega)).not_gt hn
    exact ⟨ex_ext (by omega) (by omega) (by omega), ex_ext (by omega) (by omega) (by omega)⟩

private lemma equal_factor_contra {a b : ℕ} {p q : Pol}
    (hp : Clean p) (hq : Clean q) (pr : 0 < p.totalDegree) (qr : 0 < q.totalDegree)
    (hs : p.totalDegree + q.totalDegree = a + b) (hr : p.totalDegree = q.totalDegree)
    (hminEx : ∃ d, coeff d p ≠ 0 ∧ Inside a b d ∧ wt d = p.totalDegree)
    (htrans : ∀ d, Inside a b d → (coeff d p ≠ 0 ↔ coeff d q ≠ 0))
    (hneg : ∀ d, Inside a b d → coeff d p ≠ 0 → coeff d p * coeff d q < 0)
    (hpos : ∀ d, 0 ≤ coeff d (p*q)) : False := by
  let t := p.support.filter (fun d => Inside a b d ∧ wt d = p.totalDegree)
  have ht : t.Nonempty := by
    obtain ⟨d,hd,hi,hw⟩ := hminEx
    exact ⟨d,mem_filter.mpr ⟨MvPolynomial.mem_support_iff.mpr hd,hi,hw⟩⟩
  obtain ⟨m,hm,hmin⟩ := exists_min_image t
    (fun d => if p.totalDegree ≤ b then d 0 else d 1) ht
  obtain ⟨hsup,hi,hw⟩ := mem_filter.mp hm
  have hdiag : coeff (m+m) (p*q) = coeff m p * coeff m q := by
    rw [coeff_mul, sum_eq_single_of_mem (m,m) (by simp)]
    · rintro ⟨u,v⟩ huv hn
      dsimp only
      by_contra h
      obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp h
      have e : u + v = m + m := mem_antidiagonal.mp huv
      obtain ⟨hu,hv,huz,hvz⟩ := top_decomp hp hq pr qr
        (by rw [wt_add,hw,hr] : wt (m+m) = _) (by simp [hi.2.2]) e ha hb
      rw [← hr] at hv
      rw [← hr] at hs
      obtain ⟨eu,ev⟩ := forbidden_diag hs hi hw hu hv huz hvz e (by
        intro d hh hdi
        apply hmin
        rcases hh with rfl | rfl
        · exact mem_filter.mpr ⟨MvPolynomial.mem_support_iff.mpr ha,hdi,hu⟩
        · exact mem_filter.mpr ⟨MvPolynomial.mem_support_iff.mpr ((htrans d hdi).mpr hb),hdi,hv⟩)
      exact hn (Prod.ext eu ev)
  have hnn := hpos (m+m)
  rw [hdiag] at hnn
  exact (hneg m hi (MvPolynomial.mem_support_iff.mp hsup)).not_ge hnn

private lemma factor_obstruction {a b : ℕ} {p q : Pol} (hface : face (p*q) = 1)
    (pr : 0 < p.totalDegree) (qr : 0 < q.totalDegree)
    (hs : p.totalDegree + q.totalDegree = a + b)
    (hempty : ∀ d, Inside a b d → coeff d (p*q) = 0)
    (hpos : ∀ d, 0 ≤ coeff d (p*q))
    (hpair : coeff (exp3 (a-1) (b-1) 2) (p*q) ≠ 0)
    (ha : 0 < a) (hb : 0 < b) : False := by
  rw [face_mul] at hface
  have hp := face_clean (IsUnit.of_mul_eq_one _ hface)
  have hq := face_clean (IsUnit.of_mul_eq_one _ ((mul_comm _ _).trans hface))
  have hc := congrArg (coeff 0) hface
  rw [const_mul, face_coeff, face_coeff] at hc
  simp only [Finsupp.zero_apply, ↓reduceIte, coeff_one] at hc
  have hcan (d : Ex) (hi : Inside a b d) :
      coeff d p * coeff 0 q + coeff 0 p * coeff d q = 0 :=
    (singleton_coeff hp hq hi.2.2).symm.trans (hempty _ hi)
  have hneg (d : Ex) (hi : Inside a b d) (h : coeff d p ≠ 0) :=
    cancel_sign hc (hcan d hi) h
  have htrans (d : Ex) (hi : Inside a b d) : coeff d p ≠ 0 ↔ coeff d q ≠ 0 := by
    constructor
    · exact fun h => right_ne_zero_of_mul (hneg d hi h).ne
    · intro h hn
      have he := hcan d hi
      rw [hn,zero_mul,zero_add] at he
      have h0 := (mul_eq_zero.mp he).resolve_right h
      simp [h0] at hc
  rw [coeff_mul] at hpair
  obtain ⟨⟨u,v⟩,huv,hne⟩ := exists_ne_zero_of_sum_ne_zero hpair
  obtain ⟨hp',hq'⟩ := mul_ne_zero_iff.mp hne
  have e : u + v = exp3 (a-1) (b-1) 2 := mem_antidiagonal.mp huv
  obtain ⟨hu,hv,huz,hvz⟩ := top_decomp hp hq pr qr
    (by rw [hs]; simp only [wt,x_exp,y_exp,z_exp]; omega : wt (exp3 (a-1) (b-1) 2) = _)
    (z_exp _ _ _) e hp' hq'
  have ex := congrArg (fun d : Ex => d 0) e
  have ey := congrArg (fun d : Ex => d 1) e
  simp only [Finsupp.add_apply,x_exp,y_exp] at ex ey
  have hi : Inside a b u := ⟨by omega, by omega,huz⟩
  have hj : Inside a b v := ⟨by omega, by omega,hvz⟩
  have hu' := wt_le ((htrans u hi).mp hp')
  have hv' := wt_le ((htrans v hj).mpr hq')
  exact equal_factor_contra hp hq pr qr hs (by omega) ⟨u,hp',hi,hu⟩ htrans hneg hpos

end Factor

/-! ## Convex subsets, inclusive extremal closures, and the reversible change of weights -/
section Counts

variable {α β : Type*} [PartialOrder α] [PartialOrder β]
variable {S L R T A B : Finset α}

/-- All intervals are taken in the induced order on S. -/
def ConvexIn (S T : Finset α) : Prop :=
  ∀ ⦃x y z : α⦄, x ∈ T → y ∈ S → z ∈ T → x ≤ y → y ≤ z → y ∈ T

def families (S : Finset α) := S.powerset.filter (ConvexIn S)

private lemma mem_families : T ∈ families S ↔ T ⊆ S ∧ ConvexIn S T := by
  simp only [families,mem_filter,mem_powerset]

private lemma empty_mem (S : Finset α) : ∅ ∈ families S :=
  mem_families.mpr ⟨empty_subset _,by simp [ConvexIn]⟩

private lemma self_mem (S : Finset α) : S ∈ families S :=
  mem_families.mpr ⟨Subset.rfl,by intro x y z _ hy _ _ _; exact hy⟩

private lemma single_mem {x : α} (h : x ∈ S) : {x} ∈ families S := by
  refine mem_families.mpr ⟨singleton_subset_iff.mpr h,?_⟩
  intro u v w hu _ hw huv hvw
  rw [mem_singleton] at hu hw ⊢
  rw [hu] at huv
  rw [hw] at hvw
  exact le_antisymm hvw huv

/-- Inclusive down-closure and up-closure generated inside S. -/
def dn (S T : Finset α) := S.filter (fun x => ∃ y ∈ T, x ≤ y)
def up (S T : Finset α) := S.filter (fun x => ∃ y ∈ T, y ≤ x)

def maxima (T : Finset α) := T.filter (Maximal (· ∈ T))
def minima (T : Finset α) := T.filter (Minimal (· ∈ T))

/-- The specialization in George and Yeats, Definition 2.1. Coordinates
0, 1, 2 correspond to x, y, z. The two extremum weights have been set to 1. -/
def Phi (S : Finset α) : Pol :=
  ∑ T ∈ families S,
    monomial (exp3 (dn S (maxima T)).card (up S (minima T)).card T.card) 1

private lemma mem_dn {x : α} : x ∈ dn S T ↔ x ∈ S ∧ ∃ y ∈ T, x ≤ y := mem_filter
private lemma mem_up {x : α} : x ∈ up S T ↔ x ∈ S ∧ ∃ y ∈ T, y ≤ x := mem_filter

theorem dn_max (S T : Finset α) : dn S (maxima T) = dn S T := by
  ext x
  rw [mem_dn,mem_dn]
  constructor
  · rintro ⟨hx,y,hy,hxy⟩
    exact ⟨hx,y,(mem_filter.mp hy).1,hxy⟩
  · rintro ⟨hx,y,hy,hxy⟩
    obtain ⟨z,hyz,hz⟩ := T.exists_le_maximal hy
    exact ⟨hx,z,mem_filter.mpr ⟨hz.1,hz⟩,hxy.trans hyz⟩

theorem up_min (S T : Finset α) : up S (minima T) = up S T := by
  ext x
  rw [mem_up,mem_up]
  constructor
  · rintro ⟨hx,y,hy,hyx⟩
    exact ⟨hx,y,(mem_filter.mp hy).1,hyx⟩
  · rintro ⟨hx,y,hy,hyx⟩
    obtain ⟨z,hzy,hz⟩ : ∃ z : α, z ≤ y ∧ Minimal (· ∈ T) z :=
      Finset.exists_le_maximal (α := αᵒᵈ) T hy
    exact ⟨hx,z,mem_filter.mpr ⟨hz.1,hz⟩,hzy.trans hyx⟩

private lemma Phi_simple (S : Finset α) :
    Phi S = ∑ T ∈ families S, monomial (exp3 (dn S T).card (up S T).card T.card) 1 := by
  simp only [Phi,dn_max,up_min]

private lemma dn_sub (S T : Finset α) : dn S T ⊆ S := filter_subset _ _
private lemma up_sub (S T : Finset α) : up S T ⊆ S := filter_subset _ _
private lemma sub_dn (h : T ⊆ S) : T ⊆ dn S T := fun x hx => mem_dn.mpr ⟨h hx,x,hx,le_rfl⟩
private lemma sub_up (h : T ⊆ S) : T ⊆ up S T := fun x hx => mem_up.mpr ⟨h hx,x,hx,le_rfl⟩

@[simp] private lemma dn_empty (S : Finset α) : dn S ∅ = ∅ := by simp [dn]
@[simp] private lemma up_empty (S : Finset α) : up S ∅ = ∅ := by simp [up]

private lemma inter_cl (h : T ∈ families S) : dn S T ∩ up S T = T := by
  obtain ⟨hs,hc⟩ := mem_families.mp h
  apply Subset.antisymm _ (subset_inter (sub_dn hs) (sub_up hs))
  intro x hx
  obtain ⟨hd,hu⟩ := mem_inter.mp hx
  obtain ⟨hxs,y,hy,hxy⟩ := mem_dn.mp hd
  obtain ⟨_,z,hz,hzx⟩ := mem_up.mp hu
  exact hc hz hxs hy hzx hxy

def idx (S T : Finset α) : Ex :=
  exp3 ((dn S T).card - T.card) ((up S T).card - T.card) T.card

def cov (S : Finset α) : Pol := ∑ T ∈ families S, monomial (idx S T) 1

private lemma idx_x (h : T ⊆ S) : idx S T 0 + idx S T 2 = (dn S T).card := by
  simp only [idx,x_exp,z_exp,Nat.sub_add_cancel (card_le_card (sub_dn h))]
private lemma idx_y (h : T ⊆ S) : idx S T 1 + idx S T 2 = (up S T).card := by
  simp only [idx,y_exp,z_exp,Nat.sub_add_cancel (card_le_card (sub_up h))]
@[simp] private lemma idx_z (S T : Finset α) : idx S T 2 = T.card := z_exp _ _ _
@[simp] private lemma idx_empty (S : Finset α) : idx S ∅ = 0 := by
  apply ex_ext <;> simp [idx]

theorem regrade (S : Finset α) :
    recode (fun m => monomial (exp3 (m 0 - m 2) (m 1 - m 2) (m 2)) 1) (Phi S) = cov S := by
  rw [Phi_simple,map_sum]
  simp only [cov,idx,recode_mono,x_exp,y_exp,z_exp]

theorem restore (S : Finset α) :
    recode (fun m => monomial (exp3 (m 0 + m 2) (m 1 + m 2) (m 2)) 1) (cov S) = Phi S := by
  rw [Phi_simple, cov,map_sum]
  refine sum_congr rfl fun T h => ?_
  have hs := (mem_families.mp h).1
  rw [recode_mono,idx_x hs,idx_y hs,idx_z]

private lemma coeff_cov (S : Finset α) (m : Ex) :
    coeff m (cov S) = ∑ T ∈ families S, if idx S T = m then (1 : ℚ) else 0 := by
  simp only [cov,coeff_sum,coeff_monomial]

private lemma nonneg (S : Finset α) (m : Ex) : 0 ≤ coeff m (cov S) := by
  rw [coeff_cov]
  exact sum_nonneg fun _ _ => by split <;> simp

private lemma occurs (h : T ∈ families S) : coeff (idx S T) (cov S) ≠ 0 := by
  rw [coeff_cov]
  exact (sum_pos' (fun _ _ => by split <;> simp) ⟨T,h,by simp⟩).ne'

private lemma witness {m : Ex} (h : coeff m (cov S) ≠ 0) :
    ∃ T ∈ families S, idx S T = m := by
  rw [coeff_cov] at h
  obtain ⟨T,hT,he⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨T,hT,by by_contra hn; simp [hn] at he⟩

private lemma const_cov (S : Finset α) : coeff 0 (cov S) = 1 := by
  rw [coeff_cov,sum_eq_single_of_mem ∅ (empty_mem S)]
  · simp
  · intro T _ h
    have he : idx S T ≠ 0 := by
      intro hh
      have e := congrArg (fun m : Ex => m 2) hh
      simp [h] at e
    rw [if_neg he]

private lemma cov_ne (S : Finset α) : cov S ≠ 0 := by
  intro h
  have he := const_cov S
  simp [h] at he

private lemma face_cov (S : Finset α) : face (cov S) = 1 := by
  ext m
  rw [face_coeff, coeff_one]
  by_cases hm : m = 0
  · simp [hm,const_cov]
  · rw [if_neg (Ne.symm hm)]
    split_ifs with hz
    · by_contra hn
      obtain ⟨T,_,rfl⟩ := witness hn
      simp only [idx_z,card_eq_zero] at hz
      exact hm (hz ▸ idx_empty S)
    · rfl

private lemma degree_cover (h : T ∈ families S) :
    wt (idx S T) = (dn S T ∪ up S T).card := by
  have hs := (mem_families.mp h).1
  have hd := idx_x hs
  have hu := idx_y hs
  have he := card_union_add_card_inter (dn S T) (up S T)
  rw [inter_cl h] at he
  have hz := idx_z S T
  unfold wt
  omega

theorem cov_degree (S : Finset α) : (cov S).totalDegree = S.card := by
  apply le_antisymm
  · apply Finset.sup_le
    intro m hm
    obtain ⟨T,ht,rfl⟩ := witness (MvPolynomial.mem_support_iff.mp hm)
    rw [wt_sum,degree_cover ht]
    exact card_le_card (union_subset (dn_sub _ _) (up_sub _ _))
  · have hw := wt_le (occurs (self_mem S))
    rw [degree_cover (self_mem S)] at hw
    exact (card_le_card ((sub_dn (Subset.rfl : S ⊆ S)).trans subset_union_left)).trans hw

private lemma cov_nonunit (h : S.Nonempty) : ¬ IsUnit (cov S) := by
  intro hu
  have hd := deg_unit hu
  rw [cov_degree] at hd
  exact (card_pos.mpr h).ne' hd

private lemma irreducible_single (hs : S.card = 1) : Irreducible (cov S) := by
  refine ⟨cov_nonunit (card_pos.mp (by omega)),?_⟩
  intro p q he
  by_contra! hn
  have hz := cov_ne S
  rw [he] at hz
  obtain ⟨hp,hq⟩ := mul_ne_zero_iff.mp hz
  have h1 := deg_pos hp hn.1
  have h2 := deg_pos hq hn.2
  have hd := cov_degree S
  rw [he,totalDegree_mul_of_isDomain hp hq] at hd
  omega

end Counts

/-! ## Construction in finite induced orders and the parallel product rule -/
section Split

variable {α β : Type*} [PartialOrder α] [PartialOrder β]
variable {S L R T A B : Finset α}

/-- A parallel split has no comparisons between its two operands. -/
def Parallel (L R : Finset α) : Prop :=
  ∀ ⦃x y⦄, x ∈ L → y ∈ R → ¬x ≤ y ∧ ¬y ≤ x

/-- In an ordinal split every left point lies strictly below every right point. -/
def OrdinalCut (L R : Finset α) : Prop :=
  ∀ ⦃x y⦄, x ∈ L → y ∈ R → x < y

private lemma Parallel.disj (h : Parallel L R) : Disjoint L R :=
  disjoint_left.mpr fun _ hx hy => (h hx hy).1 le_rfl

private lemma Parallel.swap (h : Parallel L R) : Parallel R L := by
  intro x y hx hy
  exact (h hy hx).symm

private lemma OrdinalCut.disj (h : OrdinalCut L R) : Disjoint L R :=
  disjoint_left.mpr fun _ hx hy => (h hx hy).ne rfl

private lemma Parallel.left (h : Parallel L R) (ha : A ⊆ L) : Parallel A R := by
  intro x y hx hy
  exact h (ha hx) hy

private lemma Parallel.right (h : Parallel L R) (hb : B ⊆ R) : Parallel L B :=
  (h.swap.left hb).swap

private lemma Parallel.join (h : Parallel L R) (h' : Parallel L T) : Parallel L (R ∪ T) := by
  intro x y hx hy
  rcases mem_union.mp hy with ha | hb
  · exact h hx ha
  · exact h' hx hb

/-- Construction on actual induced finite orders. No representation tree or
uniqueness of a construction is part of the hypothesis. -/
inductive SeriesParallel : Finset α → Prop
  | empty : SeriesParallel ∅
  | point {S : Finset α} (card : S.card = 1) : SeriesParallel S
  | parallel {L R : Finset α} (neL : L.Nonempty) (neR : R.Nonempty)
      (left : SeriesParallel L) (right : SeriesParallel R) (split : Parallel L R) :
      SeriesParallel (L ∪ R)
  | ordinal {L R : Finset α} (neL : L.Nonempty) (neR : R.Nonempty)
      (left : SeriesParallel L) (right : SeriesParallel R) (split : OrdinalCut L R) :
      SeriesParallel (L ∪ R)

private lemma SeriesParallel.combine (hl : SeriesParallel L) (hr : SeriesParallel R)
    (hh : Parallel L R ∨ OrdinalCut L R) : SeriesParallel (L ∪ R) := by
  rcases eq_empty_or_nonempty L with rfl | h
  · simpa using hr
  rcases eq_empty_or_nonempty R with rfl | k
  · simpa using hl
  rcases hh with hp | ho
  · exact .parallel h k hl hr hp
  · exact .ordinal h k hl hr ho

private lemma SeriesParallel.restrict (hs : SeriesParallel S) (ht : T ⊆ S) : SeriesParallel T := by
  induction hs generalizing T with
  | empty =>
    rw [subset_empty.mp ht]
    exact .empty
  | point hc =>
    rcases eq_empty_or_nonempty T with rfl | h
    · exact .empty
    have := card_le_card ht
    have := card_pos.mpr h
    exact .point (by omega)
  | @parallel L R _ _ _ _ h ihl ihr =>
    have eq : T = T ∩ L ∪ T ∩ R := by rw [← inter_union_distrib_left,inter_eq_left.mpr ht]
    rw [eq]
    exact (ihl inter_subset_right).combine (ihr inter_subset_right)
      (.inl ((h.left inter_subset_right).right inter_subset_right))
  | @ordinal L R _ _ _ _ h ihl ihr =>
    have eq : T = T ∩ L ∪ T ∩ R := by rw [← inter_union_distrib_left,inter_eq_left.mpr ht]
    rw [eq]
    refine (ihl inter_subset_right).combine (ihr inter_subset_right) (.inr ?_)
    intro x y hx hy
    exact h (mem_inter.mp hx).2 (mem_inter.mp hy).2

private lemma from_piece (h : T ∈ families (L ∪ R)) : T ∩ L ∈ families L := by
  refine mem_families.mpr ⟨inter_subset_right,?_⟩
  intro x y z hx hy hz hxy hyz
  exact mem_inter.mpr ⟨(mem_families.mp h).2 (mem_inter.mp hx).1
    (mem_union_left _ hy) (mem_inter.mp hz).1 hxy hyz,hy⟩

private lemma parallel_convex (h : Parallel L R) (ha : A ∈ families L) (hb : B ∈ families R) :
    A ∪ B ∈ families (L ∪ R) := by
  obtain ⟨al,ac⟩ := mem_families.mp ha
  obtain ⟨br,bc⟩ := mem_families.mp hb
  refine mem_families.mpr ⟨union_subset_union al br,?_⟩
  intro x y z hx hy hz hxy hyz
  rcases mem_union.mp hy with yl | yr
  · have xa := (mem_union.mp hx).resolve_right fun xb => (h yl (br xb)).2 hxy
    have za := (mem_union.mp hz).resolve_right fun zb => (h yl (br zb)).1 hyz
    exact mem_union_left _ (ac xa yl za hxy hyz)
  · have xb := (mem_union.mp hx).resolve_left fun xa => (h (al xa) yr).1 hxy
    have zb := (mem_union.mp hz).resolve_left fun za => (h (al za) yr).2 hyz
    exact mem_union_right _ (bc xb yr zb hxy hyz)

private lemma parallel_dn (h : Parallel L R) (ha : A ⊆ L) (hb : B ⊆ R) :
    dn (L ∪ R) (A ∪ B) = dn L A ∪ dn R B := by
  ext x
  rw [mem_dn,mem_union,mem_union,mem_dn,mem_dn]
  constructor
  · rintro ⟨hx,y,hy,e⟩
    rcases hx with xl | xr
    · exact .inl ⟨xl,y,(mem_union.mp hy).resolve_right (fun hy' => (h xl (hb hy')).1 e),e⟩
    · exact .inr ⟨xr,y,(mem_union.mp hy).resolve_left (fun hy' => (h (ha hy') xr).2 e),e⟩
  · rintro (⟨hx,y,hy,e⟩|⟨hx,y,hy,e⟩)
    · exact ⟨.inl hx,y,mem_union_left _ hy,e⟩
    · exact ⟨.inr hx,y,mem_union_right _ hy,e⟩

private lemma parallel_up (h : Parallel L R) (ha : A ⊆ L) (hb : B ⊆ R) :
    up (L ∪ R) (A ∪ B) = up L A ∪ up R B := by
  have h' : Parallel (α := αᵒᵈ) L R := by
    intro x y hx hy
    exact (h hx hy).symm
  exact parallel_dn h' ha hb

private lemma parallel_idx (h : Parallel L R) (ha : A ⊆ L) (hb : B ⊆ R) :
    idx (L ∪ R) (A ∪ B) = idx L A + idx R B := by
  have hd := card_le_card (sub_dn ha)
  have he := card_le_card (sub_dn hb)
  have hu := card_le_card (sub_up ha)
  have hv := card_le_card (sub_up hb)
  unfold idx
  rw [parallel_dn h ha hb,parallel_up h ha hb,card_union_of_disjoint (h.disj.mono ha hb),
    card_union_of_disjoint (h.disj.mono (dn_sub _ _) (dn_sub _ _)),
    card_union_of_disjoint (h.disj.mono (up_sub _ _) (up_sub _ _))]
  apply ex_ext <;> simp only [x_exp,y_exp,z_exp,Finsupp.add_apply] <;> omega

theorem parallel_cov (h : Parallel L R) : cov (L ∪ R) = cov L * cov R := by
  unfold cov
  rw [sum_mul_sum]
  symm
  rw [← sum_product' ]
  refine sum_bij' (fun p _ => p.1 ∪ p.2) (fun T _ => (T ∩ L,T ∩ R)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    exact parallel_convex h (mem_product.mp hp).1 (mem_product.mp hp).2
  · intro T ht
    refine mem_product.mpr ⟨from_piece ht,from_piece (R := L) ?_⟩
    rwa [union_comm]
  · rintro ⟨A,B⟩ hh
    obtain ⟨ha,hb⟩ := mem_product.mp hh
    have al : A ⊆ L := (mem_families.mp ha).1
    have br : B ⊆ R := (mem_families.mp hb).1
    apply Prod.ext
    · exact Finset.ext fun x => by
        simp only [mem_inter,mem_union]
        constructor
        · exact fun ⟨hx,hl⟩ => hx.resolve_right fun hb' => disjoint_left.mp h.disj hl (br hb')
        · exact fun hx => ⟨.inl hx,al hx⟩
    · exact Finset.ext fun x => by
        simp only [mem_inter,mem_union]
        constructor
        · exact fun ⟨hx,hr⟩ => hx.resolve_left fun ha' => disjoint_left.mp h.disj (al ha') hr
        · exact fun hx => ⟨.inr hx,br hx⟩
  · intro T ht
    dsimp only
    rw [← inter_union_distrib_left,inter_eq_left.mpr (mem_families.mp ht).1]
  · rintro ⟨A,B⟩ hh
    obtain ⟨ha,hb⟩ := mem_product.mp hh
    dsimp only
    rw [parallel_idx h (mem_families.mp ha).1 (mem_families.mp hb).1,monomial_mul,one_mul]

end Split

/-! ## The crossing pair and irreducibility for an arbitrary ordinal sum -/
section Ordinal

variable {α β : Type*} [PartialOrder α] [PartialOrder β]
variable {S L R T A B : Finset α}

private lemma OrdinalCut.dual (h : OrdinalCut L R) : OrdinalCut (α := αᵒᵈ) R L := by
  intro x y hx hy
  exact h hy hx

private lemma OrdinalCut.dn_large (h : OrdinalCut L R) {x : α} (hx : x ∈ R) (ht : x ∈ T) :
    L.card < (dn (L ∪ R) T).card := by
  have ha : insert x L ⊆ dn (L ∪ R) T := by
    intro y hy
    rcases mem_insert.mp hy with rfl | hy'
    · exact mem_dn.mpr ⟨mem_union_right _ hx,_,ht,le_rfl⟩
    · exact mem_dn.mpr ⟨mem_union_left _ hy',x,ht,(h hy' hx).le⟩
  have hc := card_le_card ha
  rw [card_insert_of_notMem (disjoint_right.mp h.disj hx)] at hc
  exact hc

private lemma OrdinalCut.up_large (h : OrdinalCut L R) {x : α} (hx : x ∈ L) (ht : x ∈ T) :
    R.card < (up (L ∪ R) T).card := by
  rw [union_comm]
  exact h.dual.dn_large hx ht

private lemma OrdinalCut.forbidden (h : OrdinalCut L R) (d : Ex) (hi : Inside L.card R.card d) :
    coeff d (cov (L ∪ R)) = 0 := by
  by_contra hn
  obtain ⟨T,ht,rfl⟩ := witness hn
  have hz := hi.2.2
  rw [idx_z] at hz
  obtain ⟨x,rfl⟩ := card_eq_one.mp hz
  have hs := (mem_families.mp ht).1
  obtain ⟨h1,h2,h3⟩ := hi
  rcases mem_union.mp (singleton_subset_iff.mp hs) with hl | hr
  · have large := h.up_large hl (mem_singleton_self x)
    have he := idx_y hs
    omega
  · have large := h.dn_large hr (mem_singleton_self x)
    have he := idx_x hs
    omega

private lemma OrdinalCut.pair_dn (h : OrdinalCut L R) {p q : α}
    (hp : p ∈ L) (hq : Minimal (· ∈ R) q) :
    dn (L ∪ R) {p,q} = insert q L := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨xs,y,hy,hxy⟩ := mem_dn.mp hx
    rcases mem_union.mp xs with xl | xr
    · exact mem_insert_of_mem xl
    have xy : x ≤ q := by
      rcases mem_insert.mp hy with rfl | hy'
      · exact hxy.trans (h hp hq.1).le
      · rwa [mem_singleton.mp hy'] at hxy
    exact mem_insert.mpr (.inl (le_antisymm xy (hq.2 xr xy)))
  · intro x hx
    rcases mem_insert.mp hx with rfl | xl
    · exact mem_dn.mpr ⟨mem_union_right _ hq.1,_,by simp,le_rfl⟩
    · exact mem_dn.mpr ⟨mem_union_left _ xl,q,by simp,(h xl hq.1).le⟩

private lemma OrdinalCut.pair (h : OrdinalCut L R) (hl : L.Nonempty) (hr : R.Nonempty) :
    coeff (exp3 (L.card-1) (R.card-1) 2) (cov (L ∪ R)) ≠ 0 := by
  obtain ⟨p,hp⟩ := L.exists_maximal hl
  obtain ⟨q,hq⟩ := R.exists_minimal hr
  have hpq := h hp.1 hq.1
  have hc : {p,q} ∈ families (L ∪ R) := by
    refine mem_families.mpr ⟨?_,?_⟩
    · exact insert_subset (mem_union_left _ hp.1)
        (singleton_subset_iff.mpr (mem_union_right _ hq.1))
    · intro x y z hx hy hz hxy hyz
      simp only [mem_insert,mem_singleton] at hx hz ⊢
      have px : p ≤ x := hx.elim (fun he => he.ge) fun he => he.symm ▸ hpq.le
      have zq : z ≤ q := hz.elim (fun he => he.symm ▸ hpq.le) fun he => he.le
      rcases mem_union.mp hy with yl | yr
      · exact .inl (le_antisymm (hp.2 yl (px.trans hxy)) (px.trans hxy))
      · exact .inr (le_antisymm (hyz.trans zq) (hq.2 yr (hyz.trans zq)))
  have hd := h.pair_dn hp.1 hq
  have hu : up (L ∪ R) {p,q} = insert p R := by
    rw [union_comm,pair_comm]
    exact h.dual.pair_dn hq.1 hp
  have hc2 : ({p,q} : Finset α).card = 2 := by simp [hpq.ne]
  have he : idx (L ∪ R) {p,q} = exp3 (L.card-1) (R.card-1) 2 := by
    unfold idx
    rw [hd,hu,hc2,card_insert_of_notMem (disjoint_right.mp h.disj hq.1),
      card_insert_of_notMem (disjoint_left.mp h.disj hp.1)]
    congr 1
  rw [← he]
  exact occurs hc

/-- The regraded polynomial of every nontrivial ordinal sum is irreducible. -/
theorem ordinal_irreducible (h : OrdinalCut L R) (hl : L.Nonempty) (hr : R.Nonempty) :
    Irreducible (cov (L ∪ R)) := by
  refine ⟨cov_nonunit (hl.mono subset_union_left),?_⟩
  intro p q he
  by_contra! hu
  have hz := cov_ne (L ∪ R)
  rw [he] at hz
  obtain ⟨hp,hq⟩ := mul_ne_zero_iff.mp hz
  have hd := cov_degree (L ∪ R)
  rw [he,totalDegree_mul_of_isDomain hp hq,card_union_of_disjoint h.disj] at hd
  exact factor_obstruction (by rw [← he]; exact face_cov _) (deg_pos hp hu.1)
    (deg_pos hq hu.2) hd (by rw [← he]; exact h.forbidden)
    (by rw [← he]; exact nonneg _) (by rw [← he]; exact h.pair hl hr)
    (card_pos.mpr hl) (card_pos.mpr hr)

end Ordinal

/-! ## Detection of a cut from singleton support, and both block projections -/
section Cut

variable {α β : Type*} [PartialOrder α] [PartialOrder β]
variable {S L R T A B : Finset α}

/-- The inclusive principal upset of a maximal member of L has at most
one point of L. Saturation makes it contain every point of R. -/
private lemma large_up {b : ℕ} (h : Disjoint L R) (hn : L.Nonempty)
    (ht : ∀ x ∈ L, b < (up (L ∪ R) {x}).card) :
    b ≤ R.card ∧ (R.card = b → OrdinalCut L R) := by
  have sub (x : α) (hx : Maximal (· ∈ L) x) : up (L ∪ R) {x} ⊆ insert x R := by
    intro y hy
    obtain ⟨hs,z,hz,hzy⟩ := mem_up.mp hy
    rw [mem_singleton.mp hz] at hzy
    rcases mem_union.mp hs with yl | yr
    · exact mem_insert.mpr (.inl (le_antisymm (hx.2 yl hzy) hzy))
    · exact mem_insert_of_mem yr
  constructor
  · obtain ⟨x,hx⟩ := L.exists_maximal hn
    have hb := card_le_card (sub x hx)
    rw [card_insert_of_notMem (disjoint_left.mp h hx.1)] at hb
    exact Nat.le_of_succ_le_succ ((ht x hx.1).trans_le hb)
  · intro he x y hx hy
    obtain ⟨z,hxz,hz⟩ := L.exists_le_maximal hx
    have hm : up (L ∪ R) {z} = insert z R :=
      eq_of_subset_of_card_le (sub z hz) (by
        rw [card_insert_of_notMem (disjoint_left.mp h hz.1),he]
        exact ht z hz.1)
    have hy' : y ∈ up (L ∪ R) {z} := by rw [hm]; exact mem_insert_of_mem hy
    obtain ⟨_,w,hw,hwy⟩ := mem_up.mp hy'
    rw [mem_singleton.mp hw] at hwy
    exact lt_of_le_of_ne (hxz.trans hwy) (fun ex => disjoint_left.mp h hx (ex.symm ▸ hy))

theorem realize_cut {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hs : S.card = a + b)
    (hf : ∀ d, Inside a b d → coeff d (cov S) = 0) :
    ∃ L R, S = L ∪ R ∧ L.card = a ∧ R.card = b ∧ OrdinalCut L R := by
  let l := S.filter fun x => (dn S {x}).card ≤ a
  let r := S \ l
  have eq : l ∪ r = S := union_sdiff_of_subset (filter_subset _ _)
  have disj : Disjoint l r := disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 hx
  have sum : l.card + r.card = a + b := by
    rw [← card_union_of_disjoint disj,eq,hs]
  have high (x) (hx : x ∈ l) : b < (up (l ∪ r) {x}).card := by
    obtain ⟨hx',hd⟩ := mem_filter.mp hx
    rw [eq]
    by_contra! hu
    apply occurs (single_mem hx')
    apply hf
    have step {v n : ℕ} (hv : v ≤ n) (hn : 0 < n) : v - 1 < n := by omega
    simp only [Inside,idx,x_exp,y_exp,z_exp,card_singleton]
    exact ⟨step hd ha,step hu hb,trivial⟩
  have low (x) (hx : x ∈ r) : a < (dn (r ∪ l) {x}).card := by
    rw [union_comm,eq]
    obtain ⟨hx',hn⟩ := mem_sdiff.mp hx
    exact lt_of_not_ge fun h => hn (mem_filter.mpr ⟨hx',h⟩)
  have al : a ≤ l.card := by
    rcases eq_empty_or_nonempty r with he | hn
    · rw [he,card_empty] at sum
      omega
    · exact (large_up (α := αᵒᵈ) (b := a) disj.symm hn low).1
  have nl : l.Nonempty := card_pos.mp (ha.trans_le al)
  obtain ⟨br,hord⟩ := large_up disj nl high
  exact ⟨l,r,eq.symm,by omega,by omega,hord (by omega)⟩

private lemma OrdinalCut.lower_convex (h : OrdinalCut L R) : families L ⊆ families (L ∪ R) := by
  intro A ha
  obtain ⟨hs,hc⟩ := mem_families.mp ha
  refine mem_families.mpr ⟨hs.trans subset_union_left,?_⟩
  intro x y z hx hy hz hxy hyz
  have yl := (mem_union.mp hy).resolve_right fun yr => (h (hs hz) yr).not_ge hyz
  exact hc hx yl hz hxy hyz

private lemma OrdinalCut.lower_dn (h : OrdinalCut L R) (hs : A ⊆ L) :
    dn (L ∪ R) A = dn L A := by
  ext x
  rw [mem_dn,mem_dn]
  constructor
  · rintro ⟨hx,y,hy,hxy⟩
    exact ⟨(mem_union.mp hx).resolve_right fun hr => (h (hs hy) hr).not_ge hxy,y,hy,hxy⟩
  · exact fun ⟨hx,ex⟩ => ⟨mem_union_left _ hx,ex⟩

private lemma OrdinalCut.lower_up (h : OrdinalCut L R) (hs : A ⊆ L) (hn : A.Nonempty) :
    up (L ∪ R) A = up L A ∪ R := by
  ext x
  rw [mem_up,mem_union,mem_union,mem_up]
  constructor
  · exact fun ⟨hx,hx'⟩ => hx.elim (fun hl => .inl ⟨hl,hx'⟩) .inr
  · rintro (⟨hl,hex⟩|hr)
    · exact ⟨.inl hl,hex⟩
    · obtain ⟨y,hy⟩ := hn
      exact ⟨.inr hr,y,hy,(h (hs hy) hr).le⟩

def lowerMap (a b : ℕ) (m : Ex) : Pol :=
  if m 0 + m 2 ≤ a then monomial (exp3 (m 0) (m 1 - b) (m 2)) 1 else 0

theorem OrdinalCut.recover_lower (h : OrdinalCut L R) :
    recode (lowerMap L.card R.card) (cov (L ∪ R)) = cov L := by
  simp only [cov,map_sum,recode_mono]
  rw [← sum_subset h.lower_convex]
  · refine sum_congr rfl fun A ha => ?_
    have hs := (mem_families.mp ha).1
    have hd := h.lower_dn hs
    have test : idx (L ∪ R) A 0 + idx (L ∪ R) A 2 ≤ L.card := by
      rw [idx_x (hs.trans subset_union_left),hd]
      exact card_le_card (dn_sub _ _)
    rw [lowerMap, if_pos test]
    rcases eq_empty_or_nonempty A with rfl | hn
    · simp [exp3]
    · simp only [idx,x_exp,y_exp,z_exp,hd,h.lower_up hs hn,
        card_union_of_disjoint (h.disj.mono (up_sub L A) Subset.rfl)]
      rw [show (up L A).card + R.card - A.card - R.card = (up L A).card - A.card by omega]
  · intro A ha hn
    have hs := (mem_families.mp ha).1
    have test : ¬ idx (L ∪ R) A 0 + idx (L ∪ R) A 2 ≤ L.card := by
      rw [idx_x hs]
      intro hle
      have hsub : A ⊆ L := by
        intro x hx
        exact (mem_union.mp (hs hx)).resolve_right fun hr => (h.dn_large hr hx).not_ge hle
      exact hn ((inter_eq_left.mpr hsub) ▸ from_piece ha)
    rw [lowerMap,if_neg test]

private lemma dual_cov (S : Finset α) :
    recode (fun m => monomial (exp3 (m 1) (m 0) (m 2)) 1) (cov S) =
      cov (α := αᵒᵈ) S := by
  have eq : families (α := αᵒᵈ) S = families S := by
    ext T
    erw [mem_families (α := αᵒᵈ),mem_families (α := α)]
    refine and_congr_right fun _ => ⟨?_,?_⟩
    · intro hc x y z hx hy hz hxy hyz
      exact hc hz hy hx hyz hxy
    · intro hc x y z hx hy hz hxy hyz
      exact hc hz hy hx hyz hxy
  unfold cov
  erw [map_sum,eq]
  refine sum_congr rfl fun T _ => ?_
  rw [recode_mono]
  simp only [idx,x_exp,y_exp,z_exp]
  rfl

theorem recover_upper {L' R' : Finset β}
    (h : OrdinalCut L R) (h' : OrdinalCut L' R')
    (hl : L.card = L'.card) (hr : R.card = R'.card)
    (eq : cov (L ∪ R) = cov (L' ∪ R')) : cov R = cov R' := by
  let sw := recode (fun m => monomial (exp3 (m 1) (m 0) (m 2)) 1)
  have eu : cov (R ∪ L) = cov (R' ∪ L') := by rw [union_comm R,union_comm R',eq]
  have he := (dual_cov (R ∪ L)).symm.trans ((congrArg sw eu).trans (dual_cov (R' ∪ L')))
  have hk : recode (lowerMap R.card L.card) = recode (lowerMap R'.card L'.card) := by
    rw [hr,hl]
  have hu : cov (α := αᵒᵈ) R = cov (α := βᵒᵈ) R' :=
    h.dual.recover_lower.symm.trans
      ((congrArg (recode (lowerMap R.card L.card)) he).trans
        ((congrArg (fun f : Pol →+ Pol => f (cov (α := βᵒᵈ) (R' ∪ L'))) hk).trans
          h'.dual.recover_lower))
  exact (dual_cov (α := αᵒᵈ) R).symm.trans
    ((congrArg sw hu).trans (dual_cov (α := βᵒᵈ) R'))

end Cut

/-! ## Matching a single prime factor, including its multiplicity by cancellation -/
section Divide

variable {α β : Type*} [PartialOrder α] [PartialOrder β]
variable {S L R T A B : Finset α}

private lemma cov_card_eq {S' : Finset β} (eq : cov S = cov S') : S.card = S'.card := by
  rw [← cov_degree,← cov_degree S',eq]

private lemma norm_unique {S' : Finset β} (h : Associated (cov S) (cov S')) : cov S = cov S' := by
  obtain ⟨u,he⟩ := h
  have hu := totalDegree_eq_zero_iff_eq_C.mp (deg_unit u.isUnit)
  have hc := congrArg (coeff 0) he
  rw [const_mul,const_cov,const_cov,one_mul] at hc
  rw [hu,hc,map_one,mul_one] at he
  exact he

private lemma cov_empty : cov (∅ : Finset α) = 1 := by
  have h := totalDegree_eq_zero_iff_eq_C.mp (cov_degree (∅ : Finset α))
  rwa [const_cov,map_one] at h

private lemma extract_prime (hs : SeriesParallel S) {p : Pol} (hp : Prime p) (hd : p ∣ cov S) :
    ∃ A B, S = A ∪ B ∧ A.Nonempty ∧ Parallel A B ∧ Associated p (cov A) := by
  induction hs with
  | empty =>
    rw [cov_empty] at hd
    exact (hp.not_isUnit (isUnit_of_dvd_one hd)).elim
  | @point S h =>
    refine ⟨S,∅,by simp,card_pos.mp (by omega),by simp [Parallel],?_⟩
    exact hp.irreducible.associated_of_dvd (irreducible_single h) hd
  | @ordinal L R hl hr _ _ h =>
    exact ⟨L ∪ R,∅,by simp,hl.mono subset_union_left,by simp [Parallel],
      hp.irreducible.associated_of_dvd (ordinal_irreducible h hl hr) hd⟩
  | @parallel L R _ _ _ _ h il ir =>
    rw [parallel_cov h] at hd
    rcases hp.dvd_or_dvd hd with hl | hr
    · obtain ⟨A,B,e,ne,sp,as⟩ := il hl
      have sub : A ⊆ L := e.symm ▸ subset_union_left
      exact ⟨A,B ∪ R,by rw [e,union_assoc],ne,sp.join (h.left sub),as⟩
    · obtain ⟨A,B,e,ne,sp,as⟩ := ir hr
      have sub : A ⊆ R := e.symm ▸ subset_union_left
      exact ⟨A,B ∪ L,by rw [union_comm L,e,union_assoc],ne,sp.join (h.swap.left sub),as⟩

private lemma match_parallel {S' : Finset β} (hl : L.Nonempty) (hr : R.Nonempty)
    (h : Parallel L R) (sl : SeriesParallel L) (st : SeriesParallel S')
    (he : cov (L ∪ R) = cov S') :
    ∃ A B : Finset α, ∃ A' B' : Finset β,
      L ∪ R = A ∪ B ∧ S' = A' ∪ B' ∧ A.Nonempty ∧ B.Nonempty ∧
      Parallel A B ∧ Parallel A' B' ∧ cov A = cov A' ∧ cov B = cov B' := by
  obtain ⟨p,hi,hd⟩ := WfDvdMonoid.exists_irreducible_factor (cov_nonunit hl) (cov_ne L)
  have hp := UniqueFactorizationMonoid.irreducible_iff_prime.mp hi
  obtain ⟨A,D,e,ne,sp,assoc⟩ := extract_prime sl hp hd
  have hsub : A ⊆ L := by rw [e]; exact subset_union_left
  have hpar := sp.join (h.left hsub)
  have hsplit : L ∪ R = A ∪ (D ∪ R) := by rw [e,union_assoc]
  have hd' : p ∣ cov S' := by rw [← he,parallel_cov h]; exact dvd_mul_of_dvd_left hd _
  obtain ⟨A',B',e',_,sp',assoc'⟩ := extract_prime st hp hd'
  have hc := norm_unique (assoc.symm.trans assoc')
  refine ⟨A,D ∪ R,A',B',hsplit,e',ne,hr.mono subset_union_right,hpar,sp',hc,?_⟩
  rw [hsplit,e',parallel_cov hpar,parallel_cov sp',hc] at he
  exact mul_left_cancel₀ (cov_ne _) he

end Divide

/-! ## Gluing genuine order isomorphisms -/
section Glue

variable {α β : Type*} [PartialOrder α] [PartialOrder β]
variable {S L R T A B : Finset α}

def glueEquiv (hd : Disjoint L R) : (↥L ⊕ ↥R) ≃ ↥(L ∪ R) :=
  Equiv.ofBijective
    (Sum.elim (fun x : ↥L => ⟨x.val,mem_union_left _ x.property⟩)
              (fun x : ↥R => ⟨x.val,mem_union_right _ x.property⟩)) (by
    constructor
    · rintro (x|x) (y|y) he
      · exact congrArg Sum.inl (Subtype.ext (congrArg (fun t : ↥(L ∪ R) => t.val) he))
      · have hxy : x.val = y.val := congrArg Subtype.val he
        exact (disjoint_left.mp hd x.property (hxy.symm ▸ y.property)).elim
      · have hxy : x.val = y.val := congrArg Subtype.val he
        exact (disjoint_left.mp hd y.property (hxy ▸ x.property)).elim
      · exact congrArg Sum.inr (Subtype.ext (congrArg (fun t : ↥(L ∪ R) => t.val) he))
    · rintro ⟨x,hx⟩
      rcases mem_union.mp hx with hl | hr
      · exact ⟨.inl ⟨x,hl⟩,rfl⟩
      · exact ⟨.inr ⟨x,hr⟩,rfl⟩)

private lemma glue_iso {L' R' : Finset β} (e : ↥L ≃o ↥L') (f : ↥R ≃o ↥R')
    (h : (Parallel L R ∧ Parallel L' R') ∨ (OrdinalCut L R ∧ OrdinalCut L' R')) :
    Nonempty (↥(L ∪ R) ≃o ↥(L' ∪ R')) := by
  have hd := h.elim (fun p => p.1.disj) (fun p => p.1.disj)
  have hd' := h.elim (fun p => p.2.disj) (fun p => p.2.disj)
  let E := ((glueEquiv hd).symm.trans (Equiv.sumCongr e.toEquiv f.toEquiv)).trans (glueEquiv hd')
  refine ⟨{ toEquiv := E, map_rel_iff' := ?_ }⟩
  intro x y
  obtain ⟨u,rfl⟩ := (glueEquiv hd).surjective x
  obtain ⟨v,rfl⟩ := (glueEquiv hd).surjective y
  simp only [E,Equiv.trans_apply,Equiv.symm_apply_apply]
  rcases u with u | u <;> rcases v with v | v
  · exact e.le_iff_le
  · change (e u).val ≤ (f v).val ↔ u.val ≤ v.val
    rcases h with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · exact iff_of_false (hb (e u).property (f v).property).1 (ha u.property v.property).1
    · exact iff_of_true (hb (e u).property (f v).property).le (ha u.property v.property).le
  · change (f u).val ≤ (e v).val ↔ u.val ≤ v.val
    rcases h with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · exact iff_of_false (hb (e v).property (f u).property).2 (ha v.property u.property).2
    · exact iff_of_false (hb (e v).property (f u).property).not_ge (ha v.property u.property).not_ge
  · exact f.le_iff_le

private lemma small_iso {S' : Finset β} (h : S.card ≤ 1) (hc : S.card = S'.card) :
    Nonempty (↥S ≃o ↥S') := by
  let e : ↥S ≃ ↥S' := Fintype.equivOfCardEq (by simpa using hc)
  refine ⟨{toEquiv := e, map_rel_iff' := ?_}⟩
  intro x y
  have he : x = y := Subtype.ext (card_le_one_iff.mp h x.property y.property)
  rw [he]
  exact iff_of_true le_rfl le_rfl

def wholeIso (α : Type*) [PartialOrder α] [Fintype α] :
    α ≃o ↥(univ : Finset α) where
  toFun x := ⟨x,mem_univ _⟩
  invFun x := x.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

end Glue

/-! ## Reconstruction by size and invariance under order isomorphism -/
section Reconstruct

variable {α β : Type*} [PartialOrder α] [PartialOrder β]
variable {S L R T A B : Finset α}

theorem reconstruct {S' : Finset β} (hs : SeriesParallel S) (ht : SeriesParallel S')
    (he : cov S = cov S') : Nonempty (↥S ≃o ↥S') := by
  induction size : S.card using Nat.strong_induction_on generalizing S S' with
  | h n ih =>
    have hc := cov_card_eq he
    by_cases hsmall : S.card ≤ 1
    · exact small_iso hsmall hc
    have finish (A B : Finset α) (A' B' : Finset β) (es : S = A ∪ B) (et : S' = A' ∪ B')
        (na : A.Nonempty) (nb : B.Nonempty)
        (hp : (Parallel A B ∧ Parallel A' B') ∨ (OrdinalCut A B ∧ OrdinalCut A' B'))
        (ea : cov A = cov A') (eb : cov B = cov B') : Nonempty (↥S ≃o ↥S') := by
      have hd : Disjoint A B := hp.elim (fun p => p.1.disj) (fun p => p.1.disj)
      have hn : A.card + B.card = n := by rw [← card_union_of_disjoint hd,← es,size]
      have ha := card_pos.mpr na
      have hb := card_pos.mpr nb
      have sa := hs.restrict (T := A) (by rw [es]; exact subset_union_left)
      have sb := hs.restrict (T := B) (by rw [es]; exact subset_union_right)
      have sa' := ht.restrict (T := A') (by rw [et]; exact subset_union_left)
      have sb' := ht.restrict (T := B') (by rw [et]; exact subset_union_right)
      obtain ⟨f⟩ := ih A.card (by omega) sa sa' ea rfl
      obtain ⟨g⟩ := ih B.card (by omega) sb sb' eb rfl
      rw [es,et]
      exact glue_iso f g hp
    cases hs with
    | empty => simp at hsmall
    | point h => exact (hsmall h.le).elim
    | parallel hl hr sl _ hp =>
      obtain ⟨A,B,A',B',es,et,na,nb,pa,pb,ea,eb⟩ := match_parallel hl hr hp sl ht he
      exact finish A B A' B' es et na nb (.inl ⟨pa,pb⟩) ea eb
    | @ordinal L R hl hr _ _ ho =>
      have hn := hc.symm.trans (card_union_of_disjoint ho.disj)
      have hf : ∀ d, Inside L.card R.card d → coeff d (cov S') = 0 := by
        rw [← he]
        exact ho.forbidden
      obtain ⟨L',R',et,el,er,ho'⟩ := realize_cut (card_pos.mpr hl) (card_pos.mpr hr) hn hf
      rw [et] at he
      have hL : cov L = cov L' := by
        rw [← ho.recover_lower,← ho'.recover_lower,el,er,he]
      exact finish L R L' R' rfl et hl hr (.inr ⟨ho,ho'⟩) hL
        (recover_upper ho ho' el.symm er.symm he)

section Invariance

private lemma iso_mem (e : α ≃o β) (T : Finset α) (x : α) :
    e x ∈ e.toEquiv.finsetCongr T ↔ x ∈ T :=
  Finset.mem_map' e.toEquiv.toEmbedding

variable [Fintype α] [Fintype β]

private lemma iso_family (e : α ≃o β) (h : T ∈ families univ) :
    e.toEquiv.finsetCongr T ∈ families univ := by
  refine mem_families.mpr ⟨subset_univ _,?_⟩
  intro x y z hx _ hz hxy hyz
  obtain ⟨u,rfl⟩ := e.surjective x
  obtain ⟨v,rfl⟩ := e.surjective y
  obtain ⟨w,rfl⟩ := e.surjective z
  exact (iso_mem _ _ _).mpr ((mem_families.mp h).2 ((iso_mem _ _ _).mp hx)
    (mem_univ v) ((iso_mem _ _ _).mp hz) (e.le_iff_le.mp hxy) (e.le_iff_le.mp hyz))

private lemma iso_dn (e : α ≃o β) (T : Finset α) :
    dn univ (e.toEquiv.finsetCongr T) = e.toEquiv.finsetCongr (dn univ T) := by
  ext y
  obtain ⟨x,rfl⟩ := e.surjective y
  rw [iso_mem,mem_dn,mem_dn]
  constructor
  · rintro ⟨_,z,hz,hxz⟩
    obtain ⟨w,rfl⟩ := e.surjective z
    exact ⟨mem_univ _,w,(iso_mem _ _ _).mp hz,e.le_iff_le.mp hxz⟩
  · rintro ⟨_,z,hz,hxz⟩
    exact ⟨mem_univ _,e z,(iso_mem _ _ _).mpr hz,e.le_iff_le.mpr hxz⟩

private lemma iso_up (e : α ≃o β) (T : Finset α) :
    up univ (e.toEquiv.finsetCongr T) = e.toEquiv.finsetCongr (up univ T) := by
  ext y
  obtain ⟨x,rfl⟩ := e.surjective y
  rw [iso_mem,mem_up,mem_up]
  constructor
  · rintro ⟨_,z,hz,hzx⟩
    obtain ⟨w,rfl⟩ := e.surjective z
    exact ⟨mem_univ _,w,(iso_mem _ _ _).mp hz,e.le_iff_le.mp hzx⟩
  · rintro ⟨_,z,hz,hzx⟩
    exact ⟨mem_univ _,e z,(iso_mem _ _ _).mpr hz,e.le_iff_le.mpr hzx⟩

theorem Phi_iso (e : α ≃o β) : Phi (univ : Finset α) = Phi (univ : Finset β) := by
  rw [Phi_simple,Phi_simple]
  refine sum_bij' (fun T _ => e.toEquiv.finsetCongr T)
    (fun U _ => e.toEquiv.finsetCongr.symm U) ?_ ?_ ?_ ?_ ?_
  · exact fun _ h => iso_family e h
  · exact fun _ h => iso_family e.symm h
  · exact fun _ _ => Equiv.symm_apply_apply _ _
  · exact fun _ _ => Equiv.apply_symm_apply _ _
  · intro T _
    rw [iso_dn,iso_up]
    simp only [Equiv.finsetCongr_apply,card_map]

/-- For arbitrary finite posets generated by parallel and ordinal
composition from points, equality of the specialization is equivalent to
existence of an order isomorphism. Empty orders are included. -/
theorem distinguishes (hα : SeriesParallel (univ : Finset α))
    (hβ : SeriesParallel (univ : Finset β)) :
    Phi (univ : Finset α) = Phi (univ : Finset β) ↔ Nonempty (α ≃o β) := by
  constructor
  · intro h
    have hb : cov (univ : Finset α) = cov (univ : Finset β) := by
      rw [← regrade,← regrade (univ : Finset β),h]
    obtain ⟨e⟩ := reconstruct hα hβ hb
    exact ⟨((wholeIso α).trans e).trans (wholeIso β).symm⟩
  · rintro ⟨e⟩
    exact Phi_iso e

end Invariance

end Reconstruct

/-! ## The literal five-input evaluation with two weights set to one -/
section Explicit

variable {α β : Type*} [PartialOrder α] [PartialOrder β]
variable {S L R T A B : Finset α}

/-- Source polynomial evaluated in the three-variable polynomial ring. -/
def PhiAt (S : Finset α) (s t x y z : Pol) : Pol :=
  ∑ T ∈ families S, s ^ (minima T).card * t ^ (maxima T).card *
    x ^ (dn S (maxima T)).card * y ^ (up S (minima T)).card * z ^ T.card

theorem source_eq (S : Finset α) : Phi S = PhiAt S 1 1 (X 0) (X 1) (X 2) := by
  simp only [PhiAt,one_pow,one_mul,X_pow_eq_monomial,monomial_mul,Phi,exp3]

/-- Answer to the first projection listed after Corollary 3.6. -/
theorem source_distinguishes [Fintype α] [Fintype β]
    (hα : SeriesParallel (univ : Finset α)) (hβ : SeriesParallel (univ : Finset β)) :
    PhiAt (univ : Finset α) 1 1 (X 0) (X 1) (X 2) =
      PhiAt (univ : Finset β) 1 1 (X 0) (X 1) (X 2) ↔ Nonempty (α ≃o β) := by
  rw [← source_eq,← source_eq,distinguishes hα hβ]

end Explicit

end ConvexSP

#print axioms ConvexSP.dn_max
#print axioms ConvexSP.up_min
#print axioms ConvexSP.regrade
#print axioms ConvexSP.restore
#print axioms ConvexSP.cov_degree
#print axioms ConvexSP.parallel_cov
#print axioms ConvexSP.ordinal_irreducible
#print axioms ConvexSP.realize_cut
#print axioms ConvexSP.OrdinalCut.recover_lower
#print axioms ConvexSP.recover_upper
#print axioms ConvexSP.reconstruct
#print axioms ConvexSP.Phi_iso
#print axioms ConvexSP.distinguishes
#print axioms ConvexSP.source_eq
#print axioms ConvexSP.source_distinguishes
