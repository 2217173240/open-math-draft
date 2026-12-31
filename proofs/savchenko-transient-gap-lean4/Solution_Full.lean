import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic

/-!
Savchenko, arXiv:2612.17583v1, §7, unnumbered transient-matrix conjecture.

The infinite power recursion uses extended nonnegative sums. In particular, a
divergent row sum cannot become zero through the default value of a real tsum.
The real intrinsic radius is used only under the source's finiteness convention.
-/

noncomputable section
open scoped Classical ENNReal
open Finset Matrix Filter Topology

namespace Savchenko

variable {I : Type*}

/-- The principal matrix on precisely the indices in F. -/
def principal (M : I → I → ℝ) (F : Finset I) : Matrix F F ℝ :=
  Matrix.of fun i j => M i.val j.val

/-- All complex characteristic roots, including roots of reducible matrices. -/
def eigs {J : Type*} [Fintype J] [DecidableEq J] (A : Matrix J J ℝ) : Finset ℂ :=
  (A.map Complex.ofReal).charpoly.roots.toFinset

/-- The usual spectral radius, the supremum of eigenvalue moduli (zero for order zero). -/
def radius {J : Type*} [Fintype J] [DecidableEq J] (A : Matrix J J ℝ) : ℝ :=
  sSup ((fun z : ℂ => ‖z‖) '' (↑(eigs A) : Set ℂ))

/-- Finite principal radii after deleting the indices in T. -/
def radii (M : I → I → ℝ) (T : Finset I) : Set ℝ :=
  {r | ∃ F : Finset I, Disjoint F T ∧ radius (principal M F) = r}

/-- Intrinsic spectral radius, using the equivalent supremum definition in §1. -/
def intrinsic (M : I → I → ℝ) : ℝ := sSup (radii M ∅)

/-- The supremum over all principal matrices of order n, with no attainment assumption. -/
def lambdaN (M : I → I → ℝ) (n : ℕ) : ℝ :=
  sSup {r | ∃ F : Finset I, F.card = n ∧ radius (principal M F) = r}

/-- The remaining intrinsic radius has least upper bound zero after a finite deletion. -/
def AlmostQuasiNilpotent (M : I → I → ℝ) : Prop :=
  ∃ T : Finset I, IsLUB (radii M T) 0

/-- Entrywise powers from ordinary matrix multiplication with nonnegative sums. -/
def entryPow (M : I → I → ℝ) : ℕ → I → I → ℝ≥0∞
  | 0, i, j => if i = j then 1 else 0
  | k + 1, i, j => ∑' l : I, ENNReal.ofReal (M i l) * entryPow M k l j

/-- The kth entry of the Green series at the reciprocal intrinsic radius. -/
def term (M : I → I → ℝ) (i j : I) (k : ℕ) : ℝ≥0∞ :=
  (ENNReal.ofReal ((intrinsic M)⁻¹)) ^ k * entryPow M k i j

/-- The source assumes a finite intrinsic radius. Its reciprocal must be defined.
Convergence of a series of nonnegative entries means its extended sum is finite. -/
def Transient (M : I → I → ℝ) : Prop :=
  BddAbove (radii M ∅) ∧ 0 < intrinsic M ∧ ∀ i j, ∑' k, term M i j k ≠ ∞

/-- The positivity in the definition expresses exactly the existence of an actual
real reciprocal in the source's series. In particular, assigning zero to the inverse
of zero in a field would not supply transience at a zero intrinsic radius. -/
theorem transient_iff_reciprocal (M : I → I → ℝ) :
    Transient M ↔ BddAbove (radii M ∅) ∧ ∃ R : ℝ, R * intrinsic M = 1 ∧
      ∀ i j, (∑' k, ENNReal.ofReal R ^ k * entryPow M k i j) ≠ ∞ := by
  constructor
  · rintro ⟨hb, hL, ht⟩
    exact ⟨hb, _, inv_mul_cancel₀ hL.ne', ht⟩
  · rintro ⟨hb, R, hr, ht⟩
    have hnn : 0 ≤ intrinsic M := by
      apply Real.sSup_nonneg
      rintro _ ⟨F, _, rfl⟩
      apply Real.sSup_nonneg
      rintro _ ⟨z, _, rfl⟩
      exact norm_nonneg z
    have hne : intrinsic M ≠ 0 := fun h => by simp [h] at hr
    have heq : R = (intrinsic M)⁻¹ := by
      rw [← one_div, eq_div_iff hne]
      exact hr
    rw [heq] at ht
    exact ⟨hb, hnn.lt_of_ne (Ne.symm hne), ht⟩

#print axioms transient_iff_reciprocal

/-- Under the standing finiteness convention the least-upper-bound definition
says exactly that the intrinsic radius of the complement is zero. -/
theorem almost_iff_sup (M : I → I → ℝ) (hb : BddAbove (radii M ∅)) :
    AlmostQuasiNilpotent M ↔ ∃ T : Finset I, sSup (radii M T) = 0 := by
  have ne (T : Finset I) : (radii M T).Nonempty :=
    ⟨_, ∅, disjoint_empty_left T, rfl⟩
  constructor
  · rintro ⟨T, hT⟩
    exact ⟨T, hT.csSup_eq (ne T)⟩
  · rintro ⟨T, hT⟩
    refine ⟨T, ?_⟩
    rw [← hT]
    apply isLUB_csSup (ne T) (hb.mono ?_)
    rintro _ ⟨F, _, rfl⟩
    exact ⟨F, disjoint_empty_right F, rfl⟩

#print axioms almost_iff_sup

section Finite

variable {J : Type*} [Fintype J] [DecidableEq J]

private lemma mem_eigs_iff {A : Matrix J J ℝ} {z : ℂ} :
    z ∈ eigs A ↔ ∃ x : J → ℂ, x ≠ 0 ∧ A.map Complex.ofReal *ᵥ x = z • x := by
  let C := A.map Complex.ofReal
  have h : z ∈ eigs A ↔ Module.End.HasEigenvalue C.toLin' z := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin']
    exact Multiset.mem_toFinset.trans (Polynomial.mem_roots C.charpoly_monic.ne_zero)
  rw [h]
  constructor
  · intro hz
    obtain ⟨x, hx⟩ := hz.exists_hasEigenvector
    exact ⟨x, hx.2, hx.apply_eq_smul⟩
  · rintro ⟨x, hx, he⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector
      (f := C.toLin') (μ := z) (x := x)
        ⟨Module.End.mem_eigenspace_iff.mpr (by rw [Matrix.toLin'_apply]; exact he), hx⟩

private lemma norm_le_radius {A : Matrix J J ℝ} {z : ℂ} (hz : z ∈ eigs A) :
    ‖z‖ ≤ radius A :=
  le_csSup (((eigs A).finite_toSet.image (fun w : ℂ => ‖w‖)).bddAbove) ⟨z, hz, rfl⟩

/-- Cayley–Hamilton over the complex numbers, then transfer back entrywise. -/
private lemma vanish_pow (A : Matrix J J ℝ) (h : ∀ z ∈ eigs A, z = 0) :
    A ^ Fintype.card J = 0 := by
  let B := A.map Complex.ofReal
  have hs := IsAlgClosed.splits B.charpoly
  have em : B.charpoly.roots.map (fun z => Polynomial.X - Polynomial.C z) =
      B.charpoly.roots.map (fun _ => (Polynomial.X : Polynomial ℂ)) := by
    refine Multiset.map_congr rfl fun z hz => ?_
    rw [h z (Multiset.mem_toFinset.mpr hz), map_zero, sub_zero]
  have hc : B.charpoly = Polynomial.X ^ Fintype.card J := by
    calc
      B.charpoly = _ := hs.eq_prod_roots_of_monic B.charpoly_monic
      _ = _ := by
        rw [em, Multiset.map_const', Multiset.prod_replicate,
          ← hs.natDegree_eq_card_roots, B.charpoly_natDegree_eq_dim]
  have hb := B.aeval_self_charpoly
  rw [hc, map_pow, Polynomial.aeval_X] at hb
  have hm : (A ^ Fintype.card J).map Complex.ofReal = 0 :=
    (A.map_pow Complex.ofRealHom _).trans hb
  ext i j
  have hij := congrArg (fun P : Matrix J J ℂ => P i j) hm
  simpa using hij

end Finite

/-- Rows in T are killed. On all other rows the entries are unchanged. -/
private def killed (M : I → I → ℝ) (F T : Finset I) : Matrix F F ℝ :=
  Matrix.of fun i j => if i.val ∈ T then 0 else M i.val j.val

/-- Every nonzero eigenvalue of the killed matrix survives on the actual
principal matrix on F ∖ T. This works for reducible sections and empty complements. -/
private lemma killed_eigs {M : I → I → ℝ} {F T : Finset I} {z : ℂ}
    (hz : z ∈ eigs (killed M F T)) (hz0 : z ≠ 0) :
    z ∈ eigs (principal M (F \ T)) := by
  obtain ⟨x, hx, he⟩ := mem_eigs_iff.mp hz
  have hzero (i : F) (hi : i.val ∈ T) : x i = 0 := by
    have heq := congrFun he i
    have hmul : z * x i = 0 := by
      simpa [killed, Matrix.mulVec, dotProduct, hi] using heq.symm
    exact (mul_eq_zero.mp hmul).resolve_left hz0
  let inc : ↥(F \ T) → F := fun i => ⟨i.val, (mem_sdiff.mp i.property).1⟩
  refine mem_eigs_iff.mpr ⟨fun i => x (inc i), ?_, ?_⟩
  · intro h
    apply hx
    funext i
    by_cases hi : i.val ∈ T
    · exact hzero i hi
    · exact congrFun h ⟨i.val, mem_sdiff.mpr ⟨i.property, hi⟩⟩
  · funext i
    change (∑ j : ↥(F \ T), (M i.val j.val : ℂ) * x (inc j)) = (z • x) (inc i)
    rw [← he]
    change _ = ∑ j : F, (↑(if (inc i).val ∈ T then (0 : ℝ) else M (inc i).val j.val) : ℂ) * x j
    have hi : (inc i).val ∉ T := (mem_sdiff.mp i.property).2
    simp only [if_neg hi]
    refine sum_bij_ne_zero (fun j _ _ => inc j) (fun _ _ _ => mem_univ _) ?_ ?_ ?_
    · intro a _ _ b _ _ hab
      exact Subtype.ext (congrArg (fun j : F => j.val) hab)
    · intro b _ hb
      have hbt : b.val ∉ T := fun h => hb (by rw [hzero b h, mul_zero])
      exact ⟨⟨b.val, mem_sdiff.mpr ⟨b.property, hbt⟩⟩, mem_univ _, hb, rfl⟩
    · intros
      rfl

private lemma killed_nil {M : I → I → ℝ} {T : Finset I} (hT : IsLUB (radii M T) 0)
    (F : Finset I) : killed M F T ^ F.card = 0 := by
  rw [← Fintype.card_coe]
  apply vanish_pow
  intro z hz
  by_contra hne
  have hle := norm_le_radius (killed_eigs hz hne)
  exact (norm_pos_iff.mpr hne).not_ge (hle.trans
    (hT.1 ⟨F \ T, Finset.sdiff_disjoint, rfl⟩))

section Positive

variable {J : Type*} [Fintype J]

private lemma mv_mono {A : Matrix J J ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {x y : J → ℝ} (h : x ≤ y) : A *ᵥ x ≤ A *ᵥ y := by
  intro i
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (hA i j)

private lemma mv_nonneg {A : Matrix J J ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {x : J → ℝ} (h : 0 ≤ x) : 0 ≤ A *ᵥ x := by
  simpa using mv_mono hA h

variable [DecidableEq J]

private lemma subinvariant_pow {A : Matrix J J ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {x : J → ℝ} (h : x ≤ A *ᵥ x) (n : ℕ) : x ≤ (A ^ n) *ᵥ x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← mulVec_mulVec]
    exact h.trans (mv_mono hA ih)

/-- Unroll a vector inequality through the killed matrix while dominating
every term that has already reached the deleted set by the full matrix. -/
private lemma unroll {B Q : Matrix J J ℝ} (hb : ∀ i j, 0 ≤ B i j)
    (hq : ∀ i j, 0 ≤ Q i j) (hqb : ∀ i j, Q i j ≤ B i j)
    {y e : J → ℝ} (he : 0 ≤ e) (hy : y ≤ e + Q *ᵥ y) (n : ℕ) :
    y ≤ (∑ k ∈ range n, (B ^ k) *ᵥ e) + (Q ^ n) *ᵥ y := by
  induction n with
  | zero => simp
  | succ n ih =>
    let u := ∑ k ∈ range n, (B ^ k) *ᵥ e
    have hu : 0 ≤ u :=
      sum_nonneg fun k _ => mv_nonneg (pow_apply_nonneg hb k) he
    have hqu : Q *ᵥ u ≤ B *ᵥ u := by
      intro i
      exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hqb i j) (hu j)
    calc
      y ≤ e + Q *ᵥ (u + (Q ^ n) *ᵥ y) := hy.trans (add_le_add_right (mv_mono hq ih) _)
      _ ≤ e + (B *ᵥ u + (Q ^ (n + 1)) *ᵥ y) := by
        rw [mulVec_add, pow_succ', ← mulVec_mulVec]
        exact add_le_add_right (add_le_add_left hqu _) _
      _ = _ := by
        dsimp [u]
        rw [sum_range_succ', mulVec_sum, ← add_assoc, add_comm e]
        simp only [pow_zero, one_mulVec, mulVec_mulVec, pow_succ']

private lemma visit {B Q : Matrix J J ℝ} (hb : ∀ i j, 0 ≤ B i j)
    (hq : ∀ i j, 0 ≤ Q i j) (hqb : ∀ i j, Q i j ≤ B i j)
    {y e : J → ℝ} (he : 0 ≤ e) (hy : y ≤ e + Q *ᵥ y) (hs : y ≤ B *ᵥ y)
    {n : ℕ} (hnil : Q ^ n = 0) :
    y ≤ ∑ k ∈ range n, (B ^ (k + n)) *ᵥ e := by
  have hu := unroll hb hq hqb he hy n
  rw [hnil, zero_mulVec, add_zero] at hu
  refine (subinvariant_pow hb hs n).trans ((mv_mono (pow_apply_nonneg hb n) hu).trans_eq ?_)
  rw [mulVec_sum]
  exact sum_congr rfl fun k _ => by rw [mulVec_mulVec, ← pow_add, Nat.add_comm]

/-- A triangle inequality replaces the choice of a Perron vector. -/
private lemma modulus_vector {A : Matrix J J ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {z : ℂ} (hz : z ∈ eigs A) (hr : 0 < ‖z‖) :
    ∃ y : J → ℝ, y ≠ 0 ∧ 0 ≤ y ∧ y ≤ (‖z‖⁻¹ • A) *ᵥ y := by
  obtain ⟨x, hx, he⟩ := mem_eigs_iff.mp hz
  refine ⟨fun i => ‖x i‖, ?_, fun i => norm_nonneg _, ?_⟩
  · intro h
    exact hx (funext fun i => norm_eq_zero.mp (congrFun h i))
  · intro i
    rw [smul_mulVec, Pi.smul_apply, smul_eq_mul, le_inv_mul_iff₀ hr]
    calc
      ‖z‖ * ‖x i‖ = ‖(A.map Complex.ofReal *ᵥ x) i‖ := by
        rw [he, Pi.smul_apply, smul_eq_mul, norm_mul]
      _ ≤ ∑ j, ‖(A i j : ℂ) * x j‖ := norm_sum_le _ _
      _ = _ := sum_congr rfl fun j _ => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hA i j)]

end Positive

/-- The finite walk estimate before comparison with the infinite Green series.
A step of Q cannot start in T. In a window of n steps at least one start is in T. -/
private lemma finite_window {M : I → I → ℝ} (hM : ∀ i j, 0 ≤ M i j)
    {T F : Finset I} (hT : IsLUB (radii M T) 0)
    {z : ℂ} (hz : z ∈ eigs (principal M F)) (hr : 0 < ‖z‖) :
    ∃ (s : F) (e : F → ℝ), s.val ∈ T ∧ 0 < e s ∧ 0 ≤ e ∧
      (∀ j, e j ≤ e s) ∧ (∀ j : F, j.val ∉ T → e j = 0) ∧
      e s ≤ ∑ k ∈ range F.card,
        (((‖z‖⁻¹ • principal M F) ^ (k + F.card)) *ᵥ e) s := by
  let B := ‖z‖⁻¹ • principal M F
  let Q := ‖z‖⁻¹ • killed M F T
  obtain ⟨y, hy, hynn, hs⟩ := modulus_vector (A := principal M F) (fun i j => hM i.val j.val) hz hr
  let e : F → ℝ := fun i => if i.val ∈ T then y i else 0
  have hn : Q ^ F.card = 0 := by
    unfold Q
    rw [smul_pow, killed_nil hT, smul_zero]
  have hb (i j : F) : 0 ≤ B i j := mul_nonneg (inv_nonneg.mpr hr.le) (hM i.val j.val)
  have hqt (i j : F) : Q i j = if i.val ∈ T then 0 else B i j := by
    simp [Q, B, killed, principal, mul_ite]
  have hq (i j : F) : 0 ≤ Q i j := by
    rw [hqt]
    split
    · exact le_rfl
    · exact hb i j
  have hqb (i j : F) : Q i j ≤ B i j := by
    rw [hqt]
    split
    · exact hb i j
    · exact le_rfl
  have he : 0 ≤ e := by
    intro i
    unfold e
    split
    · exact hynn i
    · exact le_rfl
  have hyq : y ≤ e + Q *ᵥ y := by
    intro i
    by_cases hi : i.val ∈ T
    · simpa [e, hi] using (le_add_of_nonneg_right (a := y i) (mv_nonneg hq hynn i))
    · have heq : (Q *ᵥ y) i = (B *ᵥ y) i := by
        simp only [Matrix.mulVec, dotProduct, hqt, if_neg hi]
      rw [Pi.add_apply, heq, show e i = 0 from if_neg hi, zero_add]
      exact hs i
  have hw := visit hb hq hqb he hyq hs hn
  have hen : e ≠ 0 := by
    intro h
    rw [h] at hw
    simp only [mulVec_zero, sum_const_zero] at hw
    exact hy (le_antisymm hw hynn)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hen
  obtain ⟨s, _, hmax⟩ := exists_max_image univ e ⟨i, mem_univ _⟩
  have hpos : 0 < e s := ((he i).lt_of_ne (Ne.symm hi)).trans_le (hmax i (mem_univ _))
  have hst : s.val ∈ T := by
    by_contra h
    exact hpos.ne' (if_neg h)
  refine ⟨s, e, hst, hpos, he, fun j => hmax j (mem_univ _),
    fun j hj => if_neg hj, ?_⟩
  have hws := hw s
  rw [Finset.sum_apply] at hws
  rw [show e s = y s from if_pos hst]
  exact hws

/-- A finite section gives a subsum of the infinite walk expansion at every length. -/
private lemma power_domination {M : I → I → ℝ} (hM : ∀ i j, 0 ≤ M i j)
    (F : Finset I) (k : ℕ) (i j : F) :
    ENNReal.ofReal ((principal M F ^ k) i j) ≤ entryPow M k i.val j.val := by
  induction k generalizing i with
  | zero =>
    by_cases hij : i = j
    · simp [entryPow, hij]
    · simp [entryPow, hij, show i.val ≠ j.val from mt Subtype.ext hij]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply, entryPow,
      ENNReal.ofReal_sum_of_nonneg (fun (l : F) _ => mul_nonneg (show 0 ≤ principal M F i l from hM i.val l.val)
        (pow_apply_nonneg (A := principal M F) (fun a b => hM a.val b.val) k l j))]
    refine le_trans ?_ (ENNReal.sum_le_tsum F)
    rw [← F.sum_coe_sort (fun l => ENNReal.ofReal (M i.val l) * entryPow M k l j.val)]
    apply sum_le_sum
    intro l _
    rw [ENNReal.ofReal_mul (show 0 ≤ principal M F i l from hM _ _)]
    exact mul_le_mul_right (ih l) _

/-- Use the original M in both powers and multiply by the two reciprocal factors
explicitly. Here r is the modulus of an eigenvalue of the unscaled section. -/
private lemma scaled_domination {M : I → I → ℝ} (hM : ∀ i j, 0 ≤ M i j)
    (htr : Transient M) (F : Finset I) {r : ℝ} (hr : 0 < r) (k : ℕ) (i j : F) :
    ((r⁻¹ • principal M F) ^ k) i j ≤
      (intrinsic M / r) ^ k * (term M i.val j.val k).toReal := by
  have hL := htr.2.1
  have hl : (intrinsic M)⁻¹ ^ k * ((principal M F ^ k) i j) ≤
      (term M i.val j.val k).toReal := by
    apply (ENNReal.ofReal_le_iff_le_toReal
      (ENNReal.ne_top_of_tsum_ne_top (htr.2.2 i.val j.val) k)).mp
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity)]
    exact mul_le_mul_right (power_domination hM F k i j) _
  rw [smul_pow, Matrix.smul_apply, smul_eq_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (intrinsic M / r) ^ k))
  rw [← mul_assoc, ← mul_pow, div_mul_eq_mul_div, mul_inv_cancel₀ hL.ne', one_div]

/-- Only the finitely many Green entries on T × T occur in this bound. -/
def greenTail (M : I → I → ℝ) (T : Finset I) (n : ℕ) : ℝ :=
  ∑ s ∈ T, ∑ t ∈ T, ∑' k : ℕ, (term M s t (k + n)).toReal

private lemma tail_limit (M : I → I → ℝ) (T : Finset I) :
    Tendsto (greenTail M T) atTop (𝓝 0) := by
  have h (s t : I) := tendsto_sum_nat_add (fun k => (term M s t k).toReal)
  have hrow (s : I) : Tendsto (fun n => ∑ t ∈ T, ∑' k : ℕ, (term M s t (k + n)).toReal)
      atTop (𝓝 0) := by
    simpa using tendsto_finsetSum T (fun t _ => h s t)
  unfold greenTail
  simpa using tendsto_finsetSum T (fun s _ => hrow s)

private lemma window_le_tail {M : I → I → ℝ} (htr : Transient M) {T : Finset I}
    {s : I} (hs : s ∈ T) (n : ℕ) :
    (∑ k ∈ range n, ∑ t ∈ T, (term M s t (k + n)).toReal) ≤ greenTail M T n := by
  rw [sum_comm]
  unfold greenTail
  refine le_trans ?_ (single_le_sum
    (f := fun i => ∑ j ∈ T, ∑' k : ℕ, (term M i j (k + n)).toReal)
    (fun _ _ => sum_nonneg fun _ _ => tsum_nonneg fun _ => ENNReal.toReal_nonneg) hs)
  refine sum_le_sum fun t _ => ?_
  have ha : Summable (fun k : ℕ => (term M s t (k + n)).toReal) :=
    (summable_nat_add_iff (f := fun k => (term M s t k).toReal) n).mpr
      (ENNReal.summable_toReal (f := term M s t) (htr.2.2 s t))
  exact ha.sum_le_tsum (range n) (fun _ _ => ENNReal.toReal_nonneg)

/-- Dominate a sum supported in T by the corresponding global row sum.
The two index types are related through the inclusion of F in I. -/
private lemma supported_row {F T : Finset I} {a : F → ℝ} {b : I → ℝ}
    (hb : ∀ j, 0 ≤ b j) (ha : ∀ j : F, j.val ∉ T → a j = 0)
    (hle : ∀ j : F, a j ≤ b j.val) :
    ∑ j : F, a j ≤ ∑ j ∈ T, b j := by
  calc
    _ ≤ ∑ j : F, if j.val ∈ T then b j.val else 0 := by
      apply sum_le_sum
      intro j _
      split
      · exact hle j
      · next hj => exact (ha j hj).le
    _ = ∑ j ∈ F with j ∈ T, b j := by
      rw [sum_filter, F.sum_coe_sort (fun j => if j ∈ T then b j else 0)]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun _ h => (mem_filter.mp h).2)
      (fun j _ _ => hb j)

/-- Uniform comparison for a nonzero complex characteristic root. E controls
the change of normalization in the window from n through 2n−1. -/
private lemma eigen_bound {M : I → I → ℝ} (hM : ∀ i j, 0 ≤ M i j)
    (htr : Transient M) {T F : Finset I} (hT : IsLUB (radii M T) 0)
    {z : ℂ} (hz : z ∈ eigs (principal M F)) (hr : 0 < ‖z‖)
    {E : ℝ} (hE : 0 ≤ E) (hscale : ∀ k < F.card, (intrinsic M / ‖z‖) ^ (k + F.card) ≤ E) :
    1 ≤ greenTail M T F.card * E := by
  obtain ⟨s, e, hst, hpos, he, hmax, hoff, hw⟩ := finite_window hM hT hz hr
  refine le_of_mul_le_mul_right ?_ hpos
  rw [one_mul, mul_assoc]
  refine hw.trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (window_le_tail htr hst F.card)
    (mul_nonneg hE hpos.le))
  rw [sum_mul]
  apply sum_le_sum
  intro k hk
  rw [sum_mul]
  change (∑ j : F, ((‖z‖⁻¹ • principal M F) ^ (k + F.card)) s j * e j) ≤ _
  refine supported_row
    (fun _ => mul_nonneg ENNReal.toReal_nonneg (mul_nonneg hE hpos.le))
    (fun j hj => by rw [hoff j hj, mul_zero]) ?_
  intro j
  have hterm := ENNReal.toReal_nonneg (a := term M s.val j.val (k + F.card))
  have hbound := (scaled_domination hM htr F hr (k + F.card) s j).trans
    (mul_le_mul_of_nonneg_right (hscale k (mem_range.mp hk)) hterm)
  refine (mul_le_mul hbound (hmax j) (he j) (mul_nonneg hE hterm)).trans_eq ?_
  ring

private lemma pass_to_sup {S : Set ℝ} {L t : ℝ} {p : ℕ} (hp : p ≠ 0)
    (ht : 0 ≤ t) (hb : BddAbove S) (h : ∀ x ∈ S, (x / L) ^ p ≤ t) :
    (sSup S / L) ^ p ≤ t := by
  rcases S.eq_empty_or_nonempty with he | he
  · simpa [he, Real.sSup_empty, zero_pow hp] using ht
  have hc : IsClosed {x : ℝ | (x / L) ^ p ≤ t} :=
    isClosed_le (by fun_prop) continuous_const
  have hs : S ⊆ {x : ℝ | (x / L) ^ p ≤ t} := fun x hx => h x hx
  exact closure_minimal hs hc (csSup_mem_closure he hb)

/-- Quantitative version for the supremum over all order-n sections. -/
theorem power_bound (M : I → I → ℝ) (hM : ∀ i j, 0 ≤ M i j)
    (htr : Transient M) (T : Finset I) (hT : IsLUB (radii M T) 0)
    (n : ℕ) (hn : 0 < n) :
    (lambdaN M n / intrinsic M) ^ (n + n) ≤ greenTail M T n := by
  have hL := htr.2.1
  have ht : 0 ≤ greenTail M T n := sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => tsum_nonneg fun _ => ENNReal.toReal_nonneg
  refine pass_to_sup (by omega) ht (htr.1.mono ?_) ?_
  · rintro _ ⟨F, _, rfl⟩
    exact ⟨F, disjoint_empty_right F, rfl⟩
  rintro _ ⟨F, hF, rfl⟩
  refine pass_to_sup (by omega) ht
    (((eigs (principal M F)).finite_toSet.image (fun z : ℂ => ‖z‖)).bddAbove) ?_
  rintro _ ⟨z, hz, rfl⟩
  change z ∈ eigs (principal M F) at hz
  rcases (norm_nonneg z).eq_or_lt with h0 | hr
  · simpa [← h0, zero_pow (show n + n ≠ 0 by omega)] using ht
  have hle : ‖z‖ ≤ intrinsic M :=
    (norm_le_radius hz).trans (le_csSup htr.1 ⟨F, disjoint_empty_right F, rfl⟩)
  have hb : 1 ≤ intrinsic M / ‖z‖ := (one_le_div hr).mpr hle
  have hpow : 0 < (intrinsic M / ‖z‖) ^ (n + n) := by positivity
  have h := eigen_bound hM htr hT hz hr hpow.le
    (fun k hk => pow_le_pow_right₀ hb (by omega))
  rw [hF] at h
  apply le_of_mul_le_mul_right _ hpow
  rw [← mul_pow, show (‖z‖ / intrinsic M) * (intrinsic M / ‖z‖) = 1 by field_simp, one_pow]
  exact h

#print axioms power_bound

/-- An explicit substitute for the subsequence-limit argument. -/
private lemma scale_estimate {L r C : ℝ} {n k : ℕ}
    (hL : 0 < L) (hC : 0 < C) (hr : L / 2 ≤ r) (hle : r ≤ L)
    (hgap : (n : ℝ) * (L - r) ≤ C) (hk : k < n) :
    (L / r) ^ (k + n) ≤ Real.exp (4 * C / L) := by
  have hr0 : 0 < r := (half_pos hL).trans_le hr
  have h1 : 1 ≤ L / r := (one_le_div hr0).mpr hle
  calc
    _ ≤ (L / r) ^ (n + n) := pow_le_pow_right₀ h1 (Nat.add_le_add_right hk.le n)
    _ ≤ Real.exp (L / r - 1) ^ (n + n) := by
      apply pow_le_pow_left₀ (zero_le_one.trans h1)
      simpa using Real.add_one_le_exp (L / r - 1)
    _ ≤ _ := by
      rw [← Real.exp_nat_mul, Real.exp_le_exp, Nat.cast_add,
        show L / r - 1 = (L - r) / r by rw [sub_div, div_self hr0.ne'],
        ← mul_div_assoc, div_le_div_iff₀ hr0 hL]
      nlinarith [mul_le_mul_of_nonneg_right hgap hL.le, mul_le_mul_of_nonneg_left hr hC.le]

/-- Every order-n spectral radius lies below the same threshold. -/
private lemma section_bound {M : I → I → ℝ} (hM : ∀ i j, 0 ≤ M i j)
    (htr : Transient M) {T : Finset I} (hT : IsLUB (radii M T) 0)
    {C : ℝ} (hC : 0 < C) (F : Finset I) (hn : 0 < (F.card : ℝ))
    (hh : intrinsic M / 2 ≤ intrinsic M - C / F.card)
    (ht : greenTail M T F.card * Real.exp (4 * C / intrinsic M) < 1) :
    radius (principal M F) ≤ intrinsic M - C / F.card := by
  have hL := htr.2.1
  refine Real.sSup_le ?_ ((half_pos hL).le.trans hh)
  rintro _ ⟨z, hz, rfl⟩
  change z ∈ eigs (principal M F) at hz
  by_contra! hlarge
  have hr := hh.trans hlarge.le
  have hr0 := (half_pos hL).trans_le hr
  have hle : ‖z‖ ≤ intrinsic M :=
    (norm_le_radius hz).trans (le_csSup htr.1 ⟨F, disjoint_empty_right F, rfl⟩)
  have hgap : (F.card : ℝ) * (intrinsic M - ‖z‖) ≤ C := by
    rw [← le_div_iff₀' hn]
    linarith
  exact ht.not_ge (eigen_bound hM htr hT hz hr0 (Real.exp_pos _).le
    (fun _ hk => scale_estimate hL hC hr hle hgap hk))

/-- Savchenko's unnumbered conjecture, §7, lines 1146–1158 of arXiv:2612.17583v1.
The indices can form any infinite type. No irreducibility or period condition is used. -/
theorem transient_gap [Infinite I] (M : I → I → ℝ) (hM : ∀ i j, 0 ≤ M i j)
    (htr : Transient M) (haq : AlmostQuasiNilpotent M) :
    Tendsto (fun n : ℕ => (n : ℝ) * (intrinsic M - lambdaN M n)) atTop atTop := by
  obtain ⟨T, hT⟩ := haq
  have hL := htr.2.1
  refine tendsto_atTop.mpr fun b => ?_
  let C := max b 1
  have hC : 0 < C := zero_lt_one.trans_le (le_max_right _ _)
  have ht : Tendsto (fun n => greenTail M T n * Real.exp (4 * C / intrinsic M))
      atTop (𝓝 0) := by
    simpa using (tail_limit M T).mul_const (Real.exp (4 * C / intrinsic M))
  have hn : ∀ᶠ n : ℕ in atTop, 2 * C / intrinsic M ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [hn, ht.eventually (gt_mem_nhds zero_lt_one)] with n hsize htail
  have hn0 : 0 < (n : ℝ) := lt_of_lt_of_le (by positivity) hsize
  have hh : intrinsic M / 2 ≤ intrinsic M - C / n := by
    have hdiv : C / n ≤ intrinsic M / 2 :=
      (div_le_iff₀ hn0).mpr (by nlinarith [(div_le_iff₀ hL).mp hsize])
    linarith
  have hl : lambdaN M n ≤ intrinsic M - C / n := by
    obtain ⟨F, hF⟩ := Infinite.exists_subset_card_eq I n
    refine csSup_le ⟨_, F, hF, rfl⟩ ?_
    rintro _ ⟨G, hG, rfl⟩
    rw [← hG] at hn0 hh htail ⊢
    exact section_bound hM htr hT hC G hn0 hh htail
  exact (le_max_left b 1).trans ((div_le_iff₀' hn0).mp (by linarith))

#print axioms transient_gap

end Savchenko
