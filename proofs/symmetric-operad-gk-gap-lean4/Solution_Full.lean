import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.EReal.Basic
import Mathlib.Data.List.Shortlex
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel
import Mathlib.Logic.Equiv.Fintype

/-!
# The gap from two to three for prime symmetric operads

Target: the symmetric question in Li, Qi, Xu, Zhang, Zhang and Zhao,
arXiv:2612.43387v1. The final theorem is
`OperadGrowth.Symmetric.no_intermediate_GKdim`. It handles both ideal
conditions over every field. The quantitative statement is stronger:
subcubic cumulative arity growth implies a quadratic bound.

## Coordinates

Input labels start at zero. The ground spaces are independent subspaces of
one ambient vector space. In the usual finite-set model, take the direct
sum over all finite nonempty subsets of the natural numbers, with canonical
summands on the initial segments. A permutation acts by transporting names,
using the inverse of the usual right action. The zeroth input of a graft
inherits the old name and the remaining inputs receive fresh consecutive
names. Extend the bilinear insertions on the canonical summands by zero on
other pairs of summands. This gives the laws of `Symmetric` below. We need
only the version of the parallel law that specifies the old labels and
allows any permutation of the fresh labels.

## Organization

First prove a factor-complexity bound for affine associative quotients
and a lower bound for modules carrying two disjoint differences. Next,
the composition laws propagate those differences. Testing in a distinguished
slot gives a graded quotient of subquadratic growth. A nonzero operation
in a second slot gives an injective shift. Otherwise only the distinguished
slot contributes. The last sections verify the ideal, finite-generation
and logarithmic limsup formulations.
-/
open Finset Module Submodule
open scoped BigOperators
noncomputable section
namespace OperadGrowth
section WordGap
open List

variable {α : Type*} [Finite α]

private def language (P : List α → Prop) (n : ℕ) : Finset (List α) :=
  ((List.finite_length_le α n).subset
    (show {w : List α | P w ∧ w.length ≤ n} ⊆ {w | w.length ≤ n} from
    fun _ h => h.2)).toFinset

@[simp] private lemma mem_language {P : List α → Prop} {n : ℕ} {w : List α} :
    w ∈ language P n ↔ P w ∧ w.length ≤ n := by
  simp [language]

/- Fewer than k length-k words imply a deterministic prefix length. -/
omit [Finite α] in
private lemma find_deterministic (S : Finset (List α)) (k : ℕ) (h : S.card < k) :
    ∃ j < k, ∀ u ∈ S, ∀ v ∈ S, u.take j = v.take j →
      u.take (j+1) = v.take (j+1) := by
  classical
  let F (j : ℕ) := S.image (List.take j)
  have aux (j : ℕ) : (F (j+1)).image (List.take j) = F j := by
    simp [F, Finset.image_image, Function.comp_def, take_take]
  have hex : ∃ j < k, (F j).card = (F (j+1)).card := by
    by_contra! hn
    have inc (j : ℕ) (hj : j < k) : (F j).card < (F (j+1)).card := by
      apply lt_of_le_of_ne _ (hn j hj)
      conv_lhs => rw [← aux j]
      exact Finset.card_image_le
    have low (i : ℕ) (hi : i ≤ k) : i ≤ (F i).card := by
      induction i with
      | zero => omega
      | succ n ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega)) (inc n hi))
    exact h.not_ge ((low k le_rfl).trans Finset.card_image_le)
  obtain ⟨j, hj, eq⟩ := hex
  have hinj : Set.InjOn (List.take j) (F (j+1) : Set (List α)) :=
    Finset.card_image_iff.mp (by rw [aux, eq])
  refine ⟨j, hj, fun u hu v hv huv => hinj (mem_image_of_mem _ hu) (mem_image_of_mem _ hv) ?_⟩
  simpa [take_take] using huv

omit [Finite α] in
private lemma recover_words {u v : List α} {j k : ℕ} (hjk : j < k)
    (hl : u.length = v.length) (hp : u.take k = v.take k)
    (hs : u.drop (u.length-k) = v.drop (v.length-k))
    (hn : ∀ i, i+k ≤ u.length → (u.drop i).take j = (v.drop i).take j →
      (u.drop i).take (j+1) = (v.drop i).take (j+1)) : u = v := by
  apply List.ext_getElem hl
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi hv
    by_cases hsmall : i < k
    · have ea : i < (u.take k).length := by simp; omega
      have eb : i < (v.take k).length := by simp; omega
      have he : (u.take k)[i] = (v.take k)[i] := by grind
      simpa using he
    by_cases hlarge : u.length - k ≤ i
    · let z := u.length - k
      have hz : z ≤ i := hlarge
      have ea : i-z < (u.drop z).length := by rw [length_drop]; omega
      have eb : i-z < (v.drop z).length := by rw [length_drop]; omega
      rw [← hl] at hs
      have he : (u.drop z)[i-z] = (v.drop z)[i-z] := by grind
      simpa [Nat.add_sub_of_le hz] using he
    have hstep : (u.drop (i-j)).take j = (v.drop (i-j)).take j := by
      apply List.ext_getElem (by simp only [length_take, length_drop, hl])
      intro t ht ht'
      simp only [length_take, length_drop] at ht ht'
      simp only [getElem_take, getElem_drop]
      apply ih _ (by omega)
    have hnext := hn (i-j) (by omega) hstep
    have ea : j < ((u.drop (i-j)).take (j+1)).length := by
      simp only [length_take, length_drop]; omega
    have eb : j < ((v.drop (i-j)).take (j+1)).length := by
      simp only [length_take, length_drop]; omega
    have he : ((u.drop (i-j)).take (j+1))[j] =
        ((v.drop (i-j)).take (j+1))[j] := by grind
    simpa [Nat.sub_add_cancel (show j ≤ i by omega)] using he

/- Two end segments and the length then determine every word. -/
private lemma factorial_gap (P : List α → Prop)
    (hf : ∀ w, P w → ∀ i k, P ((w.drop i).take k))
    (h : ∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, C * (language P n).card < n^2) :
    ∃ C : ℕ, ∀ n, (language P n).card ≤ C * (n+1) := by
  classical
  let F (k : ℕ) := (language P k).filter fun w => w.length = k
  have hk : ∃ k, (F k).card < k := by
    by_contra! hall
    obtain ⟨N,hN⟩ := h 4
    let n := N+1
    have hbound := hN (2*n) (by unfold n; omega)
    have hc : (language P (2*n)).card = ∑ i ∈ Finset.range (2*n+1), (F i).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := List.length) (t := Finset.range (2*n+1))
        (s := language P (2*n)) (by
          intro w hw
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le (mem_language.mp hw).2))]
      refine sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      congr 1
      ext w
      simp only [F, Finset.mem_filter, mem_language]
      grind
    have l : ∑ i ∈ Finset.range (2*n+1), i ≤ (language P (2*n)).card := by
      rw [hc]; exact Finset.sum_le_sum fun i _ => hall i
    rw [Finset.sum_range_id] at l
    have hh : 2*n*n ≤ (language P (2*n)).card := by
      apply le_trans _ l
      apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
      rw [Nat.add_sub_cancel]
      nlinarith
    nlinarith
  obtain ⟨k,hk⟩ := hk
  obtain ⟨j,hj,H⟩ := find_deterministic (F k) k hk
  let T := (List.finite_length_le α k).toFinset
  refine ⟨T.card * T.card, fun n => ?_⟩
  let code (w : List α) := ((w.take k, w.drop (w.length - k)), w.length)
  have hmap : Set.MapsTo code ↑(language P n) ↑((T ×ˢ T) ×ˢ Finset.range (n+1)) := by
    intro w hw
    have hw' := (mem_language.mp hw).2
    simp only [code, mem_coe, Finset.mem_product, T, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
      length_take, length_drop, Finset.mem_range]
    omega
  have hinj : Set.InjOn code ↑(language P n) := by
    intro u hu v hv huv
    simp only [code, Prod.mk.injEq] at huv
    apply recover_words hj huv.2 huv.1.1 huv.1.2
    intro i hi heq
    have hw (w : List α) (hw : w ∈ language P n) (hwi : i+k ≤ w.length) :
        (w.drop i).take k ∈ F k := by
      simp only [F, Finset.mem_filter, mem_language, length_take, length_drop]
      exact ⟨⟨hf w (mem_language.mp hw).1 i k, by omega⟩, by omega⟩
    have he := H _ (hw _ hu hi) _ (hw _ hv (by omega))
    simpa only [take_take, Nat.min_eq_left hj.le, Nat.min_eq_left hj] using
      he (by simpa [take_take, Nat.min_eq_left hj.le] using heq)
  simpa using Finset.card_le_card_of_injOn code hmap hinj

section Algebra
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {b : ℕ}

private abbrev Earlier (u v : List (Fin b)) := List.Shortlex (· < ·) u v

private lemma snoc_lex {u v : List (Fin b)} (h : List.Lex (· < ·) u v)
    (e : u.length = v.length) (t : List (Fin b)) : List.Lex (· < ·) (u ++ t) (v ++ t) := by
  induction h with
  | nil => simp at e
  | rel h => exact .rel h
  | cons _ ih => exact .cons (ih (by simpa using e))

private lemma earlier_context {u v : List (Fin b)} (h : Earlier u v) (p t : List (Fin b)) :
    Earlier (p ++ u ++ t) (p ++ v ++ t) := by
  rw [List.append_assoc, List.append_assoc]
  apply List.Shortlex.append_left
  rcases List.shortlex_def.mp h with h | ⟨e,h⟩
  · exact List.Shortlex.of_length_lt (by simp only [length_append]; omega)
  · exact List.Shortlex.of_lex (by simp [e]) (snoc_lex h e t)

variable (K) (v : List (Fin b) → V) in
private def kept (w : List (Fin b)) :=
  v w ∉ Submodule.span K (v '' {u | Earlier u w})

variable (K) (v : List (Fin b) → V) in
private def wordSpace (n : ℕ) := Submodule.span K (v '' {w | w.length ≤ n})

variable (K) (v : List (Fin b) → V)

private lemma kept_factors
    (hc : ∀ p t, ∃ L : V →ₗ[K] V, ∀ w, L (v w) = v (p ++ w ++ t))
    (w) (hw : kept K v w) (i k : ℕ) : kept K v ((w.drop i).take k) := by
  let p := w.take i
  let s := (w.drop i).take k
  let t := (w.drop i).drop k
  have hw' : p ++ s ++ t = w := by simp [p,s,t, List.append_assoc]
  obtain ⟨L,hL⟩ := hc p t
  intro h
  have hm : L (v s) ∈ Submodule.map L (Submodule.span K (v '' {u | Earlier u s})) :=
    Submodule.mem_map_of_mem h
  rw [hL, hw', Submodule.map_span, Set.image_image] at hm
  apply hw
  refine Submodule.span_mono ?_ hm
  rintro _ ⟨u, hu, rfl⟩
  refine ⟨p ++ u ++ t, ?_, (hL u).symm⟩
  change Earlier (p ++ u ++ t) w
  simpa only [hw'] using earlier_context (show Earlier u s from hu) p t

private lemma kept_lower (S : Finset (List (Fin b))) (hS : ∀ w ∈ S, kept K v w) :
    S.card ≤ finrank K (Submodule.span K (v '' (S : Set (List (Fin b))))) := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hs
    · simp
    obtain ⟨w,hw,hmax⟩ := S.exists_max_image (fun u => toLex (u.length,u)) hs
    have prev : (↑(S.erase w) : Set (List (Fin b))) ⊆ {u | Earlier u w} := by
      intro u hu
      obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hu
      have hl := lt_of_le_of_ne (hmax u hmem) (by
        intro hh
        exact hne (congrArg (fun x => (ofLex x).2) hh))
      exact List.shortlex_def.mpr ((Prod.Lex.lt_iff.mp hl).imp_right fun hx =>
        ⟨hx.1, (List.lt_iff_lex_lt u w).mp hx.2⟩)
    have := FiniteDimensional.span_of_finite K (S.finite_toSet.image v)
    have lt : Submodule.span K (v '' (↑(S.erase w) : Set (List (Fin b)))) <
        Submodule.span K (v '' (S : Set (List (Fin b)))) := by
      refine lt_of_le_not_ge (span_mono (Set.image_mono (Finset.erase_subset _ _))) ?_
      intro he
      exact hS w hw (span_mono (Set.image_mono prev) (he (subset_span ⟨w,hw,rfl⟩)))
    have h1 := ih (S.erase w) (erase_ssubset hw) (fun u hu => hS u (Finset.mem_erase.mp hu).2)
    have h2 := Submodule.finrank_lt_finrank_of_lt lt
    have h3 := Finset.card_erase_add_one hw
    omega

private lemma word_dimension (n : ℕ) :
    finrank K (wordSpace K v n) = (language (kept K v) n).card := by
  classical
  let S := language (kept K v) n
  let U := Submodule.span K (v '' (S : Set (List (Fin b))))
  have hspace : wordSpace K v n = U := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨w,hw,rfl⟩
      change w.length ≤ n at hw
      change v w ∈ U
      induction w using (List.Shortlex.wf (show WellFounded ((· < ·) : Fin b → Fin b → Prop)
        from wellFounded_lt)).induction with
      | h w ih =>
        by_cases h : kept K v w
        · exact subset_span ⟨w,mem_language.mpr ⟨h,hw⟩, rfl⟩
        unfold kept at h
        refine (Submodule.span_le.mpr ?_ : Submodule.span K (v '' {u | Earlier u w}) ≤ U)
          (not_not.mp h)
        rintro _ ⟨u,hu,rfl⟩
        refine ih u hu ?_
        rcases List.shortlex_def.mp hu with l | ⟨l,_⟩ <;> omega
    · apply span_mono
      exact Set.image_mono (fun _ h => (mem_language.mp h).2)
  rw [hspace]
  apply le_antisymm
  · have hcard := finrank_span_finset_le_card (R := K) (S.image v)
    rw [Finset.coe_image] at hcard
    exact le_trans hcard Finset.card_image_le
  · exact kept_lower K v S (fun _ hw => (mem_language.mp hw).1)

private theorem word_gap
    (hc : ∀ p t, ∃ L : V →ₗ[K] V, ∀ w, L (v w) = v (p ++ w ++ t))
    (h : ∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, C * finrank K (wordSpace K v n) < n^2) :
    ∃ C : ℕ, ∀ n, finrank K (wordSpace K v n) ≤ C * (n+1) := by
  simp only [word_dimension] at h ⊢
  exact factorial_gap (kept K v) (kept_factors K v hc) h

end Algebra

end WordGap
end OperadGrowth
end

open Finset Module Submodule Equiv
noncomputable section
namespace OperadGrowth

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def Fits (n : ℕ) (σ : Perm ℕ) := ∀ a : ℕ, n ≤ a → σ a = a

private lemma Fits.mul {n : ℕ} {σ τ : Perm ℕ} (hs : Fits n σ) (ht : Fits n τ) :
    Fits n (σ * τ) := fun a ha => by rw [Perm.mul_apply, ht a ha, hs a ha]

private lemma swFits {i j n : ℕ} (hi : i < n) (hj : j < n) : Fits n (swap i j) :=
  fun _ _ => swap_apply_of_ne_of_ne (by omega) (by omega)

private lemma Fits.lt {n : ℕ} {σ : Perm ℕ} (hs : Fits n σ) {a} (ha : a < n) :
    σ a < n := by
  by_contra! h
  have h' := σ.injective (hs _ h)
  omega

private lemma Fits.inv {n : ℕ} {σ : Perm ℕ} (hs : Fits n σ) : Fits n σ⁻¹ :=
  fun a ha => σ.injective (by exact (σ.apply_symm_apply a).trans (hs a ha).symm)

structure Action (K V : Type*) [Field K] [AddCommGroup V] [Module K V] where
  space : ℕ → Submodule K V
  finite : ∀ n, Module.Finite K (space n)
  rho : Perm ℕ →* (V ≃ₗ[K] V)
  stable : ∀ {n σ x}, Fits n σ → x ∈ space n → rho σ x ∈ space n

namespace Action
variable (P : Action K V)

abbrev S (a b : ℕ) : V →ₗ[K] V := (P.rho (swap a b)).toLinearMap
private abbrev D (a b c : ℕ) : V →ₗ[K] V := P.S a b - P.S b c

private lemma mul_act (s t : Perm ℕ) (x : V) :
    P.rho (s*t) x = P.rho s (P.rho t x) := by rw [map_mul]; rfl

private lemma conjugate (s : Perm ℕ) (a b : ℕ) (v : V) :
    P.rho s (P.S a b v) = P.S (s a) (s b) (P.rho s v) := by
  change P.rho s (P.rho _ v) = P.rho _ (P.rho _ v)
  rw [← mul_act, ← mul_act, Equiv.mul_swap_eq_swap_mul]

private lemma S_twice (a b : ℕ) (v : V) : P.S a b (P.S a b v) = v := by
  change P.rho (swap a b) (P.rho (swap a b) v) = v
  rw [← mul_act, Equiv.swap_mul_self, map_one]
  rfl

private lemma S_mem {n a b : ℕ} {v : V} (ha : a < n) (hb : b < n)
    (hv : v ∈ P.space n) : P.S a b v ∈ P.space n :=
  P.stable (swFits ha hb) hv

private lemma D_mem {n a b c : ℕ} {v : V} (ha : a < n) (hb : b < n) (hc : c < n)
    (hv : v ∈ P.space n) : P.D a b c v ∈ P.space n :=
  (P.space n).sub_mem (P.S_mem ha hb hv) (P.S_mem hb hc hv)

private lemma S_comm {a b c d : ℕ} (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (v : V) :
    P.S a b (P.S c d v) = P.S c d (P.S a b v) := by
  have h := P.conjugate (swap a b) c d v
  rw [swap_apply_of_ne_of_ne hac.symm hbc.symm,
      swap_apply_of_ne_of_ne had.symm hbd.symm] at h
  exact h

private lemma S_braid {a b c : ℕ} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (v : V) :
    P.S a b (P.S b c (P.S a b v)) = P.S b c (P.S a b (P.S b c v)) := by
  have l := P.conjugate (swap a b) b c (P.S a b v)
  have r := P.conjugate (swap b c) a b (P.S b c v)
  rw [swap_apply_right, swap_apply_of_ne_of_ne hac.symm hbc.symm] at l
  rw [swap_apply_left, swap_apply_of_ne_of_ne hab hac] at r
  change P.S a b _ = P.S a c (P.S a b (P.S a b v)) at l
  change P.S b c _ = P.S a c (P.S b c (P.S b c v)) at r
  rw [l, r, S_twice, S_twice]

private lemma D_cube {a b c : ℕ} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (v : V) :
    P.D a b c (P.D a b c (P.D a b c v)) =
      P.D a b c v + P.D a b c v + P.D a b c v := by
  simp only [D, LinearMap.sub_apply, map_sub, S_twice, P.S_braid hab hbc hac]
  abel

private lemma S_D {a b c d e : ℕ} (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (v : V) :
    P.S a b (P.D c d e v) = P.D c d e (P.S a b v) := by
  unfold D
  rw [LinearMap.sub_apply, map_sub, P.S_comm hac had hbc hbd, P.S_comm had hae hbd hbe]
  rfl

private abbrev A : V →ₗ[K] V := P.D 0 1 2
private abbrev B : V →ₗ[K] V := P.D 3 4 5
private abbrev AB : V →ₗ[K] V := P.A.comp P.B

private lemma BA (v : V) : P.B (P.A v) = P.A (P.B v) := by
  change (P.S 3 4 - P.S 4 5) (P.D 0 1 2 v) =
    P.D 0 1 2 ((P.S 3 4 - P.S 4 5) v)
  change P.S 3 4 (P.A v) - P.S 4 5 (P.A v) = P.A (P.S 3 4 v - P.S 4 5 v)
  rw [map_sub]
  congr 1 <;> apply S_D <;> decide

private lemma AB_cubed (v : V) (hz : P.AB v + P.AB v = 0) :
    P.AB (P.AB (P.AB v)) = P.AB v := by
  change P.A (P.B (P.A (P.B (P.A (P.B v))))) = P.A (P.B v)
  simp only [BA]
  have h0 : P.B (P.B (P.B v)) = P.B v + P.B v + P.B v :=
    P.D_cube (by decide : 3 ≠ 4) (by decide : 4 ≠ 5) (by decide) _
  have h1 : P.A (P.A (P.A (P.B v))) = P.A (P.B v) + P.A (P.B v) + P.A (P.B v) :=
    P.D_cube (by decide : 0 ≠ 1) (by decide : 1 ≠ 2) (by decide) _
  change P.A (P.B v) + P.A (P.B v) = 0 at hz
  have h2 : P.A (P.B v + P.B v + P.B v) = P.A (P.B v) := by
    rw [map_add, map_add, hz, zero_add]
  rw [h0, h2, h1, hz, zero_add]

private lemma AB_mem {n : ℕ} (hn : 6 ≤ n) {v : V} (hv : v ∈ P.space n) :
    P.AB v ∈ P.space n :=
  P.D_mem (by omega) (by omega) (by omega) (P.D_mem (by omega) (by omega) (by omega) hv)

private lemma ext_comm {i j : ℕ} (hi : 6 ≤ i) (hj : 6 ≤ j) (v : V) :
    P.S i j (P.AB v) = P.AB (P.S i j v) := by
  change P.S i j (P.D 0 1 2 (P.D 3 4 5 v)) = P.D 0 1 2 (P.D 3 4 5 (P.S i j v))
  rw [P.S_D (by omega : i ≠ 0) (by omega : i ≠ 1) (by omega : i ≠ 2)
       (by omega) (by omega) (by omega)]
  congr 1
  apply S_D <;> omega

private abbrev U (j : ℕ) := P.S (6+2*j) (7+2*j)

private lemma U_comm {i j : ℕ} (hne : i ≠ j) (v : V) :
    P.U i (P.U j v) = P.U j (P.U i v) := by apply S_comm <;> omega

private lemma U_AB (i : ℕ) (v : V) : P.U i (P.AB v) = P.AB (P.U i v) :=
  P.ext_comm (by omega) (by omega) v

/- Choose eigenvectors for disjoint exterior swaps while keeping both
active differences nonzero. When plus and minus both fail, their common
image is killed by 2. The cubic identity for differences supplies the
replacement vector also in this characteristic. -/
private lemma simultaneous {n : ℕ} {x : V} (hx : x ∈ P.space n) (hbad : P.AB x ≠ 0)
    (m : ℕ) (hbound : 6+2*m ≤ n) :
    ∃ v ∈ P.space n, P.AB v ≠ 0 ∧ ∀ i < m, ∃ c : K, P.U i v = c • v := by
  induction m with
  | zero => exact ⟨x,hx,hbad,fun i hi => by omega⟩
  | succ m ih =>
    obtain ⟨v,hv,hn,hold⟩ := ih (by omega)
    have hm : P.U m v ∈ P.space n := P.S_mem (by omega) (by omega) hv
    have ht : P.U m (P.U m v) = v := P.S_twice _ _ _
    by_cases hp : P.AB (v + P.U m v) = 0
    · by_cases hq : P.AB (v - P.U m v) = 0
      · have ht' : P.U m (P.AB v) = P.AB v := by
          rw [P.U_AB]; exact (sub_eq_zero.mp (by rwa [map_sub] at hq)).symm
        have hz : P.AB v + P.AB v = 0 := by rw [map_add, ← P.U_AB, ht'] at hp; exact hp
        have hab : P.AB (P.AB v) ≠ 0 := by
          intro ha
          have h := P.AB_cubed v hz
          rw [ha, map_zero] at h
          exact hn h.symm
        refine ⟨P.AB v, P.AB_mem (by omega) hv, hab, fun i hi => ?_⟩
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hlt
        · exact ⟨1, by rw [ht', one_smul]⟩
        obtain ⟨c,hc⟩ := hold i hlt
        exact ⟨c, by rw [P.U_AB, hc, map_smul]⟩
      refine ⟨_, (P.space n).sub_mem hv hm, hq, fun i hi => ?_⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hlt
      · exact ⟨-1, by rw [map_sub, ht, neg_one_smul, neg_sub]⟩
      obtain ⟨c,hc⟩ := hold i hlt
      exact ⟨c, by rw [map_sub, P.U_comm hlt.ne, hc, map_smul, smul_sub]⟩
    refine ⟨_, (P.space n).add_mem hv hm, hp, fun i hi => ?_⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hlt
    · exact ⟨1, by rw [map_add, ht, one_smul, add_comm]⟩
    obtain ⟨c,hc⟩ := hold i hlt
    exact ⟨c, by rw [map_add, P.U_comm hlt.ne, hc, map_smul, smul_add]⟩

private abbrev M (a b : ℕ) (c : K) : V →ₗ[K] V := P.S a b - c • LinearMap.id

private lemma pick {i : ℕ} (c : K) {v : V} (h : P.D i (i+1) (i+2) v ≠ 0) :
    ∃ a, i ≤ a ∧ a ≤ i+1 ∧ P.M a (a+1) c v ≠ 0 := by
  by_cases h0 : P.M i (i+1) c v = 0
  · refine ⟨i+1, by omega, le_rfl, fun h1 => h ?_⟩
    exact sub_eq_zero.mpr ((sub_eq_zero.mp h0).trans (sub_eq_zero.mp h1).symm)
  exact ⟨i, le_rfl, by omega, h0⟩

private lemma pick_both (c d : K) {v : V} (h : P.AB v ≠ 0) :
    ∃ a ≤ 1, ∃ b, 3 ≤ b ∧ b ≤ 4 ∧ P.M a (a+1) c (P.M b (b+1) d v) ≠ 0 := by
  have hb : P.B (P.A v) ≠ 0 := by rw [BA]; exact h
  obtain ⟨b,hb0,hb1,hb2⟩ := P.pick (i := 3) d hb
  have hd : P.A (P.M b (b+1) d v) ≠ 0 := by
    change P.A (P.S b (b+1) v - d • v) ≠ 0
    change P.S b (b+1) (P.D 0 1 2 v) - d • P.A v ≠ 0 at hb2
    rw [P.S_D (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)] at hb2
    rw [map_sub, map_smul]
    exact hb2
  obtain ⟨a,_,ha,hne⟩ := P.pick (i := 0) c hd
  exact ⟨a,ha,b,hb0,hb1,hne⟩

private def move (a i : ℕ) : Perm ℕ := (swap a (6+2*i)) * (swap (a+1) (7+2*i))

private lemma move_fits {a i n : ℕ} (ha : a ≤ 4) (hi : 7+2*i < n) : Fits n (move a i) :=
  (swFits (by omega) (by omega)).mul (swFits (by omega) (by omega))

private lemma move_self {a i : ℕ} (ha : a ≤ 4) :
    move a i a = 6+2*i ∧ move a i (a+1) = 7+2*i := by
  simp only [move, Perm.mul_apply, swap_apply_def]
  split_ifs <;> omega

private lemma move_fix {a i j : ℕ} (ha : a ≤ 4) (hj : j ≠ i) :
    move a i (6+2*j) = 6+2*j ∧ move a i (7+2*j) = 7+2*j := by
  simp only [move, Perm.mul_apply, swap_apply_def]
  split_ifs <;> omega

private lemma move_small {a i k : ℕ} (hk : k ≤ 5) (hka : k ≠ a) (hka' : k ≠ a+1) :
    move a i k = k := by
  simp only [move, Perm.mul_apply, swap_apply_def]
  split_ifs <;> omega

private lemma M_perm (s : Perm ℕ) (a b : ℕ) (c : K) (v : V) :
    P.M (s a) (s b) c (P.rho s v) = P.rho s (P.M a b c v) := by
  change P.S _ _ _ - c • P.rho s v = P.rho s (P.S a b v - c • v)
  rw [map_sub, map_smul, P.conjugate]

private lemma independent_tests {ι : Type*} [Fintype ι] {W : Submodule K V}
    [Module.Finite K W] (T : ι → V →ₗ[K] V)
    (ht : ∀ i, ∃ v ∈ W, T i v ≠ 0 ∧ ∀ j, j ≠ i → T j v = 0) :
    Fintype.card ι ≤ finrank K W := by
  classical
  choose x hx hx' hz using ht
  have hlin : LinearIndependent K x := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg i
    have hzero := congrArg (T i) hg
    rw [map_sum, map_zero, sum_eq_single i, map_smul] at hzero
    · exact (smul_eq_zero.mp hzero).resolve_right (hx' i)
    · intro b _ hbi
      rw [map_smul, hz b i (Ne.symm hbi), smul_zero]
    · simp
  rw [← finrank_span_eq_card hlin]
  apply Submodule.finrank_mono
  exact Submodule.span_le.mpr (Set.range_subset_iff.mpr hx)

private abbrev test (i : ℕ) (c : K) := P.M (6+2*i) (7+2*i) c

private lemma tests_comm {i j : ℕ} (h : i ≠ j) (c d : K) (v : V) :
    P.test i c (P.test j d v) = P.test j d (P.test i c v) := by
  change P.U i (P.U j v - d • v) - c • (P.U j v - d • v) =
         P.U j (P.U i v - c • v) - d • (P.U i v - c • v)
  simp only [map_sub, map_smul, smul_sub, P.U_comm h, smul_comm c d]
  abel

private lemma transport {n i j : ℕ} (hi : 7+2*i < n) (hj : 7+2*j < n) (hne : i ≠ j)
    (c : ℕ → K) {v : V} (hv : v ∈ P.space n) (hbad : P.AB v ≠ 0) :
    ∃ w ∈ P.space n, P.test i (c i) (P.test j (c j) w) ≠ 0 ∧
      ∀ k, k ≠ i → k ≠ j → P.U k v = c k • v → P.test k (c k) w = 0 := by
  obtain ⟨a,ha,b,hb,hb',h⟩ := P.pick_both (c i) (c j) hbad
  let s := move a i * move b j
  have hfit : Fits n s := (move_fits (by omega : a ≤ 4) hi).mul (move_fits hb' hj)
  refine ⟨_, P.stable hfit hv, ?_, ?_⟩
  · have ha1 : a ≤ 4 := by omega
    have hsa : s a = 6+2*i := by
      rw [show s = _ * _ from rfl, Perm.mul_apply, move_small (a := b) (by omega) (by omega) (by omega),
        (move_self ha1).1]
    have hsa' : s (a+1) = 7+2*i := by
      simp only [s, Perm.mul_apply]
      rw [move_small (a := b) (by omega) (by omega) (by omega), (move_self ha1).2]
    have hsb : s b = 6+2*j := by
      simp only [s, Perm.mul_apply]
      rw [(move_self hb').1, (move_fix ha1 hne.symm).1]
    have hsb' : s (b+1) = 7+2*j := by
      simp only [s, Perm.mul_apply]
      rw [(move_self hb').2, (move_fix ha1 hne.symm).2]
    have hz := (P.rho s).map_ne_zero_iff.mpr h
    rw [← P.M_perm, ← P.M_perm, hsa, hsa', hsb, hsb'] at hz
    exact hz
  · intro k hki hkj he
    have hk0 : s (6+2*k) = 6+2*k := by
      simp only [s, Perm.mul_apply, (move_fix hb' hkj).1, (move_fix (by omega : a ≤ 4) hki).1]
    have hk1 : s (7+2*k) = 7+2*k := by
      simp only [s, Perm.mul_apply, (move_fix hb' hkj).2, (move_fix (by omega : a ≤ 4) hki).2]
    have h0 : P.M (6+2*k) (7+2*k) (c k) v = 0 := sub_eq_zero.mpr he
    have hh := P.M_perm s (6+2*k) (7+2*k) (c k) v
    rw [hk0, hk1, h0, map_zero] at hh
    exact hh

/- For every pair of exterior slots, transport the two active differences
to that pair. All the other coordinate tests annihilate this witness. -/
private lemma blocks {n r : ℕ} (hr : 6+4*r ≤ n) {x : V} (hx : x ∈ P.space n)
    (hbad : P.AB x ≠ 0) : r*r ≤ finrank K (P.space n) := by
  classical
  obtain ⟨v,hv,hd,he⟩ := P.simultaneous hx hbad (2*r) (by omega)
  choose! c hc using he
  let T (p : Fin r × Fin r) :=
    (P.test p.1 (c p.1)).comp (P.test (r+p.2.val) (c (r+p.2.val)))
  have := P.finite n
  rw [← Fintype.card_fin r, ← Fintype.card_prod]
  apply independent_tests T
  rintro ⟨i,j⟩
  obtain ⟨w,hw,hne,hz⟩ := P.transport (i := i) (j := r+j.val)
    (by omega) (by omega) (by omega) c hv hd
  refine ⟨w,hw,hne,?_⟩
  rintro ⟨a,b⟩ hneq
  change P.test a.val _ (P.test (r+b.val) _ w) = 0
  by_cases h : b = j
  · subst b
    have ha : a ≠ i := fun e => hneq (by rw [e])
    rw [P.tests_comm (by omega), hz a.val (by omega) (by omega) (hc a.val (by omega)), map_zero]
  · rw [hz (r+b.val) (by omega) (by omega) (hc _ (by omega)), map_zero]

private lemma relabel {n : ℕ} {ι : Type*} [Finite ι] (f g : ι → ℕ)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hfn : ∀ i, f i < n) (hgn : ∀ i, g i < n) :
    ∃ s : Perm ℕ, Fits n s ∧ ∀ i, s (f i) = g i := by
  let f' (i : ι) : {x : ℕ // x < n} := ⟨f i,hfn i⟩
  let g' (i : ι) : {x : ℕ // x < n} := ⟨g i,hgn i⟩
  obtain ⟨s,hs⟩ := Perm.exists_extending_pair f' g'
    (fun _ _ h => hf (congrArg Subtype.val h)) (fun _ _ h => hg (congrArg Subtype.val h))
  refine ⟨Perm.ofSubtype s, fun a ha => Perm.ofSubtype_apply_of_not_mem s (not_lt.mpr ha), ?_⟩
  intro i
  rw [Perm.ofSubtype_apply_of_mem s (hfn i)]
  exact congrArg Subtype.val (hs i)

private lemma D_rho (s : Perm ℕ) (a b c : ℕ) (v : V) :
    P.rho s (P.D a b c v) = P.D (s a) (s b) (s c) (P.rho s v) := by
  change P.rho s (P.S _ _ v - P.S _ _ v) = P.S _ _ _ - P.S _ _ _
  rw [map_sub, conjugate, conjugate]

private def Large (n : ℕ) : Prop :=
  ∃ v ∈ P.space n, ∃ f : Fin 6 → ℕ, Function.Injective f ∧ (∀ i, f i < n) ∧
    P.D (f 0) (f 1) (f 2) (P.D (f 3) (f 4) (f 5) v) ≠ 0

private lemma large_bound {n r : ℕ} (hr : 6+4*r ≤ n) (h : P.Large n) :
    r*r ≤ finrank K (P.space n) := by
  obtain ⟨v,hv,f,hi,hfn,hne⟩ := h
  obtain ⟨s,hs,hmap⟩ := relabel f (fun i => i.val) hi Fin.val_injective hfn (fun i => by omega)
  have ht := (P.rho s).map_ne_zero_iff.mpr hne
  rw [D_rho, D_rho, hmap, hmap, hmap, hmap, hmap, hmap] at ht
  exact P.blocks hr (P.stable hs hv) ht

end Action

/-- Slots are zero based. The zeroth leaf of a graft inherits the slot,
    followed by all other new leaves at fresh indices. -/
def slot (m i j : ℕ) := if j = 0 then i else m+j-1

private lemma slot_lt {i j m n : ℕ} (hi : i < m) (hj : j < n) :
    slot m i j < m+n-1 := by unfold slot; split <;> omega

private lemma slot_inj {i m : ℕ} (hi : i < m) : Function.Injective (slot m i) := by
  intro j k h
  unfold slot at h
  split_ifs at h <;> omega

private lemma slot_miss {i j m : ℕ} (hj : j < m) (hne : j ≠ i) (a : ℕ) :
    j ≠ slot m i a := by unfold slot; split <;> omega

private lemma slot_partition {m n i j : ℕ} (hi : i < m) (hn : 0 < n)
    (hj : j < m+n-1) :
    (j < m ∧ j ≠ i) ∨ ∃ a < n, j = slot m i a := by
  by_cases h : j = i
  · exact Or.inr ⟨0,hn,by simp [h,slot]⟩
  by_cases h' : j < m
  · exact Or.inl ⟨h',h⟩
  exact Or.inr ⟨j-m+1, by omega, by unfold slot; split <;> omega⟩

/-- A linear model of the positive arities, in a common ambient space.
    Only the equivariance, associativity and grading laws used below are needed.
    The action is on names. Permutations fixing all labels from n onwards
    act on the n-th canonical component. -/
structure Symmetric (K V : Type*) [Field K] [AddCommGroup V] [Module K V]
    extends Action K V where
  comp : ℕ → V →ₗ[K] V →ₗ[K] V
  unit : V
  no_nullary : space 0 = ⊥
  connected : space 1 = K ∙ unit
  left_unit : ∀ {n x}, x ∈ space n → comp 0 unit x = x
  right_unit : ∀ {m x i}, x ∈ space m → i < m → comp i x unit = x
  independent : iSupIndep space
  grade : ∀ {m n x y i}, x ∈ space m → y ∈ space n → i < m →
    comp i x y ∈ space (m+n-1)
  outer : ∀ {m n x y i σ}, x ∈ space m → y ∈ space n → i < m → Fits m σ →
    comp (σ i) (rho σ x) y = rho σ (comp i x y)
  inner : ∀ {m n x y i a b}, x ∈ space m → y ∈ space n → i < m → a < n → b < n →
    comp i x (rho (swap a b) y) = rho (swap (slot m i a) (slot m i b)) (comp i x y)
  seq : ∀ {m n r x y z i j}, x ∈ space m → y ∈ space n → z ∈ space r → i < m → j < n →
    comp i x (comp j y z) = comp (slot m i j) (comp i x y) z
  par : ∀ {m n r x y z i j}, x ∈ space m → y ∈ space n → z ∈ space r →
    i < m → j < m → i ≠ j →
    ∃ s, Fits (m+n+r-2) s ∧ (∀ a < m, s a = a) ∧
      comp j (comp i x y) z = rho s (comp i (comp j x z) y)

namespace Symmetric

variable (P : Symmetric K V)

/-- The ordered chain-or-parallel criterion for primeness. -/
def Prime : Prop :=
  ∀ {m n x y}, x ∈ P.space m → y ∈ P.space n → x ≠ 0 → y ≠ 0 →
    ∃ r > 0, ∃ z ∈ P.space r,
      (∃ i < m, ∃ j < r, P.comp i x (P.comp j z y) ≠ 0) ∨
      (∃ i < r, ∃ j < r, i ≠ j ∧ P.comp j (P.comp i z x) y ≠ 0)

/-- Bounded generating arity. Equivalently, remove one terminal generator
    from each tree of arity greater than the bound. -/
def Generated (M : ℕ) : Prop :=
  2 ≤ M ∧ ∀ n > M, P.space n ≤ Submodule.span K
    {v | ∃ m ≥ 2, ∃ k ≥ 2, k ≤ M ∧ m+k-1 = n ∧
      ∃ x ∈ P.space m, ∃ y ∈ P.space k, ∃ i < m, ∃ s, Fits n s ∧
        v = P.rho s (P.comp i x y)}

private lemma par_zero {m n r i j x y z} (hx : x ∈ P.space m) (hy : y ∈ P.space n)
    (hz : z ∈ P.space r) (hi : i < m) (hj : j < m) (hne : i ≠ j) :
    P.comp j (P.comp i x y) z = 0 ↔ P.comp i (P.comp j x z) y = 0 := by
  obtain ⟨s,_,_,h⟩ := P.par hx hy hz hi hj hne
  rw [h, LinearEquiv.map_eq_zero_iff]

private lemma some_above (hp : P.Prime) {n b} (hn : 2 ≤ n) (hb : b ∈ P.space n)
    (hne : b ≠ 0) : ∃ m ≥ 2, ∃ a ∈ P.space m, ∃ i < m, P.comp i a b ≠ 0 := by
  obtain ⟨r,hr,z,hz,h|h⟩ := hp hb hb hne hne
  · obtain ⟨i,hi,j,hj,h⟩ := h
    rw [P.seq hb hz hb hi hj] at h
    exact ⟨_,by omega,_,P.grade hb hz hi,_,slot_lt hi hj,h⟩
  · obtain ⟨i,hi,j,hj,_,h⟩ := h
    exact ⟨_,by omega,_,P.grade hz hb hi,j,by omega,h⟩

private lemma reduce_above {M} (hg : P.Generated M) {n b} (hb : b ∈ P.space n)
    {m a i} (hm : 2 ≤ m) (ha : a ∈ P.space m) (hi : i < m)
    (hne : P.comp i a b ≠ 0) :
    ∃ k ≥ 2, k ≤ M ∧ ∃ x ∈ P.space k, ∃ j < k, P.comp j x b ≠ 0 := by
  induction m using Nat.strong_induction_on generalizing a i with
  | h m ih =>
    by_cases hsmall : m ≤ M
    · exact ⟨m,hm,hsmall,a,ha,i,hi,hne⟩
    by_contra hnone
    apply hne
    have hsp := hg.2 m (by omega) ha
    clear ha hne
    induction hsp using Submodule.span_induction with
    | zero => simp
    | add x y _ _ hx hy => simp only [map_add, LinearMap.add_apply, hx, hy, add_zero]
    | smul c x _ hx => simp only [map_smul, LinearMap.smul_apply, hx, smul_zero]
    | mem w hw =>
      obtain ⟨l,hl,k,hk,hk',e,x,hx,y,hy,j,hj,s,hs,rfl⟩ := hw
      subst m
      let d := s⁻¹ i
      have hd : d < l+k-1 := hs.inv.lt hi
      have he := P.outer (P.grade hx hy hj) hb hd hs
      have hsd : s d = i := s.apply_symm_apply _
      rw [hsd] at he
      rw [he, LinearEquiv.map_eq_zero_iff]
      rcases slot_partition hj (by omega : 0 < k) hd with ⟨hd',hne'⟩ | ⟨t,ht,ht'⟩
      · rw [P.par_zero hx hy hb hj hd' hne'.symm]
        have hzero : P.comp d x b = 0 := by
          by_contra h
          exact hnone (ih l (by omega) hl hx hd' h)
        rw [hzero, map_zero, LinearMap.zero_apply]
      · rw [ht', ← P.seq hx hy hb hj ht]
        have hzero : P.comp t y b = 0 := by
          by_contra h
          exact hnone ⟨k,hk,hk',y,hy,t,ht,h⟩
        rw [hzero, map_zero]

private lemma bounded_above {M} (hp : P.Prime) (hg : P.Generated M)
    {n b} (hn : 2 ≤ n) (hb : b ∈ P.space n) (hne : b ≠ 0) :
    ∃ m ≥ 2, m ≤ M ∧ ∃ a ∈ P.space m, ∃ i < m, P.comp i a b ≠ 0 := by
  obtain ⟨_,hm,_,ha,_,hi,h⟩ := P.some_above hp hn hb hne
  exact P.reduce_above hg hb hm ha hi h

private lemma inner_D {m n x y i a b c}
    (hx : x ∈ P.space m) (hy : y ∈ P.space n) (hi : i < m)
    (ha : a < n) (hb : b < n) (hc : c < n) :
    P.comp i x (P.D a b c y) =
      P.D (slot m i a) (slot m i b) (slot m i c) (P.comp i x y) := by
  change P.comp i x (P.rho (swap a b) y - P.rho (swap b c) y) = _
  rw [map_sub, P.inner hx hy hi ha hb, P.inner hx hy hi hb hc]
  rfl

/- Propagation never grafts into a leaf of the original witness. -/
private lemma propagate {M} (hp : P.Prime) (hg : P.Generated M)
    {n} (h : P.toAction.Large n) :
    ∃ t, n < t ∧ t ≤ n+M ∧ P.toAction.Large t := by
  obtain ⟨v,hv,f,hf,hn,hbad⟩ := h
  have hn' : 2 ≤ n := by
    have := hf.ne (by decide : (0:Fin 6) ≠ 1)
    have := hn 0
    have := hn 1
    omega
  have hh := P.toAction.D_mem (hn 3) (hn 4) (hn 5) hv
  have hhh := P.toAction.D_mem (hn 0) (hn 1) (hn 2) hh
  obtain ⟨m,hm,hm',x,hx,i,hi,hne⟩ := P.bounded_above hp hg hn' hhh hbad
  refine ⟨m+n-1,by omega,by omega,_,P.grade hx hv hi,
    slot m i ∘ f,(slot_inj hi).comp hf,fun j => slot_lt hi (hn j),?_⟩
  rw [P.inner_D hx hh hi (hn 0) (hn 1) (hn 2),
      P.inner_D hx hv hi (hn 3) (hn 4) (hn 5)] at hne
  exact hne

end Symmetric

def total (h : ℕ → ℕ) (n : ℕ) := ∑ i ∈ Finset.range n, h i
def Slow (d : ℕ) (h : ℕ → ℕ) : Prop :=
  ∀ c : ℕ, ∃ N : ℕ, ∀ n ≥ N, c * total h n < n^d

private lemma total_mono (h : ℕ → ℕ) : Monotone (total h) :=
  fun _ _ hab => Finset.sum_le_sum_of_subset (Finset.range_mono hab)

private lemma total_step (h : ℕ → ℕ) {i j k : ℕ} (hij : i ≤ j) (hjk : j < k) :
    total h i + h j ≤ total h k := by
  have h1 := total_mono h hij
  have h2 := total_mono h hjk
  change total h (j+1) ≤ total h k at h2
  unfold total at h2
  rw [Finset.sum_range_succ] at h2
  exact (Nat.add_le_add h1 (le_refl _)).trans h2

private lemma Slow.rescaled {d h} (hs : Slow d h) (c r : ℕ) (hr : 0 < r) :
    ∃ N : ℕ, ∀ n ≥ N, c * total h (r*n) < n^d := by
  obtain ⟨N,hn⟩ := hs (r^d*c)
  refine ⟨N, fun n hN => ?_⟩
  have hc := hn (r*n) (hN.trans (Nat.le_mul_of_pos_left n hr))
  rw [mul_pow, mul_assoc] at hc
  exact lt_of_mul_lt_mul_left' hc

private lemma recurrence {L : ℕ → Prop} {M a} (h0 : L a)
    (h : ∀ {n}, L n → ∃ t, n < t ∧ t ≤ n+M ∧ L t) :
    ∀ n ≥ a, ∃ t, n ≤ t ∧ t ≤ n+M ∧ L t := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact ⟨a,le_rfl,by omega,h0⟩
  | succ n _ ih =>
    obtain ⟨t,ht,hb,hL⟩ := ih
    by_cases he : t = n
    · subst t
      obtain ⟨u,hu,hu',hu''⟩ := h hL
      exact ⟨u,hu,by omega,hu''⟩
    exact ⟨t,by omega,by omega,hL⟩

private lemma many_terms {L : ℕ → Prop} {M a} (h0 : L a)
    (h : ∀ {n}, L n → ∃ t, n < t ∧ t ≤ n+M ∧ L t)
    {f : ℕ → ℕ} (r C : ℕ) (hr : a ≤ r)
    (hc : ∀ i ≥ r, L i → C ≤ f i) (k : ℕ) :
    k*C ≤ total f (r+k*(M+1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨t,ht,hb,hL⟩ := recurrence h0 h (r+k*(M+1)) (by omega)
    rw [Nat.succ_mul, Nat.succ_mul]
    exact (Nat.add_le_add ih (hc t (by omega) hL)).trans (total_step f ht (by omega))

def Action.dim (P : Action K V) (n : ℕ) := finrank K (P.space n)

namespace Symmetric
variable (P : Symmetric K V)

private lemma no_large {M} (hp : P.Prime) (hg : P.Generated M)
    (hs : Slow 3 P.toAction.dim) (a) : ¬ P.toAction.Large a := by
  intro hl
  obtain ⟨N,hN⟩ := hs.rescaled 1 (M+11) (by omega)
  let r := N+a+1
  have hb := many_terms hl (P.propagate hp hg) (f := P.toAction.dim)
    (6+4*r) (r*r) (by unfold r; omega) (fun i hi h => P.toAction.large_bound hi h) r
  have hu := hN r (by unfold r; omega)
  have hm : 6+4*r+r*(M+1) ≤ (M+11)*r := by
    have : 0 < r := by unfold r; omega
    nlinarith
  rw [one_mul, pow_succ, sq, mul_assoc] at hu
  exact hu.not_ge (hb.trans (total_mono _ hm))

private def Diff (n : ℕ) (y : V) : Prop :=
  ∃ a < n, ∃ b < n, ∃ c < n, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    ∃ x ∈ P.space n, y = P.D a b c x

private lemma diff_mem {n y} (h : P.Diff n y) : y ∈ P.space n := by
  obtain ⟨_,ha,_,hb,_,hc,_,_,_,_,hx,rfl⟩ := h
  exact P.toAction.D_mem ha hb hc hx

private lemma diff_lift {m n i x y} (hx : x ∈ P.space m) (hi : i < m)
    (hy : P.Diff n y) : P.Diff (m+n-1) (P.comp i x y) := by
  obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc,v,hv,rfl⟩ := hy
  exact ⟨_,slot_lt hi ha,_,slot_lt hi hb,_,slot_lt hi hc,
    (slot_inj hi).ne hab, (slot_inj hi).ne hac, (slot_inj hi).ne hbc,
    _, P.grade hx hv hi, P.inner_D hx hv hi ha hb hc⟩

private lemma diff_perm {n y σ} (h : P.Diff n y) (hs : Fits n σ) :
    P.Diff n (P.rho σ y) := by
  obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc,v,hv,rfl⟩ := h
  exact ⟨_,hs.lt ha,_,hs.lt hb,_,hs.lt hc,σ.injective.ne hab,σ.injective.ne hac,
    σ.injective.ne hbc, _, P.toAction.stable hs hv, P.toAction.D_rho σ a b c v⟩

private lemma double {n a b c d e f : ℕ} {v : V} (hdbl : ¬ P.toAction.Large n)
    (hv : v ∈ P.space n)
    (ha : a < n) (hb : b < n) (hc : c < n) (hd : d < n) (he : e < n) (hf : f < n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hde : d ≠ e) (hdf : d ≠ f) (hef : e ≠ f)
    (had : a ≠ d) (hae : a ≠ e) (haf : a ≠ f)
    (hbd : b ≠ d) (hbe : b ≠ e) (hbf : b ≠ f)
    (hcd : c ≠ d) (hce : c ≠ e) (hcf : c ≠ f) :
    P.D a b c (P.D d e f v) = 0 := by
  by_contra h
  apply hdbl
  refine ⟨v,hv,![a,b,c,d,e,f],?_,?_,h⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp <;> omega
  · intro i
    fin_cases i <;> simp <;> omega

private def Thin := ∀ n, ¬ P.toAction.Large n

private lemma outer_fixed {m n x y i a b} (hx : x ∈ P.space m) (hy : y ∈ P.space n)
    (hi : i < m) (ha : a < m) (hb : b < m) (hia : i ≠ a) (hib : i ≠ b) :
    P.comp i (P.S a b x) y = P.S a b (P.comp i x y) := by
  have h := P.outer hx hy hi (swFits ha hb)
  rw [swap_apply_of_ne_of_ne hia hib] at h
  exact h

private lemma exterior {m n x y i a b c} (hdbl : P.Thin)
    (hx : x ∈ P.space m) (dy : P.Diff n y)
    (hi : i < m) (ha : a < m) (hb : b < m) (hc : c < m)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hia : i ≠ a) (hib : i ≠ b) (hic : i ≠ c) :
    P.comp i (P.D a b c x) y = 0 := by
  have hy := P.diff_mem dy
  change P.comp i (P.S a b x - P.S b c x) y = 0
  rw [map_sub, LinearMap.sub_apply, P.outer_fixed hx hy hi ha hb hia hib,
      P.outer_fixed hx hy hi hb hc hib hic]
  change P.D a b c (P.comp i x y) = 0
  obtain ⟨d,hd,e,he,f,hf,hde,hdf,hef,v,hv,rfl⟩ := dy
  rw [P.inner_D hx hv hi hd he hf]
  exact P.double (hdbl _) (P.grade hx hv hi) (by omega) (by omega) (by omega)
    (slot_lt hi hd) (slot_lt hi he) (slot_lt hi hf) hab hac hbc
    ((slot_inj hi).ne hde) ((slot_inj hi).ne hdf) ((slot_inj hi).ne hef)
    (slot_miss ha hia.symm _) (slot_miss ha hia.symm _) (slot_miss ha hia.symm _)
    (slot_miss hb hib.symm _) (slot_miss hb hib.symm _) (slot_miss hb hib.symm _)
    (slot_miss hc hic.symm _) (slot_miss hc hic.symm _) (slot_miss hc hic.symm _)

private lemma parallel_diff {m n r x y z i j} (hdbl : P.Thin)
    (hx : x ∈ P.space m) (dy : P.Diff n y) (dz : P.Diff r z)
    (hi : i < m) (hj : j < m) (hne : i ≠ j) :
    P.comp j (P.comp i x y) z = 0 := by
  obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc,v,hv,rfl⟩ := dy
  rw [P.inner_D hx hv hi ha hb hc]
  exact P.exterior hdbl (P.grade hx hv hi) dz (by omega) (slot_lt hi ha)
    (slot_lt hi hb) (slot_lt hi hc) ((slot_inj hi).ne hab)
    ((slot_inj hi).ne hac) ((slot_inj hi).ne hbc)
    (slot_miss hj hne.symm _) (slot_miss hj hne.symm _) (slot_miss hj hne.symm _)

/- The testing family consists of high-arity three-cycle differences.
The difference of two overlapping transpositions is a translated
three-cycle difference. The family is closed under grafting above it. -/
private structure Test where
  n : ℕ
  hi : 5 ≤ n
  v : V
  diff : P.Diff n v

private lemma test_mem (y : P.Test) : y.v ∈ P.space y.n := P.diff_mem y.diff

private def probe (i : ℕ) : V →ₗ[K] (P.Test → V) :=
  LinearMap.pi fun y => (P.comp i).flip y.v

private def marked (m : ℕ) := (P.space m).map (P.probe 0)
private def mdim (m : ℕ) := finrank K (P.marked m)
private def dead (i : ℕ) (x : V) := P.probe i x = 0

private lemma dead_iff {i x} : P.dead i x ↔ ∀ y : P.Test, P.comp i x y.v = 0 :=
  ⟨fun h y => congrFun h y, fun h => funext h⟩

private lemma dead_D {m x a b c i} (hdbl : P.Thin) (hx : x ∈ P.space m)
    (ha : a < m) (hb : b < m) (hc : c < m) (hi : i < m)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hia : i ≠ a) (hib : i ≠ b) (hic : i ≠ c) : P.dead i (P.D a b c x) :=
  P.dead_iff.mpr fun y => P.exterior hdbl hx y.diff hi ha hb hc hab hac hbc hia hib hic

private lemma dead_perm {m x i s} (hx : x ∈ P.space m) (hi : i < m) (hs : Fits m s) :
    P.dead (s i) (P.rho s x) ↔ P.dead i x := by
  rw [dead_iff,dead_iff]
  apply forall_congr'
  intro y
  rw [P.outer hx (P.test_mem y) hi hs, LinearEquiv.map_eq_zero_iff]

private lemma dead_side {m n i j x g} (hx : x ∈ P.space m) (hg : g ∈ P.space n)
    (hi : i < m) (hj : j < m) (hne : i ≠ j) (hd : P.dead i x) :
    P.dead i (P.comp j x g) := by
  rw [dead_iff]
  intro y
  rw [P.par_zero hx hg (P.test_mem y) hj hi hne.symm, P.dead_iff.mp hd y, map_zero,
    LinearMap.zero_apply]

private lemma dead_below {m n i j x g} (hx : x ∈ P.space m) (hg : g ∈ P.space n)
    (hi : i < m) (hj : j < n) (hd : P.dead i x) :
    P.dead (slot m i j) (P.comp i x g) := by
  rw [dead_iff]
  intro y
  rw [← P.seq hx hg (P.test_mem y) hi hj]
  have h := y.hi
  exact P.dead_iff.mp hd ⟨n+y.n-1, by omega, _, P.diff_lift hg hj y.diff⟩

private lemma dead_above {m n i j x g} (hx : x ∈ P.space m) (hg : g ∈ P.space n)
    (hi : i < m) (hj : j < n) (hd : P.dead j g) :
    P.dead (slot m i j) (P.comp i x g) := by
  rw [dead_iff]
  intro y
  rw [← P.seq hx hg (P.test_mem y) hi hj, P.dead_iff.mp hd y, map_zero]

private lemma probe_sub {i x y} : P.probe i x = P.probe i y ↔ P.dead i (x-y) := by
  rw [dead, map_sub, sub_eq_zero]

private lemma exterior_move {m n r i j k x y z}
    (ht : P.Thin) (hm : 4 ≤ m) (hx : x ∈ P.space m) (dy : P.Diff n y)
    (hz : z ∈ P.space r) (hi : i < m) (hj : j < m) (hk : k < m)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (h : P.comp j (P.comp i x y) z = 0) : P.comp k (P.comp i x y) z = 0 := by
  have hy := P.diff_mem dy
  have hn : 0 < n := by obtain ⟨_,ht',_⟩ := dy; omega
  obtain ⟨t,hmt,hti,htj,htk⟩ : ∃ t < m, t ≠ i ∧ t ≠ j ∧ t ≠ k := by
    by_cases h0 : 0 ≠ i ∧ 0 ≠ j ∧ 0 ≠ k
    · exact ⟨0,by omega,h0⟩
    by_cases h1 : 1 ≠ i ∧ 1 ≠ j ∧ 1 ≠ k
    · exact ⟨1,by omega,h1⟩
    by_cases h2 : 2 ≠ i ∧ 2 ≠ j ∧ 2 ≠ k
    · exact ⟨2,by omega,h2⟩
    exact ⟨3,by omega,by omega,by omega,by omega⟩
  have eq := P.exterior ht hx dy hi hk hj hmt hjk.symm htk.symm htj.symm hik hij hti.symm
  change P.comp i (P.S k j x - P.S j t x) y = 0 at eq
  rw [map_sub, LinearMap.sub_apply, P.outer_fixed hx hy hi hk hj hik hij,
    P.outer_fixed hx hy hi hj hmt hij hti.symm, sub_eq_zero] at eq
  have hxy := P.grade hx hy hi
  have aux := P.outer hxy hz (show j < m+n-1 by omega)
    (swFits (show k < m+n-1 by omega) (show j < m+n-1 by omega))
  rw [swap_apply_right, h, map_zero] at aux
  change P.comp k (P.S k j (P.comp i x y)) z = 0 at aux
  rw [eq, P.outer_fixed hxy hz (by omega) (by omega) (by omega) hjk.symm htk.symm] at aux
  exact (P.rho (swap j t)).map_eq_zero_iff.mp aux

private def Side (g : V) :=
  ∃ m, ∃ u ∈ P.space m, ∃ v : P.Test, ∃ a < m, ∃ b < m, a ≠ b ∧
    P.comp b (P.comp a u v.v) g ≠ 0

/- Moving one spare attachment between the two marked factors in a
prime composition rules out a nonzero kernel on the tested quotient. -/
private lemma regular_side (hp : P.Prime) (ht : P.Thin) {m n x g i j}
    (hm : 5 ≤ m) (hx : x ∈ P.space m) (hg : g ∈ P.space n)
    (_hn : 2 ≤ n) (hi : i < m) (hj : j < m) (hij : i ≠ j)
    (hs : P.Side g) (hd : P.dead i (P.comp j x g)) : P.dead i x := by
  rw [dead_iff]
  intro y
  by_contra hb
  obtain ⟨l,u,hu,v,a,ha,b,hb',hab,ha'⟩ := hs
  have hy := P.test_mem y
  have hv := P.test_mem v
  have y5 := y.hi
  have v5 := v.hi
  have hxy := P.grade hx hy hi
  have dxy := P.diff_lift hx hi y.diff
  have huv := P.grade hu hv ha
  have duv := P.diff_lift hu ha v.diff
  have hb0 : b < l+v.n-1 := by omega
  have huvg := P.grade huv hg hb0
  have hbg : P.comp j (P.comp i x y.v) g = 0 :=
    (P.par_zero hx hy hg hi hj hij).mpr (P.dead_iff.mp hd y)
  obtain ⟨r,hr,z,hz,H|H⟩ := hp hxy huvg hb ha'
  · obtain ⟨p,hp',q,hq,hne⟩ := H
    rw [P.seq hz huv hg hq hb0,
      P.seq hxy (P.grade hz huv hq) hg hp' (slot_lt hq hb0)] at hne
    let c := P.comp q z (P.comp a u v.v)
    have hc := P.grade hz huv hq
    have dc := P.diff_lift hz hq duv
    have hpj : p ≠ j := by
      rintro rfl
      rw [P.parallel_diff ht hx y.diff dc hi hj hij, map_zero, LinearMap.zero_apply] at hne
      contradiction
    have hd0 : P.comp j (P.comp p (P.comp i x y.v) c) g = 0 := by
      rw [P.par_zero hxy hc hg hp' (by omega) hpj, hbg, map_zero, LinearMap.zero_apply]
    unfold c at hd0
    have hzu := P.grade hz hu hq
    have hF := P.grade hxy hzu hp'
    have hqa := slot_lt hq ha
    have hqb := slot_lt hq hb'
    have hpa := slot_lt hp' hqa
    have hpb := slot_lt hp' hqb
    rw [P.seq hz hu hv hq ha, P.seq hxy hzu hv hp' hqa] at hd0 hne
    apply hne
    exact P.exterior_move ht (by omega) hF v.diff hg hpa (by omega) hpb
      (slot_miss (by omega) hpj.symm _).symm
      ((slot_inj hp').ne ((slot_inj hq).ne hab)) (slot_miss (by omega) hpj.symm _) hd0
  · obtain ⟨p,hp',q,hq,hpq,hne⟩ := H
    have hz' := P.grade hz hxy hp'
    rw [P.seq hz' huv hg (by omega) hb0, P.parallel_diff ht hz dxy duv hp' hq hpq,
      map_zero, LinearMap.zero_apply] at hne
    contradiction

end Symmetric

section Rank
variable {W Z : Type*} [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z]

private lemma split_rank (X : Submodule K V) [Module.Finite K X] (f : V →ₗ[K] W) :
    finrank K (X.map f) + finrank K (X ⊓ LinearMap.ker f : Submodule K V) = finrank K X := by
  let R := LinearMap.ker (f.domRestrict X)
  have he : R.map X.subtype = X ⊓ LinearMap.ker f := by
    ext x
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨v.2,hv⟩
    · rintro ⟨hx,hf⟩
      exact ⟨⟨x,hx⟩,hf,rfl⟩
  have hi : Function.Injective (X.subtype.domRestrict R) :=
    fun _ _ h => Subtype.ext (Subtype.ext h)
  rw [← he, ← LinearMap.range_domRestrict, ← LinearMap.range_domRestrict,
      LinearMap.finrank_range_of_inj hi]
  exact LinearMap.finrank_range_add_finrank_ker _

private lemma split_image (X : Submodule K V) [Module.Finite K X]
    (f : V →ₗ[K] W) (g : V →ₗ[K] Z) :
    finrank K (X.map g) ≤ finrank K (X.map f) +
      finrank K ((X ⊓ LinearMap.ker f : Submodule K V).map g) := by
  have hle : (X ⊓ LinearMap.ker f) ⊓ LinearMap.ker g ≤ X ⊓ LinearMap.ker g :=
    inf_le_inf_right _ inf_le_left
  have := Submodule.finrank_mono hle
  have hf := split_rank X f
  have hg := split_rank X g
  have hfg := split_rank (X ⊓ LinearMap.ker f) g
  omega

private lemma rank_cover {ι : Type*} [Fintype ι] (X : Submodule K V)
    [Module.Finite K X] (f : V →ₗ[K] W) (g : ι → V →ₗ[K] Z)
    (Y : ι → Submodule K Z) [∀ i, Module.Finite K (Y i)]
    (hmem : ∀ i, ∀ v ∈ X, g i v ∈ Y i)
    (hker : ∀ v ∈ X, (∀ i, g i v = 0) → f v = 0) :
    finrank K (X.map f) ≤ ∑ i, finrank K (Y i) := by
  let T : X →ₗ[K] (∀ i, Y i) :=
    LinearMap.pi fun i => ((g i).domRestrict X).codRestrict (Y i) (fun x => hmem i x x.2)
  have hk : LinearMap.ker T ≤ LinearMap.ker (f.domRestrict X) :=
    fun x hx => hker x x.2 (fun i => congrArg Subtype.val (congrFun (LinearMap.mem_ker.mp hx) i))
  have h : finrank K (LinearMap.range (f.domRestrict X)) ≤ finrank K (LinearMap.range T) := by
    have := Submodule.finrank_mono hk
    have h1 := LinearMap.finrank_range_add_finrank_ker T
    have h2 := LinearMap.finrank_range_add_finrank_ker (f.domRestrict X)
    omega
  rw [LinearMap.range_domRestrict] at h
  refine h.trans ?_
  rw [← Module.finrank_pi_fintype K (M := fun i => ↥(Y i))]
  exact Submodule.finrank_le _

private lemma rank_pack {ι : Type*} [Fintype ι]
    (X : Submodule K V) [Module.Finite K X] (Y : Submodule K W) [Module.Finite K Y]
    (g : ι → V →ₗ[K] W)
    (h : ∀ i, ∀ y ∈ Y, ∃ v ∈ X, g i v = y ∧ ∀ j, j ≠ i → g j v = 0) :
    Fintype.card ι * finrank K Y ≤ finrank K X := by
  classical
  let L : (ι → Y) →ₗ[K] (ι → W) :=
    LinearMap.pi fun i => Y.subtype.comp (LinearMap.proj i)
  have hi : Function.Injective L := fun _ _ he => funext fun i => Subtype.ext (congrFun he i)
  have hle : LinearMap.range L ≤ X.map (LinearMap.pi g) := by
    rintro _ ⟨z,rfl⟩
    choose x hx he hz using fun i => h i (z i) (z i).2
    refine ⟨∑ i, x i, X.sum_mem (fun i _ => hx i), ?_⟩
    ext i
    change g i (∑ j, x j) = (z i).val
    rw [map_sum, Fintype.sum_eq_single i (f := fun j => g i (x j)) (fun j hj => hz j i (Ne.symm hj)), he]
  have ht := (Submodule.finrank_mono hle).trans (Submodule.finrank_map_le _ _)
  rw [LinearMap.finrank_range_of_inj hi, Module.finrank_pi_fintype] at ht
  simpa using ht
end Rank

namespace Symmetric
variable (P : Symmetric K V)

/- In the marked quotient, a representative with one inactive unmarked
slot can be replaced by one supported on just three slots. -/
private def edge (m : ℕ) := ((P.space m) ⊓ LinearMap.ker (P.probe 1)).map (P.probe 0)
private def edim (m : ℕ) := finrank K (P.edge m)

private instance finite_marked (m) : Module.Finite K (P.marked m) := by
  have := P.finite m
  exact Module.Finite.map _ _

private instance finite_edge (m) : Module.Finite K (P.edge m) := by
  have := P.finite m
  exact Module.Finite.map _ _

private lemma edge_of_dead {m x j} (ht : P.Thin) (hm : 4 ≤ m) (hx : x ∈ P.space m)
    (hj : j < m) (hj0 : j ≠ 0) (hd : P.dead j x) : P.probe 0 x ∈ P.edge m := by
  by_cases hj1 : j = 1
  · subst j; exact ⟨x,⟨hx,hd⟩,rfl⟩
  obtain ⟨t,htm,ht0,ht1,htj⟩ : ∃ t < m, t ≠ 0 ∧ t ≠ 1 ∧ t ≠ j := by
    by_cases e : j = 2
    · exact ⟨3,by omega,by omega,by omega,by omega⟩
    exact ⟨2,by omega,by omega,by omega,by omega⟩
  have hm1 : 1 < m := by omega
  have h0 : 0 < m := by omega
  have htx := P.toAction.S_mem hm1 htm hx
  have hd1 := (P.dead_perm hx hj (swFits hm1 htm)).mpr hd
  rw [swap_apply_of_ne_of_ne hj1 htj.symm] at hd1
  have hd2 := (P.dead_perm htx hj (swFits hj hm1)).mpr hd1
  rw [swap_apply_left] at hd2
  refine ⟨_,⟨P.toAction.S_mem hj hm1 htx,hd2⟩,(P.probe_sub).mpr ?_⟩
  have he := P.dead_D ht htx hj hm1 htm h0 hj1 htj.symm ht1.symm hj0.symm
    (by decide) ht0.symm
  change P.dead 0 (P.S j 1 (P.S 1 t x) - P.S 1 t (P.S 1 t x)) at he
  rw [P.toAction.S_twice] at he
  exact he

private lemma edge_repr (ht : P.Thin) {m y} (hm : 3 ≤ m) (hy : y ∈ P.edge m) :
    ∃ x ∈ P.space m, P.probe 0 x = y ∧ ∀ j, 3 ≤ j → j < m → P.dead j x := by
  obtain ⟨v,⟨hv,hd⟩,rfl⟩ := hy
  have h0 : 0 < m := by omega
  have h1 : 1 < m := by omega
  have h2 : 2 < m := by omega
  have hs := P.toAction.S_mem h0 h1 hv
  have h' := (P.dead_perm hv h1 (swFits h0 h1)).mpr hd
  rw [swap_apply_right] at h'
  have h'' := (P.dead_perm hs h0 (swFits h1 h2)).mpr h'
  rw [swap_apply_of_ne_of_ne (by decide : (0:ℕ) ≠ 1) (by decide : (0:ℕ) ≠ 2)] at h''
  refine ⟨_,P.toAction.D_mem h0 h1 h2 hs,?_,fun j hj hj' =>
    P.dead_D ht hs h0 h1 h2 hj' (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)⟩
  change P.probe 0 (P.S 0 1 (P.S 0 1 v) - P.S 1 2 (P.S 0 1 v)) = P.probe 0 v
  change P.probe 0 (P.S 1 2 (P.S 0 1 v)) = 0 at h''
  rw [P.toAction.S_twice, map_sub, h'', sub_zero]

private lemma edge_bound (ht : P.Thin) {m r : ℕ} (h : 3*r ≤ m) :
    r * P.edim m ≤ P.toAction.dim m := by
  by_cases hr : r = 0
  · simp [hr]
  have hm : 3 ≤ m := by omega
  have ex (i : Fin r) : ∃ s : Perm ℕ, Fits m s ∧ ∀ j : Fin 3, s j.val = 3*i.val+j.val :=
    Action.relabel (fun j : Fin 3 => j.val) (fun j : Fin 3 => 3*i.val+j.val)
      Fin.val_injective (fun _ _ h' => Fin.ext (Nat.add_left_cancel h'))
      (fun _ => by omega) (fun _ => by omega)
  choose s hs he using ex
  have := P.finite m
  let L (i : Fin r) := (P.probe 0).comp (P.rho (s i)⁻¹).toLinearMap
  unfold edim Action.dim
  apply le_trans (b := Fintype.card (Fin r) * finrank K (P.edge m)) (by simp)
  apply rank_pack (P.space m) (P.edge m) L
  intro i y hy
  obtain ⟨x,hx,hπ,hd⟩ := P.edge_repr ht hm hy
  refine ⟨_,P.stable (hs i) hx,?_,?_⟩
  · change P.probe 0 (P.rho (s i)⁻¹ (P.rho (s i) x)) = y
    rw [← P.toAction.mul_act, inv_mul_cancel, map_one]
    exact hπ
  intro j hji
  have hj : s j 0 = 3*j.val := he j 0
  let k := (s i)⁻¹ (s j 0)
  have hk : s i k = s j 0 := (s i).apply_symm_apply _
  have hkm := (hs i).inv.lt ((hs j).lt (by omega : 0 < m))
  have hk3 : 3 ≤ k := by
    by_contra! hsmall
    have h' : s i k = 3*i.val+k := he i ⟨k,hsmall⟩
    omega
  have hd' := (P.dead_perm hx hkm (hs i)).mpr (hd k hk3 hkm)
  change P.dead (s i k) _ at hd'
  rw [hk] at hd'
  have hd'' := (P.dead_perm (P.stable (hs i) hx) ((hs j).lt (by omega : 0 < m))
    (hs j).inv).mpr hd'
  rw [show (s j)⁻¹ (s j 0) = 0 from (s j).symm_apply_apply _] at hd''
  exact hd''

private def TrivialAlt : Prop := ∀ n y, P.Diff n y → y = 0

private lemma high_diff {M} (hp : P.Prime) (hg : P.Generated M) (h : ¬ P.TrivialAlt) :
    ∃ y : P.Test, y.v ≠ 0 := by
  unfold TrivialAlt at h
  push Not at h
  obtain ⟨n,y,dy,hy⟩ := h
  have hr : ∀ k, ∃ m ≥ k, ∃ v, P.Diff m v ∧ v ≠ 0 := by
    intro k
    induction k with
    | zero => exact ⟨n,Nat.zero_le _, y, dy, hy⟩
    | succ k ih =>
      obtain ⟨m,hm,v,hv,hne⟩ := ih
      have hm' : 2 ≤ m := by obtain ⟨a,ha,b,hb,_,_,hab,_⟩ := hv; omega
      obtain ⟨r,hr,_,x,hx,i,hi,h'⟩ := P.bounded_above hp hg hm' (P.diff_mem hv) hne
      exact ⟨r+m-1,by omega,_,P.diff_lift hx hi hv,h'⟩
  obtain ⟨m,hm,v,hv,hne⟩ := hr 5
  exact ⟨⟨m,hm,v,hv⟩,hne⟩

private lemma witness {M} (hp : P.Prime) (hg : P.Generated M)
    (ht : P.Thin) (ha : ¬ P.TrivialAlt) :
    ∃ m ≥ 5, ∃ x ∈ P.space m, ¬ P.dead 0 x ∧ ∃ j < m, j ≠ 0 ∧ P.dead j x := by
  obtain ⟨y,hy⟩ := P.high_diff hp hg ha
  have hyv := P.test_mem y
  have hm := y.hi
  obtain ⟨r,hr,z,hz,H|H⟩ := hp hyv hyv hy hy
  · obtain ⟨i,hi,k,hk,hne⟩ := H
    have hact : ¬ P.dead i y.v := fun h => hne
      (P.dead_iff.mp h ⟨r+y.n-1,by omega,_,P.diff_lift hz hk y.diff⟩)
    have hs := swFits hi (show 0 < y.n by omega)
    have dn := mt (P.dead_perm hyv hi hs).mp hact
    rw [swap_apply_left] at dn
    have d := P.diff_perm y.diff hs
    refine ⟨_,hm,_,P.diff_mem d,dn,?_⟩
    obtain ⟨a,h1,b,h2,c,h3,h4,h5,h6,v,hv,e⟩ := d
    rw [e]
    have aux (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 4) (hja : j ≠ a)
        (hjb : j ≠ b) (hjc : j ≠ c) :
        ∃ j < y.n, j ≠ 0 ∧ P.dead j (P.D a b c v) :=
      ⟨j, by omega, by omega, P.dead_D ht hv h1 h2 h3 (by omega) h4 h5 h6 hja hjb hjc⟩
    by_cases h1' : 1 ≠ a ∧ 1 ≠ b ∧ 1 ≠ c
    · exact aux 1 le_rfl (by omega) h1'.1 h1'.2.1 h1'.2.2
    by_cases h2' : 2 ≠ a ∧ 2 ≠ b ∧ 2 ≠ c
    · exact aux 2 (by omega) (by omega) h2'.1 h2'.2.1 h2'.2.2
    by_cases h3' : 3 ≠ a ∧ 3 ≠ b ∧ 3 ≠ c
    · exact aux 3 (by omega) (by omega) h3'.1 h3'.2.1 h3'.2.2
    exact aux 4 (by omega) le_rfl (by omega) (by omega) (by omega)
  · obtain ⟨i,hi,j,hj,hij,hne⟩ := H
    exact False.elim (hne (P.parallel_diff ht hz y.diff y.diff hi hj hij))

private lemma side_vanish {m n x g} (hp : P.Prime) (ht : P.Thin) (hm : 5 ≤ m)
    (hx : x ∈ P.space m) (ha : ¬ P.dead 0 x) (hn : 2 ≤ n) (hg : g ∈ P.space n)
    (hz : P.dead 0 (P.comp 1 x g)) : ¬ P.Side g :=
  fun hs => ha (P.regular_side hp ht hm hx hg hn (by omega) (by omega) (by omega) hs hz)

private lemma inactive_of_no_side {m n x g j} (hx : x ∈ P.space m) (hg : g ∈ P.space n)
    (hm : 2 ≤ m) (hj : j < m) (hs : ¬ P.Side g) :
    ∃ i < m, i ≠ j ∧ P.dead i (P.comp j x g) := by
  obtain ⟨i,hi,hij⟩ : ∃ i < m, i ≠ j := by
    by_cases h : j = 0
    · exact ⟨1,by omega,by omega⟩
    exact ⟨0,by omega,by omega⟩
  refine ⟨i,hi,hij,P.dead_iff.mpr fun y => ?_⟩
  rw [P.par_zero hx hg (P.test_mem y) hj hi hij.symm]
  by_contra h
  exact hs ⟨m,x,hx,y,i,hi,j,hj,hij,h⟩

private lemma separate (hp : P.Prime) {n g} (hg : g ∈ P.space n)
    (hs : ¬ P.Side g) (hd : ∀ i < n, P.dead i g)
    (y : P.Test) (hy : y.v ≠ 0) : g = 0 := by
  by_contra h
  obtain ⟨r,hr,z,hz,H|H⟩ := hp hg (P.test_mem y) h hy
  · obtain ⟨i,hi,j,hj,hne⟩ := H
    have := y.hi
    exact hne (P.dead_iff.mp (hd i hi) ⟨r+y.n-1,by omega,_,P.diff_lift hz hj y.diff⟩)
  · obtain ⟨i,hi,j,hj,hij,hne⟩ := H
    apply hs
    refine ⟨r,z,hz,y,j,hj,i,hi,hij.symm,?_⟩
    exact mt (P.par_zero hz hg (P.test_mem y) hi hj hij).mpr hne

end Symmetric

private lemma total_diff_le {f g : ℕ → ℕ} {a b C D : ℕ}
    (ha : a ≤ b) (h : ∀ i, a ≤ i → i < b → C * f i ≤ D * g i) :
    C * total f b ≤ C * total f a + D * total g b := by
  induction b, ha using Nat.le_induction with
  | base => omega
  | succ k hk ih =>
    have h0 := ih (fun i h1 h2 => h i h1 (by omega))
    have h1 := h k hk (by omega)
    unfold total at h0 ⊢
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.mul_add, Nat.mul_add D]
    omega

private lemma slow_weighted {f g : ℕ → ℕ}
    (h : ∀ {i r : ℕ}, 3*r ≤ i → r * f i ≤ g i) (hs : Slow 3 g) : Slow 2 f := by
  intro C
  obtain ⟨N,hN⟩ := hs (48*C)
  let B := N+12
  have bounds (n : ℕ) : 2*C * total f n ≤ 2*C * total f B + n^2 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n ≤ B
      · exact (Nat.mul_le_mul_left _ (total_mono f hn)).trans (by omega)
      have hn0 : n ≥ 12 := by unfold B at hn; omega
      have h2 : (n/2)^2 * 2 ≤ n^2 := by
        have hd := Nat.pow_le_pow_left (show 2*(n/2) ≤ n by omega) 2
        rw [mul_pow] at hd
        omega
      have prior := ih (n/2) (by omega)
      have he : n * total f n ≤ n * total f (n/2) + 12 * total g n := by
        apply total_diff_le (by omega)
        intro i hi _
        have h1 := h (show 3*(n/6) ≤ i by omega)
        calc
          _ ≤ (12*(n/6))*f i := Nat.mul_le_mul_right _ (by omega)
          _ ≤ _ := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ h1
      have hg := hN n (by unfold B at hn; omega)
      have h3 : n * (4*C * total f n) ≤ n * (4*C * total f (n/2) + n^2) := by
        nlinarith only [Nat.mul_le_mul_left (4*C) he, hg]
      have h4 := Nat.le_of_mul_le_mul_left h3 (show 0 < n by omega)
      nlinarith only [prior,h4,h2]
  refine ⟨2*C*total f B + 1, fun n hn => ?_⟩
  nlinarith only [bounds n, hn, Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) n]

private lemma slow_dom {f g : ℕ → ℕ} (hs : Slow 2 g)
    (D B C r : ℕ) (hr : 0 < r) (h : ∀ n ≥ B, total f n ≤ D + C * total g (r*n)) :
    Slow 2 f := by
  intro c
  obtain ⟨N,hN⟩ := hs.rescaled (2*c*C) r hr
  refine ⟨N+B+2*c*D+1,fun n hn => ?_⟩
  have h1 := hN n (by omega)
  have h2 := Nat.mul_le_mul_left (2*c) (h n (by omega))
  have h3 : 2*c*D < n := by omega
  nlinarith only [h1,h2,h3,Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) n]

private lemma total_window {ι : Type*} [Fintype ι] {f : ℕ → ℕ} (g : ℕ → ℕ)
    (d : ι → ℕ) (A B : ℕ) (h : ∀ n ≥ A, f n ≤ ∑ i, g (n+d i))
    (hd : ∀ i, d i ≤ B) (n : ℕ) (hn : A ≤ n) :
    total f n ≤ total f A + Fintype.card ι * total g (n+B) := by
  have aux (k : ℕ) (hk : A ≤ k) :
      total f k ≤ total f A + ∑ i, total g (k+d i) := by
    induction k, hk using Nat.le_induction with
    | base => omega
    | succ k hk ih =>
      have hstep (i : ι) : total g (k+1+d i) = total g (k+d i) + g (k+d i) := by
        rw [show k+1+d i = k+d i+1 by omega, total, Finset.sum_range_succ]; rfl
      have h' : total f (k+1) = total f k + f k := Finset.sum_range_succ _ _
      rw [h', Finset.sum_congr rfl (fun i _ => hstep i), Finset.sum_add_distrib]
      exact (Nat.add_le_add ih (h k hk)).trans (by omega)
  apply (aux n hn).trans
  apply Nat.add_le_add_left
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    total_mono g (show n+d i ≤ n+B by specialize hd i; omega))

namespace Symmetric

variable (P : Symmetric K V)

private lemma slow_edge (ht : P.Thin) (hs : Slow 3 P.toAction.dim) : Slow 2 P.edim :=
  slow_weighted (fun h => P.edge_bound ht h) hs

private def BasisIndex (M : ℕ) := Σ i : Fin (M+1), Fin (P.toAction.dim (i.val+2))

private instance (M) : Fintype (P.BasisIndex M) := by unfold BasisIndex; infer_instance

private def basis (m : ℕ) : Module.Basis (Fin (P.toAction.dim m)) K (P.space m) :=
  have := P.finite m
  Module.finBasis K (P.space m)

private lemma detect_up {M} (hp : P.Prime) (hg : P.Generated M)
    {n g} (hn : 2 ≤ n) (hgn : g ∈ P.space n)
    (h : ∀ j : P.BasisIndex M, P.dead 0
      (P.comp 0 (P.basis (j.1.val+2) j.2).val g)) : P.dead 0 g := by
  apply P.dead_iff.mpr
  intro y
  by_contra hne
  have hy := P.test_mem y
  have hy5 := y.hi
  have hgy := P.grade hgn hy (by omega : 0 < n)
  obtain ⟨k,hk,hk',u,hu,i,hi,he⟩ := P.bounded_above hp hg (by omega) hgy hne
  have hall (t : Fin (M+1)) :
      ∀ w ∈ P.space (t.val+2), P.probe 0 (P.comp 0 w g) = 0 := by
    let L := ((P.probe 0).comp ((P.comp 0).flip g)).domRestrict (P.space (t.val+2))
    have eq : L = 0 := (P.basis (t.val+2)).ext fun j => h ⟨t,j⟩
    intro w hw
    exact DFunLike.congr_fun eq ⟨w,hw⟩
  have hh : ∀ w ∈ P.space k, P.probe 0 (P.comp 0 w g) = 0 := by
    simpa only [Nat.sub_add_cancel hk] using hall ⟨k-2, by omega⟩
  have hs := swFits hi (by omega : 0 < k)
  have hu' := P.stable hs hu
  have hz := P.dead_iff.mp (show P.dead 0 _ from hh _ hu') y
  have h0 : 0 < k := by omega
  have hc := P.outer hu hgy hi hs
  rw [swap_apply_left, P.seq hu' hgn hy h0 (by omega), show slot k 0 0 = 0 from rfl, hz] at hc
  exact he ((P.rho _).map_eq_zero_iff.mp hc.symm)

/- Bound all marked classes by testing a single fixed second-slot
insertion, then probing the kernel by bounded-arity outer operations. -/
private lemma marked_bound {M} (hp : P.Prime) (hg : P.Generated M)
    (ht : P.Thin) {m x j} (hm : 5 ≤ m) (hx : x ∈ P.space m)
    (hx0 : ¬ P.dead 0 x) (hj : j < m) (hj0 : j ≠ 0) (hd : P.dead j x)
    {n : ℕ} (hn : 5 ≤ n) :
    P.mdim n ≤ P.edim (n+(m-1)) + ∑ i : P.BasisIndex M, P.edim (n+(i.1.val+1)) := by
  have := P.finite n
  let F := (P.probe 0).comp (P.comp 1 x)
  let X := P.space n ⊓ LinearMap.ker F
  refine (split_image (P.space n) F (P.probe 0)).trans (Nat.add_le_add ?_ ?_)
  · apply Submodule.finrank_mono
    rintro _ ⟨g,hgn,rfl⟩
    rw [show n+(m-1) = m+n-1 by omega]
    apply P.edge_of_dead ht (by omega) (P.grade hx hgn (by omega : 1 < m))
      (show j < m+n-1 by omega) hj0
    by_cases he : j = 1
    · subst j
      exact P.dead_below hx hgn (by omega : 1 < m) (by omega : 0 < n) hd
    exact P.dead_side hx hgn hj (by omega) he hd
  · let G (i : P.BasisIndex M) := (P.probe 0).comp
      (P.comp 0 (P.basis (i.1.val+2) i.2).val)
    apply rank_cover X (P.probe 0) G (fun i => P.edge (n+(i.1.val+1)))
    · intro i g hgn
      have hno := P.side_vanish hp ht hm hx hx0 (by omega : 2 ≤ n) hgn.1 hgn.2
      have hb := (P.basis (i.1.val+2) i.2).property
      obtain ⟨l,hl,hl0,hdl⟩ := P.inactive_of_no_side hb hgn.1
        (by omega) (by omega : 0 < i.1.val+2) hno
      rw [show n+(i.1.val+1) = i.1.val+2+n-1 by omega]
      exact P.edge_of_dead ht (by omega) (P.grade hb hgn.1 (by omega : 0 < i.1.val+2))
        (by omega) hl0 hdl
    intro g hgn hzero
    exact P.detect_up hp hg (by omega : 2 ≤ n) hgn.1 hzero

private lemma slow_marked {M} (hp : P.Prime) (hg : P.Generated M) (ht : P.Thin)
    (hs : Slow 3 P.toAction.dim) (hn : ¬ P.TrivialAlt) : Slow 2 P.mdim := by
  obtain ⟨m,hm,x,hx,hx0,j,hj,hj0,hd⟩ := P.witness hp hg ht hn
  let d : Option (P.BasisIndex M) → ℕ := fun i =>
    match i with
    | none => m-1
    | some a => a.1.val+1
  have hbound : ∀ n ≥ 5, P.mdim n ≤ ∑ i, P.edim (n+d i) := by
    intro n h
    rw [Fintype.sum_option]
    exact P.marked_bound hp hg ht hm hx hx0 hj hj0 hd h
  have hD : ∀ i, d i ≤ m+M+1 := by
    rintro (_|a) <;> simp only [d] <;> omega
  apply slow_dom (P.slow_edge ht hs) (total P.mdim 5) 5
    (Fintype.card (Option (P.BasisIndex M))) (m+M+2) (by omega)
  intro n h
  apply (total_window _ d 5 (m+M+1) hbound hD n h).trans
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  exact total_mono _ (by nlinarith)

end Symmetric

namespace Action

variable (P : Action K V)
variable {W : Type*} [AddCommGroup W] [Module K W]

private lemma swap_same (L : V →ₗ[K] W) {n l a b c d} {x : V} (_hx : x ∈ P.space n)
    (he : ∀ i j k, l ≤ i → i < n → l ≤ j → j < n → l ≤ k → k < n →
      i ≠ j → i ≠ k → j ≠ k → L (P.D i j k x) = 0)
    (ha : l ≤ a) (ha' : a < n) (hb : l ≤ b) (hb' : b < n)
    (hc : l ≤ c) (hc' : c < n) (hd : l ≤ d) (hd' : d < n)
    (hab : a ≠ b) (hcd : c ≠ d) :
    L (P.S a b x) = L (P.S c d x) := by
  have aux (i j k : ℕ) (hi : l ≤ i) (hi' : i < n) (hj : l ≤ j) (hj' : j < n)
      (hk : l ≤ k) (hk' : k < n) (hij : i ≠ j) (hik : i ≠ k) :
      L (P.S i j x) = L (P.S i k x) := by
    by_cases e : j = k
    · rw [e]
    have h := he j i k hj hj' hi hi' hk hk' hij.symm e hik
    change L (P.rho (swap j i) x - P.S i k x) = 0 at h
    rw [map_sub, sub_eq_zero, swap_comm j i] at h
    exact h
  by_cases h : a = c
  · subst c
    exact aux _ _ _ ha ha' hb hb' hd hd' hab hcd
  have h1 := aux _ _ _ ha ha' hb hb' hc hc' hab h
  have h2 := aux _ _ _ hc hc' ha ha' hd hd' (Ne.symm h) hcd
  rw [h1]
  change L (P.rho (swap a c) x) = _
  rw [swap_comm]
  exact h2

private lemma perm_cover (L : V →ₗ[K] W) {n l a b x s} (hx : x ∈ P.space n)
    (he : ∀ y ∈ P.space n, ∀ i j k, l ≤ i → i < n → l ≤ j → j < n →
      l ≤ k → k < n → i ≠ j → i ≠ k → j ≠ k → L (P.D i j k y) = 0)
    (ha : l ≤ a) (ha' : a < n) (hb : l ≤ b) (hb' : b < n) (hab : a ≠ b)
    (hs : Fits n s) (hfix : ∀ i < l, s i = i) :
    L (P.rho s x) = L x ∨ L (P.rho s x) = L (P.S a b x) := by
  have aux (r : ℕ) (hr : r ≤ n) (σ : Perm ℕ) (hσ : Fits r σ) (hf : ∀ i < l, σ i = i) :
      (L (P.rho σ x) = L x ∧ L (P.S a b (P.rho σ x)) = L (P.S a b x)) ∨
      (L (P.rho σ x) = L (P.S a b x) ∧ L (P.S a b (P.rho σ x)) = L x) := by
    induction r generalizing σ with
    | zero =>
      have h : σ = 1 := Equiv.ext fun i => hσ i (by omega)
      rw [h,map_one]
      exact Or.inl ⟨rfl,rfl⟩
    | succ r ih =>
      by_cases hh : σ r = r
      · apply ih (by omega) σ _ hf
        intro i hi
        rcases hi.eq_or_lt with e | h
        · exact e ▸ hh
        exact hσ i h
      have hr0 : l ≤ r := by by_contra! H; exact hh (hf r H)
      have hk : σ r < r+1 := hσ.lt (by omega)
      have hk0 : l ≤ σ r := by
        by_contra! h
        exact hh (σ.injective (hf _ h))
      let τ := swap (σ r) r * σ
      have ht : Fits r τ := by
        intro i hi
        change swap (σ r) r (σ i) = i
        rcases hi.eq_or_lt with e | h
        · subst i; exact swap_apply_left _ _
        rw [hσ i h, swap_apply_of_ne_of_ne (by omega) (by omega)]
      have ht0 : ∀ i < l, τ i = i := by
        intro i hi
        change swap (σ r) r (σ i) = i
        rw [hf i hi, swap_apply_of_ne_of_ne (by omega) (by omega)]
      have hx' := P.stable (show Fits n σ from fun i hi => hσ i (by omega)) hx
      have hy' := P.stable (show Fits n τ from fun i hi => ht i (by omega)) hx
      have eq1 := P.swap_same L hx' (he _ hx') hk0 (by omega) hr0 (by omega)
        ha ha' hb hb' hh hab
      have eq2 := P.swap_same L hy' (he _ hy') hk0 (by omega) hr0 (by omega)
        ha ha' hb hb' hh hab
      have et : P.rho τ x = P.S (σ r) r (P.rho σ x) := P.mul_act _ _ x
      rw [← et] at eq1
      rw [et, S_twice, ← et] at eq2
      rcases ih (by omega) τ ht ht0 with ⟨u,v⟩ | ⟨u,v⟩
      · exact Or.inr ⟨eq2.trans v,eq1.symm.trans u⟩
      · exact Or.inl ⟨eq2.trans v,eq1.symm.trans u⟩
  exact (aux n le_rfl s hs hfix).imp And.left And.left

end Action

namespace Symmetric

variable (P : Symmetric K V)

private lemma marked_perm (ht : P.Thin) {n x s a b}
    (hx : x ∈ P.space n) (hs : Fits n s) (hs0 : s 0 = 0)
    (ha : 0 < a) (ha' : a < n) (hb : 0 < b) (hb' : b < n) (hab : a ≠ b) :
    P.probe 0 (P.rho s x) = P.probe 0 x ∨
    P.probe 0 (P.rho s x) = P.probe 0 (P.S a b x) := by
  apply P.toAction.perm_cover (P.probe 0) hx _ ha ha' hb hb' hab hs
  · intro i hi
    rw [show i = 0 by omega, hs0]
  intro y hy i j k hi hi' hj hj' hk hk' hij hik hjk
  exact P.dead_D ht hy hi' hj' hk' (by omega) hij hik hjk (by omega) (by omega) (by omega)

private lemma alt_perm (ha : P.TrivialAlt) {n x s a b} (hx : x ∈ P.space n)
    (hs : Fits n s) (ha' : a < n) (hb' : b < n) (hab : a ≠ b) :
    P.rho s x = x ∨ P.rho s x = P.S a b x := by
  apply P.toAction.perm_cover (LinearMap.id : V →ₗ[K] V) hx _
    (Nat.zero_le _) ha' (Nat.zero_le _) hb' hab hs
  · intro i hi; omega
  intro y hy i j k _ hi _ hj _ hk hij hik hjk
  exact ha n _ ⟨i,hi,j,hj,k,hk,hij,hik,hjk,y,hy,rfl⟩

private lemma marked_graft_aux (ht : P.Thin) {m n x y s t i z} (hm : 4 ≤ m) (hn : 2 ≤ n)
    (hx : x ∈ P.space m) (hy : y ∈ P.space n) (hi : i ≤ 1)
    (hs : Fits (m+n-1) s) (ht' : Fits (m+n-1) t) (h : t (s⁻¹ 0) = 0)
    (e : P.comp i x y = P.rho t z) :
    ∃ u ∈ P.space m, P.probe 0 (P.rho s z) = P.probe 0 (P.comp i u y) := by
  have hi' : i < m := by omega
  have h0 : (s*t⁻¹) 0 = 0 := by
    have he : t⁻¹ 0 = s⁻¹ 0 := t.injective ((t.apply_symm_apply 0).trans h.symm)
    rw [Perm.mul_apply, he]
    exact s.apply_symm_apply 0
  have hh := P.marked_perm ht (P.grade hx hy hi') (hs.mul ht'.inv) h0
    (by decide : 0 < 2) (by omega) (by decide : 0 < 3) (by omega) (by decide)
  have eq : P.rho (s*t⁻¹) (P.comp i x y) = P.rho s z := by
    rw [e, ← P.toAction.mul_act, inv_mul_cancel_right]
  rw [eq] at hh
  rcases hh with h1|h2
  · exact ⟨x,hx,h1⟩
  exact ⟨_,P.toAction.S_mem (by omega : 2 < m) (by omega : 3 < m) hx,
    by rw [P.outer_fixed hx hy hi' (by omega) (by omega) (by omega) (by omega)]; exact h2⟩

private lemma mark_graft (ht : P.Thin) {m n x y s i} (hm : 4 ≤ m) (hn : 2 ≤ n)
    (hx : x ∈ P.space m) (hy : y ∈ P.space n) (hi : i < m) (hs : Fits (m+n-1) s) :
    ∃ j ≤ 1, ∃ u ∈ P.space m, ∃ v ∈ P.space n,
      P.probe 0 (P.rho s (P.comp i x y)) = P.probe 0 (P.comp j u v) := by
  let a := s⁻¹ 0
  have ha : a < m+n-1 := hs.inv.lt (by omega)
  rcases slot_partition hi (by omega : 0 < n) ha with ⟨ham,hai⟩|⟨b,hb,hab⟩
  · let t := swap a 0
    let τ := swap (t i) 1 * t
    have ht0 : t a = 0 := swap_apply_left _ _
    have hti : t i ≠ 0 := by rw [← ht0]; exact t.injective.ne hai.symm
    have htf : Fits m t := swFits ham (by omega)
    have hτ : Fits m τ := (swFits (htf.lt hi) (by omega)).mul htf
    have hτ0 : τ a = 0 := by
      change swap (t i) 1 (t a) = 0
      rw [ht0, swap_apply_of_ne_of_ne hti.symm (by decide)]
    have e := P.outer hx hy hi hτ
    rw [show τ i = 1 from swap_apply_left (t i) 1] at e
    obtain ⟨u,hu,h⟩ := P.marked_graft_aux ht hm hn (P.stable hτ hx) hy le_rfl hs
      (show Fits (m+n-1) τ from fun k hk => hτ k (by omega)) hτ0 e
    exact ⟨1,le_rfl,u,hu,y,hy,h⟩
  · let t := swap i 0
    let τ := swap (slot m i b) (slot m i 0)
    have htf : Fits m t := swFits hi (by omega)
    have ht' : Fits (m+n-1) t := fun k hk => htf k (by omega)
    have hτ : Fits (m+n-1) τ := swFits (slot_lt hi hb) (slot_lt hi (by omega))
    have hy' := P.stable (swFits hb (show 0 < n by omega)) hy
    have hta : (t*τ) a = 0 := by
      rw [Perm.mul_apply, hab]
      change t (swap _ _ (slot m i b)) = _
      rw [swap_apply_left]
      exact swap_apply_left i 0
    have e := P.outer hx hy' hi htf
    rw [show t i = 0 from swap_apply_left _ _, P.inner hx hy hi hb (by omega),
      ← P.toAction.mul_act] at e
    obtain ⟨u,hu,h⟩ := P.marked_graft_aux ht hm hn (P.stable htf hx) hy'
      (by decide : 0 ≤ 1) hs (ht'.mul hτ) hta e
    exact ⟨0,by decide,u,hu,_,hy',h⟩

private lemma side_move (ht : P.Thin) {m n x y} (hm : 4 ≤ m)
    (hn : 2 ≤ n) (hx : x ∈ P.space m) (hy : y ∈ P.space n) :
    P.probe 0 (P.comp 1 x y) = P.probe 0 (P.comp 2 x y) := by
  let s := (swap (1:ℕ) 2) * (swap 2 3)
  have hs : Fits m s := (swFits (by omega) (by omega)).mul (swFits (by omega) (by omega))
  have eq {l : ℕ} {z : V} (hl : 4 ≤ l) (hz : z ∈ P.space l) :
      P.probe 0 (P.rho s z) = P.probe 0 z := by
    apply P.probe_sub.mpr
    have hd := P.dead_D ht (P.toAction.S_mem (by omega : 2 < l) (by omega : 3 < l) hz)
      (by omega : 1 < l) (by omega : 2 < l) (by omega : 3 < l) (by omega : 0 < l)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    change P.dead 0 (P.S 1 2 (P.S 2 3 z) - P.S 2 3 (P.S 2 3 z)) at hd
    rw [P.toAction.S_twice] at hd
    rw [show s = swap (1:ℕ) 2 * swap 2 3 from rfl, P.toAction.mul_act]
    exact hd
  have hsx := P.stable hs hx
  have hd := P.dead_side ((P.space m).sub_mem hsx hx) hy (by omega : 0 < m)
      (by omega : 2 < m) (by decide) (P.probe_sub.mp (eq hm hx))
  rw [map_sub, LinearMap.sub_apply, ← probe_sub] at hd
  have e := P.outer hx hy (by omega : 1 < m) hs
  rw [show s 1 = 2 by decide] at e
  rw [e, eq (by omega) (P.grade hx hy (by omega : 1 < m))] at hd
  exact hd

private def shift (g : V) (m : ℕ) : Submodule K (P.Test → V) :=
  (P.space m).map ((P.probe 0).comp ((P.comp 1).flip g))

private lemma shift_le {d g} (hg : g ∈ P.space (d+1)) {m} (hm : 5 ≤ m) :
    P.shift g m ≤ P.marked (m+d) := by
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨P.comp 1 x g,?_,rfl⟩
  change P.comp 1 x g ∈ P.space (m+d)
  simpa only [show m+(d+1)-1 = m+d by omega] using P.grade hx hg (by omega : 1 < m)

private lemma shift_rank (hp : P.Prime) (ht : P.Thin) {d g}
    (hg : g ∈ P.space (d+1)) (hd : 0 < d) (hs : P.Side g)
    {m} (hm : 5 ≤ m) : finrank K (P.shift g m) = P.mdim m := by
  let T := (P.probe 0).comp ((P.comp 1).flip g)
  have := P.finite m
  have he : P.space m ⊓ LinearMap.ker T = P.space m ⊓ LinearMap.ker (P.probe 0) := by
    ext x
    constructor
    · rintro ⟨hx,h⟩
      exact ⟨hx,P.regular_side hp ht hm hx hg (by omega)
        (by omega : 0 < m) (by omega : 1 < m) (by omega) hs h⟩
    rintro ⟨hx,h⟩
    exact ⟨hx,P.dead_side hx hg (by omega : 0 < m) (by omega : 1 < m) (by omega) h⟩
  have h1 := split_rank (P.space m) T
  have h2 := split_rank (P.space m) (P.probe 0)
  rw [he] at h1
  exact Nat.add_right_cancel (h1.trans h2.symm)

private lemma shift_perm (ht : P.Thin) {d g m x s}
    (hm : 5 ≤ m) (hd : 0 < d) (hx : x ∈ P.space m) (hg : g ∈ P.space (d+1))
    (hs : Fits (m+d) s) (hs0 : s 0 = 0) :
    P.probe 0 (P.rho s (P.comp 1 x g)) ∈ P.shift g m := by
  have h := P.grade hx hg (by omega : 1 < m)
  rw [show m+(d+1)-1 = m+d by omega] at h
  rcases P.marked_perm ht h hs hs0 (by decide : 0 < 2) (by omega)
    (by decide : 0 < 3) (by omega) (by decide) with e | e
  · exact ⟨x,hx,e.symm⟩
  rw [e, ← P.outer_fixed hx hg (by omega : 1 < m) (by omega : 2 < m)
    (by omega : 3 < m) (by decide) (by decide)]
  exact ⟨_,P.toAction.S_mem (by omega : 2 < m) (by omega : 3 < m) hx,rfl⟩

private lemma shift_insert (ht : P.Thin) {d g m n x y j}
    (hm : 5 ≤ m) (hn : 2 ≤ n) (hd : 0 < d) (hg : g ∈ P.space (d+1))
    (hx : x ∈ P.space (m+d)) (hy : y ∈ P.space n) (hj : j ≤ 1)
    (he : P.probe 0 x ∈ P.shift g m) :
    P.probe 0 (P.comp j x y) ∈ P.shift g (m+n-1) := by
  obtain ⟨u,hu,heq⟩ := he
  change P.probe 0 (P.comp 1 u g) = _ at heq
  have hug := P.grade hu hg (by omega : 1 < m)
  rw [show m+(d+1)-1 = m+d by omega] at hug
  have he' : P.probe 0 (P.comp j (P.comp 1 u g) y) = P.probe 0 (P.comp j x y) := by
    rw [P.probe_sub, ← LinearMap.sub_apply, ← map_sub]
    have hu' := (P.space _).sub_mem hug hx
    have hh := P.probe_sub.mp heq
    by_cases h0 : j = 0
    · subst j
      exact P.dead_below hu' hy (by omega : 0 < m+d) (by omega : 0 < n) hh
    exact P.dead_side hu' hy (by omega) (by omega) (Ne.symm h0) hh
  rw [← he']
  have aux (k : ℕ) (hk : k < m) (hne : 1 ≠ k) :
      P.probe 0 (P.comp k (P.comp 1 u g) y) ∈ P.shift g (m+n-1) := by
    obtain ⟨s,hs,h0,e⟩ := P.par hu hg hy (by omega : 1 < m) hk hne
    rw [show m+(d+1)+n-2 = m+n-1+d by omega] at hs
    rw [e]
    exact P.shift_perm ht (by omega) hd (P.grade hu hy hk) hg hs (h0 0 (by omega))
  by_cases hj0 : j = 0
  · exact aux _ (by omega) (by omega)
  rw [show j = 1 by omega, P.side_move ht (by omega) hn hug hy]
  exact aux 2 (by omega) (by decide)

private lemma shift_advance {M} (hg' : P.Generated M) (ht : P.Thin)
    {d g n} (hd : 0 < d) (hg : g ∈ P.space (d+1)) (hn : 5+M ≤ n)
    (prev : ∀ k, k < n → n ≤ k+M → P.marked (k+d) ≤ P.shift g k) :
    P.marked (n+d) ≤ P.shift g n := by
  apply Submodule.map_le_iff_le_comap.mpr
  apply (hg'.2 _ (by omega)).trans
  apply Submodule.span_le.mpr
  rintro _ ⟨m,hm,l,hl,hl',e,x,hx,y,hy,i,hi,s,hs,rfl⟩
  change P.probe 0 _ ∈ P.shift g n
  rw [← e] at hs
  obtain ⟨j,hj,u,hu,v,hv,h⟩ := P.mark_graft ht (by omega) hl hx hy hi hs
  rw [h]
  have hu' : u ∈ P.space (m-d+d) := by rw [Nat.sub_add_cancel (by omega : d ≤ m)]; exact hu
  have hprev := prev (m-d) (by omega) (by omega)
  have hshift := P.shift_insert ht (by omega) hl hd hg hu' hv hj
    (hprev (Submodule.mem_map_of_mem hu'))
  rw [show m-d+l-1 = n by omega] at hshift
  exact hshift

end Symmetric

/- A positive jump in every bounded interval of a nondecreasing
shifted dimension sequence forces quadratic cumulative growth. -/
private lemma slow_strip {h : ℕ → ℕ} {d : ℕ} (hd : 0 < d) (hh : Slow 2 h)
    (hm : ∀ n ≥ 5, h n ≤ h (n+d)) (M : ℕ) :
    ∃ a ≥ 5, ∀ n ≥ a, n ≤ a+M → h (n+d) ≤ h n := by
  by_contra! hn
  let W (n : ℕ) := total h (n+d) - total h n
  have hw (n : ℕ) : total h (n+d) = total h n + W n :=
    (Nat.add_sub_of_le (total_mono h (show n ≤ n+d by omega))).symm
  have he (n : ℕ) : W (n+1) + h n = W n + h (n+d) := by
    have h0 := hw n
    have h1 := hw (n+1)
    rw [show n+1+d = n+d+1 by omega] at h1
    unfold total at h0 h1
    rw [Finset.sum_range_succ, Finset.sum_range_succ] at h1
    omega
  have mon {a b : ℕ} (ha : 5 ≤ a) (hab : a ≤ b) : W a ≤ W b := by
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ b hb ih =>
      have := he b
      have := hm b (by omega)
      omega
  have inc (k : ℕ) : k ≤ W (5+k*(M+1)) := by
    induction k with
    | zero => omega
    | succ k ih =>
      obtain ⟨n,hl,hu,hle⟩ := hn (5+k*(M+1)) (by omega)
      rw [Nat.succ_mul]
      have := mon (by omega) hl
      have := he n
      have := mon (by omega : 5 ≤ n+1) (show n+1 ≤ 5+(k*(M+1)+(M+1)) by omega)
      omega
  obtain ⟨N,hN⟩ := hh.rescaled 1 (M+d+6) (by omega)
  let k := N+1
  let a := 5+k*(M+1)
  have ha : 5 ≤ a := by unfold a; omega
  have hW : k ≤ W a := inc k
  have low (i : ℕ) : i*k ≤ total h (a+i*d) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.succ_mul,Nat.succ_mul,← add_assoc a (i*d) d,hw]
      exact Nat.add_le_add ih (hW.trans (mon ha (by omega)))
  have hN' := hN k (by unfold k; omega)
  rw [one_mul, sq] at hN'
  have hle : a+k*d ≤ (M+d+6)*k := by
    have : k ≥ 1 := by unfold k; omega
    unfold a
    nlinarith
  exact hN'.not_ge ((low k).trans (total_mono _ hle))

namespace Symmetric
variable (P : Symmetric K V)

private lemma eventual_shift {M d g} (hp : P.Prime) (hg' : P.Generated M)
    (ht : P.Thin) (hslow : Slow 2 P.mdim) (hd : 0 < d) (hg : g ∈ P.space (d+1))
    (hs : P.Side g) : ∃ a ≥ 5, ∀ n ≥ a, P.marked (n+d) ≤ P.shift g n := by
  have mono (n : ℕ) (hn : 5 ≤ n) : P.mdim n ≤ P.mdim (n+d) := by
    rw [← P.shift_rank hp ht hg hd hs hn]
    exact Submodule.finrank_mono (P.shift_le hg hn)
  obtain ⟨a,ha,hA⟩ := slow_strip hd hslow mono M
  refine ⟨a,ha,?_⟩
  intro n hn
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hle : n ≤ a+M
    · have hn5 : 5 ≤ n := by omega
      apply le_of_eq
      symm
      exact Submodule.eq_of_le_of_finrank_le (P.shift_le hg hn5)
        (by rw [P.shift_rank hp ht hg hd hs hn5]; exact hA n hn hle)
    exact P.shift_advance hg' ht hd hg (by omega)
      (fun k hk hk' => ih k hk (by omega))

private lemma bound_shift {d g a} (hp : P.Prime) (ht : P.Thin)
    (hd : 0 < d) (hg : g ∈ P.space (d+1)) (hs : P.Side g)
    (ha : 5 ≤ a) (hA : ∀ n ≥ a, P.marked (n+d) ≤ P.shift g n) :
    ∀ n, P.mdim n ≤ total P.mdim (a+d) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < a+d
    · have := total_step P.mdim (Nat.zero_le n) h
      omega
    have h0 : n = n-d+d := (Nat.sub_add_cancel (by omega : d ≤ n)).symm
    have e := le_antisymm (hA (n-d) (by omega)) (P.shift_le hg (by omega))
    have h1 := P.shift_rank hp ht hg hd hs (show 5 ≤ n-d by omega)
    rw [← e, ← h0] at h1
    exact h1.le.trans (ih (n-d) (by omega))

private lemma extend_tests {m f d g a} (hm : 2 ≤ m) (hf : f ∈ P.space m)
    (hd : 0 < d) (hg : g ∈ P.space (d+1)) (ha : 5 ≤ a)
    (hA : ∀ n ≥ a, P.marked (n+d) ≤ P.shift g n)
    (hsmall : ∀ r, 5 ≤ r → r < a+d → ∀ z ∈ P.space r, P.dead 0 (P.comp 0 f z)) :
    ∀ r ≥ 5, ∀ z ∈ P.space r, P.dead 0 (P.comp 0 f z) := by
  intro r hr
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro z hz
    by_cases h : r < a+d
    · exact hsmall r hr h z hz
    have h0 : r-d+d = r := by omega
    have h1 := hA (r-d) (by omega)
    rw [h0] at h1
    obtain ⟨u,hu,he⟩ := h1 (Submodule.mem_map_of_mem hz)
    change P.probe 0 (P.comp 1 u g) = P.probe 0 z at he
    have hug := P.grade hu hg (by omega : 1 < r-d)
    rw [show r-d+(d+1)-1 = r by omega] at hug
    have hu' := ih (r-d) (by omega) (by omega) u hu
    have eq : P.probe 0 (P.comp 0 f (P.comp 1 u g)) = P.probe 0 (P.comp 0 f z) := by
      rw [P.probe_sub, ← map_sub]
      exact P.dead_above hf ((P.space r).sub_mem hug hz)
        (by omega : 0 < m) (by omega : 0 < r) (P.probe_sub.mp he)
    unfold dead
    rw [← eq, P.seq hf hu hg (by omega) (by omega)]
    exact P.dead_side (P.grade hf hu (by omega : 0 < m)) hg (by omega)
      (slot_lt (by omega : 0 < m) (by omega : 1 < r-d))
      (by simp [slot]; omega) hu'

private lemma test_all {m f} (hp : P.Prime) (ht : P.Thin) (hm : 2 ≤ m)
    (hf : f ∈ P.space m) (h : ∀ r ≥ 5, ∀ z ∈ P.space r, P.dead 0 (P.comp 0 f z)) :
    P.dead 0 f := by
  apply P.dead_iff.mpr
  intro y
  by_contra hne
  have hy := P.test_mem y
  have hn := y.hi
  have hfy := P.grade hf hy (by omega : 0 < m)
  have dfy := P.diff_lift hf (by omega : 0 < m) y.diff
  obtain ⟨r,hr,z,hz,H|H⟩ := hp hfy hy hne (by intro e; rw [e,map_zero] at hne; contradiction)
  · obtain ⟨p,hp',q,hq,hne'⟩ := H
    have dz := P.diff_lift hz hq y.diff
    rcases slot_partition (by omega : 0 < m) (by omega : 0 < y.n) hp' with
      ⟨hpm,hp0⟩|⟨a,ha,e⟩
    · exact hne' (P.parallel_diff ht hf y.diff dz (by omega) hpm hp0.symm)
    subst p
    have sy := P.stable (swFits ha (by omega : 0 < y.n)) hy
    have hd := h _ hn _ sy
    rw [P.inner hf hy (by omega) ha (by omega)] at hd
    have hs := swFits (slot_lt (by omega : 0 < m) ha)
      (slot_lt (by omega : 0 < m) (by omega : 0 < y.n))
    have hd' := P.dead_perm hfy (slot_lt (by omega : 0 < m) ha) hs
    rw [swap_apply_left] at hd'
    exact hne' (P.dead_iff.mp (hd'.mp hd) ⟨_,by omega,_,dz⟩)
  · obtain ⟨p,hp',q,hq,hpq,hne'⟩ := H
    exact hne' (P.parallel_diff ht hz dfy y.diff hp' hq hpq)

private lemma selected_tests {m f d g a} (hp : P.Prime) (ht : P.Thin)
    (hm : 2 ≤ m) (hf : f ∈ P.space m)
    (hd : 0 < d) (hg : g ∈ P.space (d+1)) (ha : 5 ≤ a)
    (hA : ∀ n ≥ a, P.marked (n+d) ≤ P.shift g n)
    (h : ∀ j : P.BasisIndex (a+d), P.dead 0
      (P.comp 0 f (P.basis (j.1.val+2) j.2).val)) : P.dead 0 f := by
  apply P.test_all hp ht hm hf
  apply P.extend_tests hm hf hd hg ha hA
  intro r hr hr'
  have hall (t : Fin (a+d+1)) : ∀ w ∈ P.space (t.val+2), P.dead 0 (P.comp 0 f w) := by
    let L := ((P.probe 0).comp (P.comp 0 f)).domRestrict (P.space (t.val+2))
    have eq : L = 0 := (P.basis (t.val+2)).ext fun j => h ⟨t,j⟩
    intro w hw
    exact DFunLike.congr_fun eq ⟨w,hw⟩
  simpa only [Nat.sub_add_cancel (by omega : 2 ≤ r)] using hall ⟨r-2,by omega⟩

/- The shift makes maps out of finitely many degrees sufficient to
separate operations. There are n choices of marked input in arity n. -/
private lemma shifted_bound {d g a} (hp : P.Prime) (ht : P.Thin)
    (hd : 0 < d) (hg : g ∈ P.space (d+1)) (hs : P.Side g)
    (ha : 5 ≤ a) (hA : ∀ n ≥ a, P.marked (n+d) ≤ P.shift g n)
    {m x} (hm : 5 ≤ m) (hx : x ∈ P.space m) (hx0 : ¬ P.dead 0 x)
    (y : P.Test) (hy : y.v ≠ 0) (n : ℕ) (hn : 2 ≤ n) :
    P.toAction.dim n ≤ total P.mdim (a+d) +
      n * Fintype.card (P.BasisIndex (a+d)) * total P.mdim (a+d) := by
  have := P.finite n
  let F := (P.probe 0).comp (P.comp 1 x)
  let X := P.space n ⊓ LinearMap.ker F
  have base : finrank K ((P.space n).map F) ≤ total P.mdim (a+d) := by
    apply le_trans _ (P.bound_shift hp ht hd hg hs ha hA (m+n-1))
    apply Submodule.finrank_mono
    rintro _ ⟨f,hf,rfl⟩
    exact ⟨_, P.grade hx hf (by omega : 1 < m),rfl⟩
  rw [Action.dim, ← split_rank (P.space n) F]
  apply Nat.add_le_add base
  let ι := Fin n × P.BasisIndex (a+d)
  let L (p : ι) := (P.probe 0).comp (((P.comp 0).flip
    (P.basis (p.2.1.val+2) p.2.2).val).comp (P.S p.1.val 0))
  let D (p : ι) := n+(p.2.1.val+2)-1
  have hmem (p : ι) (f : V) (hf : f ∈ X) : L p f ∈ P.marked (D p) :=
    ⟨_, P.grade (P.toAction.S_mem p.1.isLt (by omega : 0 < n) hf.1)
      (P.basis _ p.2.2).property (by omega : 0 < n), rfl⟩
  have hker (f : V) (hf : f ∈ X) (hLf : ∀ p, L p f = 0) : f = 0 := by
    apply P.separate hp hf.1 (P.side_vanish hp ht hm hx hx0 hn hf.1 hf.2) _ y hy
    intro i hi
    have he := P.dead_perm hf.1 hi (swFits hi (by omega : 0 < n))
    rw [swap_apply_left] at he
    apply he.mp
    exact P.selected_tests hp ht hn (P.toAction.S_mem hi (by omega : 0 < n) hf.1)
      hd hg ha hA (fun j => hLf (⟨i,hi⟩,j))
  have hc := rank_cover X (LinearMap.id : V →ₗ[K] V) L
    (fun p => P.marked (D p)) hmem hker
  rw [Submodule.map_id] at hc
  apply hc.trans
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun (p : ι) _ =>
    P.bound_shift hp ht hd hg hs ha hA (D p))
  simpa [ι,mdim] using hsum

end Symmetric

def Quadratic (h : ℕ → ℕ) : Prop := ∃ c : ℕ, ∀ n, total h n ≤ c*(n+1)^2

private lemma linear_components {h : ℕ → ℕ} (B C : ℕ) (hb : ∀ i ≥ B, h i ≤ C*(i+1)) :
    Quadratic h := by
  refine ⟨total h B + C, fun n => ?_⟩
  have hle (i : ℕ) (_hi : i ∈ Finset.range n) : h i ≤ (total h B + C)*(n+1) := by
    have hi := Finset.mem_range.mp _hi
    by_cases he : B ≤ i
    · exact (hb i he).trans (Nat.mul_le_mul (by omega) (by omega))
    have hh := total_step h (Nat.zero_le i) (by omega : i < B)
    exact (show h i ≤ total h B + C by omega).trans
      (Nat.le_mul_of_pos_right _ (by omega))
  have hh := Finset.sum_le_sum hle
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at hh
  exact hh.trans (by nlinarith)

namespace Symmetric
variable (P : Symmetric K V)

private lemma has_side_gap {M} (hp : P.Prime) (hg' : P.Generated M)
    (ht : P.Thin) (hs : Slow 3 P.toAction.dim) (hn : ¬ P.TrivialAlt)
    {k g} (hk : 2 ≤ k) (hg : g ∈ P.space k) (hs' : P.Side g) :
    Quadratic P.toAction.dim := by
  let d := k-1
  have hd : 0 < d := by unfold d; omega
  have hg0 : g ∈ P.space (d+1) := by rw [show d+1 = k by unfold d; omega]; exact hg
  obtain ⟨a,ha,hA⟩ := P.eventual_shift hp hg' ht (P.slow_marked hp hg' ht hs hn) hd hg0 hs'
  obtain ⟨m,hm,x,hx,hx0,_⟩ := P.witness hp hg' ht hn
  obtain ⟨y,hy⟩ := P.high_diff hp hg' hn
  let C := total P.mdim (a+d)
  let J := Fintype.card (P.BasisIndex (a+d))
  apply linear_components 2 (C + J*C)
  intro n hn'
  apply (P.shifted_bound hp ht hd hg0 hs' ha hA hm hx hx0 y hy n hn').trans
  change C + n*J*C ≤ _
  nlinarith

/-- Graded ideals for the associative product at the zeroth slot. -/
private structure Cuts where
  J : ℕ → Submodule K V
  sub : ∀ n, J n ≤ P.space n
  left : ∀ {m n x y}, 0 < m → 0 < n → x ∈ P.space m → y ∈ J n →
    P.comp 0 x y ∈ J (m+n-1)
  right : ∀ {m n x y}, 0 < m → 0 < n → x ∈ J m → y ∈ P.space n →
    P.comp 0 x y ∈ J (m+n-1)

private lemma unit_mem : P.unit ∈ P.space 1 := by
  rw [P.connected]
  exact Submodule.mem_span_singleton_self _

private lemma zero_arity {x} (hx : x ∈ P.space 0) : x = 0 := by
  rw [P.no_nullary] at hx
  exact hx

private def cumulativeSpace {W : Type*} [AddCommGroup W] [Module K W]
    (Y : ℕ → Submodule K W) : ℕ → Submodule K W
  | 0 => ⊥
  | n+1 => cumulativeSpace Y n ⊔ Y n

private lemma cumulative_le {W : Type*} [AddCommGroup W] [Module K W]
    (Y : ℕ → Submodule K W) (n : ℕ) (U : Submodule K W) :
    cumulativeSpace Y n ≤ U ↔ ∀ i < n, Y i ≤ U := by
  induction n with
  | zero => simp [cumulativeSpace]
  | succ n ih =>
    rw [cumulativeSpace, sup_le_iff, ih]
    constructor
    · rintro ⟨h1,h2⟩ i hi
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with e|h
      · exact e.symm ▸ h2
      exact h1 _ h
    · intro h
      exact ⟨fun i hi => h i (by omega), h n (by omega)⟩

private lemma cumulative_finite {W : Type*} [AddCommGroup W] [Module K W]
    (Y : ℕ → Submodule K W) (hfin : ∀ i, Module.Finite K (Y i)) (n : ℕ) :
    Module.Finite K (cumulativeSpace Y n) := by
  induction n with
  | zero => rw [cumulativeSpace]; infer_instance
  | succ n ih => rw [cumulativeSpace]; have := hfin n; infer_instance

private lemma cumulative_rank {W : Type*} [AddCommGroup W] [Module K W]
    (Y : ℕ → Submodule K W) (hfin : ∀ i, Module.Finite K (Y i))
    (hind : iSupIndep Y) (n : ℕ) :
    finrank K (cumulativeSpace Y n) = total (fun i => finrank K (Y i)) n := by
  induction n with
  | zero => rw [cumulativeSpace, finrank_bot]; simp [total]
  | succ n ih =>
    have := cumulative_finite Y hfin n
    have := hfin n
    have hd : Disjoint (cumulativeSpace Y n) (Y n) := by
      apply Disjoint.symm
      apply (iSupIndep_def.mp hind n).mono_right
      apply (cumulative_le _ _ _).mpr
      intro i hi
      exact le_iSup_of_le i (le_iSup_of_le (Ne.symm (ne_of_gt hi)) le_rfl)
    have hh := Submodule.finrank_sup_add_finrank_inf_eq (cumulativeSpace Y n) (Y n)
    rw [hd.eq_bot, ih] at hh
    rw [cumulativeSpace, total, Finset.sum_range_succ]
    simpa only [total,finrank_bot,Nat.add_zero] using hh

namespace Cuts
variable {P} (Q : P.Cuts)

private def allCuts := ⨆ n, Q.J n
private abbrev proj := Q.allCuts.mkQ
private def level (n : ℕ) := (P.space n).map Q.proj
private def dim (n : ℕ) := finrank K (Q.level n)

private lemma sum_le (i : ℕ) : Q.J i ≤ Q.allCuts := le_iSup Q.J i

private lemma cofactor {i x} (hx : x ∈ P.space i)
    (hh : Q.proj x ∈ (⨆ j, ⨆ (_ : j ≠ i), Q.level j)) :
    x ∈ Q.J i := by
  let Y := ⨆ j, ⨆ (_ : j ≠ i), P.space j
  have hco : Q.allCuts ≤ Q.J i ⊔ Y := by
    apply iSup_le
    intro j
    by_cases e : j = i
    · rw [e]; exact le_sup_left
    exact le_sup_of_le_right (le_iSup_of_le j (le_iSup_of_le e (Q.sub j)))
  have hmap : Y.map Q.proj = ⨆ j, ⨆ (_ : j ≠ i), Q.level j := by
    unfold Y level
    simp only [Submodule.map_iSup]
  rw [← hmap] at hh
  obtain ⟨z,hz,heq⟩ := hh
  have hdiff : x-z ∈ Q.allCuts := by
    rw [← Submodule.ker_mkQ Q.allCuts, LinearMap.mem_ker, map_sub, sub_eq_zero]
    exact heq.symm
  obtain ⟨u,hu,v,hv,hvu⟩ := Submodule.mem_sup.mp (hco hdiff)
  have hxu : x - u = v + z := by rw [sub_eq_iff_eq_add.mp hvu.symm]; abel
  have hn := (P.space i).sub_mem hx (Q.sub i hu)
  have he := Submodule.disjoint_def.mp (iSupIndep_def.mp P.independent i) (x-u) hn
    (by rw [hxu]; exact Y.add_mem hv hz)
  exact (sub_eq_zero.mp he).symm ▸ hu

private lemma independent : iSupIndep Q.level := by
  rw [iSupIndep_def]
  intro i
  rw [Submodule.disjoint_def]
  rintro _ ⟨x,hx,rfl⟩ hh
  exact (Submodule.Quotient.mk_eq_zero _).mpr (Q.sum_le _ (Q.cofactor hx hh))

private lemma dim_eq (n : ℕ) :
    Q.dim n + finrank K (Q.J n) = P.toAction.dim n := by
  have := P.finite n
  have h : P.space n ⊓ LinearMap.ker Q.proj = Q.J n := by
    apply le_antisymm
    · intro x hx
      apply Q.cofactor hx.1
      rw [LinearMap.mem_ker.mp hx.2]
      exact zero_mem _
    rw [proj, Submodule.ker_mkQ]
    exact le_inf (Q.sub n) (Q.sum_le n)
  have he := split_rank (P.space n) Q.proj
  rw [h] at he
  exact he

private instance level_finite (n : ℕ) : Module.Finite K (Q.level n) := by
  have := P.finite n
  exact Module.Finite.map _ _

private lemma left_desc {m x} (hm : 0 < m) (hx : x ∈ P.space m) :
    ∃ L : (V ⧸ Q.allCuts) →ₗ[K] (V ⧸ Q.allCuts), ∀ y, L (Q.proj y) = Q.proj (P.comp 0 x y) := by
  have h : Q.allCuts ≤ Q.allCuts.comap (P.comp 0 x) := by
    apply iSup_le
    intro n y hy
    by_cases hn : 0 < n
    · exact Q.sum_le _ (Q.left hm hn hx hy)
    have he := P.zero_arity (show y ∈ P.space 0 from
      (show n = 0 by omega) ▸ Q.sub n hy)
    rw [he]; exact zero_mem _
  exact ⟨Q.allCuts.mapQ Q.allCuts _ h, fun _ => rfl⟩

private lemma right_desc {n y} (hn : 0 < n) (hy : y ∈ P.space n) :
    ∃ L : (V ⧸ Q.allCuts) →ₗ[K] (V ⧸ Q.allCuts), ∀ x, L (Q.proj x) = Q.proj (P.comp 0 x y) := by
  have h : Q.allCuts ≤ Q.allCuts.comap ((P.comp 0).flip y) := by
    apply iSup_le
    intro m x hx
    by_cases hm : 0 < m
    · exact Q.sum_le _ (Q.right hm hn hx hy)
    have he := P.zero_arity (show x ∈ P.space 0 from
      (show m = 0 by omega) ▸ Q.sub m hx)
    rw [he]; exact zero_mem _
  exact ⟨Q.allCuts.mapQ Q.allCuts _ h, fun _ => rfl⟩

end Cuts

private abbrev Alphabet (B : ℕ) := Fin (Fintype.card (P.BasisIndex B))

private def decodeLetter (B : ℕ) : P.Alphabet B ≃ P.BasisIndex B :=
  (Fintype.equivFin _).symm

private def weight {B : ℕ} (a : P.Alphabet B) := (P.decodeLetter B a).1.val + 1

private def basisVector {B : ℕ} (j : P.BasisIndex B) : V :=
  (P.basis (j.1.val+2) j.2).val

private def letter {B : ℕ} (a : P.Alphabet B) : V :=
  P.basisVector (P.decodeLetter B a)

private lemma letter_mem {B} (a : P.Alphabet B) :
    P.letter a ∈ P.space (P.weight a + 1) :=
  (P.basis _ (P.decodeLetter B a).2).property

private def ar {B} : List (P.Alphabet B) → ℕ
  | [] => 1
  | a :: w => P.weight a + ar w

private def value {B} : List (P.Alphabet B) → V
  | [] => P.unit
  | a :: w => P.comp 0 (P.letter a) (value w)

private lemma ar_bounds {B} (w : List (P.Alphabet B)) :
    0 < P.ar w ∧ P.ar w ≤ (B+1)*w.length+1 := by
  induction w with
  | nil => simp [ar]
  | cons a w ih =>
    rw [ar, List.length_cons, Nat.mul_succ]
    unfold weight
    omega

private lemma val_mem {B} (w : List (P.Alphabet B)) : P.value w ∈ P.space (P.ar w) := by
  induction w with
  | nil => exact P.unit_mem
  | cons a w ih =>
    rw [value,ar]
    have h := P.grade (P.letter_mem a) ih (by omega : 0 < P.weight a + 1)
    rw [show P.weight a+1+P.ar w-1 = P.weight a + P.ar w by omega] at h
    exact h

private lemma val_append {B} (u v : List (P.Alphabet B)) :
    P.value (u ++ v) = P.comp 0 (P.value u) (P.value v) := by
  induction u with
  | nil => exact (P.left_unit (P.val_mem v)).symm
  | cons a u ih =>
    rw [List.cons_append,value,value,ih,
      P.seq (P.letter_mem a) (P.val_mem u) (P.val_mem v)
        (by omega : 0 < P.weight a + 1) (P.ar_bounds u).1]
    rfl

namespace Cuts
variable {P} (Q : P.Cuts)

private def ev (B : ℕ) (w : List (P.Alphabet B)) : V ⧸ Q.allCuts := Q.proj (P.value w)

private lemma ev_context (B : ℕ) (p t : List (P.Alphabet B)) :
    ∃ L : (V ⧸ Q.allCuts) →ₗ[K] (V ⧸ Q.allCuts), ∀ w,
      L (Q.ev B w) = Q.ev B (p ++ w ++ t) := by
  obtain ⟨L,hL⟩ := Q.left_desc (P.ar_bounds p).1 (P.val_mem p)
  obtain ⟨R,hR⟩ := Q.right_desc (P.ar_bounds t).1 (P.val_mem t)
  refine ⟨R.comp L, fun w => ?_⟩
  rw [LinearMap.comp_apply, ev, hL, hR, ev, P.val_append, P.val_append]

private lemma upper_word (B n : ℕ) :
    finrank K (wordSpace K (Q.ev B) n) ≤ total Q.dim ((B+1)*n+2) := by
  let r := (B+1)*n+2
  have := cumulative_finite Q.level Q.level_finite r
  rw [show total Q.dim ((B+1)*n+2) = finrank K (cumulativeSpace Q.level r) from
    (cumulative_rank Q.level Q.level_finite Q.independent r).symm]
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨w,hw,rfl⟩
  have hw' : w.length ≤ n := hw
  have hle : P.ar w < r := by
    have := (P.ar_bounds w).2
    have := Nat.mul_le_mul_left (B+1) hw'
    unfold r
    omega
  have hsub := (cumulative_le Q.level r _).mp (le_refl _) (P.ar w) hle
  exact hsub (Submodule.mem_map_of_mem (P.val_mem w))

private lemma word_product {B m k i j : ℕ} {x y : V} (_hi : 0 < i) (hj : 0 < j)
    (_hx : x ∈ P.space i) (hy : y ∈ P.space j)
    (hx' : Q.proj x ∈ wordSpace K (Q.ev B) m)
    (hy' : Q.proj y ∈ wordSpace K (Q.ev B) k) :
    Q.proj (P.comp 0 x y) ∈ wordSpace K (Q.ev B) (m+k) := by
  obtain ⟨R,hR⟩ := Q.right_desc hj hy
  rw [← hR]
  have aux : wordSpace K (Q.ev B) m ≤ (wordSpace K (Q.ev B) (m+k)).comap R := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u,hu,rfl⟩
    change R (Q.proj (P.value u)) ∈ wordSpace K (Q.ev B) (m+k)
    rw [hR]
    obtain ⟨L,hL⟩ := Q.left_desc (P.ar_bounds u).1 (P.val_mem u)
    rw [← hL]
    have aux' : wordSpace K (Q.ev B) k ≤ (wordSpace K (Q.ev B) (m+k)).comap L := by
      apply Submodule.span_le.mpr
      rintro _ ⟨v,hv,rfl⟩
      change L (Q.proj (P.value v)) ∈ wordSpace K (Q.ev B) (m+k)
      rw [hL, ← P.val_append]
      have hlen : (u ++ v).length ≤ m+k := by
        rw [List.length_append]
        exact Nat.add_le_add hu hv
      exact Submodule.subset_span ⟨u++v,hlen,rfl⟩
    exact aux' hy'
  exact aux hx'

private def ProductGenerated (B : ℕ) : Prop :=
  ∀ n > B, Q.level n ≤ Submodule.span K
    {w | ∃ m ≥ 2, ∃ k ≥ 2, m+k-1 = n ∧ ∃ x ∈ P.space m, ∃ y ∈ P.space k,
      w = Q.proj (P.comp 0 x y)}

private lemma space_mono {B i j : ℕ} (h : i ≤ j) :
    wordSpace K (Q.ev B) i ≤ wordSpace K (Q.ev B) j :=
  Submodule.span_mono (Set.image_mono (fun _ hw => Nat.le_trans hw h))

private lemma single_letter (B : ℕ) (t : P.BasisIndex B) :
    Q.proj (P.basisVector t) ∈ wordSpace K (Q.ev B) 1 := by
  obtain ⟨a,rfl⟩ := (P.decodeLetter B).surjective t
  have he : P.value [a] = P.letter a := by
    rw [value, value, P.right_unit (P.letter_mem a) (by omega)]
  change Q.proj (P.letter a) ∈ _
  rw [← he]
  exact Submodule.subset_span ⟨[a], show [a].length ≤ 1 from le_rfl, rfl⟩

private lemma basis_in (B : ℕ) (k : Fin (B+1)) :
    Q.level (k.val+2) ≤ wordSpace K (Q.ev B) 1 := by
  let U := (wordSpace K (Q.ev B) 1).comap (Q.proj.domRestrict (P.space (k.val+2)))
  have ht : ⊤ ≤ U := by
    rw [← (P.basis (k.val+2)).span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    change Q.proj ((P.basis (k.val+2) j).val) ∈ wordSpace K (Q.ev B) 1
    have h := Q.single_letter B ⟨k,j⟩
    unfold basisVector at h
    exact h
  rintro _ ⟨x,hx,rfl⟩
  exact ht (show (⟨x,hx⟩ : P.space (k.val+2)) ∈ (⊤ : Submodule K (P.space (k.val+2))) from
    Submodule.mem_top)

private lemma generation {B} (hgen : Q.ProductGenerated B) (n : ℕ) :
    Q.level n ≤ wordSpace K (Q.ev B) (n-1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ B
    · by_cases hn0 : n = 0
      · subst n
        simp [level, P.no_nullary]
      by_cases hn1 : n = 1
      · subst n
        apply Submodule.map_le_iff_le_comap.mpr
        rw [P.connected]
        apply Submodule.span_le.mpr
        rintro _ (rfl : _ = P.unit)
        exact Submodule.subset_span ⟨[],Nat.zero_le _,rfl⟩
      have h := Q.basis_in B ⟨n-2,by omega⟩
      change Q.level (n-2+2) ≤ _ at h
      rw [Nat.sub_add_cancel (by omega : 2 ≤ n)] at h
      exact h.trans (Q.space_mono (by omega))
    apply (hgen n (by omega)).trans
    apply Submodule.span_le.mpr
    rintro _ ⟨m,hm,k,hk,e,x,hx,y,hy,rfl⟩
    have hw := Q.word_product (by omega : 0 < m) (by omega : 0 < k) hx hy
      ((ih m (by omega)) (Submodule.mem_map_of_mem hx))
      ((ih k (by omega)) (Submodule.mem_map_of_mem hy))
    exact Q.space_mono (by omega : m-1+(k-1) ≤ n-1) hw

private lemma gap {B} (hgen : Q.ProductGenerated B) (h : Slow 2 Q.dim) :
    ∃ C, ∀ n, total Q.dim n ≤ C*(n+1) := by
  have hw (c : ℕ) : ∃ N, ∀ n ≥ N, c * finrank K (wordSpace K (Q.ev B) n) < n^2 := by
    obtain ⟨N,hN⟩ := h.rescaled c (B+3) (by omega)
    refine ⟨N+1,fun n hn => ?_⟩
    have he : (B+1)*n+2 ≤ (B+3)*n := by nlinarith
    exact lt_of_le_of_lt (Nat.mul_le_mul_left c
      ((Q.upper_word B n).trans (total_mono _ he))) (hN n (by omega))
  obtain ⟨C,hC⟩ := word_gap K (Q.ev B) (Q.ev_context B) hw
  refine ⟨C,fun n => ?_⟩
  have : Module.Finite K (wordSpace K (Q.ev B) n) :=
    FiniteDimensional.span_of_finite K ((List.finite_length_le (P.Alphabet B) n).image
    (Q.ev B))
  have hle : cumulativeSpace Q.level n ≤ wordSpace K (Q.ev B) n :=
    (cumulative_le _ _ _).mpr (fun i hi => (Q.generation hgen i).trans
      (Q.space_mono (by omega)))
  have h' := Submodule.finrank_mono hle
  rw [cumulative_rank Q.level Q.level_finite Q.independent] at h'
  exact h'.trans (hC n)

end Cuts

/- The first associative quotient is by the kernel of the marked tests. -/
private def markedCuts : P.Cuts where
  J n := P.space n ⊓ LinearMap.ker (P.probe 0)
  sub _ := inf_le_left
  left {m n x y} hm hn hx hy := by
    refine ⟨P.grade hx hy.1 hm,?_⟩
    have h := P.dead_above hx hy.1 hm hn hy.2
    rw [show slot m 0 0 = 0 from rfl] at h
    exact h
  right {m n x y} hm hn hx hy := by
    refine ⟨P.grade hx.1 hy hm,?_⟩
    have h := P.dead_below hx.1 hy hm hn hx.2
    rw [show slot m 0 0 = 0 from rfl] at h
    exact h

private lemma marked_dim : P.markedCuts.dim = P.mdim := by
  ext n
  have := P.finite n
  exact Nat.add_right_cancel ((P.markedCuts.dim_eq n).trans
    (split_rank (P.space n) (P.probe 0)).symm)

private lemma marked_eq {n x y} (hx : x ∈ P.space n) (hy : y ∈ P.space n)
    (he : P.probe 0 x = P.probe 0 y) : P.markedCuts.proj x = P.markedCuts.proj y := by
  rw [← sub_eq_zero, ← map_sub]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  exact P.markedCuts.sum_le n ⟨(P.space n).sub_mem hx hy,P.probe_sub.mp he⟩

private def NoSide := ∀ n ≥ 2, ∀ g ∈ P.space n, ¬ P.Side g

private lemma marked_generated {M} (hg : P.Generated M) (ht : P.Thin) (hno : P.NoSide) :
    P.markedCuts.ProductGenerated (M+4) := by
  intro n hn
  apply Submodule.map_le_iff_le_comap.mpr
  apply (hg.2 _ (by omega)).trans
  apply Submodule.span_le.mpr
  rintro _ ⟨m,hm,k,hk,hk',e,x,hx,y,hy,i,hi,s,hs,rfl⟩
  subst n
  have hmem := P.stable hs (P.grade hx hy hi)
  obtain ⟨j,hj,u,hu,v,hv,he⟩ := P.mark_graft ht (by omega) hk hx hy hi hs
  have h := P.marked_eq hmem (P.grade hu hv (by omega : j < m)) he
  rw [SetLike.mem_coe, Submodule.mem_comap,h]
  by_cases hj0 : j = 0
  · subst j
    exact Submodule.subset_span ⟨m,hm,k,hk,rfl,u,hu,v,hv,rfl⟩
  have hd : P.dead 0 (P.comp j u v) := by
    apply P.dead_iff.mpr
    intro z
    rw [P.par_zero hu hv (P.test_mem z) (by omega : j < m) (by omega : 0 < m) hj0]
    by_contra hne
    exact hno k hk v hv ⟨m,u,hu,z,0,by omega,j,by omega,Ne.symm hj0,hne⟩
  have hz := P.marked_eq (P.grade hu hv (by omega : j < m))
    ((P.space (m+k-1)).zero_mem) (by rw [map_zero]; exact hd)
  rw [hz,map_zero]
  exact zero_mem _

private lemma no_side_bound (hp : P.Prime) (hno : P.NoSide)
    (y : P.Test) (hy : y.v ≠ 0) (n : ℕ) (hn : 2 ≤ n) :
    P.toAction.dim n ≤ n * P.mdim n := by
  have := P.finite n
  let G (i : Fin n) := (P.probe 0).comp (P.S i.val 0)
  have hmem (i : Fin n) (x : V) (hx : x ∈ P.space n) : G i x ∈ P.marked n :=
    Submodule.mem_map_of_mem (P.toAction.S_mem i.isLt (by omega : 0 < n) hx)
  have hker (x : V) (hx : x ∈ P.space n) (h : ∀ i, G i x = 0) : x = 0 := by
    apply P.separate hp hx (hno n hn x hx) _ y hy
    intro i hi
    have he := P.dead_perm hx hi (swFits hi (by omega : 0 < n))
    rw [swap_apply_left] at he
    exact he.mp (h ⟨i,hi⟩)
  have h := rank_cover (P.space n) (LinearMap.id : V →ₗ[K] V) G (fun _ => P.marked n) hmem hker
  rw [Submodule.map_id] at h
  simpa [Action.dim,mdim] using h

private lemma no_side_gap {M} (hp : P.Prime) (hg : P.Generated M) (ht : P.Thin)
    (hs : Slow 3 P.toAction.dim) (hn : ¬ P.TrivialAlt) (hno : P.NoSide) :
    Quadratic P.toAction.dim := by
  have hslow := P.slow_marked hp hg ht hs hn
  obtain ⟨C,hC⟩ := P.markedCuts.gap (P.marked_generated hg ht hno)
    (by rw [P.marked_dim]; exact hslow)
  rw [P.marked_dim] at hC
  obtain ⟨y,hy⟩ := P.high_diff hp hg hn
  refine ⟨total P.toAction.dim 2 + C, fun n => ?_⟩
  by_cases h : 2 ≤ n
  · have hh := total_diff_le (f := P.toAction.dim) (g := P.mdim) (C := 1) (D := n)
        h (fun i hi hi' => by
          rw [one_mul]
          exact (P.no_side_bound hp hno y hy i hi).trans (Nat.mul_le_mul_right _ hi'.le))
    have h' := Nat.mul_le_mul_left n (hC n)
    simp only [one_mul] at hh
    rw [add_mul]
    apply hh.trans
    apply Nat.add_le_add
    · exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _))
    exact h'.trans ((Nat.mul_le_mul_right _ (show n ≤ n+1 by omega)).trans (le_of_eq (by ring)))
  have h' := total_mono P.toAction.dim (show n ≤ 2 by omega)
  exact h'.trans ((Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _))))

private lemma alt_three (h : P.TrivialAlt) {m x i j k}
    (hx : x ∈ P.space m) (hi : i < m) (hj : j < m) (hk : k < m)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    P.rho (swap i j * swap j k) x = x := by
  have hc := h m _ ⟨i,hi,j,hj,k,hk,hij,hik,hjk,_,P.toAction.S_mem hj hk hx,rfl⟩
  change P.S i j (P.S j k x) - P.S j k (P.S j k x) = 0 at hc
  rw [P.toAction.S_twice, sub_eq_zero] at hc
  rw [P.toAction.mul_act]
  exact hc

private lemma relocate (h : P.TrivialAlt) {m n x y i j}
    (hm : 3 ≤ m) (hn : 0 < n) (hx : x ∈ P.space m) (hy : y ∈ P.space n)
    (hi : i < m) (hj : j < m) :
    ∃ s, Fits (m+n-1) s ∧ P.comp j x y = P.rho s (P.comp i x y) := by
  by_cases he : i = j
  · subst j; exact ⟨1, fun _ _ => rfl, by rw [map_one]; rfl⟩
  obtain ⟨k,hk,hik,hjk⟩ : ∃ k < m, i ≠ k ∧ j ≠ k := by
    by_cases h0 : i ≠ 0 ∧ j ≠ 0
    · exact ⟨0,by omega,h0⟩
    by_cases h1 : i ≠ 1 ∧ j ≠ 1
    · exact ⟨1,by omega,h1⟩
    exact ⟨2,by omega,by omega,by omega⟩
  let s := swap i j * swap j k
  have hs : Fits m s := (swFits hi hj).mul (swFits hj hk)
  have hsi : s i = j := by
    rw [show s = swap i j * swap j k from rfl, Perm.mul_apply,
      swap_apply_of_ne_of_ne he hik,swap_apply_left]
  have he' := P.outer hx hy hi hs
  have h3 : P.rho s x = x := P.alt_three h hx hi hj hk he hik hjk
  rw [hsi,h3] at he'
  exact ⟨s, fun a ha => hs a (by omega), he'⟩

private lemma zero_move (h : P.TrivialAlt) {m n x y i j}
    (hm : 3 ≤ m) (hn : 0 < n) (hx : x ∈ P.space m) (hy : y ∈ P.space n)
    (hi : i < m) (hj : j < m) (he : P.comp i x y = 0) : P.comp j x y = 0 := by
  obtain ⟨s,_,eq⟩ := P.relocate h hm hn hx hy hi hj
  rw [eq, he, map_zero]

private lemma alt_cancel (hp : P.Prime) (h : P.TrivialAlt) {m n x y}
    (hm : 5 ≤ m) (hn : 2 ≤ n) (hx : x ∈ P.space m) (hy : y ∈ P.space n)
    (hne : y ≠ 0) (he : P.comp 0 x y = 0) : x = 0 := by
  by_contra hx0
  obtain ⟨r,hr,z,hz,H|H⟩ := hp hx hy hx0 hne
  · obtain ⟨i,hi,j,hj,h'⟩ := H
    rw [P.seq hx hz hy hi hj] at h'
    obtain ⟨k,hk,hik⟩ : ∃ k < m, i ≠ k := by
      by_cases h0 : i = 0
      · exact ⟨1,by omega,by omega⟩
      exact ⟨0,by omega,h0⟩
    apply h'
    apply P.zero_move h (by omega) (by omega) (P.grade hx hz hi) hy
      (by omega : k < m+r-1) (slot_lt hi hj)
    rw [P.par_zero hx hz hy hi hk hik,
      P.zero_move h (by omega) (by omega) hx hy (by omega) hk he, map_zero, LinearMap.zero_apply]
  · obtain ⟨i,hi,j,hj,_,h'⟩ := H
    apply h'
    have h0 := P.seq hz hx hy hi (by omega : 0 < m)
    rw [he, map_zero] at h0
    exact P.zero_move h (by omega) (by omega) (P.grade hz hx hi) hy
      (slot_lt hi (by omega : 0 < m)) (by omega) h0.symm

/- For alternating-trivial actions the other quotient is by the image
of multiplication by a single operation on the high-arity tail. -/
private def tailImage (d : ℕ) (t : V) (n : ℕ) : Submodule K V :=
  if 5+d ≤ n then (P.space (n-d)).map ((P.comp 0).flip t) else ⊥

private lemma tail_mem {d t m x} (hm : 5 ≤ m) (hx : x ∈ P.space m) :
    P.comp 0 x t ∈ P.tailImage d t (m+d) := by
  rw [tailImage, if_pos (by omega), Nat.add_sub_cancel]
  exact ⟨x,hx,rfl⟩

private lemma alt_right (h : P.TrivialAlt) {m n d x y t} (hm : 5 ≤ m) (hn : 0 < n)
    (hx : x ∈ P.space m) (hy : y ∈ P.space n) (ht : t ∈ P.space (d+1)) :
    P.comp 0 (P.comp 0 x t) y ∈ P.tailImage d t (m+n-1+d) := by
  have h0 : 0 < m := by omega
  have h1 : 1 < m := by omega
  have hxt := P.grade hx ht h0
  have hxy := P.grade hx hy h1
  obtain ⟨s,hs,hs'⟩ := P.relocate h (by omega) hn hxt hy
    (by omega : 1 < m+(d+1)-1) (by omega : 0 < m+(d+1)-1)
  obtain ⟨r,hr,_,he⟩ := P.par hx ht hy h0 h1 (by decide)
  rw [hs', he, ← P.toAction.mul_act]
  have hnew := P.grade hxy ht (by omega : 0 < m+n-1)
  rw [show m+(d+1)-1+n-1 = m+n-1+(d+1)-1 by omega] at hs
  rw [show m+(d+1)+n-2 = m+n-1+(d+1)-1 by omega] at hr
  rcases P.alt_perm h hnew (hs.mul hr) (by omega : 1 < m+n-1+(d+1)-1)
      (by omega : 2 < m+n-1+(d+1)-1) (by decide) with H|H
  · rw [H]; exact P.tail_mem (by omega) hxy
  rw [H, ← P.outer_fixed hxy ht (by omega : 0 < m+n-1)
    (by omega : 1 < m+n-1) (by omega : 2 < m+n-1) (by decide) (by decide)]
  exact P.tail_mem (by omega) (P.toAction.S_mem (by omega) (by omega) hxy)

private def altCuts (h : P.TrivialAlt) {d t} (ht : t ∈ P.space (d+1)) : P.Cuts where
  J := P.tailImage d t
  sub n := by
    unfold tailImage
    split
    · rintro _ ⟨u,hu,rfl⟩
      have hh := P.grade hu ht (by omega : 0 < n-d)
      rw [show n-d+(d+1)-1 = n by omega] at hh
      exact hh
    exact bot_le
  left {m n x y} hm _ hx hy := by
    unfold tailImage at hy
    split at hy
    · obtain ⟨u,hu,rfl⟩ := hy
      change P.comp 0 x (P.comp 0 u t) ∈ _
      rw [P.seq hx hu ht hm (by omega),show slot m 0 0 = 0 from rfl]
      have h0 := P.tail_mem (t := t) (d := d) (by omega) (P.grade hx hu hm)
      rw [show m+(n-d)-1+d = m+n-1 by omega] at h0
      exact h0
    rw [show y = 0 from hy, map_zero]
    exact zero_mem _
  right {m n x y} _ hn hx hy := by
    unfold tailImage at hx
    split at hx
    · obtain ⟨u,hu,rfl⟩ := hx
      have he := P.alt_right h (by omega) hn hu hy ht
      rw [show m-d+n-1+d = m+n-1 by omega] at he
      exact he
    rw [show x = 0 from hx, map_zero,LinearMap.zero_apply]
    exact zero_mem _

private lemma alt_dim (hp : P.Prime) (h : P.TrivialAlt) {d t} (hd : 0 < d)
    (ht : t ∈ P.space (d+1)) (hne : t ≠ 0) {m} (hm : 5 ≤ m) :
    (P.altCuts h ht).dim (m+d) + P.toAction.dim m = P.toAction.dim (m+d) := by
  have := P.finite m
  have he := (P.altCuts h ht).dim_eq (m+d)
  change (P.altCuts h ht).dim (m+d) + finrank K (P.tailImage d t (m+d)) = _ at he
  rw [tailImage,if_pos (by omega),Nat.add_sub_cancel,← LinearMap.range_domRestrict] at he
  have hi : Function.Injective (((P.comp 0).flip t).domRestrict (P.space m)) := by
    intro x y hxy
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply P.alt_cancel hp h hm (by omega) ((P.space m).sub_mem x.2 y.2) ht hne
    rw [map_sub,LinearMap.sub_apply,sub_eq_zero]
    exact hxy
  rw [LinearMap.finrank_range_of_inj hi] at he
  exact he

private lemma alt_generated {M} (hg : P.Generated M) (h : P.TrivialAlt) (Q : P.Cuts) :
    Q.ProductGenerated M := by
  intro n hn
  apply Submodule.map_le_iff_le_comap.mpr
  apply (hg.2 _ hn).trans
  apply Submodule.span_le.mpr
  rintro _ ⟨m,hm,k,hk,_,e,x,hx,y,hy,i,hi,s,hs,rfl⟩
  subst n
  have h0 : 0 < m := by omega
  have hr := swFits hi h0
  have hu := P.stable hr hx
  have he := P.outer hx hy hi hr
  rw [swap_apply_left] at he
  let r := swap i 0
  have hr' : Fits (m+k-1) r := fun j hj => hr j (by omega)
  have hh : P.rho s (P.comp i x y) = P.rho (s*r⁻¹) (P.comp 0 (P.rho r x) y) := by
    rw [show P.comp 0 (P.rho r x) y = _ from he, ← P.toAction.mul_act]
    exact congrArg (fun u => P.rho u (P.comp i x y)) (inv_mul_cancel_right s r).symm
  rw [SetLike.mem_coe, Submodule.mem_comap, hh]
  have hu' : P.rho r x ∈ P.space m := hu
  rcases P.alt_perm h (P.grade hu' hy h0) (hs.mul hr'.inv)
      (slot_lt h0 (by omega : 0 < k)) (slot_lt h0 (by omega : 1 < k))
      ((slot_inj h0).ne (by decide)) with H|H
  · rw [H]
    exact Submodule.subset_span ⟨m,hm,k,hk,rfl,_,hu',y,hy,rfl⟩
  rw [H]
  apply Submodule.subset_span
  exact ⟨m,hm,k,hk,rfl,_,hu',_,P.toAction.S_mem (by omega : 0 < k)
    (by omega : 1 < k) hy,congrArg Q.proj (P.inner hu' hy h0 (by omega) (by omega)).symm⟩

end Symmetric

private lemma telescope {p q : ℕ → ℕ} {d : ℕ}
    (he : ∀ m ≥ 5, q (m+d) + p m = p (m+d)) (n : ℕ) (hn : 5 ≤ n) :
    total q (n+d) + total p n + total p (5+d) =
      total p (n+d) + total q (5+d) + total p 5 := by
  induction n, hn using Nat.le_induction with
  | base => omega
  | succ n hn ih =>
    have ht := he n hn
    rw [show n+1+d = n+d+1 by omega]
    unfold total at ih ⊢
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    omega

private lemma slow_difference {p q : ℕ → ℕ} {d : ℕ}
    (he : ∀ m ≥ 5, q (m+d) + p m = p (m+d)) (hs : Slow 3 p) :
    Slow 2 q := by
  let R := total q (5+d) + total p 5
  have bound (n : ℕ) (hn : 5 ≤ n) (k : ℕ) :
      k * total q n ≤ total p (n+k*d) + k*R := by
    induction k with
    | zero => simp
    | succ k ih =>
      have ht := telescope he (n+k*d) (by omega)
      have hq := total_mono q (show n ≤ n+k*d+d by omega)
      rw [Nat.succ_mul,Nat.succ_mul,Nat.succ_mul,← add_assoc n (k*d) d]
      unfold R at *
      omega
  intro c
  obtain ⟨N,hN⟩ := hs.rescaled (2*c) (d+1) (by omega)
  refine ⟨N+5+2*c*R, fun n hn => ?_⟩
  have hu := hN n (by omega)
  have hh := bound n (by omega) n
  rw [show n+n*d = (d+1)*n by ring] at hh
  have hn0 : 0 < n := by omega
  have hR : 2*c*R < n^2 :=
    lt_of_lt_of_le (by omega : 2*c*R < n) (Nat.le_self_pow (by decide : 2 ≠ 0) n)
  apply lt_of_mul_lt_mul_left' (a := n)
  nlinarith only [Nat.mul_le_mul_left (2*c) hh, hu, Nat.mul_lt_mul_of_pos_left hR hn0]

private lemma lift_linear {p q : ℕ → ℕ} {d : ℕ} (hd : 0 < d)
    (he : ∀ m ≥ 5, q (m+d) + p m = p (m+d))
    (hl : ∃ C, ∀ n, total q n ≤ C*(n+1)) : Quadratic p := by
  obtain ⟨C,hC⟩ := hl
  let R := total p (5+d)
  have bound (n : ℕ) : total p n ≤ R+n*(R+total q (n+d)) := by
    induction n with
    | zero => simp [total]
    | succ n ih =>
      by_cases h : n < 5
      · exact (total_mono p (show n+1 ≤ 5+d by omega)).trans (Nat.le_add_right _ _)
      have ht := telescope he n (by omega)
      have hp' := total_mono p (show n+1 ≤ n+d by omega)
      have hq := total_mono q (show n+d ≤ n+1+d by omega)
      have ha := Nat.mul_le_mul_left n (Nat.add_le_add (le_refl R) hq)
      rw [Nat.succ_mul]
      unfold R at *
      omega
  refine ⟨R+C*(d+1),fun n => ?_⟩
  have hq : total q (n+d) ≤ C*(d+1)*(n+1) :=
    (hC (n+d)).trans (by rw [mul_assoc]; apply Nat.mul_le_mul_left; nlinarith)
  calc
    _ ≤ _ := bound n
    _ ≤ R + n*(R+C*(d+1)*(n+1)) :=
      Nat.add_le_add (le_refl _) (Nat.mul_le_mul_left _ (Nat.add_le_add (le_refl _) hq))
    _ ≤ (R+C*(d+1))*(n+1)^2 := by
      have hb : R ≤ R*(n+1) := Nat.le_mul_of_pos_right _ (by omega)
      have hc : R ≤ (R+C*(d+1))*(n+1) :=
        hb.trans (Nat.mul_le_mul_right _ (by omega))
      have hh := Nat.add_le_add hc
        (Nat.mul_le_mul_left n (Nat.add_le_add hb (le_refl (C*(d+1)*(n+1)))))
      nlinarith only [hh]

namespace Symmetric

variable (P : Symmetric K V)

private lemma alt_gap {M} (hp : P.Prime) (hg : P.Generated M)
    (hs : Slow 3 P.toAction.dim) (ha : P.TrivialAlt) : Quadratic P.toAction.dim := by
  by_cases h : ∃ k ≥ 2, ∃ t ∈ P.space k, t ≠ 0
  · obtain ⟨k,hk,t,ht,hne⟩ := h
    let d := k-1
    have hd : 0 < d := by unfold d; omega
    have ht' : t ∈ P.space (d+1) := by rw [show d+1 = k by unfold d; omega]; exact ht
    let Q := P.altCuts ha ht'
    have he : ∀ m ≥ 5, Q.dim (m+d) + P.toAction.dim m = P.toAction.dim (m+d) :=
      fun _ hm => P.alt_dim hp ha hd ht' hne hm
    exact lift_linear hd he (Q.gap (P.alt_generated hg ha Q) (slow_difference he hs))
  push Not at h
  apply linear_components 2 0
  intro i hi
  have h0 : P.space i = ⊥ := by
    apply bot_unique
    intro x hx
    exact show x = 0 from h i hi x hx
  rw [Action.dim, h0, finrank_bot, zero_mul]

/-- Quantitative symmetric gap over an arbitrary field. The dimensions
    are ordinary arity dimensions. All positive arities are represented
    in a common vector space with independent graded summands. -/
theorem symmetric_gap {M : ℕ} (hgen : P.Generated M) (hprime : P.Prime)
    (hsmall : Slow 3 P.toAction.dim) : Quadratic P.toAction.dim := by
  by_cases ha : P.TrivialAlt
  · exact P.alt_gap hprime hgen hsmall ha
  have ht : P.Thin := P.no_large hprime hgen hsmall
  by_cases h : P.NoSide
  · exact P.no_side_gap hprime hgen ht hsmall ha h
  unfold NoSide at h
  push Not at h
  obtain ⟨k,hk,g,hg,hside⟩ := h
  exact P.has_side_gap hprime hgen ht hsmall ha hk hg hside

#print axioms symmetric_gap

/-- Equivariant operadic ideals. Transpositions generate the relabellings. -/
structure OperadicIdeal where
  I : ℕ → Submodule K V
  sub : ∀ n, I n ≤ P.space n
  swap_mem : ∀ {n a b x}, a < n → b < n → x ∈ I n → P.S a b x ∈ I n
  left : ∀ {m n x y i}, 0 < n → x ∈ P.space m → y ∈ I n → i < m →
    P.comp i x y ∈ I (m+n-1)
  right : ∀ {m n x y i}, 0 < n → x ∈ I m → y ∈ P.space n → i < m →
    P.comp i x y ∈ I (m+n-1)

def OperadicIdeal.Nonzero {P : Symmetric K V} (A : P.OperadicIdeal) :=
  ∃ n > 0, ∃ x ∈ A.I n, x ≠ 0

/-- The symmetric span of products is nonzero precisely when one of
    its generating insertions is nonzero. -/
def IdealPrime : Prop :=
  ∀ A B : P.OperadicIdeal, A.Nonzero → B.Nonzero →
    ∃ m > 0, ∃ n > 0, ∃ x ∈ A.I m, ∃ y ∈ B.I n,
      ∃ i < m, P.comp i x y ≠ 0

/- If both prime-test shapes vanished, the blockers of b and their
right annihilator would be nonzero operadic ideals of zero product. -/
private def Blocks (b : V) (m : ℕ) (x : V) : Prop :=
  (∀ r > 0, ∀ z ∈ P.space r, ∀ i < m, ∀ j < r, P.comp i x (P.comp j z b) = 0) ∧
  (∀ r > 0, ∀ z ∈ P.space r, ∀ i < r, ∀ j < r, i ≠ j →
    P.comp j (P.comp i z x) b = 0)

private def blockers (b : V) (m : ℕ) : Submodule K V where
  carrier := {x | x ∈ P.space m ∧ P.Blocks b m x}
  zero_mem' := by
    refine ⟨zero_mem _,?_,?_⟩
    · intros; simp
    · intros; simp
  add_mem' := by
    rintro x y ⟨hx,ax,bx⟩ ⟨hy,ay,by'⟩
    refine ⟨(P.space m).add_mem hx hy,?_,?_⟩
    · intro r hr z hz i hi j hj
      rw [map_add,LinearMap.add_apply,ax r hr z hz i hi j hj,ay r hr z hz i hi j hj,add_zero]
    intro r hr z hz i hi j hj hij
    rw [map_add,map_add,LinearMap.add_apply,bx r hr z hz i hi j hj hij,
      by' r hr z hz i hi j hj hij,add_zero]
  smul_mem' := by
    rintro c x ⟨hx,ax,bx⟩
    refine ⟨(P.space m).smul_mem c hx,?_,?_⟩
    · intro r hr z hz i hi j hj
      rw [map_smul,LinearMap.smul_apply,ax r hr z hz i hi j hj,smul_zero]
    intro r hr z hz i hi j hj hij
    rw [map_smul,map_smul,LinearMap.smul_apply,bx r hr z hz i hi j hj hij,smul_zero]

private lemma block_swap {m n x b a c} (hb : b ∈ P.space n)
    (ha : a < m) (hc : c < m) (hx : x ∈ P.blockers b m) :
    P.S a c x ∈ P.blockers b m := by
  obtain ⟨hx,hnest,hpar⟩ := hx
  refine ⟨P.toAction.S_mem ha hc hx,?_,?_⟩
  · intro r hr z hz i hi j hj
    have hs := swFits ha hc
    have he := P.outer hx (P.grade hz hb hj) (hs.inv.lt hi) hs
    rw [show swap a c ((swap a c)⁻¹ i) = i from (swap a c).apply_symm_apply _,
      hnest r hr z hz _ (hs.inv.lt hi) j hj, map_zero] at he
    exact he
  intro r hr z hz i hi j hj hij
  change P.comp j (P.comp i z (P.rho (swap a c) x)) b = _
  rw [P.inner hz hx hi ha hc]
  exact (P.outer_fixed (P.grade hz hx hi) hb (by omega) (slot_lt hi ha) (slot_lt hi hc)
    (slot_miss hj hij.symm a) (slot_miss hj hij.symm c)).trans
      (by rw [hpar r hr z hz i hi j hj hij,map_zero])

private lemma block_above {m n k b u x i} (hb : b ∈ P.space k) (_hk : 0 < k)
    (hn : 0 < n) (hu : u ∈ P.space m) (hx : x ∈ P.blockers b n) (hi : i < m) :
    P.comp i u x ∈ P.blockers b (m+n-1) := by
  obtain ⟨hx,hnest,hpar⟩ := hx
  refine ⟨P.grade hu hx hi,?_,?_⟩
  · intro r hr z hz p hp j hj
    have hzb := P.grade hz hb hj
    rcases slot_partition hi hn hp with ⟨hp',hne⟩ | ⟨l,hl,e⟩
    · rw [P.par_zero hu hx hzb hi hp' hne.symm, P.seq hu hz hb hp' hj]
      rw [P.par_zero (P.grade hu hz hp') hb hx (slot_lt hp' hj) (by omega)
        (slot_miss hi hne.symm j).symm]
      exact hpar _ (by omega) _ (P.grade hu hz hp') i (by omega) _ (slot_lt hp' hj)
        (slot_miss hi hne.symm j)
    rw [e,← P.seq hu hx hzb hi hl, hnest r hr z hz l hl j hj, map_zero]
  intro r hr z hz p hp q hq hpq
  rw [P.seq hz hu hx hp hi]
  exact hpar _ (by omega) _ (P.grade hz hu hp) _ (slot_lt hp hi) q (by omega)
    (slot_miss hq hpq.symm i).symm

private lemma block_below {m n k b u x i} (hb : b ∈ P.space k) (_hk : 0 < k)
    (hn : 0 < n) (hx : x ∈ P.blockers b m) (hu : u ∈ P.space n) (hi : i < m) :
    P.comp i x u ∈ P.blockers b (m+n-1) := by
  obtain ⟨hx,hnest,hpar⟩ := hx
  refine ⟨P.grade hx hu hi,?_,?_⟩
  · intro r hr z hz p hp j hj
    have hzb := P.grade hz hb hj
    rcases slot_partition hi hn hp with ⟨hp',hne⟩ | ⟨l,hl,e⟩
    · rw [P.par_zero hx hu hzb hi hp' hne.symm,hnest r hr z hz p hp' j hj,map_zero,
        LinearMap.zero_apply]
    rw [e,← P.seq hx hu hzb hi hl,P.seq hu hz hb hl hj]
    exact hnest _ (by omega) _ (P.grade hu hz hl) i hi _ (slot_lt hl hj)
  intro r hr z hz p hp q hq hpq
  rw [P.seq hz hx hu hp hi, P.par_zero (P.grade hz hx hp) hu hb
    (slot_lt hp hi) (by omega) (slot_miss hq hpq.symm i).symm,
    hpar r hr z hz p hp q hq hpq, map_zero,LinearMap.zero_apply]

private def blockerIdeal {k b} (hb : b ∈ P.space k) (hk : 0 < k) : P.OperadicIdeal where
  I := P.blockers b
  sub _ := fun _ h => h.1
  swap_mem := P.block_swap hb
  left := P.block_above hb hk
  right := P.block_below hb hk

private def rightNull (A : P.OperadicIdeal) (n : ℕ) : Submodule K V where
  carrier := {y | y ∈ P.space n ∧ ∀ m, ∀ x ∈ A.I m, ∀ i < m, P.comp i x y = 0}
  zero_mem' := ⟨zero_mem _,fun _ _ _ _ _ => map_zero _⟩
  add_mem' := by
    rintro x y ⟨hx,h⟩ ⟨hy,k⟩
    refine ⟨(P.space n).add_mem hx hy,?_⟩
    intro m z hz i hi
    rw [map_add,h m z hz i hi,k m z hz i hi,add_zero]
  smul_mem' := by
    rintro c x ⟨hx,h⟩
    refine ⟨(P.space n).smul_mem c hx,?_⟩
    intro m z hz i hi
    rw [map_smul,h m z hz i hi,smul_zero]

private def nullIdeal (A : P.OperadicIdeal) : P.OperadicIdeal where
  I := P.rightNull A
  sub _ := fun _ h => h.1
  swap_mem := by
    rintro n a b y ha hb ⟨hy,h⟩
    refine ⟨P.toAction.S_mem ha hb hy,?_⟩
    intro m x hx i hi
    change P.comp i x (P.rho _ _) = _
    rw [P.inner (A.sub _ hx) hy hi ha hb, h m x hx i hi, map_zero]
  left := by
    rintro m n x y i _ hx ⟨hy,h⟩ hi
    refine ⟨P.grade hx hy hi,?_⟩
    intro r z hz j hj
    rw [P.seq (A.sub _ hz) hx hy hj hi]
    exact h _ _ (A.right (by omega : 0 < m) hz hx hj) _ (slot_lt hj hi)
  right := by
    rintro m n x y i _ ⟨hx,h⟩ hy hi
    refine ⟨P.grade hx hy hi,?_⟩
    intro r z hz j hj
    rw [P.seq (A.sub _ hz) hx hy hj hi,h r z hz j hj,map_zero,LinearMap.zero_apply]

private lemma chain_criterion (hp : P.IdealPrime) : P.Prime := by
  intro m n x y hx hy hx0 hy0
  have hm : 0 < m := by
    by_contra! e
    exact hx0 (P.zero_arity ((show m = 0 by omega) ▸ hx))
  have hn : 0 < n := by
    by_contra! e
    exact hy0 (P.zero_arity ((show n = 0 by omega) ▸ hy))
  by_contra h
  let A := P.blockerIdeal hy hn
  have ha : A.Nonzero := by
    refine ⟨m,hm,x,⟨hx,?_,?_⟩,hx0⟩
    · intro r hr z hz i hi j hj
      by_contra he
      exact h ⟨r,hr,z,hz,Or.inl ⟨i,hi,j,hj,he⟩⟩
    intro r hr z hz i hi j hj hij
    by_contra he
    exact h ⟨r,hr,z,hz,Or.inr ⟨i,hi,j,hj,hij,he⟩⟩
  have hb : (P.nullIdeal A).Nonzero := by
    refine ⟨n,hn,y,⟨hy,?_⟩,hy0⟩
    intro r z hz i hi
    have hh := hz.2.1 1 (by omega) P.unit P.unit_mem i hi 0 (by omega)
    rw [P.left_unit hy] at hh
    exact hh
  obtain ⟨p,_,q,_,u,hu,v,hv,i,hi,hne⟩ := hp A (P.nullIdeal A) ha hb
  exact hne (hv.2 p u hu i hi)

/-- The symmetric gap with primeness stated using products of ideals. -/
theorem ideal_prime_gap {M : ℕ} (hgen : P.Generated M) (hprime : P.IdealPrime)
    (hsmall : Slow 3 P.toAction.dim) : Quadratic P.toAction.dim :=
  P.symmetric_gap hgen (P.chain_criterion hprime) hsmall

#print axioms ideal_prime_gap

/-- In a locally finite graded collection this is exactly infinite
    dimension and finite codimension of every nonzero ideal. -/
def JustInfinite : Prop :=
  (∀ N, ∃ n ≥ N, ∃ x ∈ P.space n, x ≠ 0) ∧
  ∀ A : P.OperadicIdeal, A.Nonzero → ∃ N, ∀ n ≥ N, P.space n ≤ A.I n

/- The just-infinite implication uses a capacity per input. When all
large products vanish, inserting an operation consumes the capacity
of its slot. The sum of the exponential costs bounds the number of
remaining input leaves. -/
private def Caps (m : ℕ) (x : V) (c : ℕ → ℕ) :=
  ∀ i < m, ∀ k > c i, ∀ y ∈ P.space k, P.comp i x y = 0

private def replaceCap (m i k : ℕ) (c : ℕ → ℕ) (j : ℕ) :=
  if j = i ∨ m ≤ j then c i+1-k else c j

private lemma cap_sum {m i k M : ℕ} (hi : i < m) (hk : 2 ≤ k) (hM : k ≤ M)
    (c : ℕ → ℕ) (hl : k ≤ c i) :
    (∑ j ∈ Finset.range (m+k-1), (M+1)^replaceCap m i k c j) ≤
      ∑ j ∈ Finset.range m, (M+1)^c j := by
  let d := c i+1-k
  let U := (Finset.range m).erase i
  have h1 : (∑ j ∈ U, (M+1)^replaceCap m i k c j) = ∑ j ∈ U, (M+1)^c j := by
    apply Finset.sum_congr rfl
    intro j hj
    obtain ⟨hj,hj'⟩ := Finset.mem_erase.mp hj
    have := Finset.mem_range.mp hj'
    rw [replaceCap, if_neg (by omega)]
  have h2 : (∑ j ∈ Finset.range (k-1), (M+1)^replaceCap m i k c (m+j)) =
      (k-1)*(M+1)^d := by
    simp [replaceCap, d]
  have h3 : k*(M+1)^d ≤ (M+1)^c i := by
    calc
      _ ≤ (M+1)^d*(M+1) := by rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
      _ = (M+1)^(d+1) := (pow_succ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by unfold d; omega)
  rw [show m+k-1 = m+(k-1) by omega, Finset.sum_range_add,h2]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_range.mpr hi),
      ← Finset.sum_erase_add (Finset.range m) (fun j => (M+1)^c j) (Finset.mem_range.mpr hi)]
  change (∑ j ∈ U, (M+1)^replaceCap m i k c j) + _ + _ ≤ _
  rw [h1, show replaceCap m i k c i = d by simp [replaceCap,d],add_assoc]
  apply Nat.add_le_add_left
  rw [← one_add_mul, Nat.add_sub_cancel' (by omega : 1 ≤ k)]
  exact h3

private lemma cap_insert {m i k x y c} (hx : x ∈ P.space m) (hy : y ∈ P.space k)
    (hi : i < m) (hk : 2 ≤ k) (hc : P.Caps m x c) :
    P.Caps (m+k-1) (P.comp i x y) (replaceCap m i k c) := by
  intro j hj r hr z hz
  rcases slot_partition hi (by omega : 0 < k) hj with ⟨hj',hne⟩|⟨a,ha,e⟩
  · rw [replaceCap,if_neg (by omega)] at hr
    rw [P.par_zero hx hy hz hi hj' hne.symm,hc j hj' r hr z hz,map_zero,LinearMap.zero_apply]
  have hji : j = i ∨ m ≤ j := by rw [e]; unfold slot; split <;> omega
  rw [replaceCap,if_pos hji] at hr
  rw [e,← P.seq hx hy hz hi ha]
  exact hc i hi _ (by omega) _ (P.grade hy hz ha)

private def Limited (N M n : ℕ) (x : V) :=
  x ∈ P.space n ∧ ∃ c, P.Caps n x c ∧ (∑ i ∈ Finset.range n, (M+1)^c i) ≤ N

private lemma limit_perm {N M n x s} (hs : Fits n s) (hx : P.Limited N M n x) :
    P.Limited N M n (P.rho s x) := by
  obtain ⟨hx,c,hc,hcost⟩ := hx
  refine ⟨P.stable hs hx,fun i => c (s⁻¹ i),?_,?_⟩
  · intro i hi k hk y hy
    have e := P.outer hx hy (hs.inv.lt hi) hs
    rw [show s (s⁻¹ i) = i from s.apply_symm_apply i, hc _ (hs.inv.lt hi) k hk y hy,
      map_zero] at e
    exact e
  apply le_trans _ hcost
  apply le_of_eq
  refine Finset.sum_nbij' (fun i => s⁻¹ i) (fun i => s i)
    (fun _ h => Finset.mem_range.mpr (hs.inv.lt (Finset.mem_range.mp h)))
    (fun _ h => Finset.mem_range.mpr (hs.lt (Finset.mem_range.mp h)))
    (fun i _ => s.apply_symm_apply i) (fun i _ => s.symm_apply_apply i) ?_
  exact fun _ _ => rfl

private lemma bounded_span {M w : ℕ} (hg : P.Generated M) (hw : 2 ≤ w)
    (hkill : ∀ m ≥ w, ∀ n ≥ w, ∀ x ∈ P.space m, ∀ y ∈ P.space n, ∀ i < m,
      P.comp i x y = 0) (n : ℕ) (hn : w ≤ n) :
    P.space n ≤ Submodule.span K {x | P.Limited ((w+M)*(M+1)^w) M n x} := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h0 : n ≤ w+M
    · intro x hx
      apply Submodule.subset_span
      refine ⟨hx, fun _ => w, fun i hi k hk y hy => hkill n hn k (Nat.le_of_lt hk) x hx y hy i hi, ?_⟩
      simpa using Nat.mul_le_mul_right ((M+1)^w) h0
    apply (hg.2 n (by omega)).trans
    apply Submodule.span_le.mpr
    rintro _ ⟨m,hm,k,hk,hk',e,x,hx,y,hy,i,hi,s,hs,rfl⟩
    subst n
    have hsp := ih m (by omega) (by omega) hx
    clear hx
    induction hsp using Submodule.span_induction with
    | zero => simp
    | add x z _ _ hx hz =>
      rw [map_add,LinearMap.add_apply,map_add]
      exact Submodule.add_mem _ hx hz
    | smul a x _ hx =>
      rw [map_smul,LinearMap.smul_apply,map_smul]
      exact Submodule.smul_mem _ _ hx
    | mem u hu =>
      obtain ⟨hu,c,hc,hcost⟩ := hu
      by_cases hle : k ≤ c i
      · apply Submodule.subset_span
        exact P.limit_perm hs ⟨P.grade hu hy hi,_,P.cap_insert hu hy hi hk hc,
          (cap_sum hi hk hk' c hle).trans hcost⟩
      rw [hc i hi k (by omega) y hy,map_zero]
      exact zero_mem _

private lemma ji_prime {M} (hg : P.Generated M) (hji : P.JustInfinite) : P.IdealPrime := by
  intro A B ha hb
  obtain ⟨a,ha'⟩ := hji.2 A ha
  obtain ⟨b,hb'⟩ := hji.2 B hb
  let w := a + b + 2
  have hw : 2 ≤ w := by unfold w; omega
  by_contra h
  have kill : ∀ m ≥ w, ∀ n ≥ w, ∀ x ∈ P.space m, ∀ y ∈ P.space n, ∀ i < m,
      P.comp i x y = 0 := by
    intro m hm n hn x hx y hy i hi
    by_contra hne
    exact h ⟨m, by omega, n, by omega, x, ha' m (by unfold w at hm; omega) hx,
      y,hb' n (by unfold w at hn; omega) hy,i,hi,hne⟩
  let C := (w+M)*(M+1)^w
  obtain ⟨n,hn,x,hx,hx0⟩ := hji.1 (C+w+1)
  have hsp := P.bounded_span hg hw kill n (by omega) hx
  have he : {u | P.Limited C M n u} ⊆ (⊥ : Submodule K V) := by
    rintro u ⟨_,c,_,hcost⟩
    have hsum := Finset.sum_le_sum (s := Finset.range n) (fun i _ =>
      (show 1 ≤ (M+1)^c i from Nat.pow_pos (Nat.succ_pos _)))
    rw [Finset.sum_const,Finset.card_range,smul_eq_mul,mul_one] at hsum
    have hle : n ≤ C := hsum.trans hcost
    omega
  exact hx0 (show x ∈ (⊥ : Submodule K V) from (Submodule.span_le.mpr he) hsp)

/-- The symmetric gap for just-infinite operads. -/
theorem just_infinite_gap {M : ℕ} (hgen : P.Generated M) (hji : P.JustInfinite)
    (hsmall : Slow 3 P.toAction.dim) : Quadratic P.toAction.dim :=
  P.ideal_prime_gap hgen (P.ji_prime hgen hji) hsmall

#print axioms just_infinite_gap

/-- A suboperad is closed under relabelling, insertion and the unit. -/
structure Suboperad where
  U : ℕ → Submodule K V
  sub : ∀ n, U n ≤ P.space n
  contains_unit : P.unit ∈ U 1
  relabel : ∀ {n s x}, Fits n s → x ∈ U n → P.rho s x ∈ U n
  closed : ∀ {m n x y i}, x ∈ U m → y ∈ U n → i < m → P.comp i x y ∈ U (m+n-1)

/-- A finite family of homogeneous generators, expressed by the
    smallest-suboperad property. -/
def FinitelyGenerated : Prop :=
  ∃ X : Finset (ℕ × V), (∀ p ∈ X, p.2 ∈ P.space p.1) ∧
    ∀ A : P.Suboperad, (∀ p ∈ X, p.2 ∈ A.U p.1) → ∀ n, P.space n ≤ A.U n

private def terminal (M n : ℕ) : Submodule K V :=
  if n ≤ M then P.space n else
    Submodule.span K {v | ∃ m ≥ 2, ∃ k ≥ 2, k ≤ M ∧ m+k-1 = n ∧
      ∃ x ∈ P.space m, ∃ y ∈ P.space k, ∃ i < m, ∃ s, Fits n s ∧
        v = P.rho s (P.comp i x y)}

private lemma terminal_sub (M n : ℕ) : P.terminal M n ≤ P.space n := by
  rw [terminal]
  split
  · exact le_rfl
  apply Submodule.span_le.mpr
  rintro _ ⟨m,_,k,_,_,e,x,hx,y,hy,i,hi,s,hs,rfl⟩
  subst n
  exact P.stable hs (P.grade hx hy hi)

private lemma terminal_perm {M n s x} (hs : Fits n s) (hx : x ∈ P.terminal M n) :
    P.rho s x ∈ P.terminal M n := by
  unfold terminal at hx ⊢
  split
  · rename_i h; rw [if_pos h] at hx; exact P.stable hs hx
  rename_i h
  rw [if_neg h] at hx
  induction hx using Submodule.span_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
  | mem v hv =>
    obtain ⟨m,hm,k,hk,hk',e,u,hu,w,hw,i,hi,t,ht,rfl⟩ := hv
    exact Submodule.subset_span ⟨m,hm,k,hk,hk',e,u,hu,w,hw,i,hi,s*t,hs.mul ht,
      (P.toAction.mul_act s t _).symm⟩

private lemma terminal_graft {M m n i x y} (hm : 2 ≤ m) (hn : 2 ≤ n) (hn' : n ≤ M)
    (hx : x ∈ P.space m) (hy : y ∈ P.space n) (hi : i < m) :
    P.comp i x y ∈ P.terminal M (m+n-1) := by
  rw [terminal]
  split
  · exact P.grade hx hy hi
  exact Submodule.subset_span ⟨m,hm,n,hn,hn',rfl,x,hx,y,hy,i,hi,1,fun _ _ => rfl,
    by rw [map_one]; rfl⟩

private lemma terminal_inner {M m n i x y s}
    (hx : x ∈ P.space m) (hy : y ∈ P.space n) (hi : i < m) (hs : Fits n s)
    (h0 : P.comp i x y ∈ P.terminal M (m+n-1)) :
    P.comp i x (P.rho s y) ∈ P.terminal M (m+n-1) := by
  have aux (r : ℕ) (hr : r ≤ n) (σ : Perm ℕ) (hσ : Fits r σ) :
      P.comp i x (P.rho σ y) ∈ P.terminal M (m+n-1) := by
    induction r generalizing σ with
    | zero =>
      have e : σ = 1 := Equiv.ext fun a => hσ a (by omega)
      rw [e,map_one]
      exact h0
    | succ r ih =>
      have hk := hσ.lt (by omega : r < r+1)
      let τ := swap (σ r) r * σ
      have ht : Fits r τ := by
        intro a ha
        change swap (σ r) r (σ a) = a
        rcases ha.eq_or_lt with e|h
        · subst a; exact swap_apply_left _ _
        rw [hσ a h,swap_apply_of_ne_of_ne (by omega) (by omega)]
      have hτ := P.stable (show Fits n τ from fun a ha => ht a (by omega)) hy
      have he : P.rho σ y = P.rho (swap (σ r) r) (P.rho τ y) := by
        rw [← P.toAction.mul_act]
        simp [τ]
      rw [he,P.inner hx hτ hi (by omega) (by omega)]
      exact P.terminal_perm
        (swFits (slot_lt hi (by omega)) (slot_lt hi (by omega))) (ih (by omega) τ ht)
  exact aux n le_rfl s hs

private def terminalSub {M} (hM : 2 ≤ M) : P.Suboperad where
  U := P.terminal M
  sub := P.terminal_sub M
  contains_unit := by rw [terminal,if_pos (by omega)]; exact P.unit_mem
  relabel := P.terminal_perm
  closed := by
    intro m n x y i hx hy hi
    have hu := P.terminal_sub M m hx
    have hv := P.terminal_sub M n hy
    by_cases h1 : m = 1
    · subst m
      have hi0 : i = 0 := by omega
      subst i
      rw [P.connected, Submodule.mem_span_singleton] at hu
      obtain ⟨a,rfl⟩ := hu
      rw [map_smul,LinearMap.smul_apply,P.left_unit hv,show 1+n-1 = n by omega]
      exact Submodule.smul_mem _ _ hy
    by_cases h2 : n = 0
    · subst n
      rw [P.zero_arity hv,map_zero]
      exact zero_mem _
    by_cases h3 : n = 1
    · subst n
      rw [P.connected,Submodule.mem_span_singleton] at hv
      obtain ⟨a,rfl⟩ := hv
      rw [map_smul,P.right_unit hu hi,Nat.add_sub_cancel]
      exact Submodule.smul_mem _ _ hx
    by_cases hn : n ≤ M
    · exact P.terminal_graft (by omega) (by omega) hn hu hv hi
    rw [terminal,if_neg hn] at hy
    clear hv
    induction hy using Submodule.span_induction with
    | zero => rw [map_zero]; exact zero_mem _
    | add u v _ _ hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv
    | smul c u _ hu => rw [map_smul]; exact Submodule.smul_mem _ _ hu
    | mem v hv =>
      obtain ⟨l,hl,k,hk,hk',e,u,hu',w,hw,j,hj,s,hs,rfl⟩ := hv
      subst n
      apply P.terminal_inner hu (P.grade hu' hw hj) hi hs
      rw [P.seq hu hu' hw hi hj, show m+(l+k-1)-1 = m+l-1+k-1 by omega]
      exact P.terminal_graft (by omega) hk hk' (P.grade hu hu' hi) hw (slot_lt hi hj)

private lemma bounded_generators (h : P.FinitelyGenerated) : ∃ M, P.Generated M := by
  classical
  obtain ⟨X,hX,hgen⟩ := h
  let M := X.sup Prod.fst + 2
  have hM : 2 ≤ M := by unfold M; omega
  refine ⟨M,hM,?_⟩
  have h0 : ∀ p ∈ X, p.2 ∈ P.terminal M p.1 := by
    intro p hp
    have he : p.1 ≤ X.sup Prod.fst := Finset.le_sup (f := Prod.fst) hp
    rw [terminal,if_pos (by unfold M; omega)]
    exact hX p hp
  intro n hn
  have he : P.space n ≤ P.terminal M n := hgen (P.terminalSub hM) h0 n
  rw [terminal, if_neg (by omega)] at he
  exact he

end Symmetric

open Filter

/-- With total using a half-open interval, the numerator here includes
    both arities zero and n. -/
def logRate (p : ℕ → ℕ) (n : ℕ) : ℝ :=
  Real.log (total p (n+1) : ℝ) / Real.log (n : ℝ)

def growthExponent (p : ℕ → ℕ) : EReal :=
  Filter.limsup (fun n => (logRate p n : EReal)) Filter.atTop

private lemma log_margin (c : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, Real.log (c : ℝ) < δ * Real.log (n : ℝ) := by
  have hh : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hh.eventually (eventually_gt_atTop (Real.log (c : ℝ) / δ))] with n hn
  rw [mul_comm]
  exact (div_lt_iff₀ hδ).mp hn

private lemma slow_of_exponent {p : ℕ → ℕ} (hu : growthExponent p < 3) : Slow 3 p := by
  obtain ⟨a,ha,h3'⟩ := EReal.lt_iff_exists_real_btwn.mp hu
  have h3 : a < 3 := (EReal.coe_lt_coe_iff (x := a) (y := 3)).mp h3'
  have hs : ∀ᶠ n in atTop, logRate p n < a := by
    have h' := eventually_lt_of_limsup_lt
      (show Filter.limsup (fun n => (logRate p n : EReal)) atTop < (a : EReal) from ha)
    exact h'.mono (fun _ h => EReal.coe_lt_coe_iff.mp h)
  intro c
  rw [← Filter.eventually_atTop]
  filter_upwards [hs,log_margin c (3-a) (by linarith),eventually_gt_atTop (1:ℕ)]
    with n hn hc hn1
  apply lt_of_le_of_lt (Nat.mul_le_mul_left c (total_mono p (Nat.le_succ n)))
  by_cases hz : c * total p (n+1) = 0
  · rw [hz]; exact Nat.pow_pos (by omega)
  have hc0 : c ≠ 0 := fun h => hz (by rw [h,zero_mul])
  have ht0 : total p (n+1) ≠ 0 := fun h => hz (by rw [h,mul_zero])
  have hlog : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast hn1)
  have hle := (div_lt_iff₀ hlog).mp hn
  have hl : 0 < (↑(c * total p (n+1)) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz)
  have hr : 0 < (↑(n^3) : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by omega))
  apply (Nat.cast_lt (α := ℝ)).mp
  apply (Real.log_lt_log_iff hl hr).mp
  rw [Nat.cast_mul, Nat.cast_pow, Real.log_mul (by exact_mod_cast hc0)
    (by exact_mod_cast ht0), Real.log_pow]
  norm_num
  linarith

private lemma exponent_of_quadratic {p : ℕ → ℕ} (hp : Quadratic p) :
    growthExponent p ≤ 2 := by
  obtain ⟨c,hc⟩ := hp
  by_contra! h
  obtain ⟨a,ha₀,ha'⟩ := EReal.lt_iff_exists_real_btwn.mp h
  have ha : (2:ℝ) < a := (EReal.coe_lt_coe_iff (x := 2) (y := a)).mp ha₀
  let C := (c+1)*9
  have he : ∀ᶠ n in atTop, logRate p n ≤ a := by
    filter_upwards [log_margin C (a-2) (by linarith), eventually_gt_atTop (1:ℕ)] with n hn hn1
    have hlog : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast hn1)
    have han : 0 < a * Real.log (n:ℝ) := mul_pos (by linarith) hlog
    unfold logRate
    apply (div_le_iff₀ hlog).mpr
    by_cases hz : total p (n+1) = 0
    · rw [hz,Nat.cast_zero,Real.log_zero]; exact han.le
    have hbb : total p (n+1) ≤ C * n^2 := by
      apply (hc (n+1)).trans
      unfold C
      rw [mul_assoc]
      apply Nat.mul_le_mul (by omega)
      nlinarith
    have hleft : 0 < (total p (n+1) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz)
    have hle := Real.log_le_log hleft (Nat.cast_le.mpr hbb)
    have hC : (C:ℝ) ≠ 0 := by exact_mod_cast (show C ≠ 0 by unfold C; omega)
    have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    rw [Nat.cast_mul, Nat.cast_pow, Real.log_mul hC (pow_ne_zero _ hn'),Real.log_pow] at hle
    norm_num at hle
    linarith
  apply ha'.not_ge
  exact Filter.limsup_le_of_le (by isBoundedDefault)
    (show ∀ᶠ n in atTop, (logRate p n : EReal) ≤ (a : EReal) from
      he.mono fun _ hh => EReal.coe_le_coe_iff.mpr hh)

namespace Symmetric
variable (P : Symmetric K V)

/-- The real logarithmic growth exponent in the symmetric question. -/
def GKdim : EReal := growthExponent P.toAction.dim

/-- Negative answer to the symmetric question, both alternatives. -/
theorem no_intermediate_GKdim (hgen : P.FinitelyGenerated)
    (h : P.IdealPrime ∨ P.JustInfinite) : ¬ (2 < P.GKdim ∧ P.GKdim < 3) := by
  rintro ⟨hl,hu⟩
  obtain ⟨M,hM⟩ := P.bounded_generators hgen
  have hsmall := slow_of_exponent (p := P.toAction.dim) hu
  have hquad : Quadratic P.toAction.dim := h.elim
    (fun hp => P.ideal_prime_gap hM hp hsmall)
    (fun hj => P.just_infinite_gap hM hj hsmall)
  exact hl.not_ge (exponent_of_quadratic hquad)

#print axioms no_intermediate_GKdim

end Symmetric
end OperadGrowth
end
