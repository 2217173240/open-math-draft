import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.Perm
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Data.Multiset.Fintype

/- Lemmas45.lean -/
/- Source: VerifiedCore.lean -/
/-!
Finite lemmas for distinct sums in cyclic groups.
The statement of the asymptotic problem uses occurrences indexed by Fin k.
The results below concern charge, choice of outputs, and switching.
-/

open Finset

namespace DistinctSums

def Ordering {n k : ℕ} (x : Fin k → ZMod n) (Y : Finset (ZMod n)) : Prop :=
  ∃ y : Fin k → ZMod n, Function.Injective y ∧ univ.image y = Y ∧
    Function.Injective (fun i => x i + y i)

def Conjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ k : ℕ, 1 ≤ k → k < n →
    ∀ x : Fin k → ZMod n, (1/2 + ε) * (n : ℝ) ≤ ((univ.image x).card : ℝ) →
    ∀ Y : Finset (ZMod n), Y.card = k → Ordering x Y

variable {n k : ℕ}

/-- Summing a proposed distinct assignment fixes the sum of its output set. -/
theorem charge (x y : Fin k → ZMod n) (hy : Function.Injective y)
    (hz : Function.Injective (fun i => x i + y i)) :
    ∑ z ∈ univ.image (fun i => x i + y i), z =
      (∑ i, x i) + ∑ a ∈ univ.image y, a := by
  rw [Finset.sum_image hz.injOn, Finset.sum_image hy.injOn, Finset.sum_add_distrib]

/-- A translate of a punctured interval of length k+1 realizes every target sum. -/
theorem choose_output_set [NeZero n] (hk : 0 < k) (hkn : k < n) (s : ZMod n) :
    ∃ Z : Finset (ZMod n), Z.card = k ∧ (∑ z ∈ Z, z) = s := by
  let P := (range (k + 1)).image (fun i : ℕ => (i : ZMod n))
  have hP : P.card = k + 1 := by
    unfold P
    rw [card_image_of_injOn, card_range]
    intro i hi j hj he
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    have hv := congrArg ZMod.val he
    rwa [ZMod.val_cast_of_lt (by omega : i < n), ZMod.val_cast_of_lt (by omega : j < n)] at hv
  let d := ((∑ z ∈ P, z) - s).val
  let j : ZMod n := ↑(d % k)
  let b : ZMod n := ↑(d / k)
  have hj : j ∈ P :=
    mem_image.mpr ⟨d % k, mem_range.mpr (by have := Nat.mod_lt d hk; omega), rfl⟩
  have hd : j + (k : ZMod n) * b = (∑ z ∈ P, z) - s := by
    have h := congrArg (fun m : ℕ => (m : ZMod n)) (Nat.mod_add_div d k)
    simp only [Nat.cast_add, Nat.cast_mul] at h
    exact h.trans (ZMod.natCast_zmod_val _)
  have hcard : (P.erase j).card = k := by rw [card_erase_of_mem hj, hP]; omega
  have hi : Function.Injective (fun z : ZMod n => z - b) :=
    fun _ _ h => sub_left_inj.mp h
  refine ⟨(P.erase j).image (fun z => z - b), ?_, ?_⟩
  · rw [card_image_of_injective _ hi, hcard]
  · rw [sum_image hi.injOn, sum_sub_distrib, sum_const, hcard, nsmul_eq_mul]
    have ht := sum_erase_add _ (fun z => z) hj
    change (∑ z ∈ P.erase j, z) + j = ∑ z ∈ P, z at ht
    rw [← ht] at hd
    linear_combination -hd

private theorem intersection_bound [NeZero n] (S T : Finset (ZMod n)) :
    S.card + T.card ≤ n + (S ∩ T).card := by
  have hu := card_le_univ (S ∪ T)
  rw [ZMod.card] at hu
  have := card_union_add_card_inter S T
  omega

/-- Number of legal w in a column switch, including the two output tests. -/
theorem switch_count [NeZero n] (A Z : Finset (ZMod n)) (r s d : ZMod n) :
    2 * A.card + 2 * Z.card ≤ 3 * n +
      (Z.filter (fun w => w + d ∈ Z ∧ w - r ∈ A ∧ w - s ∈ A)).card := by
  let R := A.image (fun a => a + r)
  let S := A.image (fun a => a + s)
  let T := Z.image (fun z => z - d)
  have hR : R.card = A.card := card_image_of_injective _ (by
    intro a b hab
    exact add_right_cancel hab)
  have hS : S.card = A.card := card_image_of_injective _ (by
    intro a b hab
    exact add_right_cancel hab)
  have hT : T.card = Z.card := card_image_of_injective _ (by
    intro a b hab
    exact sub_left_inj.mp hab)
  have hu : ((R ∩ S) ∩ (Z ∩ T)) ⊆
      Z.filter (fun w => w + d ∈ Z ∧ w - r ∈ A ∧ w - s ∈ A) := by
    intro w hw
    obtain ⟨hrs, hzt⟩ := mem_inter.mp hw
    obtain ⟨hr, hs⟩ := mem_inter.mp hrs
    obtain ⟨hz, ht⟩ := mem_inter.mp hzt
    obtain ⟨a, ha, har⟩ := mem_image.mp hr
    obtain ⟨b, hb, hbs⟩ := mem_image.mp hs
    obtain ⟨z, hzz, hzd⟩ := mem_image.mp ht
    exact mem_filter.mpr ⟨hz, by rwa [← hzd, sub_add_cancel],
      by rwa [← har, add_sub_cancel_right], by rwa [← hbs, add_sub_cancel_right]⟩
  have h₁ := intersection_bound R S
  have h₂ := intersection_bound Z T
  have h₃ := intersection_bound (R ∩ S) (Z ∩ T)
  have h₄ := card_le_card hu
  omega

/-- All four cells of the switch are legitimate additions. -/
theorem switch_cells (r s w d : ZMod n) :
    (w-r) + r = w ∧ (w-s) + (s+d) = w+d ∧
    (w-r) + (r+d) = w+d ∧ (w-s) + s = w := by
  constructor
  · abel
  constructor
  · abel
  constructor <;> abel

/-- The two directed column differences extracted from one triple carry its charge. -/
theorem initial_differences (x y z a b u : ZMod n) :
    ((x+u-a)-u) + ((a+y-b)-(z-b)) = x+y-z := by abel

/-- The reflected partner of a matched edge is another edge. -/
theorem partner (a b c s : ZMod n) (h : a+b = c) :
    (s-a) + (-b) = s-c := by rw [← h]; abel

#print axioms charge
#print axioms choose_output_set
#print axioms switch_count
#print axioms switch_cells
#print axioms initial_differences
#print axioms partner


/-- The half-density boundary fails at every positive multiple of four. -/
theorem half_density_obstruction (m : ℕ) (hm : 0 < m) :
    ∃ x : Fin (2*m) → ZMod (4*m), Function.Injective x ∧
      (univ.image x).card = 2*m ∧ ¬ Ordering x (univ.image x) := by
  let _ : NeZero (4*m) := ⟨by omega⟩
  let x : Fin (2*m) → ZMod (4*m) := fun i => ↑(i.val * 2)
  have hx : Function.Injective x := by
    intro i j he
    have hi := i.isLt
    have hj := j.isLt
    have hv := congrArg ZMod.val he
    change ((↑(i.val * 2) : ZMod (4*m))).val = ((↑(j.val * 2) : ZMod (4*m))).val at hv
    rw [ZMod.val_cast_of_lt (by omega : i.val * 2 < 4*m),
      ZMod.val_cast_of_lt (by omega : j.val * 2 < 4*m)] at hv
    exact Fin.ext (by omega)
  have hcard : (univ.image x).card = 2*m := by
    rw [card_image_of_injective _ hx, card_univ, Fintype.card_fin]
  have hsum : (∑ i, x i) ≠ 0 := by
    have hnat : ((∑ j ∈ range (2*m), j*2) + 2*m) = (4*m)*m := by
      rw [← Finset.sum_mul, sum_range_id_mul_two]
      have ht : 2*m-1+1 = 2*m := by omega
      calc
        2*m*(2*m-1)+2*m = 2*m*(2*m-1+1) := by ring
        _ = (4*m)*m := by rw [ht]; ring
    have he : (∑ i, x i) + (↑(2*m : ℕ) : ZMod (4*m)) = 0 := by
      change (∑ i : Fin (2*m), (↑(i.val * 2) : ZMod (4*m))) + _ = 0
      rw [Fin.sum_univ_eq_sum_range (fun i => (↑(i * 2) : ZMod (4*m))),
          ← Nat.cast_sum, ← Nat.cast_add, hnat, Nat.cast_mul, ZMod.natCast_self, zero_mul]
    intro hz
    rw [hz, zero_add] at he
    have hv := congrArg ZMod.val he
    rw [ZMod.val_cast_of_lt (by omega : 2*m < 4*m), ZMod.val_zero] at hv
    omega
  refine ⟨x, hx, hcard, ?_⟩
  rintro ⟨y, hy, hY, hdist⟩
  have hsub : (univ.image (fun i => x i + y i)) ⊆ univ.image x := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := mem_image.mp hz
    have hmem : y i ∈ univ.image x := hY ▸ mem_image_of_mem y (mem_univ i)
    obtain ⟨j, _, heq⟩ := mem_image.mp hmem
    rw [← heq]
    let a := i.val + j.val
    by_cases ha : a < 2*m
    · refine mem_image.mpr ⟨⟨a, ha⟩, mem_univ _, ?_⟩
      change (↑(a*2) : ZMod (4*m)) = ↑(i.val*2) + ↑(j.val*2)
      rw [← Nat.cast_add, ← add_mul]
    · have hi := i.isLt
      have hj := j.isLt
      have hb : a < 4*m := by unfold a; omega
      refine mem_image.mpr ⟨⟨a-2*m, by omega⟩, mem_univ _, ?_⟩
      change (↑((a-2*m)*2) : ZMod (4*m)) = ↑(i.val*2) + ↑(j.val*2)
      have he : i.val*2+j.val*2 = (a-2*m)*2 + 4*m := by unfold a at *; omega
      rw [← Nat.cast_add, he, Nat.cast_add, ZMod.natCast_self, add_zero]
  have hset := eq_of_subset_of_card_le hsub (by
    rw [hcard, card_image_of_injective _ hdist, card_univ, Fintype.card_fin])
  have he := charge x y hy hdist
  rw [hset, hY] at he
  exact hsum (add_right_cancel (he.symm.trans (zero_add _).symm))

#print axioms half_density_obstruction


/-- Numerator of the output slack of the uniform array. -/
def misses (x : Fin k → ZMod n) (Y : Finset (ZMod n)) (z : ZMod n) : ℕ :=
  ((univ : Finset (Fin k)).filter (fun i => z - x i ∉ Y)).card

private theorem support_misses [NeZero n] (x : Fin k → ZMod n)
    (Y : Finset (ZMod n)) (z : ZMod n) :
    (Yᶜ.filter (fun h => z - h ∈ univ.image x)).card ≤ misses x Y z := by
  let U := (univ : Finset (Fin k)).filter (fun i => z - x i ∉ Y)
  have hs : Yᶜ.filter (fun h => z - h ∈ univ.image x) ⊆ U.image (fun i => z - x i) := by
    intro h hh
    obtain ⟨hc, hm⟩ := mem_filter.mp hh
    obtain ⟨i, hi, he⟩ := mem_image.mp hm
    have hz : z - x i = h := by rw [he, sub_sub_cancel]
    exact mem_image.mpr ⟨i, mem_filter.mpr ⟨hi, by rw [hz]; exact mem_compl.mp hc⟩, hz⟩
  exact (card_le_card hs).trans card_image_le

private theorem translate_count [NeZero n] (A S : Finset (ZMod n)) (a h : ZMod n) :
    A.card + S.card - n ≤ (S.filter (fun s => s + a - h ∈ A)).card := by
  let T := A.image (fun x => x + h - a)
  have ht : T.card = A.card := card_image_of_injective _ (by
    intro i j hij
    exact add_right_cancel (sub_left_inj.mp hij))
  have hs : T ∩ S ⊆ S.filter (fun s => s + a - h ∈ A) := by
    intro z hz
    obtain ⟨hm, hS⟩ := mem_inter.mp hz
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hm
    exact mem_filter.mpr ⟨hS, by rwa [sub_add_cancel, add_sub_cancel_right]⟩
  have h₁ := intersection_bound T S
  have h₂ := card_le_card hs
  omega

/-- Both row and column slack estimates, with multiplicities, in a common form.
Take S equal to the column set or to the support of the sequence. -/
theorem uniform_slack [NeZero n] (x : Fin k → ZMod n) (Y S : Finset (ZMod n))
    (a : ZMod n) :
    (n - Y.card) * ((univ.image x).card + S.card - n) ≤
      ∑ s ∈ S, misses x Y (s+a) := by
  calc
    _ = ∑ _h ∈ Yᶜ, ((univ.image x).card + S.card - n) := by
      rw [sum_const, smul_eq_mul, card_compl, ZMod.card]
    _ ≤ ∑ h ∈ Yᶜ, (S.filter (fun s => s+a-h ∈ univ.image x)).card :=
      sum_le_sum (fun h _ => translate_count (univ.image x) S a h)
    _ = ∑ s ∈ S, (Yᶜ.filter (fun h => s+a-h ∈ univ.image x)).card := by
      simp only [Finset.card_filter]
      rw [sum_comm]
    _ ≤ _ := sum_le_sum (fun s _ => support_misses x Y (s+a))

/-- A quantitative count of choices meeting a given slack target. -/
theorem many_safe [NeZero n] (x : Fin k → ZMod n) (Y S : Finset (ZMod n))
    (a : ZMod n) (b : ℕ) :
    (n - Y.card) * ((univ.image x).card + S.card - n) ≤
      S.card * b + (S.filter (fun s => b ≤ misses x Y (s+a))).card * k := by
  apply (uniform_slack x Y S a).trans
  have hb (s : ZMod n) : misses x Y (s+a) ≤ b + if b ≤ misses x Y (s+a) then k else 0 := by
    have hu : misses x Y (s+a) ≤ k := by
      unfold misses
      exact (card_filter_le _ _).trans (by simp)
    split <;> omega
  refine (sum_le_sum (s := S) (fun s _ => hb s)).trans ?_
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, smul_eq_mul, smul_eq_mul]

#print axioms uniform_slack
#print axioms many_safe


/-- A zero step is deleted from a walk. -/
def step (a : ZMod n) : Multiset (ZMod n) := if a = 0 then 0 else {a}

def inputs : List (ZMod n) → Multiset (ZMod n)
  | [] => 0
  | d :: ds => step d + inputs ds

/-- Directed differences of the translated triangles, starting at prefix p. -/
def triangles (p : ZMod n) : List (ZMod n) → Multiset (ZMod n)
  | [] => 0
  | d :: ds =>
    step (-d) + step (-p) + step (p+d) + triangles (p+d) ds

/-- Each entry of the list specifies one pair of opposite steps. -/
def switches (p : ZMod n) : List (ZMod n) → List (ZMod n)
  | [] => []
  | d :: ds => d :: (p+d) :: switches (p+d) ds

def oppositePairs : List (ZMod n) → Multiset (ZMod n)
  | [] => 0
  | d :: ds => step d + step (-d) + oppositePairs ds

private theorem prefix_balance (p : ZMod n) (ds : List (ZMod n)) :
    inputs ds + triangles p ds + step (-(p + ds.sum)) =
      step (-p) + oppositePairs (switches p ds) := by
  induction ds generalizing p with
  | nil => simp [inputs, triangles, switches, oppositePairs]
  | cons d ds ih =>
    rw [inputs, triangles, List.sum_cons, ← add_assoc p, switches,
        oppositePairs, oppositePairs]
    calc
      _ = step d + step (-d) + step (-p) + step (p+d) +
          (inputs ds + triangles (p+d) ds + step (-(p+d+ds.sum))) := by ac_rfl
      _ = _ := by rw [ih]; ac_rfl

/-- All the column differences of any zero-charge list, with its auxiliary
walks, decompose into opposite pairs. This includes arbitrary vanishing prefixes. -/
theorem triangle_cancellation (ds : List (ZMod n)) (hs : ds.sum = 0) :
    inputs ds + triangles 0 ds = oppositePairs (switches 0 ds) := by
  have hzero : step (0 : ZMod n) = 0 := if_pos rfl
  simpa only [hs, add_zero, neg_zero, hzero, zero_add] using prefix_balance (0 : ZMod n) ds

/-- At most two switches per original directed pair are needed. -/
theorem switch_budget (p : ZMod n) (ds : List (ZMod n)) :
    (switches p ds).length = 2 * ds.length := by
  induction ds generalizing p with
  | nil => rfl
  | cons d ds ih =>
    simp only [switches, List.length_cons, ih]
    omega

/-- The translated walk realizes precisely the three prescribed differences. -/
theorem triangle_steps (h p d : ZMod n) :
    (h-d) - h = -d ∧ (h-(p+d)) - (h-d) = -p ∧ h - (h-(p+d)) = p+d := by
  constructor
  · abel
  constructor <;> abel

/-- Legal starting points for a transfer of difference d. -/
def starts (Y : Finset (ZMod n)) (d : ZMod n) : Finset (ZMod n) :=
  Y.filter (fun u => u+d ∈ Y)

/-- Only the boundary of Y contributes to the averaged residual. -/
theorem transfer_boundary [NeZero n] (Y : Finset (ZMod n)) (d : ZMod n) :
    2 * Y.card ≤ n + (starts Y d).card ∧
    (starts Y d).card = (starts Y (-d)).card ∧
    ((starts Y d) \ (starts Y (-d))).card ≤ n - Y.card ∧
    ((starts Y (-d)) \ (starts Y d)).card ≤ n - Y.card := by
  have bound (e : ZMod n) : 2 * Y.card ≤ n + (starts Y e).card := by
    have h := translate_count Y Y e 0
    simp only [sub_zero] at h
    unfold starts
    omega
  have move (e : ZMod n) : (starts Y e).card ≤ (starts Y (-e)).card := by
    have h : (starts Y e).image (fun u => u+e) ⊆ starts Y (-e) := by
      intro w hw
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hw
      obtain ⟨hy, hy'⟩ := mem_filter.mp hu
      exact mem_filter.mpr ⟨hy', by simpa using hy⟩
    have hc := card_le_card h
    rw [card_image_of_injective _ (fun u v huv => add_right_cancel huv)] at hc
    exact hc
  have diff (e : ZMod n) : ((starts Y e) \ (starts Y (-e))).card ≤ n - Y.card := by
    have hu : (starts Y e) ∪ (starts Y (-e)) ⊆ Y :=
      union_subset (filter_subset _ _) (filter_subset _ _)
    have hc := card_le_card hu
    have ha := card_sdiff_add_card (starts Y e) (starts Y (-e))
    have hb := bound (-e)
    omega
  exact ⟨bound d, Nat.le_antisymm (move d) (by simpa using move (-d)),
    diff d, by simpa using diff (-d)⟩

#print axioms triangle_cancellation
#print axioms switch_budget
#print axioms triangle_steps
#print axioms transfer_boundary


section BoundedPieces

open Filter

variable {t q : ℕ}

private noncomputable def translateBox (v : Fin t → ZMod n) (a : ZMod n) (r : ℕ) : Finset (ZMod n) :=
  (Fintype.piFinset (fun _ : Fin t => Icc (-(r : ℤ)) (r : ℤ))).image
    (fun p : Fin t → ℤ => a + ∑ i, (p i : ZMod n)*v i)

private theorem box_size (v : Fin t → ZMod n) (a : ZMod n) (r : ℕ) :
    (translateBox v a r).card ≤ (2*r+1)^t := by
  unfold translateBox
  refine card_image_le.trans ?_
  rw [Fintype.card_piFinset_const, Int.card_Icc]
  have h : ((r : ℤ) + 1 - -(r : ℤ)).toNat = 2*r+1 := by omega
  rw [h]

private theorem box_center (v : Fin t → ZMod n) (a : ZMod n) (r : ℕ) :
    a ∈ translateBox v a r := by
  refine mem_image.mpr ⟨fun _ => (0 : ℤ), ?_, by simp⟩
  refine Fintype.mem_piFinset.mpr (fun _ => mem_Icc.mpr ?_)
  exact ⟨by omega, by omega⟩

private theorem box_step (v : Fin t → ZMod n) (a : ZMod n) (r : ℕ)
    {x : ZMod n} (hx : x ∈ translateBox v a r) (i : Fin t)
    (b : ℤ) (hb : -1 ≤ b) (hb' : b ≤ 1) :
    x + (b : ZMod n) * v i ∈ translateBox v a (r+1) := by
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
  let p' : Fin t → ℤ := fun j => p j + if i = j then b else 0
  refine mem_image.mpr ⟨p', ?_, ?_⟩
  · refine Fintype.mem_piFinset.mpr (fun j => mem_Icc.mpr ?_)
    have hj := mem_Icc.mp (Fintype.mem_piFinset.mp hp j)
    dsimp [p']
    split <;> constructor <;> omega
  · simp [p', add_mul, sum_add_distrib, ite_mul, add_assoc]

private theorem growth_radius (t q : ℕ) (hq : 0 < q) :
    ∃ R : ℕ, ((2*R+1 : ℕ) : ℝ)^t < (((q : ℝ)+1)/q)^R := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  let b := ((q : ℝ)+1)/q
  have hb : 1 < b := (one_lt_div hqr).mpr (by linarith)
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt t hb
  have he := hlim.eventually (gt_mem_nhds (show (0:ℝ) < 1/3^t by positivity))
  obtain ⟨R, hR, hR'⟩ := (he.and (eventually_ge_atTop 1)).exists
  change (R : ℝ)^t / b^R < 1/3^t at hR
  have hbp : 0 < b := by linarith
  rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul] at hR
  refine ⟨R, lt_of_le_of_lt ?_ hR⟩
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  exact_mod_cast (show 2*R+1 ≤ R*3 by omega)

private theorem slow_growth (t q : ℕ) (hq : 0 < q) {R : ℕ}
    (hR : ((2*R+1 : ℕ) : ℝ)^t < (((q : ℝ)+1)/q)^R)
    (f : ℕ → ℕ) (hzero : 1 ≤ f 0) (hend : f R ≤ (2*R+1)^t) :
    ∃ r < R, q * f (r+1) ≤ (q+1) * f r := by
  by_contra! h
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hlow (r : ℕ) (hr : r ≤ R) : (((q : ℝ)+1)/q)^r ≤ (f r : ℝ) := by
    induction r with
    | zero => rw [pow_zero]; exact_mod_cast hzero
    | succ r ih =>
      rw [pow_succ', div_mul_eq_mul_div, div_le_iff₀ hqr]
      refine le_trans (mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity)) ?_
      rw [mul_comm (f (r+1) : ℝ)]
      exact_mod_cast (h r (by omega)).le
  exact (not_lt_of_ge ((hlow R le_rfl).trans (by exact_mod_cast hend))) hR

private theorem extract_piece (t q : ℕ) (hq : 0 < q) {R : ℕ}
    (hR : ((2*R+1 : ℕ) : ℝ)^t < (((q : ℝ)+1)/q)^R)
    (v : Fin t → ZMod n) (U : Finset (ZMod n)) (hu : U.Nonempty) :
    ∃ P B : Finset (ZMod n), P.Nonempty ∧ P ⊆ U ∧ B ⊆ P ∧
      P.card ≤ (2*R+1)^t ∧ q * B.card ≤ P.card ∧
      ∀ x ∈ P \ B, ∀ i : Fin t,
        (x + v i ∈ U → x + v i ∈ P) ∧ (x - v i ∈ U → x - v i ∈ P) := by
  obtain ⟨a, ha⟩ := hu
  let C := fun r => U ∩ translateBox v a r
  have hc (r : ℕ) : (C r).Nonempty := ⟨a, mem_inter.mpr ⟨ha, box_center v a r⟩⟩
  have hsize (r : ℕ) : (C r).card ≤ (2*r+1)^t :=
    (card_le_card inter_subset_right).trans (box_size v a r)
  obtain ⟨r, hr, hslow⟩ := slow_growth t q hq hR (fun r => (C r).card)
    (card_pos.mpr (hc 0)) (hsize R)
  have hsub : C r ⊆ C (r+1) := by
    intro x hx
    obtain ⟨hxU, hxm⟩ := mem_inter.mp hx
    obtain ⟨p, hp, he⟩ := mem_image.mp hxm
    refine mem_inter.mpr ⟨hxU, mem_image.mpr ⟨p, Fintype.mem_piFinset.mpr ?_, he⟩⟩
    intro j
    have h := mem_Icc.mp (Fintype.mem_piFinset.mp hp j)
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  refine ⟨C (r+1), C (r+1) \ C r, hc _, inter_subset_left, sdiff_subset, ?_, ?_, ?_⟩
  · apply (hsize _).trans
    exact Nat.pow_le_pow_left (by omega) _
  · have hd := card_sdiff_add_card_eq_card hsub
    have hm := congrArg (fun z => q*z) hd
    rw [Nat.mul_add] at hm
    rw [Nat.add_mul, one_mul] at hslow
    have := card_le_card hsub
    omega
  · intro x hx i
    obtain ⟨hm, hb⟩ := mem_sdiff.mp hx
    have hx' : x ∈ C r := by
      by_contra hn
      exact hb (mem_sdiff.mpr ⟨hm, hn⟩)
    have hbox := (mem_inter.mp hx').2
    constructor
    · intro h
      exact mem_inter.mpr ⟨h, by simpa using box_step v a r hbox i 1 (by decide) le_rfl⟩
    · intro h
      exact mem_inter.mpr ⟨h, by
        simpa [sub_eq_add_neg] using box_step v a r hbox i (-1) le_rfl (by decide)⟩


/-- A fixed finite list of translations partitions any finite subset into
uniformly bounded classes after at most a 1/q fraction of vertices are set aside.
The bound is independent of the modulus and of the translations. -/
theorem bounded_translation_pieces (t q : ℕ) (hq : 0 < q) :
    ∃ M : ℕ, ∀ n : ℕ, ∀ v : Fin t → ZMod n, ∀ U : Finset (ZMod n),
      ∃ B : Finset (ZMod n), B ⊆ U ∧ q * B.card ≤ U.card ∧
        ∃ cell : ZMod n → Finset (ZMod n),
          (∀ x ∈ U, x ∈ cell x ∧ cell x ⊆ U ∧ (cell x).card ≤ M ∧
            ∀ y ∈ cell x, cell y = cell x) ∧
          (∀ x ∈ U \ B, ∀ i : Fin t, x + v i ∈ U \ B → cell (x+v i) = cell x) := by
  obtain ⟨R, hR⟩ := growth_radius t q hq
  refine ⟨(2*R+1)^t, ?_⟩
  intro n v U
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases hu : U.Nonempty
    · obtain ⟨P, B, hp, hpu, hbp, hsize, hcost, hstep⟩ :=
        extract_piece t q hq hR v U hu
      have hs : U \ P ⊂ U := by
        refine ⟨sdiff_subset, ?_⟩
        intro h
        obtain ⟨x, hx⟩ := hp
        exact (mem_sdiff.mp (h (hpu hx))).2 hx
      obtain ⟨D, hD, hd, f, hf, hg⟩ := ih (U \ P) hs
      have hdU : D ⊆ U := hD.trans sdiff_subset
      refine ⟨B ∪ D, union_subset (hbp.trans hpu) hdU, ?_,
        (fun x => if x ∈ P then P else f x), ?_, ?_⟩
      · refine (Nat.mul_le_mul_left q (card_union_le B D)).trans ?_
        rw [Nat.mul_add]
        have hsum := card_sdiff_add_card_eq_card hpu
        omega
      · intro x hx
        dsimp only
        split
        next hxp =>
          exact ⟨hxp, hpu, hsize, fun y hy => if_pos hy⟩
        next hxp =>
          obtain ⟨h₁, h₂, h₃, h₄⟩ := hf x (mem_sdiff.mpr ⟨hx, hxp⟩)
          exact ⟨h₁, h₂.trans sdiff_subset, h₃, fun y hy =>
            (if_neg (mem_sdiff.mp (h₂ hy)).2).trans (h₄ y hy)⟩
      · intro x hx i hy
        obtain ⟨hxU, hxBD⟩ := mem_sdiff.mp hx
        obtain ⟨hyU, hyBD⟩ := mem_sdiff.mp hy
        have hxB : x ∉ B := fun h => hxBD (mem_union_left D h)
        have hyB : x + v i ∉ B := fun h => hyBD (mem_union_left D h)
        by_cases hxP : x ∈ P
        · have hyP := (hstep x (mem_sdiff.mpr ⟨hxP,hxB⟩) i).1 hyU
          simp only [if_pos hxP, if_pos hyP]
        · have hyP : x + v i ∉ P := by
            intro hy'
            have h := (hstep _ (mem_sdiff.mpr ⟨hy',hyB⟩) i).2
            apply hxP
            simpa using h (by simpa using hxU)
          simp only [if_neg hxP, if_neg hyP]
          exact hg x (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hxU,hxP⟩,
            fun h => hxBD (mem_union_right B h)⟩) i
            (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hyU,hyP⟩,
              fun h => hyBD (mem_union_right B h)⟩)
    · rw [not_nonempty_iff_eq_empty.mp hu]
      exact ⟨∅, by simp, by simp, fun _ => ∅, by simp, by simp⟩

#print axioms bounded_translation_pieces

end BoundedPieces


section AtomicRounding

open Matrix

/-- The restriction of a permutation of the disjoint union to arrows
from the first side to the second side is a matching. The following
distribution on such permutations realizes all edge marginals exactly. -/
theorem bipartite_marginals {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq J] (D : Matrix I J ℝ) (hn : ∀ i j, 0 ≤ D i j)
    (hr : ∀ i, ∑ j, D i j ≤ 1) (hc : ∀ j, ∑ i, D i j ≤ 1) :
    ∃ w : Equiv.Perm (I ⊕ J) → ℝ, (∀ σ, 0 ≤ w σ) ∧ (∑ σ, w σ) = 1 ∧
      ∀ i j, (∑ σ, if σ (Sum.inl i) = Sum.inr j then w σ else 0) = D i j := by
  let M : Matrix (I ⊕ J) (I ⊕ J) ℝ :=
    Matrix.fromBlocks
      (Matrix.diagonal (fun i => 1 - ∑ j, D i j)) D D.transpose
      (Matrix.diagonal (fun j => 1 - ∑ i, D i j))
  have hM : M ∈ doublyStochastic ℝ (I ⊕ J) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨?_, ?_, ?_⟩
    · rintro (i|j) (i'|j')
      · simp [M, diagonal_apply]
        split
        · exact sub_nonneg.mpr (hr i)
        · exact le_rfl
      · exact hn _ _
      · exact hn _ _
      · simp [M, diagonal_apply]
        split
        · exact sub_nonneg.mpr (hc j)
        · exact le_rfl
    · rintro (i|j)
      · simp [Fintype.sum_sum_type, M, diagonal_apply]
      · simp [Fintype.sum_sum_type, M, diagonal_apply]
    · rintro (i|j)
      · simp [Fintype.sum_sum_type, M, diagonal_apply]
      · simp [Fintype.sum_sum_type, M, diagonal_apply]
  obtain ⟨w, hw, hs, he⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hM
  refine ⟨w, hw, hs, ?_⟩
  intro i j
  have h := congrArg (fun N : Matrix (I ⊕ J) (I ⊕ J) ℝ => N (Sum.inl i) (Sum.inr j)) he
  simpa [M, Matrix.sum_apply, Equiv.toPEquiv_apply, mul_ite] using h

#print axioms bipartite_marginals

end AtomicRounding


/-- Expansion into the permanent half on both sides and the absence of large
empty rectangles imply a matching after balanced deletions of flexible slots. -/
theorem template_after_deletions {I J : Type} [DecidableEq I] [DecidableEq J]
    (E : I → J → Prop) [DecidableRel E]
    (L R : Finset I) (P Q : Finset J) (d : ℕ)
    (hl : L ⊆ R) (hp : P ⊆ Q) (heq : R.card = Q.card)
    (smallL : ∀ U : Finset I, U ⊆ R → U.card ≤ d →
      U.card ≤ (P.filter fun y => ∃ x ∈ U, E x y).card)
    (smallR : ∀ V : Finset J, V ⊆ Q → V.card ≤ d →
      V.card ≤ (L.filter fun x => ∃ y ∈ V, E x y).card)
    (large : ∀ U : Finset I, U ⊆ R → ∀ V : Finset J, V ⊆ Q →
      d < U.card → d < V.card → ∃ x ∈ U, ∃ y ∈ V, E x y) :
    ∃ f : (↥R) ≃ (↥Q), ∀ x : ↥R, E x (f x) := by
  classical
  have hall (U : Finset I) (hu : U ⊆ R) :
      U.card ≤ (Q.filter fun y => ∃ x ∈ U, E x y).card := by
    let W := Q.filter (fun y => ∃ x ∈ U, E x y)
    let V := Q \ W
    have hv : V ⊆ Q := sdiff_subset
    have hw : W ⊆ Q := filter_subset _ _
    have hno (x : I) (hx : x ∈ U) (y : J) (hy : y ∈ V) : ¬E x y := by
      intro he
      exact (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨hv hy, x,hx,he⟩)
    change U.card ≤ W.card
    by_cases hs : U.card ≤ d
    · apply (smallL U hu hs).trans
      exact card_le_card (filter_subset_filter _ hp)
    by_cases ht : V.card ≤ d
    · have hsub : (L.filter fun x => ∃ y ∈ V, E x y) ⊆ R \ U := by
        intro x hx
        obtain ⟨hxl, y, hy, hex⟩ := mem_filter.mp hx
        exact mem_sdiff.mpr ⟨hl hxl, fun h => hno x h y hy hex⟩
      have h₁ := (smallR V hv ht).trans (card_le_card hsub)
      have h₂ : V.card + W.card = Q.card := card_sdiff_add_card_eq_card hw
      have h₃ := card_sdiff_add_card_eq_card hu
      omega
    obtain ⟨x,hx,y,hy,h⟩ := large U hu V hv (by omega) (by omega)
    exact (hno x hx y hy h).elim
  let nb := fun x : ↥R => Q.filter (fun y => E x y)
  have hall' (T : Finset (↥R)) : T.card ≤ (T.biUnion nb).card := by
    let U := T.image Subtype.val
    have hu : U ⊆ R := by
      intro x hx
      obtain ⟨u, _, rfl⟩ := mem_image.mp hx
      exact u.property
    have hcard : U.card = T.card := card_image_of_injective _ Subtype.val_injective
    rw [← hcard]
    apply (hall U hu).trans
    apply card_le_card
    intro y hy
    obtain ⟨hyQ, x, hxu, he⟩ := mem_filter.mp hy
    obtain ⟨x', hx', rfl⟩ := mem_image.mp hxu
    exact mem_biUnion.mpr ⟨x',hx',mem_filter.mpr ⟨hyQ,he⟩⟩
  obtain ⟨f, hf, hE⟩ := (all_card_le_biUnion_card_iff_existsInjective' nb).mp hall'
  let g : (↥R) → (↥Q) := fun x => ⟨f x, (mem_filter.mp (hE x)).1⟩
  have hg : Function.Injective g := fun _ _ h => hf (congrArg Subtype.val h)
  have hb := (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg, by simpa using heq⟩
  exact ⟨Equiv.ofBijective g hb, fun x => (mem_filter.mp (hE x)).2⟩

#print axioms template_after_deletions


/-- Uniform finite choice of heavy and light cutoffs. Here m is the
nonincreasing multiplicity sequence indexed from zero, padded by zeros.
For any requested accuracy q and any piece-size bound S, one short band
has small total mass and everything after it has small single-shift mass
even after weighting by the size of a piece. -/
theorem multiplicity_gap (q : ℕ) (hq : 0 < q) (S : ℕ → ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, ∀ m : ℕ → ℕ, Antitone m →
      (∀ L : ℕ, ∑ i ∈ range L, m i ≤ n) →
      ∃ t L : ℕ, q ≤ t ∧ t < L ∧ L ≤ N ∧
        q * ((∑ i ∈ range L, m i) - ∑ i ∈ range t, m i) ≤ n ∧
        q * S t * m L ≤ n := by
  let a : ℕ → ℕ := Nat.rec q (fun _ k => k + 1 + q*S k)
  have hstep (i : ℕ) : a (i+1) = a i + 1 + q*S (a i) := rfl
  have hmono : StrictMono a := strictMono_nat_of_lt_succ (fun i => by rw [hstep]; omega)
  refine ⟨a q, ?_⟩
  intro n m hm htot
  let P := fun t => ∑ i ∈ range t, m i
  have gap : ∃ i < q, q * (P (a (i+1)) - P (a i)) ≤ n := by
    by_contra! he
    have grow (k : ℕ) (hk : k ≤ q) (hk' : 0 < k) : k*n < q*P (a k) := by
      induction k with
      | zero => omega
      | succ i ih =>
        have hi : i*n ≤ q * P (a i) := by
          by_cases hi0 : i = 0
          · simp [hi0]
          · exact (ih (by omega) (by omega)).le
        have h := he i (by omega)
        rw [Nat.mul_sub] at h
        rw [Nat.succ_mul]
        omega
    exact (not_lt_of_ge (Nat.mul_le_mul_left q (htot (a q)))) (grow q le_rfl hq)
  obtain ⟨i, hi, hgap⟩ := gap
  have hp : q ≤ a i := hmono.monotone (Nat.zero_le i)
  refine ⟨a i, a (i+1), hp, hmono (Nat.lt_succ_self i),
    hmono.monotone hi, hgap, ?_⟩
  have hl : q * S (a i) ≤ a (i+1) := by rw [hstep]; omega
  refine (Nat.mul_le_mul_right _ hl).trans ?_
  calc
    _ = ∑ _j ∈ range (a (i+1)), m (a (i+1)) := by
      rw [sum_const, smul_eq_mul, card_range]
    _ ≤ ∑ j ∈ range (a (i+1)), m j :=
      sum_le_sum fun j hj => hm (mem_range.mp hj).le
    _ ≤ n := htot _

#print axioms multiplicity_gap

end DistinctSums

/- Source: SmallCodegree.lean -/
/-!
A finite quantitative matching theorem for 3-uniform hypergraphs.
A fresh Bernoulli trial for each vertex makes the probability of surviving
a round the same for all vertices. All averages are explicit finite sums.
-/

open Finset
noncomputable section
namespace SmallCodegree

section Averages
variable {Ω H : Type} [Fintype Ω]

private def avg (μ : Ω → ℝ) (f : Ω → ℝ) : ℝ := ∑ o, μ o * f o

private lemma avg_mono {μ : Ω → ℝ} (hm : ∀ o, 0 ≤ μ o)
    {f g : Ω → ℝ} (h : ∀ o, f o ≤ g o) : avg μ f ≤ avg μ g :=
  sum_le_sum fun o _ => mul_le_mul_of_nonneg_left (h o) (hm o)

private lemma avg_const {μ : Ω → ℝ} (hm : ∑ o, μ o = 1) (r : ℝ) :
    avg μ (fun _ => r) = r := by rw [avg, ← sum_mul, hm, one_mul]

private lemma avg_add (μ f g : Ω → ℝ) :
    avg μ (fun o => f o + g o) = avg μ f + avg μ g := by
  simp only [avg, mul_add, sum_add_distrib]

private lemma avg_sub (μ f g : Ω → ℝ) :
    avg μ (fun o => f o - g o) = avg μ f - avg μ g := by
  simp only [avg, mul_sub, sum_sub_distrib]

private lemma avg_scale (μ : Ω → ℝ) (r : ℝ) (f : Ω → ℝ) :
    avg μ (fun o => r * f o) = r * avg μ f := by
  simp only [avg, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

private lemma avg_sum (μ : Ω → ℝ) (s : Finset H) (f : H → Ω → ℝ) :
    avg μ (fun o => ∑ i ∈ s, f i o) = ∑ i ∈ s, avg μ (f i) := by
  simp only [avg, mul_sum]
  rw [sum_comm]

private lemma avg_choice {μ : Ω → ℝ} (hm : ∀ o, 0 ≤ μ o)
    (hs : ∑ o, μ o = 1) (f : Ω → ℝ) : ∃ o, avg μ f ≤ f o := by
  by_contra! h
  have hp : ∃ o ∈ (univ : Finset Ω), 0 < μ o := by
    by_contra! hc
    have := sum_nonpos hc
    linarith
  have hl : avg μ f < avg μ (fun _ => avg μ f) := by
    obtain ⟨o, ho, hp⟩ := hp
    exact sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (h i).le (hm i))
      ⟨o, ho, mul_lt_mul_of_pos_left (h o) hp⟩
  rw [avg_const hs] at hl
  exact lt_irrefl _ hl

end Averages

variable {I V E : Type} [DecidableEq I] [DecidableEq V] [DecidableEq E]

private def dry (s o : Finset I) : ℝ := if Disjoint o s then 1 else 0
private def survive (a : I → ℝ) (s : Finset I) := ∏ i ∈ s, (1 - a i)

private lemma dry_union (s t o : Finset I) : dry s o * dry t o = dry (s ∪ t) o := by
  simp only [dry, disjoint_union_right]
  split <;> simp_all

private lemma dry_erase (s : Finset I) {i : I} (hi : i ∈ s) (o : Finset I) :
    (if i ∈ o ∧ Disjoint o (s.erase i) then (1 : ℝ) else 0) =
      dry (s.erase i) o - dry s o := by
  have h : Disjoint o s ↔ i ∉ o ∧ Disjoint o (s.erase i) := by
    conv => lhs; rw [← insert_erase hi]
    rw [disjoint_insert_right]
  simp only [dry, h]
  by_cases h₁ : i ∈ o <;> by_cases h₂ : Disjoint o (s.erase i) <;> simp [h₁, h₂]

private lemma survive_bounds {a : I → ℝ} (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (s : Finset I) :
    0 ≤ survive a s ∧ survive a s ≤ 1 ∧ 1 - ∑ i ∈ s, a i ≤ survive a s := by
  unfold survive
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi]
    have h := ha i
    refine ⟨mul_nonneg (by linarith) ih.1, ?_, ?_⟩
    · exact (mul_le_of_le_one_left ih.1 (by linarith : 1 - a i ≤ 1)).trans ih.2.1
    · nlinarith [mul_le_of_le_one_right h.1 ih.2.1, ih.2.2]

section Trials
variable [Fintype I]

private def law (a : I → ℝ) (o : Finset I) : ℝ :=
  (∏ i ∈ o, a i) * ∏ i ∈ oᶜ, (1-a i)

private lemma law_pos {a : I → ℝ} (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (o : Finset I) :
    0 ≤ law a o :=
  mul_nonneg (prod_nonneg fun i _ => (ha i).1)
    (prod_nonneg fun i _ => sub_nonneg.mpr (ha i).2)

private lemma law_sum (a : I → ℝ) : ∑ o, law a o = 1 := by
  rw [show law a = fun o : Finset I => (∏ i ∈ o, a i) * ∏ i ∈ oᶜ, (1-a i) from rfl,
      ← Fintype.prod_add a (fun i => 1-a i)]
  simp

private lemma avg_dry (a : I → ℝ) (s : Finset I) :
    avg (law a) (dry s) = survive a s := by
  let g := fun i => if i ∈ s then 0 else a i
  calc
    _ = ∑ o : Finset I, (∏ i ∈ o, g i) * ∏ i ∈ oᶜ, (1-a i) := by
        refine sum_congr rfl ?_
        intro o _
        by_cases ho : Disjoint o s
        · have h : ∏ i ∈ o, g i = ∏ i ∈ o, a i :=
            prod_congr rfl fun i hi => if_neg (disjoint_left.mp ho hi)
          rw [h, dry, if_pos ho, mul_one]; rfl
        · obtain ⟨i, hi, his⟩ := not_disjoint_iff.mp ho
          have hz : ∏ j ∈ o, g j = 0 := prod_eq_zero hi (if_pos his)
          rw [hz, dry, if_neg ho, mul_zero, zero_mul]
    _ = ∏ i, (g i + (1 - a i)) := (Fintype.prod_add g (fun i => 1-a i)).symm
    _ = ∏ i, if i ∈ s then 1-a i else 1 := by
        refine prod_congr rfl fun i _ => ?_
        unfold g
        split <;> ring
    _ = survive a s := by rw [← prod_filter]; simp [survive]

private lemma lone_prob {a : I → ℝ} (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1)
    (s : Finset I) {i : I} (hi : i ∈ s) :
    a i * survive a s ≤
      avg (law a) (fun o => if i ∈ o ∧ Disjoint o (s.erase i) then 1 else 0) := by
  simp_rw [dry_erase s hi]
  rw [avg_sub, avg_dry, avg_dry]
  have he : (1-a i) * survive a (s.erase i) = survive a s :=
    mul_prod_erase s (fun j => 1-a j) hi
  rw [← he]
  nlinarith [mul_nonneg (sq_nonneg (a i)) (survive_bounds ha (s.erase i)).1]

end Trials

omit [DecidableEq V] in
private lemma cover_mass {w : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    (S : Finset I) (U : Finset V) (C : V → Finset I)
    (hh : ∀ i ∈ S, ∃ v ∈ U, i ∈ C v)
    (d : ℝ) (hd : ∀ v ∈ U, ∑ i ∈ C v, w i ≤ d) :
    ∑ i ∈ S, w i ≤ U.card * d := by
  calc
    _ ≤ ∑ i ∈ S, ∑ v ∈ U, if i ∈ C v then w i else 0 := by
      apply sum_le_sum
      intro i hi
      obtain ⟨v, hv, hvi⟩ := hh i hi
      conv => lhs; rw [← if_pos hvi (e := (0:ℝ)) (t := w i)]
      exact single_le_sum (f := fun u => if i ∈ C u then w i else 0)
        (fun _ _ => by split; exact hw i; exact le_rfl) hv
    _ = ∑ v ∈ U, ∑ i ∈ S with i ∈ C v, w i := by simp_rw [sum_filter]; rw [sum_comm]
    _ ≤ ∑ _v ∈ U, d := by
      refine sum_le_sum fun v hv => le_trans ?_ (hd v hv)
      exact sum_le_sum_of_subset_of_nonneg (fun i hi => (mem_filter.mp hi).2)
        (fun i _ _ => hw i)
    _ = _ := by rw [sum_const, nsmul_eq_mul]

section Joint

variable {q δ : ℝ} {a : I → ℝ} {C : V → Finset I}

private lemma joint_survival (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1)
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (hd : 0 ≤ δ)
    (hc : ∀ v, survive a (C v) = q)
    (hp : ∀ u v, u ≠ v → ∑ i ∈ C u ∩ C v, a i ≤ δ)
    (B : Finset V) :
    q ^ B.card ≤ survive a (B.biUnion C) ∧
      survive a (B.biUnion C) ≤ q ^ B.card + (B.card : ℝ)^2 * δ := by
  induction B using Finset.induction_on with
  | empty => simp [survive]
  | @insert v B hv ih =>
    let A := B.biUnion C
    have hb : ∑ i ∈ C v ∩ A, a i ≤ B.card * δ := by
      apply cover_mass (fun i => (ha i).1) _ B (fun u => C v ∩ C u)
      · intro i hi
        obtain ⟨h₁, h₂⟩ := mem_inter.mp hi
        obtain ⟨u, hu, hcu⟩ := mem_biUnion.mp h₂
        exact ⟨u, hu, mem_inter.mpr ⟨h₁,hcu⟩⟩
      · exact fun u hu => hp v u (by rintro rfl; contradiction)
    have hj : survive a (C v ∪ A) * survive a (C v ∩ A) = q * survive a A := by
      rw [← hc v]
      exact prod_union_inter (s₁ := C v) (s₂ := A) (f := fun i => 1 - a i)
    obtain ⟨hl, hu, _⟩ := survive_bounds ha (C v ∪ A)
    obtain ⟨_, ht, hg⟩ := survive_bounds ha (C v ∩ A)
    rw [biUnion_insert, card_insert_of_notMem hv, pow_succ', Nat.cast_add, Nat.cast_one]
    constructor
    · exact (mul_le_mul_of_nonneg_left ih.1 hq).trans
        (hj.symm.le.trans (mul_le_of_le_one_right hl ht))
    · have hk : survive a (C v ∪ A) ≤ q * survive a A + B.card * δ := by
        have hm : 0 ≤ 1 - survive a (C v ∩ A) := sub_nonneg.mpr ht
        have ht' := mul_le_of_le_one_left hm hu
        linarith
      have hn : 0 ≤ (B.card : ℝ) := by positivity
      have he := mul_le_mul_of_nonneg_left ih.2 hq
      have hf := mul_le_of_le_one_left (mul_nonneg (sq_nonneg (B.card : ℝ)) hd) hq1
      change q * survive a A ≤ _ at he
      apply hk.trans
      linarith [mul_nonneg hn hd]

end Joint

variable [Fintype E]

/-- Edge indices incident to a vertex. Multiple indices with the same endpoints are allowed. -/
def star (e : E → Finset V) (v : V) : Finset E := univ.filter (fun i => v ∈ e i)

def load (e : E → Finset V) (w : E → ℝ) (v : V) : ℝ := ∑ i ∈ star e v, w i

def Feasible (e : E → Finset V) (w : E → ℝ) (δ : ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ (∀ v, load e w v ≤ 1) ∧
    ∀ u v, u ≠ v → ∑ i ∈ star e u ∩ star e v, w i ≤ δ

def Supported (e : E → Finset V) (w : E → ℝ) (M : Finset E) : Prop :=
  (∀ i ∈ M, 0 < w i) ∧ ∀ i ∈ M, ∀ j ∈ M, i ≠ j → Disjoint (e i) (e j)

omit [DecidableEq E] in
private lemma star_iff {e : E → Finset V} {v : V} {i : E} :
    i ∈ star e v ↔ v ∈ e i := by simp [star]

private def tests (e : E → Finset V) (v : V) : Finset (E ⊕ V) :=
  insert (.inr v) ((star e v).image Sum.inl)

private lemma real_test {e : E → Finset V} {v : V} {i : E} :
    Sum.inl i ∈ tests e v ↔ v ∈ e i := by simp [tests, star_iff]

private lemma trial_params {e : E → Finset V} {w : E → ℝ} {p δ : ℝ}
    (he : ∀ i, (e i).card = 3) (h : Feasible e w δ) (hp : 0 < p) (hp' : p ≤ 1/2) :
    ∃ a : E ⊕ V → ℝ, (∀ i, 0 ≤ a i ∧ a i ≤ 1) ∧
      (∀ i, a (.inl i) = p * w i) ∧ (∀ v, survive a (tests e v) = 1 - p) ∧
      ∀ u v, u ≠ v → ∑ i ∈ tests e u ∩ tests e v, a i ≤ δ := by
  let r := fun i => p * w i
  have hr (i : E) : 0 ≤ r i ∧ r i ≤ 1 := by
    obtain ⟨v, hv⟩ := card_pos.mp (show 0 < (e i).card by rw [he]; decide)
    have hi : w i ≤ 1 :=
      (single_le_sum (f := w) (fun j _ => h.1 j) (star_iff.mpr hv)).trans (h.2.1 v)
    exact ⟨mul_nonneg hp.le (h.1 i), (mul_le_of_le_one_right hp.le hi).trans (by linarith)⟩
  let b := fun v => survive r (star e v)
  have hb (v : V) : 1-p ≤ b v := by
    refine le_trans ?_ (survive_bounds hr (star e v)).2.2
    unfold r
    rw [← mul_sum]
    exact sub_le_sub_left (mul_le_of_le_one_right hp.le (h.2.1 v)) _
  have hb' (v : V) : 0 < b v := by linarith [hb v]
  let a : E ⊕ V → ℝ := Sum.elim r (fun v => 1 - (1-p)/b v)
  refine ⟨a, ?_, fun _ => rfl, ?_, ?_⟩
  · rintro (i|v)
    · exact hr i
    · change 0 ≤ 1-(1-p)/b v ∧ 1-(1-p)/b v ≤ 1
      exact ⟨sub_nonneg.mpr ((div_le_one (hb' v)).mpr (hb v)),
        sub_le_self _ (div_nonneg (by linarith) (hb' v).le)⟩
  · intro v
    rw [survive, tests, prod_insert (by simp), prod_image (by
      exact (Function.Injective.injOn (f := (Sum.inl : E → E ⊕ V)) Sum.inl_injective))]
    change (1-(1-(1-p)/b v))*b v = 1-p
    rw [sub_sub_cancel, div_mul_cancel₀ _ (hb' v).ne']
  · intro u v huv
    have heq : tests e u ∩ tests e v =
        (star e u ∩ star e v).image Sum.inl := by
      ext i
      cases i with
      | inl i => simp [real_test, star_iff]
      | inr i =>
        simp only [tests, mem_inter, mem_insert, mem_image]
        simp
        grind
    rw [heq, sum_image (Sum.inl_injective.injOn)]
    apply le_trans _ (h.2.2 u v huv)
    exact sum_le_sum fun i _ => mul_le_of_le_one_left (h.1 i) (by linarith : p ≤ 1)

private def twice (e : E → Finset V) (v : V) (i : E) :=
  star e v ∩ ((e i).erase v).biUnion (star e)

private lemma second_hit {e : E → Finset V} {w : E → ℝ} {δ : ℝ}
    (h : Feasible e w δ) (he : ∀ i, (e i).card = 3)
    (v : V) {i : E} (hi : i ∈ star e v) :
    ∑ j ∈ twice e v i, w j ≤ 2 * δ := by
  have hc : ((e i).erase v).card = 2 := by
    rw [card_erase_of_mem (star_iff.mp hi), he]
  have hcov (j) (hj : j ∈ twice e v i) :
      ∃ u ∈ (e i).erase v, j ∈ star e v ∩ star e u := by
    obtain ⟨hjv,hju⟩ := mem_inter.mp hj
    obtain ⟨u,hu,hju⟩ := mem_biUnion.mp hju
    exact ⟨u,hu,mem_inter.mpr ⟨hjv,hju⟩⟩
  have hb := cover_mass h.1 _ _ (fun u => star e v ∩ star e u) hcov δ
    (fun u hu => h.2.2 v u (mem_erase.mp hu).1.symm)
  simpa [hc] using hb

private lemma five_vertices {e : E → Finset V} (he : ∀ i, (e i).card = 3)
    {i j : E} {v : V} (hi : i ∈ star e v) (hj : j ∈ star e v) (hh : j ∉ twice e v i) :
    (e i ∪ e j).card = 5 := by
  have hu : e i ∩ e j = {v} := by
    apply Subset.antisymm
    · intro u h
      obtain ⟨h₁,h₂⟩ := mem_inter.mp h
      apply mem_singleton.mpr
      by_contra hne
      exact hh (mem_inter.mpr ⟨hj,mem_biUnion.mpr
        ⟨u,mem_erase.mpr ⟨hne,h₁⟩,star_iff.mpr h₂⟩⟩)
    · exact singleton_subset_iff.mpr (mem_inter.mpr ⟨star_iff.mp hi, star_iff.mp hj⟩)
  have h := card_union_add_card_inter (e i) (e j)
  rw [hu, card_singleton, he, he] at h
  omega

section Moments

variable [Fintype V]

private def live (e : E → Finset V) (B : Finset V) (o : Finset (E ⊕ V)) : ℝ :=
  dry (B.biUnion (tests e)) o

omit [Fintype V] in
private lemma live_union (e : E → Finset V) (A B : Finset V) (o : Finset (E ⊕ V)) :
    live e A o * live e B o = live e (A ∪ B) o := by
  simp only [live, union_biUnion, dry_union]

private def diff (e : E → Finset V) (q : ℝ) (v : V) (i : E) (o : Finset (E ⊕ V)) :=
  live e (e i) o - q^2 * live e {v} o

private def Moments (e : E → Finset V) (μ : Finset (E ⊕ V) → ℝ) (q δ : ℝ) : Prop :=
  (∀ v, avg μ (live e {v}) = q) ∧ (∀ i, q^3 ≤ avg μ (live e (e i))) ∧
    (∀ B : Finset V, B.card = 5 → avg μ (live e B) ≤ q^5 + 25*δ) ∧
    ∀ B : Finset V, avg μ (live e B) ≤ 1

omit [Fintype V] in
private lemma prod_diff (e : E → Finset V) (q : ℝ) (v : V)
    (i j : E) (hi : i ∈ star e v) (hj : j ∈ star e v) (o : Finset (E ⊕ V)) :
    diff e q v i o * diff e q v j o =
      live e (e i ∪ e j) o - q^2 * live e (e i) o - q^2 * live e (e j) o +
        q^4 * live e {v} o := by
  have hi' : live e (e i) o * live e {v} o = live e (e i) o := by
    rw [live_union, union_eq_left.mpr (singleton_subset_iff.mpr (star_iff.mp hi))]
  have hj' : live e (e j) o * live e {v} o = live e (e j) o := by
    rw [live_union, union_eq_left.mpr (singleton_subset_iff.mpr (star_iff.mp hj))]
  have hv : live e {v} o * live e {v} o = live e {v} o := by rw [live_union, union_idempotent]
  unfold diff
  rw [← live_union]
  linear_combination -(q^2) * hi' - (q^2) * hj' + (q^4) * hv

private lemma covariance {e : E → Finset V} {q δ : ℝ} {μ : Finset (E ⊕ V) → ℝ}
    (he : ∀ i, (e i).card = 3) (hm : Moments e μ q δ) (hq : 0 ≤ q) (hd : 0 ≤ δ)
    (v : V) {i j : E} (hi : i ∈ star e v) (hj : j ∈ star e v) :
    avg μ (fun o => diff e q v i o * diff e q v j o) ≤
      25 * δ + if j ∈ twice e v i then 1 else 0 := by
  have hub : avg μ (live e (e i ∪ e j)) ≤
      q^5 + 25*δ + if j ∈ twice e v i then 1 else 0 := by
    split
    next => exact (hm.2.2.2 _).trans (by linarith [show 0 ≤ q^5 by positivity])
    next h' => rw [add_zero]; exact hm.2.2.1 _ (five_vertices he hi hj h')
  simp_rw [prod_diff e q v i j hi hj]
  rw [avg_add, avg_sub, avg_sub, avg_scale, avg_scale, avg_scale, hm.1]
  linarith [mul_le_mul_of_nonneg_left (hm.2.1 i) (sq_nonneg q),
    mul_le_mul_of_nonneg_left (hm.2.1 j) (sq_nonneg q)]

private lemma spread {e : E → Finset V} {w : E → ℝ} {q δ : ℝ} {μ : Finset (E ⊕ V) → ℝ}
    (he : ∀ i, (e i).card = 3) (h : Feasible e w δ) (hm : Moments e μ q δ)
    (hq : 0 ≤ q) (hd : 0 ≤ δ) (v : V) :
    avg μ (fun o => (∑ i ∈ star e v, w i * diff e q v i o)^2) ≤ 27*δ := by
  have row (i) (hi : i ∈ star e v) :
      ∑ j ∈ star e v, w j * avg μ (fun o => diff e q v i o * diff e q v j o) ≤ 27*δ := by
    calc
      _ ≤ ∑ j ∈ star e v, w j * (25*δ + if j ∈ twice e v i then 1 else 0) :=
        sum_le_sum fun _ hj => mul_le_mul_of_nonneg_left
          (covariance he hm hq hd v hi hj) (h.1 _)
      _ = load e w v * (25*δ) + ∑ j ∈ twice e v i, w j := by
        simp only [mul_add, mul_ite, mul_one, mul_zero, sum_add_distrib,
          ← sum_mul, ← sum_filter, load]
        have hf : (star e v).filter (fun j => j ∈ twice e v i) = twice e v i := by
          ext j
          simp [twice, and_assoc]
        rw [hf]
      _ ≤ _ := by
        linarith [second_hit h he v hi, mul_le_of_le_one_left
          (show 0 ≤ 25*δ by positivity) (h.2.1 v)]
  have hexp (o : Finset (E ⊕ V)) :
      (∑ i ∈ star e v, w i * diff e q v i o)^2 =
        ∑ i ∈ star e v, w i * ∑ j ∈ star e v, w j *
          (diff e q v i o * diff e q v j o) := by
    rw [sq, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  simp_rw [hexp]
  rw [avg_sum]
  refine le_trans ?_ (show (∑ i ∈ star e v, w i * (27*δ)) ≤ 27*δ from ?_)
  · refine sum_le_sum fun i hi => ?_
    rw [avg_scale, avg_sum]
    apply mul_le_mul_of_nonneg_left _ (h.1 i)
    simp_rw [avg_scale]
    exact row i hi
  · rw [← sum_mul]
    exact mul_le_of_le_one_left (by positivity) (h.2.1 v)

private def raw (e : E → Finset V) (w : E → ℝ) (q : ℝ) (o : Finset (E ⊕ V)) (i : E) : ℝ :=
  (w i / q^2) * live e (e i) o

omit [Fintype V] in
private lemma raw_bounds {e : E → Finset V} {w : E → ℝ} {q : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hq : 1/2 ≤ q) (o : Finset (E ⊕ V)) (i : E) :
    0 ≤ raw e w q o i ∧ raw e w q o i ≤ 4*w i := by
  have hq' : (1:ℝ)/4 ≤ q^2 := by nlinarith
  unfold raw live dry
  split
  · rw [mul_one]
    refine ⟨div_nonneg (hw i) (sq_nonneg _), (div_le_iff₀ (by linarith : 0 < q^2)).mpr ?_⟩
    nlinarith [mul_le_mul_of_nonneg_left hq' (hw i)]
  · rw [mul_zero]
    exact ⟨le_rfl, mul_nonneg (by norm_num) (hw i)⟩

private def over (e : E → Finset V) (u : E → ℝ) (v : V) := max (load e u v - 1) 0

private lemma mean_over {e : E → Finset V} {w : E → ℝ} {q δ r : ℝ}
    {μ : Finset (E ⊕ V) → ℝ}
    (he : ∀ i, (e i).card = 3) (h : Feasible e w δ) (hm : Moments e μ q δ)
    (hm0 : ∀ o, 0 ≤ μ o) (hs : ∑ o, μ o = 1)
    (hq : 1/2 ≤ q) (hd : 0 ≤ δ) (hr : 0 < r) (hδ : δ ≤ r^2) (v : V) :
    avg μ (fun o => over e (raw e w q o) v) ≤ 112*r := by
  let D := fun o => ∑ i ∈ star e v, w i * diff e q v i o
  have hq' : (1:ℝ)/4 ≤ q^2 := by nlinarith
  have hq0 : 0 < q := by linarith
  have hpoint (o) : r * over e (raw e w q o) v ≤ 4 * (r^2 + D o ^ 2) := by
    have hid : D o = q^2 * load e (raw e w q o) v - q^2 * load e w v * live e {v} o := by
      unfold D load
      rw [mul_sum, mul_sum, sum_mul, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      unfold diff raw
      field_simp
    have hv : load e w v * live e {v} o ≤ 1 := by
      unfold live dry
      split
      · simpa using h.2.1 v
      · simp
    have hl : q^2 * (load e (raw e w q o) v - 1) ≤ D o := by
      linarith [mul_le_mul_of_nonneg_left hv (sq_nonneg q)]
    unfold over
    rcases le_total (load e (raw e w q o) v - 1) 0 with hu|hu
    · rw [max_eq_right hu, mul_zero]
      positivity
    · rw [max_eq_left hu]
      have hk := (mul_le_mul_of_nonneg_right hq' hu).trans hl
      nlinarith [mul_le_mul_of_nonneg_left hk hr.le, sq_nonneg (r - D o),
        sq_nonneg r, sq_nonneg (D o)]
  have hb := avg_mono hm0 hpoint
  rw [avg_scale, avg_scale, avg_add, avg_const hs] at hb
  have hv : avg μ (fun o => D o ^ 2) ≤ 27*δ :=
    spread he h hm hq0.le hd v
  apply le_of_mul_le_mul_left _ hr
  linarith

private def trim (e : E → Finset V) (u : E → ℝ) (i : E) :=
  u i * max (1 - ∑ v ∈ e i, over e u v) 0

omit [DecidableEq E] [Fintype V] in
private lemma trim_bounds {e : E → Finset V} {u : E → ℝ} (hu : ∀ i, 0 ≤ u i)
    (i : E) : 0 ≤ trim e u i ∧ trim e u i ≤ u i := by
  refine ⟨mul_nonneg (hu i) (le_max_right ..), mul_le_of_le_one_right (hu i) ?_⟩
  exact max_le (sub_le_self _ (sum_nonneg fun _ _ => le_max_right ..)) zero_le_one

omit [DecidableEq E] [Fintype V] in
private lemma trim_load {e : E → Finset V} {u : E → ℝ} (hu : ∀ i, 0 ≤ u i)
    (v : V) : load e (trim e u) v ≤ 1 := by
  calc
    _ ≤ ∑ i ∈ star e v, u i * max (1 - over e u v) 0 := by
      refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hu i)
      exact max_le_max (sub_le_sub_left (single_le_sum (f := over e u)
        (fun _ _ => le_max_right ..) (star_iff.mp hi)) _) le_rfl
    _ = load e u v * max (1 - over e u v) 0 := (sum_mul ..).symm
    _ ≤ 1 := by
      unfold over
      rcases le_total (load e u v - 1) 0 with h|h
      · rw [max_eq_right h]
        simp
        linarith
      · rw [max_eq_left h]
        rcases le_total (1 - (load e u v - 1)) 0 with h'|h'
        · rw [max_eq_right h', mul_zero]; exact zero_le_one
        rw [max_eq_left h']
        nlinarith [sq_nonneg (load e u v - 1)]

omit [DecidableEq E] in
private lemma trim_loss {e : E → Finset V} {u : E → ℝ} (hu : ∀ i, 0 ≤ u i)
    {K : ℝ} (hl : ∀ v, load e u v ≤ K) :
    (∑ i, u i) - K * ∑ v, over e u v ≤ ∑ i, trim e u i := by
  rw [sub_le_comm, ← sum_sub_distrib]
  calc
    _ ≤ ∑ i, ∑ v ∈ e i, u i * over e u v := by
      refine sum_le_sum fun i _ => ?_
      rw [← mul_sum, sub_le_comm]
      unfold trim
      linarith [mul_le_mul_of_nonneg_left (le_max_left
        (1 - ∑ v ∈ e i, over e u v) 0) (hu i)]
    _ = ∑ v, load e u v * over e u v := by
      simp only [load, star, sum_mul, sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      simp only [ite_mul, zero_mul]
      rw [← sum_filter]
      simp
    _ ≤ _ := by
      rw [mul_sum]
      exact sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (hl v) (le_max_right ..)

private def nextWeight (e : E → Finset V) (w : E → ℝ) (q : ℝ) (o : Finset (E ⊕ V)) :=
  trim e (raw e w q o)

omit [Fintype V] in
private lemma next_feasible {e : E → Finset V} {w : E → ℝ} {q δ : ℝ}
    (h : Feasible e w δ) (hq : 1/2 ≤ q) (o : Finset (E ⊕ V)) :
    Feasible e (nextWeight e w q o) (4*δ) := by
  have hr := raw_bounds (e := e) h.1 hq o
  have hz (i) := (hr i).1
  refine ⟨fun i => (trim_bounds hz i).1, trim_load hz, ?_⟩
  intro u v huv
  apply le_trans _ (mul_le_mul_of_nonneg_left (h.2.2 u v huv) (by norm_num : (0:ℝ) ≤ 4))
  rw [mul_sum]
  exact sum_le_sum fun i _ => (trim_bounds hz i).2.trans (hr i).2

private lemma mean_weight {e : E → Finset V} {w : E → ℝ} {q δ r : ℝ}
    {μ : Finset (E ⊕ V) → ℝ}
    (he : ∀ i, (e i).card = 3) (h : Feasible e w δ) (hm : Moments e μ q δ)
    (hm0 : ∀ o, 0 ≤ μ o) (hs : ∑ o, μ o = 1)
    (hq : 1/2 ≤ q) (hd : 0 ≤ δ) (hr : 0 < r) (hδ : δ ≤ r^2) :
    q * (∑ i, w i) - 448*r*Fintype.card V ≤
      avg μ (fun o => ∑ i, nextWeight e w q o i) := by
  have hq0 : 0 < q := by linarith
  have ht (o : Finset (E ⊕ V)) :
      (∑ i, raw e w q o i) - 4 * ∑ v, over e (raw e w q o) v ≤
      ∑ i, nextWeight e w q o i := by
    have ha := raw_bounds (e := e) h.1 hq o
    apply trim_loss (fun i => (ha i).1)
    intro v
    refine (sum_le_sum (s := star e v) fun i _ => (ha i).2).trans ?_
    rw [← mul_sum]
    exact mul_le_of_le_one_right (by norm_num) (h.2.1 v)
  apply le_trans _ (avg_mono hm0 ht)
  rw [avg_sub, avg_scale, avg_sum, avg_sum]
  apply sub_le_sub
  · rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    unfold raw
    rw [avg_scale]
    calc
      _ = w i / q^2 * q^3 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (hm.2.1 i) (div_nonneg (h.1 i) (sq_nonneg _))
  · have hu := sum_le_sum (s := univ)
      (fun v _ => mean_over he h hm hm0 hs hq hd hr hδ v)
    rw [sum_const, nsmul_eq_mul, card_univ] at hu
    linarith

private def target (e : E → Finset V) (i : E) := (e i).biUnion (tests e)

private def picked (e : E → Finset V) (w : E → ℝ) (o : Finset (E ⊕ V)) :=
  univ.filter (fun i => 0 < w i ∧ Sum.inl i ∈ o ∧ Disjoint o ((target e i).erase (.inl i)))

omit [Fintype V] in
private lemma picked_ok (e : E → Finset V) (w : E → ℝ) (o : Finset (E ⊕ V)) :
    Supported e w (picked e w o) := by
  refine ⟨fun _ hi => (mem_filter.mp hi).2.1, ?_⟩
  intro i hi j hj hij
  have hd := (mem_filter.mp hi).2.2.2
  have hj' := (mem_filter.mp hj).2.2.1
  refine disjoint_left.mpr fun v hvi hvj => disjoint_left.mp hd hj' ?_
  exact mem_erase.mpr ⟨by simp [hij.symm], mem_biUnion.mpr ⟨v, hvi, real_test.mpr hvj⟩⟩

omit [Fintype V] in
private lemma extend {e : E → Finset V} {w : E → ℝ} {q : ℝ} {o : Finset (E ⊕ V)}
    {M : Finset E} (he : ∀ i, (e i).card = 3) (hw : ∀ i, 0 ≤ w i) (hq : 1/2 ≤ q)
    (hM : Supported e (nextWeight e w q o) M) :
    Supported e w (picked e w o ∪ M) ∧ Disjoint (picked e w o) M := by
  have hp := picked_ok e w o
  have hu (i) (hi : i ∈ M) : 0 < raw e w q o i :=
    (hM.1 i hi).trans_le (trim_bounds
      (e := e) (fun j => (raw_bounds (e := e) hw hq o j).1) i).2
  have cross (i) (hi : i ∈ picked e w o) (j) (hj : j ∈ M) : Disjoint (e i) (e j) := by
    have ho := (mem_filter.mp hi).2.2.1
    have h := hu j hj
    unfold raw live dry at h
    split at h
    next hd =>
      exact disjoint_left.mpr fun v hvi hvj =>
        disjoint_left.mp hd ho (mem_biUnion.mpr ⟨v,hvj,real_test.mpr hvi⟩)
    next => simp at h
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i hi
    rcases mem_union.mp hi with hl|hr
    · exact hp.1 i hl
    · have ht := (hu i hr).trans_le (raw_bounds (e := e) hw hq o i).2
      linarith
  · intro i hi j hj hij
    rcases mem_union.mp hi with hl|hr <;> rcases mem_union.mp hj with hl'|hr'
    · exact hp.2 i hl j hl' hij
    · exact cross i hl j hr'
    · exact (cross j hl' i hr).symm
    · exact hM.2 i hr j hr' hij
  · refine disjoint_left.mpr fun i hi hj => ?_
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (e i).card by rw [he]; decide)
    exact disjoint_left.mp (cross i hi i hj) hv hv

private lemma mean_picked {e : E → Finset V} {w : E → ℝ} {p q δ : ℝ} {a : E ⊕ V → ℝ}
    (he : ∀ i, (e i).card = 3) (hw : ∀ i, 0 ≤ w i) (hp : 0 < p)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (ha' : ∀ i, a (.inl i) = p * w i)
    (hm : Moments e (law a) q δ) :
    p * q^3 * (∑ i, w i) ≤ avg (law a) (fun o => ((picked e w o).card : ℝ)) := by
  have hexp (o : Finset (E ⊕ V)) : ((picked e w o).card : ℝ) =
      ∑ i, if 0 < w i ∧ Sum.inl i ∈ o ∧ Disjoint o ((target e i).erase (.inl i))
        then (1 : ℝ) else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    rfl
  simp_rw [hexp]
  rw [avg_sum, mul_sum]
  refine sum_le_sum fun i _ => ?_
  obtain ⟨v, hv⟩ := card_pos.mp (show 0 < (e i).card by rw [he]; decide)
  have hi : Sum.inl i ∈ target e i := mem_biUnion.mpr ⟨v,hv,real_test.mpr hv⟩
  by_cases hwi : 0 < w i
  · simp only [hwi, true_and]
    apply le_trans _ (lone_prob ha _ hi)
    have hq := hm.2.1 i
    unfold live at hq
    rw [avg_dry] at hq
    rw [ha', mul_right_comm p]
    exact mul_le_mul_of_nonneg_left hq (mul_nonneg hp.le hwi.le)
  · have hz := le_antisymm (not_lt.mp hwi) (hw i)
    simp [hz, avg]

private lemma moments_exist {e : E → Finset V} {w : E → ℝ} {p δ : ℝ}
    (he : ∀ i, (e i).card = 3) (h : Feasible e w δ) (hp : 0 < p)
    (hp' : p ≤ 1/2) (hd : 0 ≤ δ) :
    ∃ μ : Finset (E ⊕ V) → ℝ, (∀ o, 0 ≤ μ o) ∧ (∑ o, μ o = 1) ∧
      Moments e μ (1-p) δ ∧ p * (1-p)^3 * (∑ i, w i) ≤
        avg μ (fun o => ((picked e w o).card : ℝ)) := by
  obtain ⟨a,ha,ha',hc,hpair⟩ := trial_params he h hp hp'
  have hj := joint_survival ha (by linarith : 0 ≤ 1-p) (by linarith) hd hc hpair
  have hm : Moments e (law a) (1-p) δ := by
    refine ⟨?_,?_,?_,?_⟩
    · intro v
      unfold live
      rw [avg_dry, singleton_biUnion, hc]
    · intro i
      unfold live
      rw [avg_dry]
      simpa [he] using (hj (e i)).1
    · intro B hB
      unfold live
      rw [avg_dry]
      have h₁ := (hj B).2
      rw [hB] at h₁
      norm_num at h₁
      exact h₁
    · intro B
      unfold live
      rw [avg_dry]
      exact (survive_bounds ha _).2.1
  exact ⟨law a, law_pos ha, law_sum _, hm, mean_picked he h.1 hp ha ha' hm⟩

end Moments

variable [Fintype V]

private lemma factor_bounds {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1/2) (T : ℕ) :
    0 ≤ (1-p)^3 * (1-(1-p)^T) ∧ (1-p)^3 * (1-(1-p)^T) ≤ 1 := by
  have hq : 0 ≤ 1-p := by linarith
  have hq1 : 1-p ≤ 1 := by linarith
  have hu : (1-p)^T ≤ 1 := pow_le_one₀ hq hq1
  have hl : 0 ≤ (1-p)^T := pow_nonneg hq _
  exact ⟨mul_nonneg (pow_nonneg hq _) (sub_nonneg.mpr hu),
    (mul_le_of_le_one_right (pow_nonneg hq 3) (by linarith)).trans (pow_le_one₀ hq hq1)⟩

/-- Finite quantitative bound. The parameters are independent of the hypergraph size.
The supported matching uses edges of positive weight only. -/
theorem rounds (e : E → Finset V) (he : ∀ i, (e i).card = 3)
    (T : ℕ) (p r : ℝ) (hp : 0 < p) (hp' : p ≤ 1/2) (hr : 0 < r)
    (w : E → ℝ) (δ : ℝ) (hd : 0 ≤ δ) (hδ : 4^T * δ ≤ r^2) (h : Feasible e w δ) :
    ∃ M : Finset E, Supported e w M ∧
      (1-p)^3 * (1-(1-p)^T) * (∑ i, w i) ≤
        M.card + T * (448*r*Fintype.card V) := by
  induction T generalizing w δ with
  | zero =>
    refine ⟨∅, ⟨by simp, by simp⟩, by simp⟩
  | succ T ih =>
    let q := 1-p
    let f := q^3 * (1-q^T)
    let D := 448*r*Fintype.card V
    have hq : 1/2 ≤ q := by unfold q; linarith
    have hf : 0 ≤ f ∧ f ≤ 1 := factor_bounds hp hp' T
    have hD : 0 ≤ D := by unfold D; positivity
    have hδ' : 4^T * (4*δ) ≤ r^2 := by rwa [← mul_assoc, ← pow_succ]
    have hsmall : δ ≤ r^2 :=
      (le_mul_of_one_le_left hd (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4))).trans hδ
    obtain ⟨μ,hpos,hs,hm,hpic⟩ := moments_exist he h hp hp' hd
    have hwt := mean_weight he h hm hpos hs hq hd hr hsmall
    let score := fun o => ((picked e w o).card : ℝ) + f * ∑ i, nextWeight e w q o i
    obtain ⟨o,ho⟩ := avg_choice hpos hs score
    have hstep : q^3 * (1-q^(T+1)) * (∑ i, w i) ≤ score o + D := by
      have hrec : q^3 * (1-q^(T+1)) = p*q^3 + f*q := by
        rw [pow_succ]; unfold f q; ring
      rw [hrec, add_mul]
      apply le_trans _ (add_le_add_left ho D)
      unfold score
      rw [avg_add, avg_scale]
      change p*q^3 * (∑ i, w i) ≤ _ at hpic
      change q * (∑ i, w i) - D ≤ avg μ (fun o => ∑ i, nextWeight e w q o i) at hwt
      linarith [mul_le_mul_of_nonneg_left hwt hf.1, mul_le_of_le_one_left hD hf.2]
    obtain ⟨M,hM,hmass⟩ := ih (nextWeight e w q o) (4*δ)
      (by positivity) hδ' (next_feasible h hq o)
    obtain ⟨hgood,hdis⟩ := extend he h.1 hq hM
    refine ⟨picked e w o ∪ M, hgood, ?_⟩
    rw [card_union_of_disjoint hdis, Nat.cast_add, Nat.cast_succ]
    change f * (∑ i, nextWeight e w q o i) ≤ (M.card : ℝ) + T*D at hmass
    change q^3 * (1-q^(T+1)) * (∑ i, w i) ≤
      ((picked e w o).card : ℝ) + M.card + (T+1)*D
    unfold score at hstep
    linarith

#print axioms rounds

private lemma mass_bound {e : E → Finset V} {w : E → ℝ} {δ : ℝ}
    (he : ∀ i, (e i).card = 3) (h : Feasible e w δ) :
    ∑ i, w i ≤ (Fintype.card V : ℝ) := by
  have hcov (i) (_ : i ∈ (univ : Finset E)) : ∃ v ∈ (univ : Finset V), i ∈ star e v := by
    obtain ⟨v, hv⟩ := card_pos.mp (show 0 < (e i).card by rw [he]; decide)
    exact ⟨v,mem_univ _,star_iff.mpr hv⟩
  simpa using cover_mass h.1 univ univ (star e) hcov 1 (fun v _ => h.2.1 v)

open Filter

/-- Uniform small-codegree matching theorem. For every relative error ε, a single
positive codegree threshold works for all finite vertex and edge types. -/
theorem small_codegree_matching (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E] [Fintype V],
      ∀ (e : E → Finset V) (w : E → ℝ), (∀ i, (e i).card = 3) → Feasible e w δ →
        ∃ M : Finset E, Supported e w M ∧ (∑ i, w i) ≤ M.card + ε * Fintype.card V := by
  let p := min (ε/12) (1/2)
  have hp : 0 < p := lt_min (by positivity) (by norm_num)
  have hp' : p ≤ 1/2 := min_le_right .. 
  have hpε : p ≤ ε/12 := min_le_left ..
  let q := 1-p
  have hq : 0 ≤ q := by unfold q; linarith
  have hq' : q < 1 := by unfold q; linarith
  obtain ⟨T,hT⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq hq').eventually
    (gt_mem_nhds (show 0 < ε/4 by positivity))).exists
  change q^T < ε/4 at hT
  let r := (ε/2) / ((T+1 : ℝ) * 448)
  have hr : 0 < r := by unfold r; positivity
  have hTr : T * (448*r) ≤ ε/2 := by
    have hx : ((T:ℝ)+1) * 448 * r = ε/2 :=
      mul_div_cancel₀ (ε/2) (by positivity)
    linarith
  let δ := r^2 / 4^T
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨δ, hd, ?_⟩
  intro V E _ _ _ _ e w he h
  have hh : 4^T * δ ≤ r^2 := (mul_div_cancel₀ _ (by positivity : (4:ℝ)^T ≠ 0)).le
  obtain ⟨M,hM,hm⟩ := rounds e he T p r hp hp' hr w δ hd.le hh h
  refine ⟨M,hM,?_⟩
  have hg : 1 - ε/2 ≤ q^3 * (1-q^T) := by
    have hq3 : 1 - 3*p ≤ q^3 := by
      unfold q
      linarith [mul_nonneg (sq_nonneg p) (show 0 ≤ 3-p by linarith)]
    have hx := mul_le_of_le_one_left (pow_nonneg hq T) (pow_le_one₀ hq hq'.le (n := 3))
    linarith
  have hw : 0 ≤ ∑ i, w i := sum_nonneg fun i _ => h.1 i
  have hv : 0 ≤ (Fintype.card V : ℝ) := by positivity
  change q^3 * (1-q^T) * (∑ i, w i) ≤ _ at hm
  linarith [mul_le_mul_of_nonneg_right hg hw,
    mul_le_mul_of_nonneg_right hTr hv,
    mul_le_mul_of_nonneg_left (mass_bound he h) hε.le]

#print axioms small_codegree_matching


/-! Rounding in the presence of preselected edges. Independent choices are
made for the parts of a partition. Different vertices in the same part may
have completely dependent availability events. -/

section Blocks

variable {B O J : Type} [Fintype B] [DecidableEq B] [Fintype O]

private def productLaw (d : B → O → ℝ) (o : B → O) := ∏ b, d b (o b)

omit [DecidableEq B] [Fintype O] in
private lemma product_pos {d : B → O → ℝ} (hd : ∀ b x, 0 ≤ d b x) (o : B → O) :
    0 ≤ productLaw d o := prod_nonneg fun b _ => hd b _

private lemma product_sum {d : B → O → ℝ} (hs : ∀ b, ∑ x, d b x = 1) :
    ∑ o, productLaw d o = 1 := by
  unfold productLaw
  rw [← Fintype.prod_sum d]
  simp [hs]

private lemma product_avg (d f : B → O → ℝ) :
    avg (productLaw d) (fun o => ∏ b, f b (o b)) = ∏ b, avg (d b) (f b) := by
  simp only [avg, productLaw, ← prod_mul_distrib]
  exact (Fintype.prod_sum (fun b x => d b x * f b x)).symm

private def twist (b : V → B) (t : V → O → ℝ) (U : Finset V) (o : B → O) :=
  ∏ v ∈ U, t v (o (b v))

omit [Fintype V] [DecidableEq V] in
private lemma twist_avg {d : B → O → ℝ} (hs : ∀ i, ∑ x, d i x = 1)
    {b : V → B} {t : V → O → ℝ} (ht : ∀ v, avg (d (b v)) (t v) = 1)
    (U : Finset V) (hu : Set.InjOn b U) :
    avg (productLaw d) (twist b t U) = 1 := by
  classical
  let f := fun c x => ∏ v ∈ U, if b v = c then t v x else 1
  have he : twist b t U = fun o => ∏ c, f c (o c) := by
    funext o
    unfold f twist
    rw [Finset.prod_comm]
    simp
  rw [he, product_avg]
  refine prod_eq_one fun c _ => ?_
  by_cases hc : ∃ v ∈ U, b v = c
  · obtain ⟨v,hv,rfl⟩ := hc
    have hf : f (b v) = t v := by
      funext x
      unfold f
      rw [prod_eq_single_of_mem v hv]
      · simp
      · exact fun u h' hne => if_neg (fun h => hne (hu h' hv h))
    rw [hf, ht]
  · have hf : f c = fun _ => 1 := by
      funext x
      exact prod_eq_one fun u hu' => if_neg (fun h => hc ⟨u,hu',h⟩)
    rw [hf, avg_const (hs c)]

omit [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B] [Fintype O] in
private lemma twist_bounds {b : V → B} {t : V → O → ℝ} {D : ℝ}
    (ht : ∀ v x, 0 ≤ t v x ∧ t v x ≤ D) (U : Finset V) (o : B → O) :
    0 ≤ twist b t U o ∧ twist b t U o ≤ D^U.card := by
  refine ⟨prod_nonneg fun v _ => (ht v _).1, ?_⟩
  rw [← prod_const]
  exact prod_le_prod (fun v _ => (ht v _).1) (fun v _ => (ht v _).2)

omit [Fintype V] in
private lemma twist_sep {d : B → O → ℝ} (hs : ∀ i, ∑ x, d i x = 1)
    {b : V → B} {t : V → O → ℝ} (ht : ∀ v, avg (d (b v)) (t v) = 1)
    (U W : Finset V) (hu : Set.InjOn b U) (hw : Set.InjOn b W)
    (hd : ∀ u ∈ U, ∀ v ∈ W, b u ≠ b v) :
    avg (productLaw d) (fun o => (twist b t U o - 1)*(twist b t W o - 1)) = 0 := by
  have hdis : Disjoint U W := disjoint_left.mpr fun v hv hv' => hd v hv v hv' rfl
  have hin : Set.InjOn b (↑(U ∪ W) : Set V) := by
    intro u hu' v hv' he
    rcases mem_union.mp hu' with h₁|h₁ <;> rcases mem_union.mp hv' with h₂|h₂
    · exact hu h₁ h₂ he
    · exact (hd u h₁ v h₂ he).elim
    · exact (hd v h₂ u h₁ he.symm).elim
    · exact hw h₁ h₂ he
  have heq (o) : (twist b t U o - 1)*(twist b t W o - 1) =
      twist b t (U ∪ W) o - twist b t U o - twist b t W o + 1 := by
    unfold twist
    rw [prod_union hdis]; ring
  simp_rw [heq]
  rw [avg_add, avg_sub, avg_sub, twist_avg hs ht _ hin, twist_avg hs ht _ hu,
    twist_avg hs ht _ hw, avg_const (product_sum hs)]
  ring

private def collides (e : E → Finset V) (b : V → B) (v : V) (i : E) :=
  (star e v).filter fun j =>
    ∃ u ∈ (e i).erase v, ∃ x ∈ (e j).erase v, b u = b x

omit [Fintype B] in
private lemma block_cost {e : E → Finset V} {w : E → ℝ} {b : V → B} {δ : ℝ} {S : ℕ}
    (he : ∀ i, (e i).card = 3) (h : Feasible e w δ) (hd : 0 ≤ δ)
    (hb : ∀ c, (univ.filter fun u => b u = c).card ≤ S)
    {v : V} {i : E} (hi : i ∈ star e v) :
    ∑ j ∈ collides e b v i, w j ≤ 2 * (S * δ) := by
  let X := fun u => (univ.filter fun x => b x = b u).erase v
  let C := fun u => (X u).biUnion fun x => star e v ∩ star e x
  have cover (j) (hj : j ∈ collides e b v i) : ∃ u ∈ (e i).erase v, j ∈ C u := by
    obtain ⟨hjv,u,hu,x,hx,heq⟩ := mem_filter.mp hj
    obtain ⟨hne,hx'⟩ := mem_erase.mp hx
    exact ⟨u,hu,mem_biUnion.mpr ⟨x,mem_erase.mpr ⟨hne,mem_filter.mpr
      ⟨mem_univ x, heq.symm⟩⟩,mem_inter.mpr ⟨hjv,star_iff.mpr hx'⟩⟩⟩
  have hc (u) (_ : u ∈ (e i).erase v) : ∑ j ∈ C u, w j ≤ S * δ := by
    refine le_trans (cover_mass h.1 (C u) (X u) (fun x => star e v ∩ star e x)
      (fun _ hj => mem_biUnion.mp hj) δ
      (fun x hx => h.2.2 v x (mem_erase.mp hx).1.symm)) ?_
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      ((card_le_card (erase_subset _ _)).trans (hb _))) hd
  have hn : ((e i).erase v).card = 2 := by rw [card_erase_of_mem (star_iff.mp hi), he]
  simpa [hn] using cover_mass h.1 _ _ _ cover _ hc

private lemma quadratic_sum {Ω : Type} [Fintype Ω] (μ : Ω → ℝ)
    (A : Finset J) (f : J → Ω → ℝ) (bound : J → ℝ)
    (h : ∀ i ∈ A, ∑ j ∈ A, avg μ (fun o => f i o * f j o) ≤ bound i) :
    avg μ (fun o => (∑ i ∈ A, f i o)^2) ≤ ∑ i ∈ A, bound i := by
  have hex (o) : (∑ i ∈ A, f i o)^2 = ∑ i ∈ A, ∑ j ∈ A, f i o * f j o := by
    rw [sq, sum_mul]; simp only [mul_sum]
  simp_rw [hex]
  rw [avg_sum]
  refine sum_le_sum fun i hi => ?_
  rw [avg_sum]
  exact h i hi

private lemma block_variance {d : B → O → ℝ} {b : V → B} {t : V → O → ℝ}
    {e : E → Finset V} {w : E → ℝ} {δ D : ℝ} {S : ℕ}
    (hd : ∀ i x, 0 ≤ d i x) (hs : ∀ i, ∑ x, d i x = 1)
    (ht : ∀ v x, 0 ≤ t v x ∧ t v x ≤ D) (ht' : ∀ v, avg (d (b v)) (t v) = 1)
    (hD : 1 ≤ D) (he : ∀ i, (e i).card = 3) (h : Feasible e w δ) (hδ : 0 ≤ δ)
    (hb : ∀ c, (univ.filter fun u => b u = c).card ≤ S) (hin : ∀ i, Set.InjOn b (e i))
    (v : V) :
    avg (productLaw d) (fun o => (∑ i ∈ star e v,
      w i * (twist b t ((e i).erase v) o - 1))^2) ≤ (2 * (S * δ)) * D^4 := by
  let U := fun i => (e i).erase v
  let μ := productLaw d
  let g := fun i o => twist b t (U i) o - 1
  have hu (i) : Set.InjOn b (U i) := (hin i).mono (coe_subset.mpr (erase_subset ..))
  have hd0 : 0 ≤ D := zero_le_one.trans hD
  have hg (i) (hi : i ∈ star e v) (o) : |g i o| ≤ D^2 := by
    have hc : (U i).card = 2 := by unfold U; rw [card_erase_of_mem (star_iff.mp hi), he]
    obtain ⟨h₁,h₂⟩ := twist_bounds (b := b) ht (U i) o
    rw [hc] at h₂
    unfold g
    rw [abs_le]
    constructor <;> linarith [one_le_pow₀ (n := 2) hD]
  have hpair (i) (hi : i ∈ star e v) (j) (hj : j ∈ star e v) :
      avg μ (fun o => g i o * g j o) ≤ if j ∈ collides e b v i then D^4 else 0 := by
    split
    next =>
      apply le_trans _ (avg_const (product_sum hs) (D^4)).le
      apply avg_mono (product_pos hd)
      intro o
      calc
        _ ≤ |g i o * g j o| := le_abs_self _
        _ = |g i o| * |g j o| := abs_mul _ _
        _ ≤ D^2 * D^2 := mul_le_mul (hg i hi o) (hg j hj o) (abs_nonneg _) (sq_nonneg _)
        _ = D^4 := by ring
    next hn =>
      have hsep : ∀ u ∈ U i, ∀ x ∈ U j, b u ≠ b x :=
        fun u hu x hx hux => hn (mem_filter.mpr ⟨hj,u,hu,x,hx,hux⟩)
      exact (twist_sep hs ht' _ _ (hu i) (hu j) hsep).le
  let K : ℝ := (2 * (S * δ)) * D^4
  have hk : 0 ≤ K := by unfold K; positivity
  let f := fun i o => w i * g i o
  have hrow (i) (hi : i ∈ star e v) :
      ∑ j ∈ star e v, avg μ (fun o => f i o * f j o) ≤ w i * K := by
    calc
      _ ≤ ∑ j ∈ star e v, w i * (w j * if j ∈ collides e b v i then D^4 else 0) := by
        refine sum_le_sum fun j hj => ?_
        have hx (o) : f i o * f j o = w i * (w j * (g i o * g j o)) := by unfold f; ring
        simp_rw [hx]
        rw [avg_scale, avg_scale]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (hpair i hi j hj) (h.1 j)) (h.1 i)
      _ ≤ _ := by
        rw [← mul_sum]
        apply mul_le_mul_of_nonneg_left _ (h.1 i)
        simp only [mul_ite, mul_zero, ← sum_filter, ← sum_mul]
        have hf : (star e v).filter (fun j => j ∈ collides e b v i) = collides e b v i :=
          by ext j; simp [collides, and_assoc]
        rw [hf]
        exact mul_le_mul_of_nonneg_right (block_cost he h hδ hb hi) (by positivity)
  apply le_trans (quadratic_sum μ (star e v) f (fun i => w i * K) hrow)
  rw [← sum_mul]
  exact mul_le_of_le_one_left hk (h.2.1 v)

private def tilted (e : E → Finset V) (w : E → ℝ) (b : V → B) (t : V → O → ℝ)
    (o : B → O) (i : E) := w i * twist b t (e i) o

omit [Fintype B] [DecidableEq B] [Fintype O] [DecidableEq E] [Fintype E]
  [DecidableEq V] [Fintype V] in
private lemma tilted_bounds {e : E → Finset V} {w : E → ℝ} {b : V → B} {t : V → O → ℝ}
    {D : ℝ} (he : ∀ i, (e i).card = 3) (hw : ∀ i, 0 ≤ w i)
    (ht : ∀ v x, 0 ≤ t v x ∧ t v x ≤ D) (o : B → O) (i : E) :
    0 ≤ tilted e w b t o i ∧ tilted e w b t o i ≤ D^3 * w i := by
  have h := twist_bounds (b := b) ht (e i) o
  rw [he] at h
  unfold tilted
  rw [mul_comm]
  exact ⟨mul_nonneg h.1 (hw i), mul_le_mul_of_nonneg_right h.2 (hw i)⟩

private lemma block_excess {d : B → O → ℝ} {b : V → B} {t : V → O → ℝ}
    {e : E → Finset V} {w : E → ℝ} {δ D r : ℝ} {S : ℕ}
    (hd : ∀ i x, 0 ≤ d i x) (hs : ∀ i, ∑ x, d i x = 1)
    (ht : ∀ v x, 0 ≤ t v x ∧ t v x ≤ D) (ht' : ∀ v, avg (d (b v)) (t v) = 1)
    (hD : 1 ≤ D) (he : ∀ i, (e i).card = 3) (h : Feasible e w δ) (hδ : 0 ≤ δ)
    (hb : ∀ c, (univ.filter fun u => b u = c).card ≤ S) (hin : ∀ i, Set.InjOn b (e i))
    (hcap : ∀ v x, t v x * load e w v ≤ 1) (hr : 0 < r)
    (ha : 2 * (S * δ) * D^4 ≤ r^2) (v : V) :
    avg (productLaw d) (fun o => over e (tilted e w b t o) v) ≤ 2 * D * r := by
  have hd0 : 0 ≤ D := zero_le_one.trans hD
  let g := fun o => ∑ i ∈ star e v, w i * (twist b t ((e i).erase v) o - 1)
  have hpt (o) : r * over e (tilted e w b t o) v ≤ D * (r^2 + g o ^ 2) := by
    have heq : load e (tilted e w b t o) v = t v (o (b v)) * (g o + load e w v) := by
      unfold g load
      rw [← sum_add_distrib, mul_sum]
      refine sum_congr rfl fun i hi => ?_
      have hi' := star_iff.mp hi
      unfold tilted twist
      rw [← mul_prod_erase (e i) (fun u => t u (o (b u))) hi']
      ring
    have hm : r * t v (o (b v)) * g o ≤ D * (r^2 + g o ^ 2) := by
      rw [mul_right_comm r, mul_comm (r * g o)]
      have hk : r * g o ≤ r^2 + g o ^ 2 := by
        nlinarith [sq_nonneg (r - g o), sq_nonneg r, sq_nonneg (g o)]
      exact (mul_le_mul_of_nonneg_left hk (ht v _).1).trans
        (mul_le_mul_of_nonneg_right (ht v _).2 (by positivity))
    unfold over
    rcases le_total (load e (tilted e w b t o) v - 1) 0 with h₁|h₁
    · rw [max_eq_right h₁, mul_zero]; positivity
    rw [max_eq_left h₁, heq]
    linarith [mul_le_mul_of_nonneg_left (hcap v (o (b v))) hr.le]
  have hmean := avg_mono (product_pos hd) hpt
  rw [avg_scale, avg_scale, avg_add, avg_const (product_sum hs)] at hmean
  have hv : avg (productLaw d) (fun o => g o ^ 2) ≤ r^2 :=
    (block_variance hd hs ht ht' hD he h hδ hb hin v).trans ha
  apply le_of_mul_le_mul_left _ hr
  linarith [mul_le_mul_of_nonneg_left hv hd0]

private lemma block_mass {d : B → O → ℝ} {b : V → B} {t : V → O → ℝ}
    {e : E → Finset V} {w : E → ℝ} {δ D r : ℝ} {S : ℕ}
    (hd : ∀ i x, 0 ≤ d i x) (hs : ∀ i, ∑ x, d i x = 1)
    (ht : ∀ v x, 0 ≤ t v x ∧ t v x ≤ D) (ht' : ∀ v, avg (d (b v)) (t v) = 1)
    (hD : 1 ≤ D) (he : ∀ i, (e i).card = 3) (h : Feasible e w δ) (hδ : 0 ≤ δ)
    (hb : ∀ c, (univ.filter fun u => b u = c).card ≤ S) (hin : ∀ i, Set.InjOn b (e i))
    (hcap : ∀ v x, t v x * load e w v ≤ 1) (hr : 0 < r)
    (ha : 2 * (S * δ) * D^4 ≤ r^2) :
    (∑ i, w i) - 2 * D^4 * r * Fintype.card V ≤
      avg (productLaw d) (fun o => ∑ i, trim e (tilted e w b t o) i) := by
  have hD0 : 0 ≤ D := zero_le_one.trans hD
  have hx (o) :
      (∑ i, tilted e w b t o i) - D^3 * ∑ v, over e (tilted e w b t o) v ≤
        ∑ i, trim e (tilted e w b t o) i := by
    have hu := tilted_bounds (b := b) he h.1 ht o
    apply trim_loss (fun i => (hu i).1)
    intro v
    refine (sum_le_sum (s := star e v) fun i _ => (hu i).2).trans ?_
    rw [← mul_sum]
    exact mul_le_of_le_one_right (by positivity) (h.2.1 v)
  apply le_trans _ (avg_mono (product_pos hd) hx)
  rw [avg_sub, avg_scale, avg_sum, avg_sum]
  apply sub_le_sub
  · refine sum_le_sum fun i _ => ?_
    unfold tilted
    rw [avg_scale, twist_avg hs ht' _ (hin i), mul_one]
  · have hmean := sum_le_sum (s := univ)
      (fun v _ => block_excess hd hs ht ht' hD he h hδ hb hin hcap hr ha v)
    rw [sum_const, card_univ, nsmul_eq_mul] at hmean
    linarith [mul_le_mul_of_nonneg_left hmean (show 0 ≤ D^3 by positivity)]

omit [Fintype B] [DecidableEq B] [Fintype O] [Fintype V] in
private lemma block_feasible {b : V → B} {t : V → O → ℝ}
    {e : E → Finset V} {w : E → ℝ} {δ D : ℝ}
    (ht : ∀ v x, 0 ≤ t v x ∧ t v x ≤ D) (hD : 1 ≤ D)
    (he : ∀ i, (e i).card = 3) (h : Feasible e w δ) (o : B → O) :
    Feasible e (trim e (tilted e w b t o)) (D^3 * δ) := by
  have hu := tilted_bounds (b := b) he h.1 ht o
  have hp i := (hu i).1
  refine ⟨fun i => (trim_bounds hp i).1, trim_load hp, ?_⟩
  intro u v huv
  have hD0 : 0 ≤ D := zero_le_one.trans hD
  apply le_trans _ (mul_le_mul_of_nonneg_left (h.2.2 u v huv) (by positivity : 0 ≤ D^3))
  rw [mul_sum]
  exact sum_le_sum fun i _ => (trim_bounds hp i).2.trans (hu i).2

omit [Fintype B] [DecidableEq B] [Fintype O] [Fintype V] [DecidableEq E] in
private lemma block_supported {b : V → B} {t : V → O → ℝ}
    {e : E → Finset V} {w : E → ℝ} {D : ℝ} {M : Finset E}
    (ht : ∀ v x, 0 ≤ t v x ∧ t v x ≤ D)
    (he : ∀ i, (e i).card = 3) (hw : ∀ i, 0 ≤ w i) {o : B → O}
    (hm : Supported e (trim e (tilted e w b t o)) M) :
    Supported e w M ∧ ∀ i ∈ M, ∀ v ∈ e i, 0 < t v (o (b v)) := by
  have hu := tilted_bounds (b := b) he hw ht o
  have hp (i) (hi : i ∈ M) : 0 < tilted e w b t o i :=
    (hm.1 i hi).trans_le (trim_bounds (e := e) (fun j => (hu j).1) i).2
  refine ⟨⟨?_,hm.2⟩,?_⟩
  · intro i hi
    by_contra! hn
    have hz := le_antisymm hn (hw i)
    have hc := hp i hi
    simp [tilted, hz] at hc
  · intro i hi v hv
    by_contra! hn
    have hz : twist b t (e i) o = 0 := prod_eq_zero hv (le_antisymm hn (ht v _).1)
    have hc := hp i hi
    simp [tilted, hz] at hc

private lemma single_avg {d : B → O → ℝ} (hs : ∀ i, ∑ x, d i x = 1)
    (i : B) (f : O → ℝ) :
    avg (productLaw d) (fun o => f (o i)) = avg (d i) f := by
  let g := fun (j : B) (x : O) => if i = j then f x else 1
  have heq : (fun o : B → O => f (o i)) = fun o => ∏ j, g j (o j) := by
    funext o
    simp [g]
  rw [heq, product_avg, prod_eq_single i]
  · simp [g]
  · intro j _ hj
    have hg : g j = fun _ => 1 := by ext; simp [g, hj.symm]
    rw [hg, avg_const (hs j)]
  · simp

private lemma sep_avg {d : B → O → ℝ} {i j : B} (hij : i ≠ j)
    (f g : O → ℝ) (hf : avg (d i) f = 0) :
    avg (productLaw d) (fun o => f (o i) * g (o j)) = 0 := by
  let F := fun (k : B) (x : O) =>
    (if i = k then f x else 1) * (if j = k then g x else 1)
  have heq : (fun o : B → O => f (o i) * g (o j)) = fun o => ∏ k, F k (o k) := by
    funext o
    unfold F
    rw [prod_mul_distrib]
    simp
  rw [heq, product_avg]
  have hF : F i = f := by ext; simp [F, hij.symm]
  apply prod_eq_zero (mem_univ i)
  rw [hF, hf]

private lemma independent_variance {d : B → O → ℝ}
    (hd : ∀ i x, 0 ≤ d i x) (hs : ∀ i, ∑ x, d i x = 1) {L : ℝ}
    (f : B → O → ℝ) (hf : ∀ i x, 0 ≤ f i x ∧ f i x ≤ L) :
    avg (productLaw d) (fun o => ((∑ i, f i (o i)) - ∑ i, avg (d i) (f i))^2) ≤
      L * ∑ i, avg (d i) (f i) := by
  let m := fun i => avg (d i) (f i)
  let g := fun i x => f i x - m i
  have hzero (i) : avg (d i) (g i) = 0 := by
    unfold g
    rw [avg_sub, avg_const (hs i)]
    exact sub_self _
  have hdiag (i) : avg (d i) (fun x => g i x * g i x) ≤ L * m i := by
    have hpt (x) : g i x * g i x ≤ L * f i x - (2 * m i) * f i x + (m i)^2 := by
      unfold g
      nlinarith [mul_le_mul_of_nonneg_right (hf i x).2 (hf i x).1]
    apply le_trans (avg_mono (hd i) hpt)
    rw [avg_add, avg_sub, avg_scale, avg_scale, avg_const (hs i)]
    unfold m
    nlinarith [sq_nonneg (avg (d i) (f i))]
  have hu (i : B) (_ : i ∈ (univ : Finset B)) :
      ∑ j, avg (productLaw d) (fun o => g i (o i) * g j (o j)) ≤ L * m i := by
    rw [sum_eq_single i]
    · rw [single_avg hs i (fun x => g i x * g i x)]
      exact hdiag i
    · intro j _ hj
      exact sep_avg hj.symm _ _ (hzero i)
    · simp
  simp_rw [← sum_sub_distrib]
  rw [mul_sum]
  exact quadratic_sum (productLaw d) univ (fun i o => g i (o i)) (fun i => L * m i) hu

private lemma clipped_mean {d : B → O → ℝ}
    (hd : ∀ i x, 0 ≤ d i x) (hs : ∀ i, ∑ x, d i x = 1) {L R m : ℝ}
    (f : B → O → ℝ) (hf : ∀ i x, 0 ≤ f i x ∧ f i x ≤ L)
    (hm : (∑ i, avg (d i) (f i)) ≤ m) (hr : 0 < R) :
    (∑ i, avg (d i) (f i)) - (R + L / R * ∑ i, avg (d i) (f i)) ≤
      avg (productLaw d) (fun o => min m (∑ i, f i (o i))) := by
  let F := fun o : B → O => ∑ i, f i (o i)
  let M := ∑ i, avg (d i) (f i)
  have hav : avg (productLaw d) F = M := by
    unfold F
    rw [avg_sum]
    exact sum_congr rfl fun i _ => single_avg hs i (f i)
  have hpt (o) : R * (F o - min m (F o)) ≤ R^2 + (F o - M)^2 := by
    change M ≤ m at hm
    rcases le_total m (F o) with hl|hl
    · rw [min_eq_left hl]
      nlinarith [sq_nonneg (R - (F o - M)), mul_le_mul_of_nonneg_left hm hr.le,
        sq_nonneg R, sq_nonneg (F o - M)]
    rw [min_eq_right hl, sub_self, mul_zero]; positivity
  have h := avg_mono (product_pos hd) hpt
  rw [avg_scale, avg_sub, hav, avg_add, avg_const (product_sum hs)] at h
  have hv : avg (productLaw d) (fun o => (F o - M)^2) ≤ L*M :=
    independent_variance hd hs f hf
  change M - (R + L / R * M) ≤ avg (productLaw d) (fun o => min m (F o))
  apply le_of_mul_le_mul_left _ hr
  have hc : R * (L / R) = L := mul_div_cancel₀ _ hr.ne'
  linarith [congrArg (fun a : ℝ => a*M) hc]

end Blocks

/-- Independent matching choices within parts of size at most S can be combined
with a light matching using only available vertices. An outcome x in part c
has probability d c x. A vertex v has multiplier t v x, zero if used in that
outcome and of mean one. The score of each heavy label j is an additive sum
of local contributions f j c x, capped at its supply m j. The product S times
the maximum light codegree is required to be small, uniformly in all sizes.
All sets, laws and score functions here are finite. -/
theorem independent_piece_rounding (ε D : ℝ) (hε : 0 < ε) (hD : 1 ≤ D) :
    ∃ θ : ℝ, 0 < θ ∧
    ∀ {V E B O J : Type} [DecidableEq V] [DecidableEq E] [Fintype E] [Fintype V]
      [Fintype B] [DecidableEq B] [Fintype O] [Fintype J],
    ∀ (e : E → Finset V) (w : E → ℝ) (δ : ℝ) (S : ℕ)
      (b : V → B) (d : B → O → ℝ) (t : V → O → ℝ)
      (f : J → B → O → ℝ) (m : J → ℝ) (L R : ℝ),
    0 ≤ δ → 1 ≤ S → S * δ ≤ θ →
    (∀ i, (e i).card = 3) → Feasible e w δ →
    (∀ c, (univ.filter fun v => b v = c).card ≤ S) → (∀ i, Set.InjOn b (e i)) →
    (∀ c x, 0 ≤ d c x) → (∀ c, ∑ x, d c x = 1) →
    (∀ v x, 0 ≤ t v x ∧ t v x ≤ D) → (∀ v, ∑ x, d (b v) x * t v x = 1) →
    (∀ v x, t v x * load e w v ≤ 1) →
    (∀ j c x, 0 ≤ f j c x ∧ f j c x ≤ L) →
    (∀ j, (∑ c, ∑ x, d c x * f j c x) ≤ m j) → 0 < R →
    ∃ (o : B → O) (M : Finset E), Supported e w M ∧ (∀ i ∈ M, ∀ v ∈ e i, 0 < t v (o (b v))) ∧
      (∑ i, w i) + (∑ j, ∑ c, ∑ x, d c x * f j c x) ≤
        M.card + (∑ j, min (m j) (∑ c, f j c (o c))) + ε * Fintype.card V +
        R * Fintype.card J + L / R * (∑ j, ∑ c, ∑ x, d c x * f j c x) := by
  obtain ⟨τ,hτ,hsolve⟩ := small_codegree_matching (ε/2) (by positivity)
  have hD0 : 0 < D := zero_lt_one.trans_le hD
  let r := (ε/2) / (2 * D^4)
  have hr : 0 < r := by unfold r; positivity
  let θ := min (τ / D^3) (r^2 / (2*D^4))
  have hθ : 0 < θ := lt_min (by positivity) (by positivity)
  refine ⟨θ,hθ,?_⟩
  intro V E B O J _ _ _ _ _ _ _ _ e w δ S b d t f m L R hδ hS hsmall he h hb hin hd hs ht ht'
    hcap hf hm hR
  have ha : 2 * (S * δ) * D^4 ≤ r^2 := by
    have h₁ := (le_div_iff₀ (show 0 < 2 * D^4 by positivity)).mp
      (hsmall.trans (min_le_right ..))
    linarith
  have hτ' : D^3 * δ ≤ τ := by
    have h₁ : (1:ℝ) ≤ S := by exact_mod_cast hS
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < D^3)).mp
      ((le_mul_of_one_le_left hδ h₁).trans (hsmall.trans (min_le_left ..)))
  let μ := productLaw d
  let g := fun j => ∑ c, avg (d c) (f j c)
  let score := fun o : B → O => ∑ j, min (m j) (∑ c, f j c (o c))
  let light := fun o : B → O => ∑ i, trim e (tilted e w b t o) i
  have hheavy : (∑ j, g j) - (R * Fintype.card J + L/R * ∑ j, g j) ≤ avg μ score := by
    have hh := sum_le_sum (s := univ) (fun j _ =>
      clipped_mean hd hs (f j) (hf j) (hm j) hR)
    unfold score
    rw [avg_sum]
    rw [sum_sub_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum,
        mul_comm (Fintype.card J : ℝ)] at hh
    exact hh
  have hlight : (∑ i, w i) - ε/2 * Fintype.card V ≤ avg μ light := by
    have h₁ := block_mass hd hs ht ht' hD he h hδ hb hin hcap hr ha
    have hr' : 2 * D^4 * r = ε/2 := mul_div_cancel₀ _ (by positivity)
    rw [hr'] at h₁
    exact h₁
  obtain ⟨o,ho⟩ := avg_choice (product_pos hd) (product_sum hs)
    (fun o => light o + score o)
  rw [avg_add] at ho
  have hw := block_feasible (b := b) ht hD he h o
  have hw' : Feasible e (trim e (tilted e w b t o)) τ :=
    ⟨hw.1,hw.2.1, fun u v huv => (hw.2.2 u v huv).trans hτ'⟩
  obtain ⟨M,hM,hsize⟩ := hsolve e _ he hw'
  obtain ⟨hsup, havail⟩ := block_supported ht he h.1 hM
  refine ⟨o,M,hsup,havail,?_⟩
  change light o ≤ M.card + ε/2 * Fintype.card V at hsize
  change avg μ light + avg μ score ≤ light o + score o at ho
  change (∑ i, w i) + (∑ j, g j) ≤ (M.card : ℝ) + score o + ε * Fintype.card V +
    R * Fintype.card J + L / R * (∑ j, g j)
  linarith

#print axioms independent_piece_rounding

end SmallCodegree
end

/- Source: PieceData.lean -/
/-! Uniform multiplicity cutoffs and bounded translation pieces. -/

noncomputable section
namespace CyclicPieces
open Finset
variable {n : ℕ} {I : Type} [Fintype I]

def fiber (x : I → ZMod n) (a : ZMod n) := univ.filter fun i => x i = a

def copies (x : I → ZMod n) (a : ZMod n) : ℕ := (fiber x a).card

variable [NeZero n]

theorem count_all (x : I → ZMod n) : ∑ a, copies x a = Fintype.card I := by
  have hc := card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := x)
    (fun _ _ => mem_univ _)
  rw [card_univ] at hc
  exact hc.symm

/-- Everything needed of the cutoffs, before introducing any weights. -/
structure Split (x : I → ZMod n) (C η θ : ℝ) where
  H : Finset (ZMod n)
  L : Finset (ZMod n)
  B : Finset (ZMod n)
  P : ZMod n → Finset (ZMod n)
  S : ℕ
  δ : ℝ
  disj : Disjoint H L
  mass : (Fintype.card I : ℝ) ≤ (∑ a ∈ H, (copies x a : ℝ)) +
    (∑ a ∈ L, (copies x a : ℝ)) + η*n
  marks : (B.card : ℝ) ≤ η*n
  internal : ∀ a ∈ H, ∀ y, y ∉ B → a + y ∉ B → P (a+y) = P y
  cover : ∀ y, y ∈ P y
  bound : ∀ y, 2 * (P y).card ≤ S
  spos : 1 ≤ S
  size : (S : ℝ) * H.card ≤ η^2 * n
  dpos : 0 ≤ δ
  small : (S : ℝ) * δ ≤ θ
  loss : (S : ℝ) * δ ≤ η
  many : ∀ a ∈ L, (copies x a : ℝ)*(C/n) ≤ δ

private def frequent (x : I → ZMod n) (t : ℕ) :=
  univ.filter fun a => n < t * copies x a

private lemma freq_size (x : I → ZMod n) (hk : Fintype.card I ≤ n) (t : ℕ) :
    (frequent x t).card ≤ t := by
  apply le_of_mul_le_mul_right _ (NeZero.pos n)
  calc
    _ = ∑ _a ∈ frequent x t, n := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ a ∈ frequent x t, t * copies x a :=
      sum_le_sum fun _ ha => (mem_filter.mp ha).2.le
    _ ≤ t*n := by
      rw [← mul_sum]
      exact Nat.mul_le_mul_left _ ((sum_le_sum_of_subset (subset_univ _)).trans
        ((count_all x).le.trans hk))

omit [NeZero n] in
private lemma band {q : ℕ} (hq : 0 < q) (F : ℕ → ℕ)
    (hf : ∀ i, F i ≤ n) : ∃ i < q, q * F (i+1) ≤ q * F i + n := by
  by_contra! h
  have hl (j : ℕ) (hj : j ≤ q) (hp : 0 < j) : j * n < q * F j := by
    induction j with
    | zero => omega
    | succ j ih =>
      have h₀ : j * n ≤ q * F j := by
        by_cases hz : j = 0
        · simp [hz]
        · exact (ih (by omega) (by omega)).le
      rw [Nat.succ_mul]
      exact (Nat.add_le_add_right h₀ n).trans_lt (h _ hj)
  exact (not_lt_of_ge (Nat.mul_le_mul_left _ (hf q))) (hl q le_rfl hq)

/-- One threshold works for all cyclic groups and occurrence types. -/
theorem split_exists {C η θ : ℝ} (hC : 0 < C) (hη : 0 < η) (hθ : 0 < θ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ [NeZero n] {I : Type} [Fintype I] (x : I → ZMod n),
      Fintype.card I ≤ n → Nonempty (Split x C η θ) := by
  classical
  obtain ⟨q,hq⟩ := exists_nat_gt (max (1/η) (C / min η θ))
  have hq₁ := (le_max_left _ _).trans hq.le
  have hq₂ := (le_max_right _ _).trans hq.le
  have hqr : (0:ℝ) < q := lt_of_lt_of_le (by positivity) hq₁
  have hqp : 0 < q := Nat.cast_pos.mp hqr
  have hsq : 1/(q:ℝ) ≤ η := (div_le_iff₀ hqr).mpr (by
    linarith [(div_le_iff₀ hη).mp hq₁])
  have hcq : C/(q:ℝ) ≤ min η θ := (div_le_iff₀ hqr).mpr (by
    linarith [(div_le_iff₀ (lt_min hη hθ)).mp hq₂])
  choose M hm using (fun t => DistinctSums.bounded_translation_pieces t q hqp)
  let S := fun t => 2 * M t + 1
  let u : ℕ → ℕ := Nat.rec 1 (fun _ t => t + q * S t)
  let K := (range q).sup (fun i => S (u i) * u i)
  obtain ⟨N,hN⟩ := exists_nat_gt ((K : ℝ) / η^2)
  refine ⟨N,?_⟩
  intro n hn inst J hJ x hk
  have hn' := hN.le.trans (Nat.cast_le.mpr hn)
  have hnk' : (K : ℝ) ≤ η^2 * n := by
    linarith [(div_le_iff₀ (by positivity : 0 < η^2)).mp hn']
  let F := fun i => ∑ a ∈ frequent x (u i), copies x a
  have hf (i) : F i ≤ n :=
    (sum_le_sum_of_subset (subset_univ _)).trans ((count_all x).le.trans hk)
  obtain ⟨i,hi,hgap⟩ := band hqp F hf
  let t := u i
  let H := frequent x t
  let T := frequent x (u (i+1))
  have step : u (i+1) = t + q * S t := rfl
  have hH : H.card ≤ t := freq_size x hk t
  have hk' : S t * t ≤ K := le_sup (f := fun j => S (u j) * u j) (mem_range.mpr hi)
  have hsub : H ⊆ T := by
    intro a ha
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2.trans_le
      (Nat.mul_le_mul_right _ (by rw [step]; exact Nat.le_add_right _ _))⟩
  have hmass : (Fintype.card J : ℝ) ≤ (∑ a ∈ H, (copies x a : ℝ)) +
      (∑ a ∈ Tᶜ, (copies x a : ℝ)) + η*n := by
    have h₁ : F (i+1) + (∑ a ∈ Tᶜ, copies x a) = Fintype.card J :=
      (sum_add_sum_compl T (copies x)).trans (count_all x)
    have h₂ : (q:ℝ) * F (i+1) ≤ (q:ℝ) * F i + n := by exact_mod_cast hgap
    have h₃ : (F (i+1) : ℝ) + (∑ a ∈ Tᶜ, (copies x a : ℝ)) = Fintype.card J := by
      exact_mod_cast h₁
    have h₄ : (F (i+1) : ℝ) - F i ≤ n/(q:ℝ) := (le_div_iff₀ hqr).mpr (by linarith)
    have h₅ : (n:ℝ)/(q:ℝ) ≤ η*n := by
      simpa [div_eq_mul_inv, mul_comm] using mul_le_mul_of_nonneg_right hsq
        (Nat.cast_nonneg n : (0:ℝ) ≤ n)
    rw [← Nat.cast_sum]
    change _ ≤ (F i : ℝ) + _ + _
    linarith
  let v : Fin t → ZMod n := fun j =>
    if hj : j.val < H.card then (H.equivFin.symm ⟨j.val,hj⟩).val else 0
  have hv (a) (ha : a ∈ H) : ∃ j, v j = a := by
    let j := H.equivFin ⟨a,ha⟩
    refine ⟨⟨j.val, j.isLt.trans_le hH⟩,?_⟩
    unfold v
    rw [dif_pos j.isLt]
    exact congrArg Subtype.val (H.equivFin.symm_apply_apply ⟨a,ha⟩)
  obtain ⟨B,_,hb,P,hp,hint⟩ := hm t n v univ
  rw [card_univ, ZMod.card] at hb
  let δ := C / ((q:ℝ)*S t)
  have hs : 1 ≤ S t := Nat.succ_pos _
  have hs' : (0:ℝ) < S t := Nat.cast_pos.mpr hs
  have hd : (S t : ℝ) * δ = C / q := by unfold δ; field_simp
  have hnpos : (0:ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  refine ⟨⟨H,Tᶜ,B,P,S t,δ,?_,hmass,?_,?_,fun y => (hp y (mem_univ _)).1,?_,hs,?_,
    by unfold δ; positivity, hd.le.trans (hcq.trans (min_le_right ..)),
    hd.le.trans (hcq.trans (min_le_left ..)),?_⟩⟩
  · exact disjoint_left.mpr fun _ ha hb' => mem_compl.mp hb' (hsub ha)
  · have hb' : (q:ℝ)*B.card ≤ n := by exact_mod_cast hb
    have h₁ : (B.card : ℝ) ≤ 1/(q:ℝ)*n := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hqr]
      linarith
    exact h₁.trans (mul_le_mul_of_nonneg_right hsq hnpos.le)
  · intro a ha y hy hz
    obtain ⟨j,rfl⟩ := hv a ha
    rw [add_comm] at hz ⊢
    exact hint _ (mem_sdiff.mpr ⟨mem_univ _,hy⟩) j (mem_sdiff.mpr ⟨mem_univ _,hz⟩)
  · intro y
    exact (Nat.mul_le_mul_left 2 (hp y (mem_univ _)).2.2.1).trans (Nat.le_succ _)
  · refine le_trans ?_ hnk'
    exact_mod_cast (Nat.mul_le_mul_left (S t) hH).trans hk'
  · intro a ha
    have h₀ : q * S t * copies x a ≤ n :=
      (Nat.mul_le_mul_right _ (show q * S t ≤ u (i+1) by rw [step]; omega)).trans
        (le_of_not_gt fun h => mem_compl.mp ha (mem_filter.mpr ⟨mem_univ _,h⟩))
    have h₁ : (q:ℝ) * S t * copies x a ≤ n := by exact_mod_cast h₀
    unfold δ
    rw [← mul_div_assoc, div_le_div_iff₀ hnpos (by positivity)]
    linarith [mul_le_mul_of_nonneg_left h₁ hC.le]

#print axioms count_all
#print axioms split_exists

end CyclicPieces
end

/- Source: PieceMass.lean -/
/-! Mass accounting in occurrence coordinates and in translation coordinates. -/
noncomputable section
namespace CyclicPieces
open Finset
variable {n : ℕ} [NeZero n] {I : Type} [Fintype I] {C η θ : ℝ}
  {x : I → ZMod n} {w : I → ZMod n → ℝ}

structure Weights (x : I → ZMod n) (w : I → ZMod n → ℝ) (C : ℝ) : Prop where
  nn : ∀ i y, 0 ≤ w i y
  hi : ∀ i y, w i y ≤ C/n
  row : ∀ i, ∑ y, w i y = 1
  col : ∀ y, ∑ i, w i y ≤ 1
  out : ∀ z, ∑ i, w i (z - x i) ≤ 1

def agg (x : I → ZMod n) (w : I → ZMod n → ℝ) (a y : ZMod n) : ℝ :=
  ∑ i ∈ fiber x a, w i y

def keep (s : Split x C η θ) (w : I → ZMod n → ℝ) (i : I) (y : ZMod n) : ℝ :=
  if x i ∈ s.L ∧ s.P y ≠ s.P (x i+y) then w i y else 0

def heavy (s : Split x C η θ) (w : I → ZMod n → ℝ) (y z : ZMod n) : ℝ :=
  if z-y ∈ s.H ∧ y ∉ s.B ∧ z ∉ s.B then (1-η)*agg x w (z-y) y else 0

variable (s : Split x C η θ) (h : Weights x w C)

private lemma agg_col (x : I → ZMod n) (w : I → ZMod n → ℝ) (y : ZMod n) :
    ∑ a, agg x w a y = ∑ i, w i y :=
  sum_fiberwise univ x (fun i => w i y)

private lemma agg_out (x : I → ZMod n) (w : I → ZMod n → ℝ) (z : ZMod n) :
    ∑ a, agg x w a (z-a) = ∑ i, w i (z-x i) := by
  rw [← sum_fiberwise univ x (fun i => w i (z-x i))]
  exact sum_congr rfl fun a _ => sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

omit [NeZero n] in
private lemma agg_keep (a y : ZMod n) : agg x (keep s w) a y =
    if a ∈ s.L ∧ s.P y ≠ s.P (a+y) then agg x w a y else 0 := by
  unfold agg keep
  rw [ite_sum_zero]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

include h

private lemma agg_nn (a y : ZMod n) : 0 ≤ agg x w a y :=
  sum_nonneg fun i _ => h.nn i _

private lemma agg_row (a : ZMod n) : ∑ y, agg x w a y = (copies x a : ℝ) := by
  unfold agg
  rw [sum_comm]
  simp [h.row, copies]

theorem keep_bounds (i : I) (y : ZMod n) : 0 ≤ keep s w i y ∧ keep s w i y ≤ w i y := by
  unfold keep
  split
  · exact ⟨h.nn _ _,le_rfl⟩
  · exact ⟨le_rfl,h.nn _ _⟩

theorem heavy_nn (he : η ≤ 1) (y z : ZMod n) : 0 ≤ heavy s w y z := by
  unfold heavy
  split
  · exact mul_nonneg (sub_nonneg.mpr he) (agg_nn h _ _)
  · exact le_rfl

theorem heavy_support {y z : ZMod n} (hp : 0 < heavy s w y z) :
    z-y ∈ s.H ∧ s.P z = s.P y ∧ ∃ i, x i + y = z ∧ 0 < w i y := by
  unfold heavy at hp
  split at hp
  next hv =>
    have hi := s.internal (z-y) hv.1 y hv.2.1 (by rw [sub_add_cancel]; exact hv.2.2)
    rw [sub_add_cancel] at hi
    refine ⟨hv.1,hi,?_⟩
    by_contra! hn
    have hz : agg x w (z-y) y = 0 := by
      apply sum_eq_zero
      intro i hi
      exact le_antisymm (hn i (by rw [(mem_filter.mp hi).2,sub_add_cancel])) (h.nn _ _)
    simp [hz] at hp
  next => exact (lt_irrefl _ hp).elim

private lemma heavy_dual (hη : 0 < η) (he : η ≤ 1) (a y : ZMod n) :
    heavy s w y (a+y) ≤ (1-η)*agg x w a y ∧
    heavy s w y (a+y) + agg x (keep s w) a y ≤ agg x w a y := by
  have hp := agg_nn h a y
  have hm := mul_nonneg (sub_nonneg.mpr he) hp
  have hh := mul_le_of_le_one_left hp (show 1-η ≤ 1 by linarith)
  rw [heavy, add_sub_cancel_right, agg_keep]
  split
  next ha =>
    rw [if_neg (fun hl => disjoint_left.mp s.disj ha.1 hl.1),add_zero]
    exact ⟨le_rfl,hh⟩
  next =>
    rw [zero_add]
    exact ⟨hm,by split; exact le_rfl; exact hp⟩

theorem col_budget (hη : 0 < η) (he : η ≤ 1) (y : ZMod n) :
    (∑ z, heavy s w y z) ≤ 1-η ∧
    (∑ z, heavy s w y z) + (∑ i, keep s w i y) ≤ 1 := by
  have heq : (∑ a, heavy s w y (a+y)) = ∑ z, heavy s w y z :=
    Equiv.sum_comp (Equiv.addRight y) (heavy s w y)
  have hb := sum_le_sum (s := univ) fun a _ => (heavy_dual s h hη he a y).1
  have hc := sum_le_sum (s := univ) fun a _ => (heavy_dual s h hη he a y).2
  rw [heq, ← mul_sum, agg_col] at hb
  rw [sum_add_distrib, heq, agg_col, agg_col] at hc
  exact ⟨hb.trans (mul_le_of_le_one_right (sub_nonneg.mpr he) (h.col _)),hc.trans (h.col _)⟩

theorem out_budget (hη : 0 < η) (he : η ≤ 1) (z : ZMod n) :
    (∑ y, heavy s w y z) ≤ 1-η ∧
    (∑ y, heavy s w y z) + (∑ i, keep s w i (z-x i)) ≤ 1 := by
  have heq : (∑ a, heavy s w (z-a) z) = ∑ y, heavy s w y z :=
    Equiv.sum_comp (Equiv.subLeft z) (fun y => heavy s w y z)
  have hb := sum_le_sum (s := univ) fun a _ => (heavy_dual s h hη he a (z-a)).1
  have hc := sum_le_sum (s := univ) fun a _ => (heavy_dual s h hη he a (z-a)).2
  simp only [add_sub_cancel] at hb hc
  rw [heq, ← mul_sum, agg_out] at hb
  rw [sum_add_distrib, heq, agg_out, agg_out] at hc
  exact ⟨hb.trans (mul_le_of_le_one_right (sub_nonneg.mpr he) (h.out _)),hc.trans (h.out _)⟩

theorem heavy_cap (hη : 0 < η) (he : η ≤ 1) (a : ZMod n) :
    (∑ y, heavy s w y (a+y)) ≤ (copies x a : ℝ) := by
  have hb := sum_le_sum (s := univ) fun y _ => (heavy_dual s h hη he a y).1
  rw [← mul_sum,agg_row h] at hb
  exact hb.trans (mul_le_of_le_one_left (by positivity) (by linarith))

private lemma heavy_loss (hη : 0 < η) (he : η ≤ 1) (hk : Fintype.card I ≤ n) :
    (∑ a ∈ s.H, (copies x a : ℝ)) ≤
    (∑ a ∈ s.H, ∑ y, heavy s w y (a+y)) + 3 * (η*n) := by
  have point (a : ZMod n) (ha : a ∈ s.H) (y : ZMod n) :
      agg x w a y ≤ heavy s w y (a+y) + η*agg x w a y +
      (if y ∈ s.B then agg x w a y else 0) +
      (if a+y ∈ s.B then agg x w a y else 0) := by
    have h₀ := agg_nn h a y
    have h₁ := mul_nonneg hη.le h₀
    have h₂ := heavy_nn s h he y (a+y)
    by_cases hy : y ∈ s.B <;> by_cases hz : a+y ∈ s.B
    · rw [if_pos hy,if_pos hz]; linarith
    · rw [if_pos hy,if_neg hz]; linarith
    · rw [if_neg hy,if_pos hz]; linarith
    · rw [if_neg hy,if_neg hz,heavy,add_sub_cancel_right,if_pos ⟨ha,hy,hz⟩]; linarith
  have hs := sum_le_sum (s := s.H) fun a ha => sum_le_sum (s := univ) fun y _ => point a ha y
  simp only [sum_add_distrib,← mul_sum,agg_row h] at hs
  have col : (∑ a ∈ s.H, ∑ y, if y ∈ s.B then agg x w a y else 0) ≤ η*n := by
    simp only [← sum_filter,filter_mem_eq_inter,univ_inter]
    rw [sum_comm]
    refine le_trans (b := ∑ _y ∈ s.B, (1:ℝ)) (sum_le_sum fun y _ => ?_) (by simpa using s.marks)
    refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun a _ _ => agg_nn h a y)) ?_
    rw [agg_col]; exact h.col y
  have out : (∑ a ∈ s.H, ∑ y, if a+y ∈ s.B then agg x w a y else 0) ≤ η*n := by
    have ea (a) : (∑ y, if a+y ∈ s.B then agg x w a y else 0) =
        ∑ z ∈ s.B, agg x w a (z-a) := by
      have hh : (∑ y, if a+y ∈ s.B then agg x w a ((a+y)-a) else 0) =
          ∑ z, if z ∈ s.B then agg x w a (z-a) else 0 :=
        Equiv.sum_comp (Equiv.addLeft a) (fun z => if z ∈ s.B then agg x w a (z-a) else 0)
      simpa only [add_sub_cancel_left,← sum_filter,filter_mem_eq_inter,univ_inter] using hh
    simp_rw [ea]
    rw [sum_comm]
    refine le_trans (b := ∑ _z ∈ s.B, (1:ℝ)) (sum_le_sum fun z _ => ?_) (by simpa using s.marks)
    refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun a _ _ => agg_nn h a (z-a))) ?_
    rw [agg_out]; exact h.out z
  have hb : (∑ a ∈ s.H, (copies x a : ℝ)) ≤ n := by
    exact_mod_cast (sum_le_sum_of_subset (f := copies x) (subset_univ s.H)).trans
      ((count_all x).le.trans hk)
  linarith [mul_le_mul_of_nonneg_left hb hη.le]

private lemma light_loss :
    (∑ a ∈ s.L, (copies x a : ℝ)) ≤ (∑ i, ∑ y, keep s w i y) + η*n := by
  have hp (y : ZMod n) : (∑ a ∈ s.L, agg x w a y) ≤
      (∑ i, keep s w i y) + η := by
    let U := s.L.filter fun a => s.P y = s.P (a+y)
    have hu : U.card ≤ s.S := by
      have ht : U.card ≤ (s.P y).card := by
        apply card_le_card_of_injOn (fun a => a+y)
        · intro a ha
          change a+y ∈ s.P y
          rw [(mem_filter.mp ha).2]
          exact s.cover _
        exact fun _ _ _ _ heq => add_right_cancel heq
      have := s.bound y
      omega
    have hsmall : ∑ a ∈ U, agg x w a y ≤ η := by
      calc
        _ ≤ ∑ _a ∈ U, s.δ := by
          refine sum_le_sum fun a ha => le_trans ?_ (s.many a (mem_filter.mp ha).1)
          apply le_trans (sum_le_card_nsmul _ _ (C/n) (fun i _ => h.hi i y))
          rw [nsmul_eq_mul]; exact le_rfl
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul]
          exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu) s.dpos).trans s.loss
    have h₁ : ∑ a ∈ s.L, agg x (keep s w) a y ≤ ∑ i, keep s w i y := by
      rw [← agg_col x]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
        fun a _ _ => sum_nonneg fun i _ => (keep_bounds s h i _).1
    have heq : (∑ a ∈ s.L, agg x w a y) =
        (∑ a ∈ s.L, agg x (keep s w) a y) + ∑ a ∈ U, agg x w a y := by
      unfold U
      rw [sum_filter,← sum_add_distrib]
      refine sum_congr rfl fun a ha => ?_
      rw [agg_keep]
      by_cases hp : s.P y = s.P (a+y) <;> simp [ha,hp]
    exact heq.le.trans (add_le_add h₁ hsmall)
  have ht := sum_le_sum (s := univ) fun y _ => hp y
  rw [sum_comm, sum_add_distrib, sum_comm (s := univ) (t := univ),
    sum_const, card_univ, ZMod.card, nsmul_eq_mul,mul_comm _ η] at ht
  simpa only [agg_row h] using ht

theorem total_mass (hη : 0 < η) (he : η ≤ 1) (hk : Fintype.card I ≤ n) :
    (Fintype.card I : ℝ) ≤ (∑ i, ∑ y, keep s w i y) +
      (∑ a ∈ s.H, ∑ y, heavy s w y (a+y)) + 5 * (η*n) := by
  linarith [s.mass, heavy_loss s h hη he hk, light_loss s h]

#print axioms keep_bounds
#print axioms heavy_nn
#print axioms heavy_support
#print axioms col_budget
#print axioms out_budget
#print axioms heavy_cap
#print axioms total_mass

end CyclicPieces
end

/- Source: PieceLight.lean -/
/-! The retained light hypergraph has small codegrees, small blocks and
three different blocks on each edge. The exact star loads are recorded. -/
noncomputable section
namespace CyclicPieces
open Finset SmallCodegree
variable {n : ℕ} [NeZero n] {I : Type} [Fintype I] {C η θ : ℝ}
  {x : I → ZMod n} {w : I → ZMod n → ℝ}

abbrev Vert (I : Type) (n : ℕ) := I ⊕ (ZMod n ⊕ ZMod n)
abbrev Part (I : Type) (n : ℕ) := I ⊕ Finset (ZMod n)

abbrev rowV (i : I) : Vert I n := .inl i
abbrev colV (y : ZMod n) : Vert I n := .inr (.inl y)
abbrev outV (z : ZMod n) : Vert I n := .inr (.inr z)

variable (s : Split x C η θ)

def lights := univ.filter fun p : I × ZMod n =>
  x p.1 ∈ s.L ∧ s.P p.2 ≠ s.P (x p.1 + p.2)

abbrev Light := ↥(lights s)

def wt (w : I → ZMod n → ℝ) (p : Light s) := w p.val.1 p.val.2

def block : Vert I n → Part I n
  | .inl i => .inl i
  | .inr (.inl y) => .inr (s.P y)
  | .inr (.inr z) => .inr (s.P z)

theorem light_mem (p : Light s) :
    x p.val.1 ∈ s.L ∧ s.P p.val.2 ≠ s.P (x p.val.1 + p.val.2) :=
  (mem_filter.mp p.property).2

theorem piece_card (c : Finset (ZMod n)) :
    2 * (univ.filter fun y => s.P y = c).card ≤ s.S := by
  let U := univ.filter fun y => s.P y = c
  by_cases hu : U.Nonempty
  · obtain ⟨y,hy⟩ := hu
    have hs : U ⊆ s.P y := fun a ha => by
      rw [(mem_filter.mp hy).2, ← (mem_filter.mp ha).2]
      exact s.cover _
    exact (Nat.mul_le_mul_left _ (card_le_card hs)).trans (s.bound y)
  · change 2 * U.card ≤ s.S
    simp [not_nonempty_iff_eq_empty.mp hu]

theorem light_mass (w : I → ZMod n → ℝ) :
    ∑ p, wt s w p = ∑ i, ∑ y, keep s w i y := by
  change (∑ p : ↥(lights s), (fun p : I × ZMod n => w p.1 p.2) p.val) = _
  rw [sum_coe_sort (lights s) (fun p : I × ZMod n => w p.1 p.2),lights,sum_filter,Fintype.sum_prod_type]
  rfl

variable [DecidableEq I]

def tri (p : Light s) : Finset (Vert I n) :=
  {rowV p.val.1,colV p.val.2,outV (x p.val.1 + p.val.2)}

theorem tri_card (p : Light s) : (tri s p).card = 3 := by simp [tri,rowV,colV,outV]

theorem block_bound (c : Part I n) :
    (univ.filter fun v => block s v = c).card ≤ s.S := by
  cases c with
  | inl i =>
    apply le_trans _ s.spos
    apply card_le_one.mpr
    intro a ha b hb
    have ea := (mem_filter.mp ha).2
    have eb := (mem_filter.mp hb).2
    rcases a with j|y|z <;> rcases b with k|u|v <;> simp [block] at ea eb ⊢
    exact ea.trans eb.symm
  | inr c =>
    let U := univ.filter fun y => s.P y = c
    have hs : (univ.filter fun v => block s v = .inr c) ⊆
        U.image (colV (I := I)) ∪ U.image (outV (I := I)) := by
      intro v hv
      have h := (mem_filter.mp hv).2
      rcases v with i|y|z
      · simp [block] at h
      · exact mem_union_left _ (mem_image_of_mem _ (show y ∈ U by simpa [block,U] using h))
      · exact mem_union_right _ (mem_image_of_mem _ (show z ∈ U by simpa [block,U] using h))
    refine (card_le_card hs).trans ((card_union_le ..).trans ?_)
    have hb : U.card + U.card ≤ s.S := by simpa [two_mul,U] using piece_card s c
    exact (Nat.add_le_add card_image_le card_image_le).trans hb

theorem block_inj (p : Light s) : Set.InjOn (block s) (tri s p) := by
  have hn := (light_mem s p).2
  intro u hu v hv huv
  simp only [tri,mem_coe,mem_insert,mem_singleton] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
    simp_all [block,rowV,colV,outV,Ne.symm hn]

private lemma load_expr (w : I → ZMod n → ℝ) (v : Vert I n) :
    load (tri s) (wt s w) v = ∑ i, ∑ y,
      if v ∈ ({rowV i,colV y,outV (x i + y)} : Finset (Vert I n)) then keep s w i y else 0 := by
  let g := fun p : I × ZMod n =>
    if v ∈ ({rowV p.1,colV p.2,outV (x p.1 + p.2)} : Finset (Vert I n))
    then w p.1 p.2 else 0
  rw [load,SmallCodegree.star,sum_filter]
  change (∑ p : ↥(lights s), g p.val) = _
  rw [sum_coe_sort,lights,sum_filter,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun y _ => ?_
  dsimp [g,keep]
  split <;> split <;> simp_all

theorem row_load (w : I → ZMod n → ℝ) (i : I) :
    load (tri s) (wt s w) (rowV i) = ∑ y, keep s w i y := by
  rw [load_expr]
  simp [rowV,colV,outV]

theorem col_load (w : I → ZMod n → ℝ) (y : ZMod n) :
    load (tri s) (wt s w) (colV y) = ∑ i, keep s w i y := by
  rw [load_expr]
  simp [rowV,colV,outV]

theorem out_load (w : I → ZMod n → ℝ) (z : ZMod n) :
    load (tri s) (wt s w) (outV z) = ∑ i, keep s w i (z-x i) := by
  rw [load_expr]
  simp [rowV,colV,outV,← sub_eq_iff_eq_add']

private lemma pair_fixed (p r : Light s) (u v : Vert I n) (huv : u ≠ v)
    (hp : p ∈ SmallCodegree.star (tri s) u ∩ SmallCodegree.star (tri s) v)
    (hr : r ∈ SmallCodegree.star (tri s) u ∩ SmallCodegree.star (tri s) v) :
    x p.val.1 = x r.val.1 ∧ p.val.2 = r.val.2 := by
  have hpair : (p.val.1 = r.val.1 ∧ p.val.2 = r.val.2) ∨
      (p.val.1 = r.val.1 ∧ x p.val.1 + p.val.2 = x r.val.1 + r.val.2) ∨
      (p.val.2 = r.val.2 ∧ x p.val.1 + p.val.2 = x r.val.1 + r.val.2) := by
    rcases u with i|y|z <;> rcases v with j|b|c <;>
      simp [SmallCodegree.star,tri,rowV,colV,outV] at hp hr huv <;> grind
  rcases hpair with ⟨h₁,h₂⟩|⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact ⟨congrArg x h₁,h₂⟩
  · rw [h₁] at h₂
    exact ⟨congrArg x h₁,add_left_cancel h₂⟩
  · rw [h₁] at h₂
    exact ⟨add_right_cancel h₂,h₁⟩

theorem light_feasible (h : Weights x w C) : Feasible (tri s) (wt s w) s.δ := by
  refine ⟨fun p => h.nn _ _, ?_, ?_⟩
  · rintro (i|y|z)
    · rw [row_load]
      exact (sum_le_sum fun y _ => (keep_bounds s h i y).2).trans_eq (h.row i)
    · rw [col_load]
      exact (sum_le_sum fun i _ => (keep_bounds s h i y).2).trans (h.col y)
    · rw [out_load]
      exact (sum_le_sum fun i _ => (keep_bounds s h i _).2).trans (h.out z)
  · intro u v huv
    let K := SmallCodegree.star (tri s) u ∩ SmallCodegree.star (tri s) v
    by_cases hk : K.Nonempty
    · obtain ⟨p,hp⟩ := hk
      have hcard : K.card ≤ copies x (x p.val.1) := by
        apply card_le_card_of_injOn (fun r : Light s => r.val.1)
        · exact fun r hr => mem_filter.mpr ⟨mem_univ _,(pair_fixed s r p u v huv hr hp).1⟩
        · exact fun r hr t ht he => Subtype.ext (Prod.ext he (pair_fixed s r t u v huv hr ht).2)
      have h₀ := h.nn p.val.1 p.val.2
      have h₁ := h.hi p.val.1 p.val.2
      refine (sum_le_card_nsmul _ _ (C/n) (fun _ _ => h.hi _ _)).trans ?_
      rw [nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (h₀.trans h₁)).trans
        (s.many _ (light_mem s p).1)
    · change (∑ p ∈ K, wt s w p) ≤ _
      rw [not_nonempty_iff_eq_empty.mp hk,sum_empty]
      exact s.dpos

#print axioms light_mem
#print axioms piece_card
#print axioms light_mass
#print axioms tri_card
#print axioms block_bound
#print axioms block_inj
#print axioms row_load
#print axioms col_load
#print axioms out_load
#print axioms light_feasible

end CyclicPieces
end

/- Source: PieceLaw.lean -/
/-! A global permutation law, sampled afresh for each piece. We suppress
arrows of zero marginal even on outcomes of probability zero. -/
noncomputable section
namespace CyclicPieces
open Finset SmallCodegree

abbrev Atom (n : ℕ) := Equiv.Perm (ZMod n ⊕ ZMod n)

section Marginal
variable {n : ℕ} [NeZero n] {D : ZMod n → ZMod n → ℝ}

abbrev Arrow (D : ZMod n → ZMod n → ℝ) (σ : Atom n) (y z : ZMod n) :=
  σ (.inl y) = .inr z ∧ 0 < D y z

def hit (D : ZMod n → ZMod n → ℝ) (σ : Atom n) (y z : ZMod n) : ℝ :=
  if Arrow D σ y z then 1 else 0

structure Law (D : ZMod n → ZMod n → ℝ) where
  μ : Atom n → ℝ
  nn : ∀ σ, 0 ≤ μ σ
  norm : ∑ σ, μ σ = 1
  marginal : ∀ y z, ∑ σ, μ σ * hit D σ y z = D y z

private lemma law_exists (hn : ∀ y z, 0 ≤ D y z)
    (hc : ∀ y, ∑ z, D y z ≤ 1) (ho : ∀ z, ∑ y, D y z ≤ 1) :
    Nonempty (Law D) := by
  obtain ⟨μ,hμ,h₁,hm⟩ := DistinctSums.bipartite_marginals D hn hc ho
  refine ⟨⟨μ,hμ,h₁,?_⟩⟩
  intro y z
  by_cases hp : 0 < D y z
  · simpa [hit, Arrow, hp, mul_ite] using hm y z
  · have hz := le_antisymm (not_lt.mp hp) (hn y z)
    simp [hit, Arrow, hz]

private lemma hit_col (D : ZMod n → ZMod n → ℝ) (y : ZMod n) (σ : Atom n) :
    0 ≤ (∑ z, hit D σ y z) ∧ (∑ z, hit D σ y z) ≤ 1 := by
  simp only [hit,sum_boole]
  refine ⟨by positivity,?_⟩
  exact_mod_cast (card_le_one (s := univ.filter fun z => Arrow D σ y z)).mpr
    (fun _ ha _ hb => Sum.inr.inj ((mem_filter.mp ha).2.1.symm.trans (mem_filter.mp hb).2.1))

private lemma hit_out (D : ZMod n → ZMod n → ℝ) (z : ZMod n) (σ : Atom n) :
    0 ≤ (∑ y, hit D σ y z) ∧ (∑ y, hit D σ y z) ≤ 1 := by
  simp only [hit,sum_boole]
  refine ⟨by positivity,?_⟩
  exact_mod_cast (card_le_one (s := univ.filter fun y => Arrow D σ y z)).mpr
    (fun _ ha _ hb => Sum.inl.inj (σ.injective
      ((mem_filter.mp ha).2.1.trans (mem_filter.mp hb).2.1.symm)))

end Marginal

section Availability
variable {G Ω : Type} [Fintype G] [Fintype Ω] {η : ℝ}

def factor (F : Ω → G → ℝ) (p : G → ℝ) (σ : Ω) :=
  (1 - ∑ j, F σ j) / (1 - ∑ j, p j)

private lemma factor_ok (μ : Ω → ℝ) (hμ : ∑ σ, μ σ = 1)
    (F : Ω → G → ℝ) (p : G → ℝ) (d : ℝ)
    (hF : ∀ σ, 0 ≤ (∑ j, F σ j) ∧ (∑ j, F σ j) ≤ 1)
    (hm : ∀ j, (∑ σ, μ σ * F σ j) = p j)
    (hη : 0 < η) (hd : 0 ≤ d)
    (hb : (∑ j, p j) ≤ 1-η ∧ (∑ j, p j) + d ≤ 1) :
    (∀ σ, 0 ≤ factor F p σ ∧ factor F p σ ≤ 1/η) ∧
    (∑ σ, μ σ * factor F p σ) = 1 ∧ (∀ σ, factor F p σ * d ≤ 1) := by
  have hp : η ≤ 1 - ∑ j, p j := by linarith [hb.1]
  have hpp := hη.trans_le hp
  refine ⟨?_,?_,?_⟩
  · intro σ
    exact ⟨div_nonneg (sub_nonneg.mpr (hF σ).2) hpp.le,
      div_le_div₀ zero_le_one (sub_le_self _ (hF σ).1) hη hp⟩
  · simp only [factor,← mul_div_assoc,← sum_div,mul_sub,mul_one,sum_sub_distrib,hμ,mul_sum]
    rw [sum_comm]
    simp_rw [hm]
    exact div_self hpp.ne'
  · intro σ
    rw [factor,div_mul_eq_mul_div,div_le_iff₀ hpp,one_mul]
    exact (mul_le_of_le_one_left hd (sub_le_self _ (hF σ).1)).trans (by linarith [hb.2])

omit [Fintype Ω] in
private lemma factor_unused {F : Ω → G → ℝ} {p : G → ℝ} {σ : Ω}
    (hf : 0 < factor F p σ) (hn : ∀ j, 0 ≤ F σ j) (hu : ∑ j, F σ j ≤ 1)
    (j : G) (he : F σ j = 1) : False := by
  have hlo : 1 ≤ ∑ k, F σ k := he.symm.le.trans (single_le_sum (fun k _ => hn k) (mem_univ _))
  rw [factor, le_antisymm hu hlo,sub_self,zero_div] at hf
  exact lt_irrefl _ hf

end Availability

variable {n : ℕ} [NeZero n] {I : Type} [Fintype I] {C η θ : ℝ}
  {x : I → ZMod n} {w : I → ZMod n → ℝ}
  (s : Split x C η θ)

theorem heavy_law (h : Weights x w C) (hη : 0 < η) (he : η ≤ 1) :
    Nonempty (Law (heavy s w)) := by
  exact law_exists (heavy_nn s h he) (fun y => (col_budget s h hη he y).1.trans
    (sub_le_self _ hη.le)) (fun z => (out_budget s h hη he z).1.trans (sub_le_self _ hη.le))

def tilt (w : I → ZMod n → ℝ) : Vert I n → Atom n → ℝ
  | .inl _ => fun _ => 1
  | .inr (.inl y) => factor (fun σ z => hit (heavy s w) σ y z) (heavy s w y)
  | .inr (.inr z) => factor (fun σ y => hit (heavy s w) σ y z) (fun y => heavy s w y z)

theorem tilt_ok [DecidableEq I] (h : Weights x w C) (hη : 0 < η) (he : η ≤ 1)
    (l : Law (heavy s w)) (v : Vert I n) :
    (∀ σ, 0 ≤ tilt s w v σ ∧ tilt s w v σ ≤ 1/η) ∧
    (∑ σ, l.μ σ * tilt s w v σ) = 1 ∧
    (∀ σ, tilt s w v σ * load (tri s) (wt s w) v ≤ 1) := by
  have hn (v : Vert I n) : 0 ≤ load (tri s) (wt s w) v :=
    sum_nonneg fun _ _ => h.nn _ _
  rcases v with i|y|z
  · have h₀ : 1 ≤ 1/η := (one_le_div hη).mpr he
    simpa [tilt,l.norm] using And.intro h₀ ((light_feasible s h).2.1 (rowV i))
  · apply factor_ok l.μ l.norm _ _ _ (hit_col _ y) (l.marginal y) hη (hn (colV y))
    rw [col_load]
    exact col_budget s h hη he y
  · apply factor_ok l.μ l.norm _ _ _ (hit_out _ z) (fun y => l.marginal y z) hη (hn (outV z))
    rw [out_load]
    exact out_budget s h hη he z

theorem tilt_col_free {σ : Atom n} {y z : ZMod n}
    (ht : 0 < tilt s w (colV y) σ) (ha : Arrow (heavy s w) σ y z) : False := by
  apply factor_unused (F := fun σ z => hit (heavy s w) σ y z)
    ht _ (hit_col _ y σ).2 z (if_pos ha)
  intro j
  unfold hit
  split <;> norm_num

theorem tilt_out_free {σ : Atom n} {y z : ZMod n}
    (ht : 0 < tilt s w (outV z) σ) (ha : Arrow (heavy s w) σ y z) : False := by
  apply factor_unused (F := fun σ y => hit (heavy s w) σ y z)
    ht _ (hit_out _ z σ).2 y (if_pos ha)
  intro j
  unfold hit
  split <;> norm_num

abbrev partOf (y : ZMod n) : Part I n := .inr (s.P y)

def score (w : I → ZMod n → ℝ) [DecidableEq I] (a : ZMod n) (c : Part I n) (σ : Atom n) :=
  ∑ y, if partOf s y = c then hit (heavy s w) σ y (a+y) else 0

def chosen (w : I → ZMod n → ℝ) (o : Part I n → Atom n) (a : ZMod n) :=
  univ.filter fun y => Arrow (heavy s w) (o (partOf s y)) y (a+y)

variable [DecidableEq I]

theorem score_bound (w : I → ZMod n → ℝ) (a : ZMod n) (c : Part I n) (σ : Atom n) :
    0 ≤ score s w a c σ ∧ score s w a c σ ≤ s.S := by
  rw [score,← sum_filter]
  refine ⟨sum_nonneg fun _ _ => by unfold hit; split <;> norm_num,?_⟩
  refine le_trans (sum_le_card_nsmul _ _ 1 (fun _ _ => by unfold hit; split <;> norm_num)) ?_
  rw [nsmul_eq_mul, mul_one]
  apply Nat.cast_le.mpr
  cases c with
  | inl i => simp [partOf]
  | inr c =>
    have ht := piece_card s c
    simp only [partOf,Sum.inr.injEq]
    omega

theorem score_count (w : I → ZMod n → ℝ) (o : Part I n → Atom n) (a : ZMod n) :
    (∑ c, score s w a c (o c)) = ((chosen s w o a).card : ℝ) := by
  unfold score
  rw [sum_comm]
  simp only [sum_ite_eq,mem_univ,if_true,hit,sum_boole,chosen]

theorem score_mean (l : Law (heavy s w)) (a : ZMod n) :
    (∑ _c : Part I n, ∑ σ, l.μ σ * score s w a _c σ) = ∑ y, heavy s w y (a+y) := by
  rw [sum_comm]
  have hs (σ : Atom n) : ∑ c, score s w a c σ = ∑ y, hit (heavy s w) σ y (a+y) := by
    unfold score
    rw [sum_comm]
    simp
  simp only [← mul_sum,hs]
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => l.marginal y (a+y)

#print axioms heavy_law
#print axioms tilt_ok
#print axioms tilt_col_free
#print axioms tilt_out_free
#print axioms score_bound
#print axioms score_count
#print axioms score_mean

end CyclicPieces
end

/- Source: PieceAssignment.lean -/
/-! Turn the joint outcome into a matching on the original row occurrences.
The chosen columns of each heavy shift and the available rows of that
shift both receive injections from a finite set of the capped size. -/
noncomputable section
namespace CyclicPieces
open Finset SmallCodegree

private lemma sum_injective {A B E : Type} {f : A → E} {g : B → E}
    (hf : Function.Injective f) (hg : Function.Injective g) (hh : ∀ a b, f a ≠ g b) :
    Function.Injective (Sum.elim f g) := by
  rintro (a|b) (a'|b') h
  · exact congrArg Sum.inl (hf h)
  · exact (hh a b' h).elim
  · exact (hh a' b h.symm).elim
  · exact congrArg Sum.inr (hg h)

variable {n : ℕ} {I : Type} {x : I → ZMod n} {Y Z : Finset (ZMod n)}

private lemma assignment {J : Type} [Fintype J] (r : J → I) (c : J → ZMod n)
    (hr : Function.Injective r) (hc : Function.Injective c)
    (hz : Function.Injective fun j => x (r j) + c j)
    (hm : ∀ j, c j ∈ Y ∧ x (r j) + c j ∈ Z) :
    ∃ (U : Finset I) (y : I → ZMod n), (∀ i ∈ U, y i ∈ Y ∧ x i + y i ∈ Z) ∧
      Set.InjOn y U ∧ Set.InjOn (fun i => x i + y i) U ∧ U.card = Fintype.card J := by
  classical
  let y := fun i => if h : ∃ j, r j = i then c h.choose else 0
  have hey (j : J) : y (r j) = c j := by
    unfold y
    split
    next h => exact congrArg c (hr h.choose_spec)
    next h => exact (h ⟨j,rfl⟩).elim
  refine ⟨univ.image r,y,?_,?_,?_,by rw [card_image_of_injective _ hr,card_univ]⟩
  · intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    rw [hey]
    exact hm j
  · intro i hi i' hi' he
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    obtain ⟨j',_,rfl⟩ := mem_image.mp hi'
    rw [hey, hey] at he
    exact congrArg r (hc he)
  · intro i hi i' hi' he
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    obtain ⟨j',_,rfl⟩ := mem_image.mp hi'
    dsimp only at he
    rw [hey, hey] at he
    exact congrArg r (hz he)

variable [NeZero n] [Fintype I] {C η θ : ℝ} {w : I → ZMod n → ℝ}
  (s : Split x C η θ) (o : Part I n → Atom n)

/-- The number of retained heavy arrows of a given shift after clipping. -/
def cap (w : I → ZMod n → ℝ) (j : ↥s.H) :=
  min (copies x j.val) (chosen s w o j.val).card

private lemma heavy_assignment (h : Weights x w C)
    (hpos : ∀ i y, 0 < w i y → y ∈ Y ∧ x i + y ∈ Z) :
    ∃ (r : (Σ j : ↥s.H, Fin (cap s o w j)) → I) (c : (Σ j : ↥s.H, Fin (cap s o w j)) → ZMod n),
      Function.Injective r ∧ Function.Injective c ∧
      Function.Injective (fun u => x (r u) + c u) ∧
      (∀ u, c u ∈ Y ∧ x (r u) + c u ∈ Z) ∧
      (∀ u, x (r u) ∈ s.H) ∧
      (∀ u, Arrow (heavy s w) (o (partOf s (c u))) (c u) (x (r u) + c u)) ∧
      (∀ u, Arrow (heavy s w) (o (partOf s (x (r u)+c u))) (c u) (x (r u) + c u)) := by
  classical
  let T := Σ j : ↥s.H, Fin (cap s o w j)
  let e (j : ↥s.H) : Fin (cap s o w j) ↪ ↥(fiber x j.val) :=
    Classical.choice (Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_fin,Fintype.card_coe]; exact min_le_left _ _))
  let g (j : ↥s.H) : Fin (cap s o w j) ↪ ↥(chosen s w o j.val) :=
    Classical.choice (Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_fin,Fintype.card_coe]; exact min_le_right _ _))
  let r := fun u : T => (e u.1 u.2).val
  let c := fun u : T => (g u.1 u.2).val
  let z := fun u : T => x (r u) + c u
  have hl (u : T) : x (r u) = u.1.val := (mem_filter.mp (e u.1 u.2).property).2
  have ha (u : T) : Arrow (heavy s w) (o (partOf s (c u))) (c u) (z u) := by
    unfold z
    rw [hl]
    exact (mem_filter.mp (g u.1 u.2).property).2
  have hb (u : T) : Arrow (heavy s w) (o (partOf s (z u))) (c u) (z u) := by
    have hs := (heavy_support s h (ha u).2).2.1
    have he : partOf s (z u) = partOf s (c u) := congrArg Sum.inr hs
    rw [he]
    exact ha u
  have hc : Function.Injective c := by
    intro u v he
    have hz : z u = z v := by
      have h₁ := (ha u).1
      rw [he] at h₁
      exact Sum.inr.inj (h₁.symm.trans (ha v).1)
    have hₗ : u.1 = v.1 := by
      unfold z at hz
      rw [hl,hl,he] at hz
      exact Subtype.ext (add_right_cancel hz)
    rcases u with ⟨a,i⟩
    rcases v with ⟨b,j⟩
    change a = b at hₗ
    subst b
    have hij : i = j := (g a).injective (Subtype.ext he)
    subst j
    rfl
  refine ⟨r,c,?_,hc,?_,?_,fun u => by rw [hl]; exact u.1.property,ha,hb⟩
  · intro u v he
    have hₗ : u.1 = v.1 := Subtype.ext ((hl u).symm.trans ((congrArg x he).trans (hl v)))
    rcases u with ⟨a,i⟩
    rcases v with ⟨b,j⟩
    change a = b at hₗ
    subst b
    have hij : i = j := (e a).injective (Subtype.ext he)
    subst j
    rfl
  · intro u v he
    change z u = z v at he
    have h₁ := (hb u).1
    rw [he] at h₁
    exact hc (Sum.inl.inj ((o (partOf s (z v))).injective (h₁.trans (hb v).1.symm)))
  · intro u
    obtain ⟨i,hi,hp⟩ := (heavy_support s h (ha u).2).2.2
    exact ⟨(hpos i _ hp).1, show z u ∈ Z from hi ▸ (hpos i _ hp).2⟩

/-- Actual occurrence assignment from one simultaneous outcome. It counts
all light edges and precisely the clipped number for each heavy label. -/
theorem caps_realized [DecidableEq I] (h : Weights x w C)
    (hpos : ∀ i y, 0 < w i y → y ∈ Y ∧ x i + y ∈ Z)
    (M : Finset (Light s)) (hm : Supported (tri s) (wt s w) M)
    (ht : ∀ p ∈ M, ∀ v ∈ tri s p, 0 < tilt s w v (o (block s v))) :
    ∃ (U : Finset I) (y : I → ZMod n), (∀ i ∈ U, y i ∈ Y ∧ x i + y i ∈ Z) ∧
      Set.InjOn y U ∧ Set.InjOn (fun i => x i + y i) U ∧
      U.card = M.card + ∑ j : ↥s.H, cap s o w j := by
  obtain ⟨r,c,hr,hc,hz,hmem,hH,ha,hb⟩ := heavy_assignment s o h hpos
  let R := fun p : ↥M => p.val.val.1
  let A := fun p : ↥M => p.val.val.2
  let B := fun p : ↥M => x (R p) + A p
  have hrow (p : ↥M) : rowV (R p) ∈ tri s p.val := by simp [tri,R]
  have hcol (p : ↥M) : colV (A p) ∈ tri s p.val := by simp [tri,A]
  have hout (p : ↥M) : outV (B p) ∈ tri s p.val := by simp [tri,B,R,A]
  have unique (p q : ↥M) (v) (hp : v ∈ tri s p.val) (hq : v ∈ tri s q.val) : p = q := by
    apply Subtype.ext
    by_contra hne
    exact disjoint_left.mp (hm.2 _ p.property _ q.property hne) hp hq
  have hR : Function.Injective R := fun p q he =>
    unique p q _ (hrow p) (by rw [he]; exact hrow q)
  have hA : Function.Injective A := fun p q he =>
    unique p q _ (hcol p) (by rw [he]; exact hcol q)
  have hB : Function.Injective B := fun p q he =>
    unique p q _ (hout p) (by rw [he]; exact hout q)
  have hri : Function.Injective (Sum.elim R r) := by
    apply sum_injective hR hr
    intro p u he
    have hl : x (R p) ∈ s.L := (light_mem s p.val).1
    rw [he] at hl
    exact disjoint_left.mp s.disj (hH u) hl
  have hci : Function.Injective (Sum.elim A c) := by
    apply sum_injective hA hc
    intro p u he
    have hf : 0 < tilt s w (colV (A p)) (o (partOf s (A p))) := ht _ p.property _ (hcol p)
    rw [he] at hf
    exact tilt_col_free s hf (ha u)
  have hzi : Function.Injective (fun j => x (Sum.elim R r j) + Sum.elim A c j) := by
    have heq : (fun j => x (Sum.elim R r j) + Sum.elim A c j) =
        Sum.elim B (fun u => x (r u) + c u) := by funext j; cases j <;> rfl
    rw [heq]
    apply sum_injective hB hz
    intro p u he
    have hf : 0 < tilt s w (outV (B p)) (o (partOf s (B p))) := ht _ p.property _ (hout p)
    rw [he] at hf
    exact tilt_out_free s hf (hb u)
  have hlegal (j) : Sum.elim A c j ∈ Y ∧ x (Sum.elim R r j) + Sum.elim A c j ∈ Z := by
    rcases j with p|u
    · exact hpos _ _ (hm.1 _ p.property)
    · exact hmem u
  obtain ⟨U,y,hy,hi,hj,hk⟩ := assignment _ _ hri hci hzi hlegal
  refine ⟨U,y,hy,hi,hj,?_⟩
  simpa only [Fintype.card_sum,Fintype.card_coe,Fintype.card_sigma,Fintype.card_fin] using hk

#print axioms caps_realized

end CyclicPieces
end

/- Source: CyclicRounding.lean -/
/-! Cyclic instantiation of the independent piece estimate. The threshold
is uniform in the occurrence type, the two sets and the whole array. -/
noncomputable section
namespace CyclicPieces
open Finset SmallCodegree
variable {n : ℕ} [NeZero n] {I : Type} [Fintype I] {C η θ : ℝ}
  {x : I → ZMod n} {w : I → ZMod n → ℝ}

private lemma size_bound (h : Weights x w C) : Fintype.card I ≤ n := by
  have ht := sum_le_sum (s := univ) fun y _ => h.col y
  rw [sum_comm] at ht
  simpa [h.row,ZMod.card] using ht

private lemma full_weights (x : I → ZMod n) (Y Z : Finset (ZMod n)) (w : I → ZMod n → ℝ)
    (hC : 0 < C)
    (hw : ∀ i y, if y ∈ Y ∧ x i+y ∈ Z then 0 ≤ w i y ∧ w i y ≤ C/n else w i y = 0)
    (hr : ∀ i, ∑ y, w i y = 1) (hc : ∀ y ∈ Y, ∑ i, w i y ≤ 1)
    (hz : ∀ z ∈ Z, ∑ i, w i (z-x i) ≤ 1) :
    Weights x w C ∧ (∀ i y, 0 < w i y → y ∈ Y ∧ x i + y ∈ Z) := by
  have hb (i y) : 0 ≤ w i y ∧ w i y ≤ C/n := by
    have ha := hw i y
    split at ha
    · exact ha
    · rw [ha]; exact ⟨le_rfl,by positivity⟩
  have ho (i y) (hno : ¬(y ∈ Y ∧ x i + y ∈ Z)) : w i y = 0 := by
    simpa [hno] using hw i y
  refine ⟨⟨fun i y => (hb i y).1, fun i y => (hb i y).2, hr,?_,?_⟩,?_⟩
  · intro y
    by_cases hy : y ∈ Y
    · exact hc y hy
    · rw [sum_eq_zero (fun i _ => ho i y (fun h => hy h.1))]
      exact zero_le_one
  · intro z
    by_cases hZ : z ∈ Z
    · exact hz z hZ
    · rw [sum_eq_zero (fun i _ => ho i (z-x i) (by simp [hZ]))]
      exact zero_le_one
  · intro i y hp
    by_contra hn
    exact hp.ne' (ho i y hn)

private lemma expense (s : Split x C η θ) (h : Weights x w C) (hη : 0 < η) (he : η ≤ 1) :
    η * Fintype.card (Vert I n) + ((s.S:ℝ)/η) * Fintype.card (↥s.H) +
    ((s.S:ℝ) / ((s.S:ℝ)/η)) * (∑ a ∈ s.H, ∑ y, heavy s w y (a+y)) ≤ 5 * (η*n) := by
  have hk := size_bound h
  have hs : (0:ℝ) < s.S := Nat.cast_pos.mpr s.spos
  have hh : (∑ a ∈ s.H, ∑ y, heavy s w y (a+y)) ≤ (n : ℝ) := by
    refine (sum_le_sum (fun a _ => heavy_cap s h hη he a)).trans ?_
    exact_mod_cast (sum_le_sum_of_subset (f := copies x) (subset_univ s.H)).trans
      ((count_all x).le.trans hk)
  have hv : (Fintype.card (Vert I n) : ℝ) ≤ 3 * n := by
    simp only [Vert,Fintype.card_sum,ZMod.card,Nat.cast_add]
    linarith [show (Fintype.card I : ℝ) ≤ n by exact_mod_cast hk]
  have hr : ((s.S:ℝ)/η) * Fintype.card (↥s.H) ≤ η*n := by
    rw [Fintype.card_coe,div_mul_eq_mul_div,div_le_iff₀ hη]
    linarith [s.size]
  rw [show (s.S:ℝ) / ((s.S:ℝ)/η) = η by field_simp]
  linarith [mul_le_mul_of_nonneg_left hv hη.le,mul_le_mul_of_nonneg_left hh hη.le]

/-- For each upper weight constant and each error tolerance, the same N
works for all occurrence types, including arbitrary repetitions. No lower
weight bound or intersection condition is needed. -/
theorem rounding (C ε : ℝ) (hC : 0 < C) (hε : 0 < ε) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ [NeZero n] {I : Type} [Fintype I]
      (x : I → ZMod n) (Y Z : Finset (ZMod n)) (w : I → ZMod n → ℝ),
      (∀ i y, if y ∈ Y ∧ x i+y ∈ Z then 0 ≤ w i y ∧ w i y ≤ C/n else w i y = 0) →
      (∀ i, ∑ y, w i y = 1) →
      (∀ y ∈ Y, ∑ i, w i y ≤ 1) →
      (∀ z ∈ Z, ∑ i, w i (z-x i) ≤ 1) →
      ∃ (U : Finset I) (y : I → ZMod n), (∀ i ∈ U, y i ∈ Y ∧ x i + y i ∈ Z) ∧
        Set.InjOn y U ∧ Set.InjOn (fun i => x i + y i) U ∧
        (Fintype.card I : ℝ) ≤ U.card + ε*n := by
  classical
  let η := min (ε/10) (1/2)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have he : η ≤ 1 := (min_le_right ..).trans (by norm_num)
  have hd : 1 ≤ 1/η := (one_le_div hη).mpr he
  obtain ⟨θ,hθ,hrnd⟩ := independent_piece_rounding η (1/η) hη hd
  obtain ⟨N,hN⟩ := split_exists hC hη hθ
  refine ⟨N+1,by omega,?_⟩
  intro n hn inst J ft x Y Z w hw hr hc hz
  obtain ⟨h,hpos⟩ := full_weights x Y Z w hC hw hr hc hz
  have hk := size_bound h
  obtain ⟨s⟩ := hN n (by omega) x hk
  obtain ⟨l⟩ := heavy_law s h hη he
  have ht := tilt_ok s h hη he l
  let f := fun j : ↥s.H => score s w j.val
  let m := fun j : ↥s.H => (copies x j.val : ℝ)
  have hm (j : ↥s.H) : (∑ c, ∑ σ, l.μ σ * f j c σ) ≤ m j :=
    (score_mean s l j.val).le.trans (heavy_cap s h hη he j.val)
  have hsum : (∑ j, ∑ c, ∑ σ, l.μ σ * f j c σ) =
      ∑ a ∈ s.H, ∑ y, heavy s w y (a+y) := by
    unfold f
    simp_rw [score_mean s l]
    exact sum_coe_sort s.H (fun a => ∑ y, heavy s w y (a+y))
  have hs : (0:ℝ) < s.S := Nat.cast_pos.mpr s.spos
  obtain ⟨o,M,hM,hfree,hrate⟩ := hrnd (tri s) (wt s w) s.δ s.S (block s)
    (fun _ => l.μ) (tilt s w) f m s.S ((s.S:ℝ)/η) s.dpos s.spos s.small
    (tri_card s) (light_feasible s h) (block_bound s) (block_inj s)
    (fun _ => l.nn) (fun _ => l.norm) (fun v => (ht v).1) (fun v => (ht v).2.1)
    (fun v => (ht v).2.2) (fun j => score_bound s w j.val) hm (div_pos hs hη)
  obtain ⟨U,y,hy,hi,hj,hk'⟩ := caps_realized s o h hpos M hM hfree
  refine ⟨U,y,hy,hi,hj,?_⟩
  have hclip : (M.card : ℝ) + (∑ j, min (m j) (∑ c, f j c (o c))) = U.card := by
    rw [hk',Nat.cast_add,Nat.cast_sum]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [cap,Nat.cast_min,← score_count]
  rw [light_mass,hsum,hclip] at hrate
  have ht₀ : 10 * η ≤ ε := by linarith [show η ≤ ε/10 from min_le_left ..]
  linarith only [hrate,total_mass s h hη he hk,expense s h hη he,
    mul_le_mul_of_nonneg_right ht₀ (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

#print axioms rounding

/-- The allowed-cell formulation of Lemma 3, with explicit remainders.
Here w can have arbitrary values off the allowed cells. Choosing c=0
is permitted. The threshold depends only on C and the tolerance. -/
theorem lemma3 (C ε : ℝ) (hC : 0 < C) (hε : 0 < ε) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ [NeZero n] {I : Type} [Fintype I] [DecidableEq I]
      (x : I → ZMod n) (Y Z : Finset (ZMod n)) (w : I → ZMod n → ℝ) {c : ℝ},
      0 ≤ c → Y.card = Fintype.card I →
      (∀ i y, y ∈ Y → x i + y ∈ Z → c/n ≤ w i y ∧ w i y ≤ C/n) →
      (∀ i, ∑ y ∈ Y with x i + y ∈ Z, w i y = 1) →
      (∀ y ∈ Y, ∑ i with x i + y ∈ Z, w i y = 1) →
      (∀ z ∈ Z, ∑ i with z-x i ∈ Y, w i (z-x i) ≤ 1) →
      ∃ (U : Finset I) (y : I → ZMod n), (∀ i ∈ U, y i ∈ Y ∧ x i + y i ∈ Z) ∧
        Set.InjOn y U ∧ Set.InjOn (fun i => x i + y i) U ∧
        (Fintype.card I : ℝ) ≤ U.card + ε*n ∧ (Uᶜ.card : ℝ) ≤ ε*n ∧
        (Y \ U.image y).card = Uᶜ.card ∧
        (Z.card = Fintype.card I → (Z \ U.image (fun i => x i + y i)).card = Uᶜ.card) := by
  obtain ⟨N,hN,hrnd⟩ := rounding C ε hC hε
  refine ⟨N,hN,?_⟩
  intro n hn inst J ft de x Y Z w c hc hY hw hr hcol hout
  let w' := fun i y => if y ∈ Y ∧ x i+y ∈ Z then w i y else 0
  have hp (i y) : if y ∈ Y ∧ x i+y ∈ Z then 0 ≤ w' i y ∧ w' i y ≤ C/n else w' i y = 0 := by
    unfold w'
    split
    next h =>
      have h₁ := hw i y h.1 h.2
      exact ⟨(div_nonneg hc (Nat.cast_nonneg n)).trans h₁.1,h₁.2⟩
    next => rfl
  have hr' (i) : ∑ y, w' i y = 1 := by
    unfold w'
    rw [← sum_filter,show (univ.filter fun y => y ∈ Y ∧ x i+y ∈ Z) =
      (Y.filter fun y => x i+y ∈ Z) by ext; simp]
    exact hr i
  have hcol' (y) (hy : y ∈ Y) : ∑ i, w' i y ≤ 1 := by
    simpa only [w',hy,true_and,← sum_filter] using (hcol y hy).le
  have hout' (z) (hz : z ∈ Z) : ∑ i, w' i (z-x i) ≤ 1 := by
    simpa only [w',add_sub_cancel,hz,and_true,← sum_filter] using hout z hz
  obtain ⟨U,y,hm,hi,hj,hk⟩ := hrnd n hn x Y Z w' hp hr' hcol' hout'
  refine ⟨U,y,hm,hi,hj,hk,?_,?_,?_⟩
  · rw [card_compl,Nat.cast_sub (card_le_univ _)]
    linarith
  · have hs : U.image y ⊆ Y := by
      intro b hb
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
      exact (hm i hi).1
    rw [card_sdiff_of_subset hs,card_image_of_injOn hi,hY,card_compl]
  · intro hZ
    have hs : U.image (fun i => x i + y i) ⊆ Z := by
      intro b hb
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
      exact (hm i hi).2
    rw [card_sdiff_of_subset hs,card_image_of_injOn hj,hZ,card_compl]

#print axioms lemma3

end CyclicPieces
end

/- Source: Marking.lean -/
/-! Simultaneously realizing many disjoint finite patterns in each of
polynomially many tests, with a linear cost constraint. -/
noncomputable section
namespace Reserve
open Finset Filter

section Mark
variable {B O E T : Type} [DecidableEq B] [Fintype O]
private def fair (d : B → O → ℝ) (f : Finset B → (B → O) → ℝ) : Prop :=
  ∀ U : Finset B, ∀ b ∉ U, ∀ o : B → O,
    (∑ v, d b v * f U (Function.update o b v)) = f (insert b U) o

private lemma fair.choose {d : B → O → ℝ} (hd : ∀ b v, 0 ≤ d b v)
    (hs : ∀ b, ∑ v, d b v = 1)
    {f : Finset B → (B → O) → ℝ} (hf : fair d f) (U : Finset B) (o : B → O) :
    ∃ x, f ∅ x ≤ f U o := by
  induction U using Finset.induction_on generalizing o with
  | empty => exact ⟨o, le_rfl⟩
  | @insert b U hb ih =>
    have hex : ∃ v, f U (Function.update o b v) ≤ f (insert b U) o := by
      by_contra! h
      obtain ⟨v,hv,hpos⟩ : ∃ v ∈ (univ : Finset O), 0 < d b v := by
        by_contra! hn
        have hl := sum_nonpos hn
        rw [hs] at hl
        exact one_ne_zero (le_antisymm hl zero_le_one)
      have hlt : (∑ w, d b w * f (insert b U) o) <
          (∑ w, d b w * f U (Function.update o b w)) :=
        sum_lt_sum (fun w _ => mul_le_mul_of_nonneg_left (h w).le (hd b w))
          ⟨v,hv,mul_lt_mul_of_pos_left (h v) hpos⟩
      rw [← sum_mul, hs, one_mul, hf U b hb] at hlt
      exact lt_irrefl _ hlt
    obtain ⟨v,hv⟩ := hex
    obtain ⟨x,hx⟩ := ih (Function.update o b v)
    exact ⟨x,hx.trans hv⟩

private def credit (d : B → O → ℝ) (f : B → O → ℝ)
    (U : Finset B) (o : B → O) (b : B) :=
  if b ∈ U then ∑ v, d b v * f b v else f b (o b)

private lemma credit_step {d : B → O → ℝ} (hs : ∀ b, ∑ v, d b v = 1)
    (f : B → O → ℝ) (i : B) :
    fair d (fun U o => credit d f U o i) := by
  intro U b hb o
  by_cases hi : i = b
  · subst i
    simp [credit,hb]
  · simp only [credit, Function.update_of_ne hi, mem_insert, hi, false_or, ← sum_mul,
      hs, one_mul]

private lemma credit_other (d : B → O → ℝ) (f : B → O → ℝ)
    (U : Finset B) (o : B → O) {i b : B} (hi : i ≠ b) (v : O) :
    credit d f U (Function.update o b v) i = credit d f (insert b U) o i := by
  simp [credit,hi]

private lemma fair_prod [DecidableEq E] {d : B → O → ℝ} (hs : ∀ b, ∑ v, d b v = 1)
    (S : Finset E) (A : E → Finset B) (f : E → Finset B → (B → O) → ℝ)
    (hf : ∀ e ∈ S, fair d (f e))
    (hl : ∀ e ∈ S, ∀ U : Finset B, ∀ b ∉ A e, ∀ o v,
      f e U (Function.update o b v) = f e (insert b U) o)
    (hd : ∀ e ∈ S, ∀ j ∈ S, e ≠ j → Disjoint (A e) (A j)) :
    fair d (fun U o => ∏ e ∈ S, f e U o) := by
  intro U b hb o
  by_cases h : ∃ e ∈ S, b ∈ A e
  · obtain ⟨e,he,ha⟩ := h
    have hp (v : O) : (∏ j ∈ S, f j U (Function.update o b v)) =
        f e U (Function.update o b v) * ∏ j ∈ S.erase e, f j (insert b U) o := by
      rw [← mul_prod_erase S _ he]
      congr 1
      refine prod_congr rfl fun j hj => ?_
      obtain ⟨hne,hm⟩ := mem_erase.mp hj
      exact hl j hm U b (disjoint_left.mp (hd e he j hm hne.symm) ha) o v
    simp_rw [hp, ← mul_assoc]
    rw [← sum_mul, hf e he U b hb o, mul_prod_erase _ (fun j => f j (insert b U) o) he]
  · have hp (v : O) : (∏ j ∈ S, f j U (Function.update o b v)) =
        ∏ j ∈ S, f j (insert b U) o :=
      prod_congr rfl fun j hj => hl j hj U b (fun h' => h ⟨j,hj,h'⟩) o v
    simp_rw [hp]
    rw [← sum_mul, hs, one_mul]

variable [DecidableEq O]

private def prob (d : B → O → ℝ) (A : Finset B) (m : B → O)
    (U : Finset B) (o : B → O) : ℝ :=
  ∏ i ∈ A, credit d (fun j v => if v = m j then 1 else 0) U o i

private def factor (d : B → O → ℝ) (A : Finset B) (m : B → O)
    (U : Finset B) (o : B → O) : ℝ :=
  1 - (1 - Real.exp (-1)) * prob d A m U o

private lemma factor_step {d : B → O → ℝ} (hs : ∀ b, ∑ v, d b v = 1)
    (A : Finset B) (m : B → O) : fair d (factor d A m) := by
  have hp : fair d (prob d A m) := by
    let f : B → O → ℝ := fun j v => if v = m j then 1 else 0
    exact fair_prod hs A (fun i => {i}) (fun i U o => credit d f U o i)
      (fun i _ => credit_step hs f i)
      (fun i _ U b h o v => credit_other d f U o (by simpa [ne_comm] using h) v)
      (fun i _ j _ hij => by simpa using hij)
  intro U b hb o
  simp only [factor, mul_sub, mul_one, sum_sub_distrib, hs]
  simp_rw [mul_left_comm (d b _) (1 - Real.exp (-1))]
  rw [← mul_sum, hp U b hb o]

private def risk (d : B → O → ℝ) (S : Finset E) (A : E → Finset B)
    (m : E → B → O) (U : Finset B) (o : B → O) : ℝ :=
  ∏ e ∈ S, factor d (A e) (m e) U o

private lemma risk_step {d : B → O → ℝ} (hs : ∀ b, ∑ v, d b v = 1)
    (S : Finset E) (A : E → Finset B) (m : E → B → O)
    (hd : ∀ e ∈ S, ∀ j ∈ S, e ≠ j → Disjoint (A e) (A j)) :
    fair d (risk d S A m) := by
  classical
  refine fair_prod hs S A (fun e => factor d (A e) (m e))
    (fun e _ => factor_step hs _ _) ?_ hd
  intro e _ U b h o v
  unfold factor prob
  congr 2
  exact prod_congr rfl fun i hi => credit_other (i:=i) (b:=b) d _ U o (fun he => h (he ▸ hi)) v

private lemma risk_end [Fintype B] (d : B → O → ℝ) (S : Finset E) (A : E → Finset B)
    (m : E → B → O) (o : B → O) :
    risk d S A m ∅ o =
      Real.exp (-((S.filter fun e => ∀ b ∈ A e, o b = m e b).card : ℝ)) := by
  let P := fun e => ∀ b ∈ A e, o b = m e b
  have he (e) : factor d (A e) (m e) ∅ o = if P e then Real.exp (-1) else 1 := by
    simp only [factor,prob,credit,notMem_empty,if_false,prod_boole]
    unfold P
    split <;> ring
  unfold risk
  simp_rw [he]
  rw [← prod_filter, prod_const, ← Real.exp_nat_mul]
  simp [P]

private lemma risk_start [Fintype B] {d : B → O → ℝ} (hd : ∀ b v, 0 ≤ d b v)
    (hs : ∀ b, ∑ v, d b v = 1) (S : Finset E) (A : E → Finset B)
    (m : E → B → O) (o : B → O) {p : ℝ}
    (hp : ∀ e ∈ S, p ≤ ∏ b ∈ A e, d b (m e b)) :
    risk d S A m univ o ≤ Real.exp (S.card * (-(1-Real.exp (-1))*p)) := by
  have h₁ : 0 ≤ 1-Real.exp (-1) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num))
  have h₂ : 1-Real.exp (-1) ≤ 1 := sub_le_self _ (Real.exp_pos _).le
  have hpr (e) : prob d (A e) (m e) univ o = ∏ b ∈ A e, d b (m e b) := by
    simp [prob,credit,mul_ite]
  have hr (e) : prob d (A e) (m e) univ o ≤ 1 := by
    rw [hpr]
    exact prod_le_one (fun i _ => hd _ _) (fun i _ => (single_le_sum
      (f := d i) (fun j _ => hd i j) (mem_univ _)).trans (hs i).le)
  rw [Real.exp_nat_mul, ← prod_const]
  refine prod_le_prod (fun e _ => sub_nonneg.mpr
    ((mul_le_of_le_one_right h₁ (hr e)).trans h₂)) ?_
  intro e he
  apply le_trans _ (Real.add_one_le_exp _)
  rw [factor,hpr]
  linarith [mul_le_mul_of_nonneg_left (hp e he) h₁]

omit [DecidableEq O] in
private lemma fair_sum {J : Type} {d : B → O → ℝ} (S : Finset J)
    (f : J → Finset B → (B → O) → ℝ) (hf : ∀ j ∈ S, fair d (f j)) :
    fair d (fun U o => ∑ j ∈ S, f j U o) := by
  intro U b hb o
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j hj => hf j hj U b hb o

omit [DecidableEq O] in
private lemma fair_combine {d : B → O → ℝ} {f g : Finset B → (B → O) → ℝ}
    (hf : fair d f) (hg : fair d g) (a c : ℝ) :
    fair d (fun U o => a * f U o + c * g U o) := by
  intro U b hb o
  simp only [mul_add, sum_add_distrib]
  simp_rw [mul_left_comm (d b _) a, mul_left_comm (d b _) c]
  rw [← mul_sum, ← mul_sum, hf U b hb o, hg U b hb o]

end Mark

/-- Every test prescribes a family of patterns on disjoint sets of coordinates.
Coordinates are shared freely across distinct tests. A single assignment realizes
a positive fraction in every family while staying within the given cost budget. -/
theorem simultaneous_marking (k : ℕ) (c p : ℝ) (hc : 0 < c) (hp : 0 < p) :
    ∃ r : ℝ, 0 < r ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ {B O E T : Type} [Fintype B] [DecidableEq B] [Fintype O] [DecidableEq O] [Nonempty O],
    ∀ (d cost : B → O → ℝ) (L : ℝ) (tests : Finset T) (S : T → Finset E)
      (A : T → E → Finset B) (m : T → E → B → O),
    (∀ b v, 0 ≤ d b v) → (∀ b, ∑ v, d b v = 1) → (∀ b v, 0 ≤ cost b v) → 0 < L →
    (∑ b, ∑ v, d b v * cost b v) ≤ L / 2 →
    tests.card ≤ n ^ k → (∀ t ∈ tests, c * n ≤ (S t).card) →
    (∀ t ∈ tests, ∀ e ∈ S t, p ≤ ∏ b ∈ A t e, d b (m t e b)) →
    (∀ t ∈ tests, ∀ e ∈ S t, ∀ j ∈ S t, e ≠ j → Disjoint (A t e) (A t j)) →
    ∃ o : B → O, (∑ b, cost b (o b)) ≤ L ∧ ∀ t ∈ tests,
      r * n ≤ (((S t).filter fun e => ∀ b ∈ A t e, o b = m t e b).card : ℝ) := by
  let a := 1-Real.exp (-1)
  have ha : 0 < a := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  let r := c * a * p / 2
  have hr : 0 < r := by unfold r; positivity
  have ht := tendsto_pow_const_div_const_pow_of_one_lt k (Real.one_lt_exp_iff.mpr hr)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually
    (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)))
  refine ⟨r,hr,N,?_⟩
  intro n hn B O E T _ _ _ _ _ d cost L tests S A m hd hs hcost hL hsum hnum hsize hprob hdis
  let F := fun t => risk d (S t) (A t) (m t)
  let f := fun U o => ∑ t ∈ tests, F t U o
  let g := fun U o => ∑ b, credit d cost U o b
  have hf : fair d f :=
    fair_sum tests F fun t h => risk_step hs _ _ _ (hdis t h)
  have hg : fair d g :=
    fair_sum univ (fun b U o => credit d cost U o b) fun b _ => credit_step hs cost b
  let y := fun _ : B => Classical.arbitrary O
  obtain ⟨o,ho⟩ := fair.choose hd hs (fair_combine hf hg (Real.exp (r*n)) L⁻¹) univ y
  have hfirst : Real.exp (r*n) * f univ y < 1/2 := by
    have hlim : (n : ℝ)^k / Real.exp r ^ n < 1/2 := hN n hn
    rw [← Real.exp_nat_mul, div_eq_mul_inv, ← Real.exp_neg] at hlim
    unfold f
    rw [mul_sum]
    apply lt_of_le_of_lt _ hlim
    calc
      _ ≤ ∑ _t ∈ tests, Real.exp (-(n*r)) := by
        refine sum_le_sum fun t ht' => ?_
        refine (mul_le_mul_of_nonneg_left (risk_start hd hs _ _ _ y (hprob t ht'))
          (Real.exp_pos _).le).trans ?_
        rw [← Real.exp_add, Real.exp_le_exp]
        change r * n + (S t).card * (-a*p) ≤ -(n*r)
        unfold r
        linarith [mul_le_mul_of_nonneg_right (hsize t ht') (mul_pos ha hp).le]
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hnum) (Real.exp_pos _).le
  have hg0 : L⁻¹ * g univ y ≤ 1/2 := by
    rw [inv_mul_le_iff₀ hL]
    simpa [g,credit,div_eq_mul_inv] using hsum
  have hscore : Real.exp (r*n) * f ∅ o + L⁻¹ * g ∅ o < 1 :=
    lt_of_le_of_lt ho (by linarith)
  have hp0 (t : T) : 0 ≤ F t ∅ o := by
    unfold F
    rw [risk_end]
    exact (Real.exp_pos _).le
  have hg' : g ∅ o = ∑ b, cost b (o b) := by simp [g,credit]
  refine ⟨o,?_,?_⟩
  · have hpos : 0 ≤ Real.exp (r*n) * f ∅ o :=
      mul_nonneg (Real.exp_pos _).le (sum_nonneg fun t _ => hp0 t)
    rw [hg'] at hscore
    have hle : L⁻¹ * (∑ b, cost b (o b)) ≤ 1 := by linarith
    simpa using (inv_mul_le_iff₀ hL).mp hle
  · intro t h
    have hgpos : 0 ≤ L⁻¹ * g ∅ o := by
      rw [hg']
      exact mul_nonneg (by positivity) (sum_nonneg fun b _ => hcost b _)
    have ht' : F t ∅ o ≤ f ∅ o :=
      single_le_sum (f := fun j => F j ∅ o) (fun i _ => hp0 i) h
    have he : Real.exp (r*n) * F t ∅ o < 1 := by
      linarith [mul_le_mul_of_nonneg_left ht' (Real.exp_pos (r*n)).le]
    unfold F at he
    rw [risk_end, ← Real.exp_add, Real.exp_lt_one_iff] at he
    exact (sub_neg.mp he).le

#print axioms simultaneous_marking

end Reserve
end

/- Source: Pool.lean -/
/-! Greedy selection and deletion of conflicting labels in a splitting reserve. -/

noncomputable section
namespace Reserve
open Finset

section Cuts
variable {J G : Type} [DecidableEq G]

/-- Removing the inverse image of forbidden labels costs at most their count. -/
theorem cut_bound (S : Finset J) (f : J → G) (hf : Set.InjOn f S) (T : Finset G) :
    S.card ≤ (S.filter fun e => f e ∉ T).card + T.card := by
  have h := card_le_card_of_injOn (s := S.filter fun e => f e ∈ T) (t := T) f
    (fun _ he => (mem_filter.mp he).2) (hf.mono (coe_subset.mpr (filter_subset ..)))
  have hsum := card_filter_add_card_filter_not (s := S) (fun e => f e ∈ T)
  omega

#print axioms cut_bound

private lemma avoid (S T : Finset G) (h : T.card < S.card) : ∃ a ∈ S, a ∉ T := by
  by_contra! hn
  exact (not_le_of_gt h) (card_le_card hn)

private lemma extend_inj [DecidableEq J] {S : Finset J} {f : J → G} {e : J}
    (hf : Set.InjOn f S) (he : f e ∉ S.image f) : Set.InjOn f ↑(insert e S) := by
  have hne : e ∉ S := fun h => he (mem_image_of_mem f h)
  rw [coe_insert, Set.injOn_insert (show e ∉ (↑S : Set J) from hne)]
  exact ⟨hf,by rw [← coe_image]; exact he⟩

end Cuts

variable {I G : Type} [AddCommGroup G] [DecidableEq G]

abbrev lab (x : I → G) (e : I × G) := x e.1
abbrev out (x : I → G) (e : I × G) := x e.1 + e.2
abbrev dif (x : I → G) (e : I × G) := x e.1 - e.2
abbrev left (t : G × G) (e : I × G) := t.1 + e.2
abbrev right (x : I → G) (t : G × G) (e : I × G) := x e.1 + t.2

/-- Injectivity on labels is stronger than injectivity on occurrences. -/
structure Separate (x : I → G) (M : Finset (I × G)) : Prop where
  labels : Set.InjOn (lab x) M
  cols : Set.InjOn Prod.snd (↑M : Set (I × G))
  outputs : Set.InjOn (out x) M

omit [DecidableEq G] in
theorem Separate.rows {x : I → G} {M : Finset (I × G)} (h : Separate x M) :
    Set.InjOn Prod.fst (↑M : Set (I × G)) :=
  fun _ he _ hf hh => h.labels he hf (congrArg x hh)

omit [DecidableEq G] in
theorem Separate.mono {x : I → G} {M S : Finset (I × G)} (h : Separate x M)
    (hs : S ⊆ M) : Separate x S :=
  ⟨h.labels.mono (coe_subset.mpr hs),h.cols.mono (coe_subset.mpr hs),
   h.outputs.mono (coe_subset.mpr hs)⟩

#print axioms Separate.rows
#print axioms Separate.mono

/-- Choose the row first. Each old edge then excludes at most three columns,
by its column, output or difference. -/
private lemma initial [Fintype I] (x : I → G) (Y : Finset G)
    (m : ℕ) (ha : m ≤ (univ.image x).card) (hy : 3*m ≤ Y.card) :
    ∃ M : Finset (I × G), M.card = m ∧ (∀ e ∈ M, e.2 ∈ Y) ∧
      Separate x M ∧ Set.InjOn (dif x) M := by
  classical
  induction m with
  | zero => exact ⟨∅,rfl,by simp,⟨by simp,by simp,by simp⟩,by simp⟩
  | succ m ih =>
    obtain ⟨M,hM,hY,h,hD⟩ := ih (by omega) (by omega)
    obtain ⟨a,ha',hf⟩ := avoid (univ.image x) (M.image (lab x))
      (by have := card_image_le (s:=M) (f:=lab x); omega)
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha'
    let S := M.image Prod.snd
    let U := M.image (fun e => out x e - x i)
    let V := M.image (fun e => x i - dif x e)
    have hc : (S ∪ U ∪ V).card < Y.card := by
      have hs : S.card ≤ M.card := card_image_le
      have hu : U.card ≤ M.card := card_image_le
      have hv : V.card ≤ M.card := card_image_le
      have := card_union_le S U
      have := card_union_le (S ∪ U) V
      omega
    obtain ⟨b,hb,hfree⟩ := avoid Y _ hc
    have hcol : b ∉ M.image Prod.snd := fun hm =>
      hfree (mem_union_left _ (mem_union_left _ hm))
    have hout : x i + b ∉ M.image (out x) := by
      intro hm
      obtain ⟨e,he,hz⟩ := mem_image.mp hm
      exact hfree (mem_union_left _ (mem_union_right _ (mem_image.mpr
        ⟨e,he,by rw [hz,add_sub_cancel_left]⟩)))
    have hdif : x i - b ∉ M.image (dif x) := by
      intro hm
      obtain ⟨e,he,hz⟩ := mem_image.mp hm
      exact hfree (mem_union_right _ (mem_image.mpr ⟨e,he,by rw [hz,sub_sub_cancel]⟩))
    have hne : (i,b) ∉ M := fun hm => hcol (mem_image_of_mem Prod.snd hm)
    refine ⟨insert (i,b) M,by rw [card_insert_of_notMem hne,hM],?_,
      ⟨extend_inj h.labels hf,extend_inj h.cols hcol,extend_inj h.outputs hout⟩,
      extend_inj hD hdif⟩
    intro e he
    rcases mem_insert.mp he with rfl|h'
    · exact hb
    · exact hY e h'

def free (x : I → G) (R : Finset G) (t : G × G) (e : I × G) : Prop :=
  left t e ∈ R ∧ right x t e ∈ R ∧ left t e ≠ right x t e

instance (x : I → G) (R : Finset G) (t : G × G) (e : I × G) :
    Decidable (free x R t e) := by unfold free; infer_instance

private def labels (x : I → G) (t : G × G) (e : I × G) : Finset G :=
  {out x e, left t e, right x t e}

private def proper (x : I → G) (t : G × G) (e : I × G) : Prop :=
  out x e ≠ left t e ∧ out x e ≠ right x t e ∧ left t e ≠ right x t e

omit [DecidableEq G] in
theorem Separate.left_inj {x : I → G} {M : Finset (I × G)} (h : Separate x M)
    (t : G × G) : Set.InjOn (left t) (↑M : Set (I × G)) :=
  fun _ he _ hf hh => h.cols he hf (add_left_cancel hh)

omit [DecidableEq G] in
theorem Separate.right_inj {x : I → G} {M : Finset (I × G)} (h : Separate x M)
    (t : G × G) : Set.InjOn (right x t) M :=
  fun _ he _ hf hh => h.labels he hf (add_right_cancel hh)

#print axioms Separate.left_inj
#print axioms Separate.right_inj

private lemma clean {x : I → G} {M : Finset (I × G)} (h : Separate x M)
    (hd : Set.InjOn (dif x) M) (t : G × G) :
    ∃ S ⊆ M, M.card ≤ S.card + 3 ∧ ∀ e ∈ S, proper x t e := by
  let P := M.filter fun e => lab x e ∉ ({t.1} : Finset G)
  let Q := P.filter fun e => e.2 ∉ ({t.2} : Finset G)
  let S := Q.filter fun e => dif x e ∉ ({t.1 - t.2} : Finset G)
  have hp : P ⊆ M := filter_subset .. 
  have hq : Q ⊆ M := (filter_subset ..).trans hp
  have h1 : M.card ≤ P.card + 1 := cut_bound M _ h.labels {t.1}
  have h2 : P.card ≤ Q.card + 1 := cut_bound P _ (h.mono hp).cols {t.2}
  have h3 : Q.card ≤ S.card + 1 :=
    cut_bound Q _ (hd.mono (coe_subset.mpr hq)) {t.1 - t.2}
  refine ⟨S,(filter_subset ..).trans hq,by omega,?_⟩
  intro e he
  obtain ⟨heq,h3'⟩ := mem_filter.mp he
  obtain ⟨hep,h2'⟩ := mem_filter.mp heq
  have h1' := (mem_filter.mp hep).2
  refine ⟨fun he' => h1' (mem_singleton.mpr (add_right_cancel he')),
    fun he' => h2' (mem_singleton.mpr (add_left_cancel he')),?_⟩
  intro he'
  apply h3'
  rw [mem_singleton,dif]
  change t.1 + e.2 = x e.1 + t.2 at he'
  exact sub_eq_sub_iff_add_eq_add.mpr (by rw [← he'])

private lemma avoid_triple {x : I → G} {S : Finset (I × G)} (h : Separate x S)
    (t : G × G) (B : Finset G) (hb : 3*B.card < S.card) :
    ∃ e ∈ S, Disjoint (labels x t e) B := by
  let P := S.filter fun e => out x e ∉ B
  let Q := P.filter fun e => left t e ∉ B
  let W := Q.filter fun e => right x t e ∉ B
  have hp : P ⊆ S := filter_subset ..
  have hq : Q ⊆ S := (filter_subset ..).trans hp
  have h1 : S.card ≤ P.card + B.card := cut_bound S _ h.outputs B
  have h2 : P.card ≤ Q.card + B.card := cut_bound P _ ((h.mono hp).left_inj t) B
  have h3 : Q.card ≤ W.card + B.card := cut_bound Q _ ((h.mono hq).right_inj t) B
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < W.card by omega)
  obtain ⟨heq,hw⟩ := mem_filter.mp he
  obtain ⟨hep,hv⟩ := mem_filter.mp heq
  obtain ⟨hes,hu⟩ := mem_filter.mp hep
  exact ⟨e,hes,by simp [labels,hu,hv,hw]⟩

private lemma disjoint_trials {x : I → G} {M : Finset (I × G)} (h : Separate x M)
    (hd : Set.InjOn (dif x) M) (t : G × G) (m : ℕ) (hm : 9*m+3 ≤ M.card) :
    ∃ S ⊆ M, S.card = m ∧ (∀ e ∈ S, proper x t e) ∧
      ∀ e ∈ S, ∀ f ∈ S, e ≠ f → Disjoint (labels x t e) (labels x t f) := by
  classical
  obtain ⟨T,ht,hc,hp⟩ := clean h hd t
  suffices ∃ S ⊆ T, S.card = m ∧
      ∀ e ∈ S, ∀ f ∈ S, e ≠ f → Disjoint (labels x t e) (labels x t f) by
    obtain ⟨S,hs,hn,hdis⟩ := this
    exact ⟨S,hs.trans ht,hn,fun e he => hp e (hs he),hdis⟩
  induction m with
  | zero => exact ⟨∅,empty_subset _,rfl,by simp⟩
  | succ m ih =>
    obtain ⟨S,hs,hn,hdis⟩ := ih (by omega)
    let B := S.biUnion (labels x t)
    have hb : B.card ≤ m*3 := by
      refine (card_biUnion_le ..).trans ?_
      calc
        _ ≤ ∑ _e ∈ S, 3 := sum_le_sum fun e _ => by
          unfold labels
          exact (card_insert_le ..).trans (Nat.succ_le_succ (card_le_two ..))
        _ = _ := by rw [sum_const,hn,smul_eq_mul]
    obtain ⟨e,he,hfree⟩ := avoid_triple (h.mono ht) t B (by omega)
    have clear (f) (hf : f ∈ S) : Disjoint (labels x t e) (labels x t f) :=
      hfree.mono_right (subset_biUnion_of_mem (labels x t) hf)
    have hne : e ∉ S := fun h' => disjoint_left.mp (clear e h')
      (mem_insert_self ..) (mem_insert_self ..)
    refine ⟨insert e S,insert_subset he hs,by rw [card_insert_of_notMem hne,hn],?_⟩
    intro i hi j hj hij
    rcases mem_insert.mp hi with rfl|h₁ <;> rcases mem_insert.mp hj with rfl|h₂
    · contradiction
    · exact clear _ h₂
    · exact (clear _ h₁).symm
    · exact hdis i h₁ j h₂ hij

/-- A sparse pool of edges and spare outputs, with linearly many choices for
every ordered input pair. The quantifier on the allowance comes first. -/
theorem make_pool (α : ℝ) (hα : 0 < α) :
    ∃ r : ℝ, 0 < r ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ {I G : Type} [Fintype I] [AddCommGroup G] [DecidableEq G] [Fintype G],
    Fintype.card G = n → ∀ (x : I → G) (Y : Finset G),
    (n : ℝ)/2 ≤ (univ.image x).card → (n : ℝ)/2 ≤ Y.card →
    ∃ (M : Finset (I × G)) (R : Finset G),
      Separate x M ∧ (∀ e ∈ M, e.2 ∈ Y ∧ out x e ∉ R) ∧
      (M.card : ℝ) + R.card ≤ α*n ∧
      ∀ t : G × G, r*n ≤ ((M.filter (free x R t)).card : ℝ) := by
  let c := min (α/100) (1/200)
  have hc : 0 < c := lt_min (by positivity) (by norm_num)
  have hc1 : c ≤ 1/200 := min_le_right ..
  have hcα : c ≤ α/100 := min_le_left ..
  have hc2 : 0 < 1-c := by linarith
  obtain ⟨r,hr,N,H⟩ := simultaneous_marking 2 c ((1-c)*c*c) hc (by positivity)
  obtain ⟨K,hK⟩ := exists_nat_gt (1/c)
  refine ⟨r,hr,max N K,?_⟩
  intro n hn I G _ _ _ _ hG x Y ha hy
  have hcn : 1 < c*n := by
    rw [mul_comm, ← div_lt_iff₀ hc]
    exact hK.trans_le (Nat.cast_le.mpr (by omega))
  let m := ⌈c*n⌉₊
  have hl : c*n ≤ m := Nat.le_ceil _
  have hu : (m : ℝ) ≤ 2*c*n := by
    have hm : (m : ℝ) < c*n + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hsize : ((9*m+3 : ℕ) : ℝ) ≤ 21*c*n := by push_cast; linarith
  have hsmall := mul_le_mul_of_nonneg_right hc1 (Nat.cast_nonneg n : (0:ℝ) ≤ _)
  have hma : 9*m+3 ≤ (univ.image x).card := Nat.cast_le (α:=ℝ) |>.mp (by linarith)
  have hmy : 3*(9*m+3) ≤ Y.card := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    rw [Nat.cast_mul, Nat.cast_ofNat]
    linarith
  obtain ⟨P,hP,hY,hsep,hD⟩ := initial x Y (9*m+3) hma hmy
  choose S hsub hcard hproper hdis using
    (fun t : G × G => disjoint_trials hsep hD t m hP.ge)
  let d := fun (_ : G) (v : Bool) => if v then c else 1-c
  let cost := fun (_ : G) (v : Bool) => if v then (1:ℝ) else 0
  let mark := fun (_ : G × G) (e : I × G) (b : G) => if b = out x e then false else true
  have hp (t : G × G) (_ : t ∈ univ) (e) (he : e ∈ S t) :
      (1-c)*c*c ≤ ∏ b ∈ labels x t e, d b (mark t e b) := by
    obtain ⟨h1,h2,h3⟩ := hproper t e he
    simp [labels,d,mark,h1,h2,h3,h1.symm,h2.symm,mul_assoc]
  have hs (b : G) : ∑ v, d b v = 1 := by simp [d]
  have hcost : (∑ b, ∑ v, d b v * cost b v) ≤ 2*c*n / 2 := by
    simp [d,cost,hG]
    linarith
  obtain ⟨o,ho,hgood⟩ := H n (by omega) d cost (2*c*n) univ S (labels x) mark
    (fun _ v => by cases v; exact hc2.le; exact hc.le) hs
    (fun _ v => by cases v <;> simp [cost]) (by linarith) hcost
    (by simp [Fintype.card_prod,hG,sq]) (fun t _ => (hcard t).symm ▸ hl) hp
    (fun t _ => hdis t)
  let R := univ.filter fun b => o b = true
  let M := P.filter fun e => out x e ∉ R
  have hm : M ⊆ P := filter_subset ..
  have hR : (R.card : ℝ) ≤ 2*c*n := by
    simpa only [cost,sum_boole,R] using ho
  have hM : (M.card : ℝ) ≤ ((9*m+3 : ℕ) : ℝ) :=
    Nat.cast_le.mpr ((card_le_card hm).trans hP.le)
  refine ⟨M,R,hsep.mono hm,fun e he => ⟨hY e (hm he),(mem_filter.mp he).2⟩,?_,?_⟩
  · linarith [mul_le_mul_of_nonneg_right hcα (Nat.cast_nonneg n : (0:ℝ) ≤ _)]
  · intro t
    apply (hgood t (mem_univ _)).trans
    apply Nat.cast_le.mpr
    apply card_le_card
    intro e he
    obtain ⟨heS,he'⟩ := mem_filter.mp he
    obtain ⟨h1,h2,h3⟩ := hproper t e heS
    have h0 := he' (out x e) (by simp [labels])
    have hL := he' (left t e) (by simp [labels])
    have hR' := he' (right x t e) (by simp [labels])
    simp only [mark,if_pos rfl,if_neg h1.symm,if_neg h2.symm] at h0 hL hR'
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hsub t heS,by simp [R,h0]⟩,
      mem_filter.mpr ⟨mem_univ _,hL⟩,mem_filter.mpr ⟨mem_univ _,hR'⟩,h3⟩

#print axioms make_pool
end Reserve
end

/- Source: SplitReserve.lean -/
/-! Simultaneous splitting of the pool for arbitrary leftover occurrences. -/
namespace Reserve
open Finset
variable {I G : Type} [AddCommGroup G] [DecidableEq G] [DecidableEq I]

/-- A matching on the actual occurrences. -/
structure Matching (x : I → G) (M : Finset (I × G)) : Prop where
  rows : Set.InjOn Prod.fst (↑M : Set (I × G))
  cols : Set.InjOn Prod.snd (↑M : Set (I × G))
  outputs : Set.InjOn (out x) M

variable {x : I → G} {M : Finset (I × G)}

private lemma add_inj {J K : Type} [DecidableEq J] [DecidableEq K]
    {S : Finset J} {f : J → K} {e : J}
    (hf : Set.InjOn f S) (he : f e ∉ S.image f) : Set.InjOn f ↑(insert e S) := by
  have hne : e ∉ S := fun h => he (mem_image_of_mem f h)
  rw [coe_insert, Set.injOn_insert (show e ∉ (↑S : Set J) from hne)]
  exact ⟨hf,by rw [← coe_image]; exact he⟩

private lemma not_image_erase {J K : Type} [DecidableEq J] [DecidableEq K]
    {S : Finset J} {f : J → K} {e : J}
    (hf : Set.InjOn f S) (he : e ∈ S) : f e ∉ (S.erase e).image f := by
  intro h
  obtain ⟨j,hj,h'⟩ := mem_image.mp h
  exact (mem_erase.mp hj).1 (hf (mem_erase.mp hj).2 he h')

private lemma insert_match (h : Matching x M) (i : I) (y : G)
    (hi : i ∉ M.image Prod.fst) (hy : y ∉ M.image Prod.snd)
    (hz : x i+y ∉ M.image (out x)) : Matching x (insert (i,y) M) :=
  ⟨add_inj h.rows hi,add_inj h.cols hy,add_inj h.outputs hz⟩

private lemma remain {R D : Finset G} {e : I × G} (h : Separate x M) (t : G × G)
    (hd : D.card ≤ 2) :
    (M.filter (free x R t)).card ≤
      ((M.erase e).filter (free x (R \ D) t)).card + 5 := by
  let S := M.filter (free x R t)
  let P := S.filter fun u => left t u ∉ D
  let Q := P.filter fun u => right x t u ∉ D
  have hs : S ⊆ M := filter_subset ..
  have hp : P ⊆ M := (filter_subset ..).trans hs
  have h1 : S.card ≤ P.card + D.card := cut_bound S _ ((h.mono hs).left_inj t) D
  have h2 : P.card ≤ Q.card + D.card := cut_bound P _ ((h.mono hp).right_inj t) D
  have hsub : Q.erase e ⊆ (M.erase e).filter (free x (R \ D) t) := by
    intro u hu
    obtain ⟨hne,hq⟩ := mem_erase.mp hu
    obtain ⟨hup,hR⟩ := mem_filter.mp hq
    obtain ⟨hus,hL⟩ := mem_filter.mp hup
    obtain ⟨hm,hl,hr,hne'⟩ := mem_filter.mp hus
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨hne,hm⟩,mem_sdiff.mpr ⟨hl,hL⟩,
      mem_sdiff.mpr ⟨hr,hR⟩,hne'⟩
  have hq : Q.card ≤ (Q.erase e).card + 1 := by
    by_cases hmem : e ∈ Q
    · rw [card_erase_of_mem hmem]; omega
    · rw [erase_eq_of_notMem hmem]; omega
  change S.card ≤ _
  have := card_le_card hsub
  omega

private lemma replace_images {J K : Type} [DecidableEq J] [DecidableEq K]
    {S : Finset J} {T V : Finset K} {e : J} {b : K} {f : J → K}
    (he : e ∈ S) (hb : b ∈ T)
    (hv : V = (S.erase e).image f ∪ T.erase b) :
    insert b (insert (f e) V) = S.image f ∪ T := by
  rw [hv,← insert_union,← image_insert,insert_erase he,← union_insert,insert_erase hb]

/-- Reserve completion. With at least 5t split options for every input,
an arbitrary set of t new rows and t new columns can be incorporated. -/
theorem split_pool (x : I → G) (M : Finset (I × G)) (R : Finset G)
    (S : Finset I) (T : Finset G)
    (h : Separate x M) (hout : ∀ e ∈ M, out x e ∉ R)
    (hs : Disjoint S (M.image Prod.fst)) (ht : Disjoint T (M.image Prod.snd))
    (heq : S.card = T.card)
    (hcap : ∀ t : G × G, 5*S.card ≤ (M.filter (free x R t)).card) :
    ∃ P : Finset (I × G), Matching x P ∧
      P.image Prod.fst = M.image Prod.fst ∪ S ∧
      P.image Prod.snd = M.image Prod.snd ∪ T ∧
      P.image (out x) ⊆ M.image (out x) ∪ R := by
  induction S using Finset.induction_on generalizing M R T with
  | empty =>
    have ht0 : T = ∅ := card_eq_zero.mp heq.symm
    exact ⟨M,⟨h.rows,h.cols,h.outputs⟩,by simp,by simp [ht0],subset_union_left⟩
  | @insert i S hi ih =>
    rw [card_insert_of_notMem hi] at heq hcap
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < T.card by omega)
    let t := (x i,y)
    obtain ⟨e,he'⟩ := card_pos.mp (show 0 < (M.filter (free x R t)).card by
      have := hcap t; omega)
    obtain ⟨he,hl,hr,hne⟩ := mem_filter.mp he'
    let D : Finset G := {left t e, right x t e}
    have hnew (u : G × G) : 5*S.card ≤ ((M.erase e).filter (free x (R \ D) u)).card := by
      have ht' := remain (R:=R) (D:=D) (e:=e) h u (card_le_two ..)
      have := hcap u
      omega
    have hM : M.erase e ⊆ M := erase_subset ..
    have hS : Disjoint S ((M.erase e).image Prod.fst) :=
      hs.mono (subset_insert ..) (image_mono _ hM)
    have hT : Disjoint (T.erase y) ((M.erase e).image Prod.snd) :=
      ht.mono (erase_subset ..) (image_mono _ hM)
    obtain ⟨P,hP,hrow,hcol,hout'⟩ := ih (M.erase e) (R \ D) (T.erase y) (h.mono hM)
      (fun u hu hr' => hout u (hM hu) (mem_sdiff.mp hr').1) hS hT
      (by rw [card_erase_of_mem hy]; omega) hnew
    have hi' : i ∉ M.image Prod.fst := disjoint_left.mp hs (mem_insert_self ..)
    have hy' : y ∉ M.image Prod.snd := disjoint_left.mp ht hy
    have he1 := mem_image_of_mem Prod.fst he
    have he2 := mem_image_of_mem Prod.snd he
    have new_i : i ∉ P.image Prod.fst := by
      rw [hrow]
      exact fun hm => (mem_union.mp hm).elim (fun h' => hi' (image_mono _ hM h')) hi
    have new_y : y ∉ P.image Prod.snd := by
      rw [hcol]
      exact fun hm => (mem_union.mp hm).elim (fun h' => hy' (image_mono _ hM h')) (notMem_erase _ _)
    have new_a : e.1 ∉ P.image Prod.fst := by
      rw [hrow]
      exact fun hm => (mem_union.mp hm).elim (not_image_erase h.rows he)
        (fun h' => disjoint_left.mp hs (mem_insert_of_mem h') he1)
    have new_b : e.2 ∉ P.image Prod.snd := by
      rw [hcol]
      exact fun hm => (mem_union.mp hm).elim (not_image_erase h.cols he)
        (fun h' => disjoint_left.mp ht (mem_of_mem_erase h') he2)
    have fresh (z : G) (hz : z ∈ R) (hd : z ∈ D) : z ∉ P.image (out x) := by
      intro hm
      rcases mem_union.mp (hout' hm) with h'|h'
      · obtain ⟨j,hj,rfl⟩ := mem_image.mp h'
        exact hout _ (hM hj) hz
      · exact (mem_sdiff.mp h').2 hd
    have na : e.1 ≠ i := fun hh => hi' (hh ▸ he1)
    have nb : y ≠ e.2 := fun hh => hy' (hh.symm ▸ he2)
    have hz₁ := fresh _ hl (show left t e ∈ D by simp [D])
    have hz₂ := fresh _ hr (show right x t e ∈ D by simp [D])
    have h₁ := insert_match hP i e.2 new_i new_b hz₁
    have h₂ := insert_match h₁ e.1 y
      (by simp [na,new_a]) (by simp [nb,new_y]) (by
        rw [image_insert]
        exact fun h' => (mem_insert.mp h').elim hne.symm hz₂)
    refine ⟨_,h₂,?_,?_,?_⟩
    · rw [image_insert,image_insert]
      change insert e.1 (insert i (P.image Prod.fst)) = _
      rw [insert_comm]
      exact replace_images he (mem_insert_self i S) (by rwa [erase_insert hi])
    · rw [image_insert,image_insert]
      exact replace_images (e:=e) (f:=Prod.snd) (b:=y) he hy hcol
    · rw [image_insert,image_insert]
      refine insert_subset (mem_union_right _ hr) (insert_subset (mem_union_right _ hl) ?_)
      exact hout'.trans (union_subset_union (image_mono _ hM) sdiff_subset)

#print axioms split_pool
end Reserve

/- Source: RectangleSets.lean -/
/-! Candidate rectangles for simultaneous trades in a cyclic addition table. -/
noncomputable section
namespace Reserve
open Finset
variable {n : ℕ} [NeZero n] {I : Type} [Fintype I]

/-- Number of absent source cells at z, counted with row multiplicity. -/
def lost (x : I → ZMod n) (Y : Finset (ZMod n)) (z : ZMod n) : ℕ :=
  (univ.filter fun i => z - x i ∉ Y).card

omit [NeZero n] in
private lemma lost_le (x : I → ZMod n) (Y : Finset (ZMod n)) (z : ZMod n) :
    lost x Y z ≤ Fintype.card I := (card_filter_le ..).trans (card_univ.le)

private lemma total_lost (x : I → ZMod n) (Y S : Finset (ZMod n)) (a : ZMod n) :
    (n-Y.card)*((univ.image x).card+S.card-n) ≤ ∑ s ∈ S, lost x Y (s+a) := by
  let e := (Fintype.equivFin I).symm
  let X := fun j => x (e j)
  have he : univ.image X = univ.image x := by
    ext z
    simp only [mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨j,rfl⟩
      exact ⟨e j,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨e.symm i,by simp [X]⟩
  have hl (z) : DistinctSums.misses X Y z = lost x Y z := by
    unfold DistinctSums.misses lost
    rw [card_filter,card_filter]
    exact Equiv.sum_comp e (fun i => if z - x i ∉ Y then 1 else 0)
  simpa only [he,hl] using DistinctSums.uniform_slack X Y S a

private lemma many (x : I → ZMod n) (Y S : Finset (ZMod n)) (a : ZMod n)
    {η δ ρ : ℝ} (hη : 0 < η) (hδ : 0 < δ) (hl : 0 < ρ) (hl' : ρ ≤ η*δ)
    (hk : Fintype.card I ≤ n) (hY : δ*n ≤ (n:ℝ)-Y.card)
    (ha : (1/2+η)*n ≤ (univ.image x).card) (hs : (1/2+η)*n ≤ S.card) :
    ρ*n ≤ ((S.filter fun s => ρ*n ≤ (lost x Y (s+a) : ℝ)).card : ℝ) := by
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hk' : (Fintype.card I : ℝ) ≤ n := Nat.cast_le.mpr hk
  have hu : S.card ≤ n := by simpa [ZMod.card] using card_le_univ S
  have hy : Y.card ≤ n := by simpa [ZMod.card] using card_le_univ Y
  have hlower : 2*η*n ≤ ((univ.image x).card : ℝ)+S.card-n := by linarith
  have hsize : n ≤ (univ.image x).card + S.card := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    rw [Nat.cast_add]
    linarith [mul_pos hη hn]
  have hb : (((n-Y.card)*((univ.image x).card+S.card-n) : ℕ) : ℝ) ≤
      ∑ s ∈ S, (lost x Y (s+a) : ℝ) := by exact_mod_cast total_lost x Y S a
  rw [Nat.cast_mul,Nat.cast_sub hy,Nat.cast_sub hsize,Nat.cast_add] at hb
  have hc : 2*ρ*n*n ≤ ∑ s ∈ S, (lost x Y (s+a) : ℝ) := by
    apply le_trans _ hb
    have hx := mul_le_mul hY hlower (by positivity) ((by positivity : 0 ≤ δ*n).trans hY)
    linarith [mul_le_mul_of_nonneg_right hl' (sq_nonneg (n:ℝ))]
  have hz (s : ZMod n) :
      (lost x Y (s+a) : ℝ) ≤ ρ*n + if ρ*n ≤ (lost x Y (s+a) : ℝ) then (n:ℝ) else 0 := by
    split
    · have ht := (Nat.cast_le (α:=ℝ) |>.mpr (lost_le x Y (s+a))).trans hk'
      linarith [mul_pos hl hn]
    · linarith
  have hd := hc.trans (sum_le_sum fun s _ => hz s)
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul,nsmul_eq_mul] at hd
  apply le_of_mul_le_mul_right _ hn
  linarith [mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hu) (mul_pos hl hn).le]

omit [Fintype I] in
private lemma cut_pairs (S : Finset (I × ZMod n)) (F : Finset (ZMod n))
    (f g : I × ZMod n → ZMod n) (h : Set.InjOn (fun e => (f e,g e)) S) :
    S.card ≤ (S.filter fun e => f e ∉ F).card + F.card*n := by
  have hbad : (S.filter fun e => f e ∈ F).card ≤ (F ×ˢ (univ : Finset (ZMod n))).card :=
    card_le_card_of_injOn (fun e => (f e,g e))
      (fun _ he => mem_product.mpr ⟨(mem_filter.mp he).2,mem_univ _⟩)
      (h.mono (coe_subset.mpr (filter_subset ..)))
  rw [card_product,card_univ,ZMod.card] at hbad
  have := card_filter_add_card_filter_not (s := S) (fun e => f e ∈ F)
  omega

/- The three tests against F exclude at most 3 |F| n partner cells. -/
omit [Fintype I] in
private lemma filter_partners (x : I → ZMod n) (R : Finset I) (Y F : Finset (ZMod n))
    (hr : Set.InjOn x R) (i : I) (y : ZMod n) :
    ∃ P : Finset (I × ZMod n), R.card * Y.card ≤ P.card + 3*F.card*n ∧
      ∀ e ∈ P, e.1 ∈ R ∧ e.2 ∈ Y ∧ x i+e.2 ∉ F ∧ x e.1+y ∉ F ∧ x e.1+e.2 ∉ F := by
  let S := R ×ˢ Y
  let U := S.filter fun e => x i+e.2 ∉ F
  let V := U.filter fun e => x e.1+y ∉ F
  let P := V.filter fun e => x e.1+e.2 ∉ F
  have hu : U ⊆ S := filter_subset ..
  have hv : V ⊆ S := (filter_subset ..).trans hu
  have h₁ : S.card ≤ U.card + F.card*n := by
    apply cut_pairs S F (fun e => x i+e.2) (fun e => x e.1)
    intro a ha b hb he
    exact Prod.ext (hr (mem_product.mp ha).1 (mem_product.mp hb).1 ((Prod.mk.inj he).2))
      (add_left_cancel ((Prod.mk.inj he).1))
  have h₂ : U.card ≤ V.card + F.card*n := by
    apply cut_pairs U F (fun e => x e.1+y) Prod.snd
    intro a ha b hb he
    exact Prod.ext (hr (mem_product.mp (hu ha)).1 (mem_product.mp (hu hb)).1
      (add_right_cancel ((Prod.mk.inj he).1))) ((Prod.mk.inj he).2)
  have h₃ : V.card ≤ P.card + F.card*n := by
    apply cut_pairs V F (fun e => x e.1+e.2) Prod.snd
    intro a ha b hb he
    have h2 : a.2 = b.2 := (Prod.mk.inj he).2
    have h1 : x a.1 + a.2 = x b.1 + b.2 := (Prod.mk.inj he).1
    rw [h2] at h1
    exact Prod.ext (hr (mem_product.mp (hv ha)).1 (mem_product.mp (hv hb)).1
      (add_right_cancel h1)) h2
  refine ⟨P,?_,?_⟩
  · have hs : S.card = R.card * Y.card := card_product ..
    rw [mul_assoc]
    omega
  · intro e he
    obtain ⟨hV,hz⟩ := mem_filter.mp he
    obtain ⟨hU,hb⟩ := mem_filter.mp hV
    obtain ⟨hs,ha⟩ := mem_filter.mp hU
    exact ⟨(mem_product.mp hs).1,(mem_product.mp hs).2,ha,hb,hz⟩

/-- Partners for every source are chosen in the initial table. Both crossed
cells have substantial slack, and all three non-source cells avoid F. -/
theorem rectangle_sets (x : I → ZMod n) (Y F : Finset (ZMod n))
    {η δ ρ : ℝ} (hη : 0 < η) (hδ : 0 < δ) (hl : 0 < ρ) (hl' : ρ ≤ η*δ)
    (hk : Y.card = Fintype.card I) (hY : δ*n ≤ (n:ℝ)-Y.card)
    (ha : (1/2+η)*n ≤ (univ.image x).card)
    (hF : (F.card : ℝ) ≤ ρ^2/6*n) :
    ∃ (R : Finset I) (P : I → ZMod n → Finset (I × ZMod n)), Set.InjOn x R ∧
      (∀ i y, ρ^2/2*n^2 ≤ ((P i y).card : ℝ)) ∧
      ∀ i y e, e ∈ P i y →
        e.1 ∈ R ∧ e.2 ∈ Y ∧ x i+e.2 ∉ F ∧ x e.1+y ∉ F ∧ x e.1+e.2 ∉ F ∧
        ρ*n ≤ (lost x Y (x i+e.2) : ℝ) ∧ ρ*n ≤ (lost x Y (x e.1+y) : ℝ) := by
  classical
  have hk' : Fintype.card I ≤ n := by rw [← hk]; simpa [ZMod.card] using card_le_univ Y
  have hsize : (1/2+η)*n ≤ Y.card := ha.trans (Nat.cast_le.mpr (by
    rw [hk]; exact card_image_le.trans card_univ.le))
  have hsur : Set.SurjOn x Set.univ (↑(univ.image x) : Set (ZMod n)) := by
    intro a h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact ⟨i,Set.mem_univ _,rfl⟩
  obtain ⟨R,_,hr,hR⟩ := exists_subset_injOn_image_eq_of_surjOn _ _ hsur
  let U := fun y => R.filter fun j => ρ*n ≤ (lost x Y (x j+y) : ℝ)
  let V := fun i => Y.filter fun v => ρ*n ≤ (lost x Y (x i+v) : ℝ)
  have hu (y) : ρ*n ≤ ((U y).card : ℝ) := by
    apply (many x Y (univ.image x) y hη hδ hl hl' hk' hY ha ha).trans
    have he : (univ.image x).filter (fun a => ρ*n ≤ (lost x Y (a+y) : ℝ)) ⊆ (U y).image x := by
      intro a h
      obtain ⟨ha',hz⟩ := mem_filter.mp h
      rw [← hR] at ha'
      obtain ⟨j,hj,rfl⟩ := mem_image.mp ha'
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,hz⟩,rfl⟩
    exact Nat.cast_le.mpr ((card_le_card he).trans card_image_le)
  have hv (i) : ρ*n ≤ ((V i).card : ℝ) := by
    simpa only [V,add_comm (x i)] using many x Y Y (x i) hη hδ hl hl' hk' hY ha hsize
  choose P hc hp using (fun i y => filter_partners x (U y) (V i) F
    (hr.mono (coe_subset.mpr (filter_subset ..))) i y)
  refine ⟨R,P,hr,?_,?_⟩
  · intro i y
    have hb : ((U y).card : ℝ) * (V i).card ≤ (P i y).card + 3*(F.card:ℝ)*n :=
      by exact_mod_cast hc i y
    have hpos : 0 ≤ ρ*n := by positivity
    linarith [mul_le_mul (hu y) (hv i) hpos (Nat.cast_nonneg _),
      mul_le_mul_of_nonneg_right hF (Nat.cast_nonneg n : (0:ℝ) ≤ _)]
  · intro i y e he
    obtain ⟨hu',hv',h₁,h₂,h₃⟩ := hp i y e he
    exact ⟨(mem_filter.mp hu').1,(mem_filter.mp hv').1,h₁,h₂,h₃,
      (mem_filter.mp hv').2,(mem_filter.mp hu').2⟩

#print axioms rectangle_sets

end Reserve
end

/- Source: Trades.lean -/
/-! All rectangles trade in one fixed table. The source has two different
tariffs according to its output. The two gains are accounted for separately. -/

noncomputable section
namespace Reserve
open Finset

private lemma rotate {A B C : Type} [Fintype A] [Fintype B] [Fintype C] (f : A → B → C → ℝ) :
    (∑ a, ∑ b, ∑ c, f a b c) = ∑ b, ∑ c, ∑ a, f a b c := by
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

private lemma reverse3 {A B C : Type} [Fintype A] [Fintype B] [Fintype C] (f : A → B → C → ℝ) :
    (∑ a, ∑ b, ∑ c, f a b c) = ∑ c, ∑ b, ∑ a, f a b c := by
  rw [rotate f, sum_comm]

section Four
variable {I G : Type} [Fintype I] [Fintype G] [DecidableEq G]

private def takeS (q : I → G → I → G → ℝ) (i : I) (y : G) := ∑ j, ∑ v, q i y j v
private def takeP (q : I → G → I → G → ℝ) (j : I) (v : G) := ∑ i, ∑ y, q i y j v
private def giveR (q : I → G → I → G → ℝ) (i : I) (v : G) := ∑ y, ∑ j, q i y j v
private def giveC (q : I → G → I → G → ℝ) (j : I) (y : G) := ∑ i, ∑ v, q i y j v

private def table (Y : Finset G) (q : I → G → I → G → ℝ) (i : I) (y : G) :=
  (if y ∈ Y then (1:ℝ) else 0) - takeS q i y - takeP q i y + giveR q i y + giveC q i y

private lemma table_row (Y : Finset G) (q : I → G → I → G → ℝ) (i : I) :
    ∑ y, table Y q i y = Y.card := by
  have h₁ : ∑ v, giveR q i v = ∑ y, takeS q i y :=
    rotate (fun v y j => q i y j v)
  have h₂ : ∑ y, giveC q i y = ∑ v, takeP q i v :=
    reverse3 (fun y j v => q j y i v)
  unfold table
  simp only [sum_add_distrib,sum_sub_distrib,h₁,h₂,sum_boole,filter_mem_eq_inter,univ_inter]
  ring

private lemma table_col (Y : Finset G) (q : I → G → I → G → ℝ) (y : G) (hy : y ∈ Y) :
    ∑ i, table Y q i y = Fintype.card I := by
  have h₁ : ∑ i, giveR q i y = ∑ j, takeP q j y :=
    (rotate (fun j i v => q i v j y)).symm
  have h₂ : ∑ j, giveC q j y = ∑ i, takeS q i y := sum_comm
  unfold table
  simp only [hy,if_true,sum_add_distrib,sum_sub_distrib,h₁,h₂,sum_const,nsmul_eq_mul,card_univ]
  ring

end Four

variable {n : ℕ} [NeZero n] {I : Type} [Fintype I]
variable {x : I → ZMod n} {Y F : Finset (ZMod n)} {ρ θ c : ℝ}

private structure Trade (x : I → ZMod n) (Y F : Finset (ZMod n)) (ρ θ c : ℝ) where
  R : Finset I
  P : I → ZMod n → Finset (I × ZMod n)
  inj : Set.InjOn x R
  pos : 0 < ρ
  small : ρ ≤ 1
  tpos : 0 < θ
  tsmall : θ ≤ 1/8
  cpos : 0 < c
  few : (F.card : ℝ) ≤ θ*n
  ratio : 2*θ ≤ ρ/4*c
  size : Y.card = Fintype.card I
  partners : ∀ i y, c*n^2 ≤ ((P i y).card : ℝ)
  valid : ∀ i y e, e ∈ P i y →
    e.1 ∈ R ∧ e.2 ∈ Y ∧ x i+e.2 ∉ F ∧ x e.1+y ∉ F ∧ x e.1+e.2 ∉ F ∧
      ρ*n ≤ (lost x Y (x i+e.2) : ℝ) ∧ ρ*n ≤ (lost x Y (x e.1+y) : ℝ)

private def source (x : I → ZMod n) (Y F : Finset (ZMod n)) (θ : ℝ) (i : I) (y : ZMod n) :=
  if y ∈ Y then (if x i+y ∈ F then (1:ℝ) else θ) else 0

namespace Trade
open scoped Classical

variable (u : Trade x Y F ρ θ c)

private def price (i : I) (y : ZMod n) := source x Y F θ i y / (u.P i y).card

private def pay (i : I) (y : ZMod n) (j : I) (v : ZMod n) :=
  if (j,v) ∈ u.P i y then u.price i y else 0

include u

private lemma posD : 0 < c*(n:ℝ)^2 := by
  exact mul_pos u.cpos (pow_pos (Nat.cast_pos.mpr (NeZero.pos n)) _)

private lemma hK : Fintype.card I ≤ n := by
  rw [← u.size]
  simpa [ZMod.card] using card_le_univ Y

private lemma price_bounds (i : I) (y : ZMod n) :
    0 ≤ u.price i y ∧ u.price i y ≤ source x Y F θ i y / (c*n^2) ∧
      source x Y F θ i y ≤ 1 := by
  have hb : 0 ≤ source x Y F θ i y ∧ source x Y F θ i y ≤ 1 := by
    unfold source
    split
    · split
      · norm_num
      · exact ⟨u.tpos.le, u.tsmall.trans (by norm_num)⟩
    · norm_num
  exact ⟨div_nonneg hb.1 (Nat.cast_nonneg _),div_le_div_of_nonneg_left hb.1 u.posD
    (u.partners i y),hb.2⟩

private lemma pay_bounds (i : I) (y : ZMod n) (j : I) (v : ZMod n) :
    0 ≤ u.pay i y j v ∧ u.pay i y j v ≤ u.price i y ∧ u.price i y ≤ 1 / (c*n^2) := by
  obtain ⟨h₁,h₂,h₃⟩ := u.price_bounds i y
  have hu := h₂.trans (div_le_div_of_nonneg_right h₃ u.posD.le)
  unfold pay
  split
  · exact ⟨h₁,le_rfl,hu⟩
  · exact ⟨le_rfl,h₁,hu⟩

private lemma paid (i : I) (y : ZMod n) :
    takeS u.pay i y = source x Y F θ i y := by
  have hp : (0:ℝ) < (u.P i y).card := u.posD.trans_le (u.partners i y)
  unfold takeS pay
  rw [← Fintype.sum_prod_type' (fun j v => if (j,v) ∈ u.P i y then u.price i y else 0)]
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,price,
    mul_div_cancel₀ _ hp.ne']

private lemma source_bound (i : I) :
    ∑ y, source x Y F θ i y ≤ 2*θ*n := by
  have h (y : ZMod n) :
      source x Y F θ i y ≤ θ + (if x i+y ∈ F then (1:ℝ) else 0) := by
    have := u.tpos
    unfold source
    split <;> split <;> linarith
  have hF : (∑ y, if x i + y ∈ F then (1:ℝ) else 0) = F.card := by
    have he := Equiv.sum_comp (Equiv.addLeft (x i)) (fun v => if v ∈ F then (1:ℝ) else 0)
    exact he.trans (by rw [sum_boole,filter_mem_eq_inter,univ_inter])
  refine (sum_le_sum (s:=univ) (fun y _ => h y)).trans ?_
  rw [sum_add_distrib,hF,sum_const,nsmul_eq_mul,card_univ,ZMod.card]
  linarith [u.few]

private lemma total : ∑ i, ∑ y, u.price i y ≤ ρ/4 := by
  have hk : (Fintype.card I : ℝ) ≤ n := Nat.cast_le.mpr u.hK
  have hp := u.tpos
  calc
    _ ≤ ∑ i, ∑ y, source x Y F θ i y / (c*n^2) :=
      sum_le_sum fun i _ => sum_le_sum fun y _ => (u.price_bounds i y).2.1
    _ = (∑ i, ∑ y, source x Y F θ i y) / (c*n^2) := by simp_rw [← sum_div]
    _ ≤ _ := by
      rw [div_le_iff₀ u.posD]
      have hb := sum_le_sum (s:=univ) (fun i _ => u.source_bound i)
      rw [sum_const,nsmul_eq_mul,card_univ] at hb
      apply hb.trans
      linarith [mul_le_mul_of_nonneg_right hk (show 0 ≤ 2*θ*n by positivity),
        mul_le_mul_of_nonneg_right u.ratio (sq_nonneg (n:ℝ))]

private lemma cost (j : I) (v : ZMod n) :
    0 ≤ takeP u.pay j v ∧ takeP u.pay j v ≤ ρ/4 := by
  exact ⟨sum_nonneg fun i _ => sum_nonneg fun y _ => (u.pay_bounds i y j v).1,
    le_trans (sum_le_sum fun i _ => sum_le_sum fun y _ =>
      (u.pay_bounds i y j v).2.1) u.total⟩

private lemma gains (i : I) (y : ZMod n) :
    (0 ≤ giveR u.pay i y ∧ giveR u.pay i y ≤ 1/c) ∧
    (0 ≤ giveC u.pay i y ∧ giveC u.pay i y ≤ 1/c) := by
  have hk : (Fintype.card I : ℝ) ≤ n := Nat.cast_le.mpr u.hK
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hc := u.cpos
  have hb : (Fintype.card I : ℝ)*(n*(1/(c*n^2))) ≤ 1/c := by
    field_simp
    exact hk
  have hu (a b j v) := (u.pay_bounds a b j v).2.1.trans (u.pay_bounds a b j v).2.2
  refine ⟨⟨sum_nonneg fun a _ => sum_nonneg fun j _ => (u.pay_bounds i a j y).1,?_⟩,
    ⟨sum_nonneg fun a _ => sum_nonneg fun v _ => (u.pay_bounds a y i v).1,?_⟩⟩
  · unfold giveR
    rw [sum_comm]
    apply (sum_le_sum fun j _ => sum_le_sum fun a _ => hu i a j y).trans
    simpa only [sum_const,nsmul_eq_mul,card_univ,ZMod.card] using hb
  · unfold giveC
    apply (sum_le_sum fun a _ => sum_le_sum fun v _ => hu a y i v).trans
    simpa only [sum_const,nsmul_eq_mul,card_univ,ZMod.card] using hb


omit [NeZero n] in
private lemma valid_pay {i j : I} {y v : ZMod n} (hp : u.pay i y j v ≠ 0) :
    j ∈ u.R ∧ y ∈ Y ∧ v ∈ Y ∧ x i+v ∉ F ∧ x j+y ∉ F ∧ x j+v ∉ F ∧
    ρ*n ≤ (lost x Y (x i+v) : ℝ) ∧ ρ*n ≤ (lost x Y (x j+y) : ℝ) := by
  have hm : (j,v) ∈ u.P i y := by
    by_contra h
    exact hp (if_neg h)
  have hy : y ∈ Y := by
    by_contra hn
    simp [pay,price,source,hn] at hp
  obtain ⟨hj,hrest⟩ := u.valid i y _ hm
  exact ⟨hj,hy,hrest⟩

private lemma no_gain (i : I) (y : ZMod n)
    (h : y ∈ Y → x i+y ∉ F → ρ*n ≤ (lost x Y (x i+y) : ℝ) → False) :
    giveR u.pay i y = 0 ∧ giveC u.pay i y = 0 := by
  constructor
  · refine sum_eq_zero fun a _ => sum_eq_zero fun j _ => ?_
    by_contra hn
    obtain ⟨_,_,hy,hnF,_,_,hs,_⟩ := u.valid_pay hn
    exact h hy hnF hs
  · refine sum_eq_zero fun j _ => sum_eq_zero fun v _ => ?_
    by_contra hn
    obtain ⟨_,hy,_,_,hnF,_,_,hs⟩ := u.valid_pay hn
    exact h hy hnF hs

private lemma cell (i : I) (y : ZMod n) :
    if y ∈ Y ∧ x i+y ∉ F then
      1/2 ≤ table Y u.pay i y ∧ table Y u.pay i y ≤ 1+2/c
    else table Y u.pay i y = 0 := by
  unfold table
  rw [u.paid]
  split
  next h =>
    obtain ⟨h₁,h₂⟩ := u.cost i y
    obtain ⟨⟨h₃,h₄⟩,⟨h₅,h₆⟩⟩ := u.gains i y
    rw [source,if_pos h.1,if_pos h.1,if_neg h.2]
    constructor <;> linarith [u.tsmall,u.small,u.tpos,show 2/c=1/c+1/c by ring]
  next h =>
    obtain ⟨h₁,h₂⟩ := u.no_gain i y (fun hy hx _ => h ⟨hy,hx⟩)
    have h₃ : takeP u.pay i y = 0 := by
      refine sum_eq_zero fun j _ => sum_eq_zero fun v _ => ?_
      by_contra hn
      obtain ⟨_,_,hy,_,_,hnF,_⟩ := u.valid_pay hn
      exact h ⟨hy,hnF⟩
    rw [h₁,h₂,h₃,source]
    by_cases hy : y ∈ Y
    · have hf : x i+y ∈ F := by by_contra hn; exact h ⟨hy,hn⟩
      simp [hy,hf]
    · simp [hy]

private lemma gain_row_output (z : ZMod n) :
    ∑ i, giveR u.pay i (z-x i) ≤ n * (ρ/4) := by
  have hk : (Fintype.card I : ℝ) ≤ n := Nat.cast_le.mpr u.hK
  unfold giveR
  calc
    _ ≤ ∑ i, ∑ y, ∑ _j : I, u.price i y :=
      sum_le_sum fun i _ => sum_le_sum fun y _ =>
        sum_le_sum fun j _ => (u.pay_bounds i y j (z-x i)).2.1
    _ = Fintype.card I * (∑ i, ∑ y, u.price i y) := by
      simp only [sum_const,card_univ,nsmul_eq_mul,← mul_sum]
    _ ≤ _ := (mul_le_mul_of_nonneg_left u.total (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hk (by have := u.pos; positivity))

private lemma gain_col_output (z : ZMod n) :
    ∑ j, giveC u.pay j (z-x j) ≤ n * (ρ/4) := by
  let f := fun j => z-x j
  have hf : Set.InjOn f u.R := fun _ h₁ _ h₂ he => u.inj h₁ h₂ (sub_right_inj.mp he)
  have ht (i : I) (v : ZMod n) :
      (∑ j, u.pay i (f j) j v) ≤ ∑ y, u.price i y := by
    calc
      _ = ∑ j ∈ u.R, u.pay i (f j) j v := by
        symm
        apply sum_subset (subset_univ _)
        intro j _ hj
        by_contra hn
        exact hj (u.valid_pay hn).1
      _ ≤ ∑ j ∈ u.R, u.price i (f j) := sum_le_sum fun j _ => (u.pay_bounds _ _ _ _).2.1
      _ = ∑ y ∈ u.R.image f, u.price i y := (sum_image hf).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => (u.price_bounds i y).1
  unfold giveC
  rw [rotate (fun j i v => u.pay i (z-x j) j v)]
  apply (sum_le_sum fun i _ => sum_le_sum fun v _ => ht i v).trans
  simp only [sum_const,card_univ,nsmul_eq_mul,ZMod.card,← mul_sum]
  exact mul_le_mul_of_nonneg_left u.total (Nat.cast_nonneg _)

private lemma output (z : ZMod n) :
    ∑ i, table Y u.pay i (z-x i) ≤ Fintype.card I := by
  have hB : (∑ i, if z-x i ∈ Y then (1:ℝ) else 0) + lost x Y z = Fintype.card I := by
    rw [sum_boole,lost,← Nat.cast_add,card_filter_add_card_filter_not,card_univ]
  have hS : 0 ≤ ∑ i, takeS u.pay i (z-x i) :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => sum_nonneg fun v _ => (u.pay_bounds _ _ _ _).1
  have hP : 0 ≤ ∑ i, takeP u.pay i (z-x i) := sum_nonneg fun i _ => (u.cost i _).1
  simp only [table,sum_add_distrib,sum_sub_distrib]
  by_cases hsafe : ρ*n ≤ (lost x Y z : ℝ)
  · linarith [u.gain_row_output z,u.gain_col_output z,mul_nonneg u.pos.le
      (Nat.cast_nonneg n : (0:ℝ) ≤ _)]
  · have hg (i : I) : giveR u.pay i (z-x i) = 0 ∧ giveC u.pay i (z-x i) = 0 :=
      u.no_gain i _ (fun _ _ h => hsafe (by simpa using h))
    rw [sum_eq_zero (fun i _ => (hg i).1),sum_eq_zero (fun i _ => (hg i).2)]
    linarith [Nat.cast_nonneg (α:=ℝ) (lost x Y z)]

private lemma normalized (hsize : (n : ℝ)/2 ≤ Fintype.card I) :
    ∃ w : I → ZMod n → ℝ,
      (∀ i y, if y ∈ Y ∧ x i+y ∈ Fᶜ then
        (1/2)/n ≤ w i y ∧ w i y ≤ (2*(1+2/c))/n else w i y = 0) ∧
      (∀ i, ∑ y, w i y = 1) ∧
      (∀ y ∈ Y, ∑ i, w i y = 1) ∧ (∀ z, ∑ i, w i (z-x i) ≤ 1) := by
  let K := (Fintype.card I : ℝ)
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hk : 0 < K := lt_of_lt_of_le (by positivity) hsize
  have hkn : K ≤ n := Nat.cast_le.mpr u.hK
  refine ⟨fun i y => table Y u.pay i y / K,?_,?_,?_,?_⟩
  · intro i y
    have h := u.cell i y
    simp only [mem_compl]
    split
    next hmem =>
      rw [if_pos hmem] at h
      obtain ⟨hl,hu⟩ := h
      refine ⟨div_le_div₀ (by linarith) hl hk hkn,?_⟩
      rw [div_le_div_iff₀ hk hn]
      have hp : 0 ≤ 1+2/c := by have := u.cpos; positivity
      change (n:ℝ)/2 ≤ K at hsize
      linarith [mul_le_mul_of_nonneg_right hu hn.le,mul_le_mul_of_nonneg_right hsize hp]
    next hmem =>
      rw [if_neg hmem] at h
      rw [h,zero_div]
  · intro i
    rw [← sum_div,table_row,u.size]
    exact div_self hk.ne'
  · intro y hy
    rw [← sum_div,table_col Y _ y hy]
    exact div_self hk.ne'
  · intro z
    rw [← sum_div,div_le_iff₀ hk,one_mul]
    exact u.output z

end Trade

/-- Lemma 4. Uniform constants for every occurrence type and every forbidden
set in the specified budget. The conclusion also controls forbidden outputs. -/
theorem slack_fractional (η δ : ℝ) (hη : 0 < η) (hδ : 0 < δ) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧
      ∀ n : ℕ, ∀ [NeZero n] {I : Type} [Fintype I] (x : I → ZMod n)
        (Y F : Finset (ZMod n)), Y.card = Fintype.card I →
        δ*n ≤ (n : ℝ)-Y.card → (1/2+η)*n ≤ (univ.image x).card →
        (F.card : ℝ) ≤ α*n →
      ∃ w : I → ZMod n → ℝ,
        (∀ i y, if y ∈ Y ∧ x i+y ∈ Fᶜ then
          (1/2)/n ≤ w i y ∧ w i y ≤ C/n else w i y = 0) ∧
        (∀ i, ∑ y, w i y = 1) ∧
        (∀ y ∈ Y, ∑ i, w i y = 1) ∧ (∀ z, ∑ i, w i (z-x i) ≤ 1) := by
  let ρ := min (η*δ) 1
  have hp : 0 < ρ := lt_min (by positivity) zero_lt_one
  have hs : ρ ≤ 1 := min_le_right ..
  let c := ρ^2/2
  have hc : 0 < c := by unfold c; positivity
  let θ := min (1/8) (min (ρ^2/6) (ρ/4*c/2))
  have ht : 0 < θ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  refine ⟨θ,2*(1+2/c),ht,by positivity,?_⟩
  intro n _ J _ x Y F hk hy ha hf
  have h1 : θ ≤ ρ^2/6 := (min_le_right ..).trans (min_le_left ..)
  have h2 : θ ≤ ρ/4*c/2 := (min_le_right ..).trans (min_le_right ..)
  obtain ⟨R,P,hinj,hp',hval⟩ := rectangle_sets x Y F hη hδ hp (min_le_left ..) hk hy ha
    (hf.trans (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)))
  let u : Trade x Y F ρ θ c := ⟨R,P,hinj,hp,hs,ht,min_le_left ..,hc,hf,by linarith,hk,hp',hval⟩
  have hb : ((univ.image x).card : ℝ) ≤ Fintype.card J :=
    Nat.cast_le.mpr (card_image_le.trans card_univ.le)
  exact u.normalized (by linarith [mul_nonneg hη.le (Nat.cast_nonneg n : (0:ℝ) ≤ _)])

#print axioms slack_fractional
end Reserve
end

/- Source: Completion.lean -/
/-! Combining a matching on the unreserved instance with split choices.
All unused columns and all unused occurrences are tracked separately. -/

namespace Reserve
open Finset

private lemma glue_inj {J K : Type} [DecidableEq J] [DecidableEq K]
    {P Q : Finset J} {f : J → K} (hp : Set.InjOn f P) (hq : Set.InjOn f Q)
    (hd : Disjoint (P.image f) (Q.image f)) : Set.InjOn f (↑(P ∪ Q) : Set J) := by
  have hn (a) (ha : a ∈ P) (b) (hb : b ∈ Q) (he : f a = f b) : False :=
    disjoint_left.mp hd (mem_image_of_mem f ha) (he.symm ▸ mem_image_of_mem f hb)
  intro a ha b hb he
  rcases mem_union.mp ha with h₁|h₁ <;> rcases mem_union.mp hb with h₂|h₂
  · exact hp h₁ h₂ he
  · exact (hn a h₁ b h₂ he).elim
  · exact (hn b h₂ a h₁ he.symm).elim
  · exact hq h₁ h₂ he

private lemma partition {J : Type} [DecidableEq J] {U A B : Finset J} (ha : A ⊆ U)
    (hb : B ⊆ U \ A) :
    Disjoint ((U \ A) \ B) A ∧ Disjoint (A ∪ ((U \ A) \ B)) B ∧
      A ∪ ((U \ A) \ B) ∪ B = U := by
  refine ⟨disjoint_left.mpr fun _ h => (mem_sdiff.mp (mem_sdiff.mp h).1).2,
    disjoint_left.mpr ?_,?_⟩
  · intro i hi hj
    rcases mem_union.mp hi with h|h
    · exact (mem_sdiff.mp (hb hj)).2 h
    · exact (mem_sdiff.mp h).2 hj
  · ext i
    simp only [mem_union,mem_sdiff]
    constructor
    · rintro ((h|h)|h)
      · exact ha h
      · exact h.1.1
      · exact (mem_sdiff.mp (hb h)).1
    · intro h
      by_cases hi : i ∈ A
      · exact Or.inl (.inl hi)
      by_cases hj : i ∈ B
      · exact Or.inr hj
      · exact Or.inl (.inr ⟨⟨h,hi⟩,hj⟩)

section Any
variable {I G : Type} [AddCommGroup G] [DecidableEq G] [DecidableEq I] [Fintype I]

omit [Fintype I] in
/-- Place a matching returned on a subtype back in the original table. -/
private lemma lift_match (x : I → G) (X : Finset I) (Y Z : Finset G)
    (U : Finset (↥X)) (y : (↥X) → G)
    (h : ∀ i ∈ U, y i ∈ Y ∧ x i + y i ∈ Z)
    (hy : Set.InjOn y U) (hz : Set.InjOn (fun i : ↥X => x i + y i) U) :
    ∃ Q : Finset (I × G), Matching x Q ∧ Q.card = U.card ∧
      Q.image Prod.fst ⊆ X ∧ Q.image Prod.snd ⊆ Y ∧ Q.image (out x) ⊆ Z := by
  let f := fun i : ↥X => (i.val,y i)
  have hf : Function.Injective f := fun _ _ he => Subtype.ext (Prod.mk.inj he).1
  let Q := U.image f
  refine ⟨Q,⟨?_,?_,?_⟩,card_image_of_injective _ hf,?_,?_,?_⟩
  · intro a ha b hb he
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp hb
    exact congrArg f (Subtype.ext he)
  · intro a ha b hb he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    exact congrArg f (hy hi hj he)
  · intro a ha b hb he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    exact congrArg f (hz hi hj he)
  · intro i hi
    obtain ⟨e,he,rfl⟩ := mem_image.mp hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp he
    exact j.property
  · intro a ha
    obtain ⟨e,he,rfl⟩ := mem_image.mp ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    exact (h i hi).1
  · intro z hz'
    obtain ⟨e,he,rfl⟩ := mem_image.mp hz'
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    exact (h i hi).2

omit [AddCommGroup G] in
/-- Repeated labels in the unreserved rows can cost at most the number of
deleted occurrences in the support estimate. -/
theorem support_left (x : I → G) (A : Finset I) :
    (univ.image x).card ≤
      (univ.image (fun i : ↥(univ \ A) => x i)).card + A.card := by
  let X := univ \ A
  let f := fun i : ↥X => x i
  have hs : univ.image x ⊆ univ.image f ∪ A.image x := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    by_cases hi : i ∈ A
    · exact mem_union_right _ (mem_image_of_mem x hi)
    · exact mem_union_left _ (mem_image.mpr
        ⟨⟨i,mem_sdiff.mpr ⟨mem_univ _,hi⟩⟩,mem_univ _,rfl⟩)
  exact (card_le_card hs).trans ((card_union_le ..).trans (Nat.add_le_add_left card_image_le _))

#print axioms support_left

variable [Fintype G]

/-- A matching on the unreserved occurrence subtype that misses at most r n/5
vertices extends to a perfect assignment using the pool. -/
theorem complete_pool (x : I → G) (Y R : Finset G) (M : Finset (I × G)) (b : ℝ)
    (hY : Y.card = Fintype.card I) (h : Separate x M)
    (hm : ∀ e ∈ M, e.2 ∈ Y ∧ out x e ∉ R)
    (hcap : ∀ t : G × G, b ≤ ((M.filter (free x R t)).card : ℝ))
    (U : Finset (↥(univ \ M.image Prod.fst))) (y : (↥(univ \ M.image Prod.fst)) → G)
    (hw : ∀ i ∈ U, y i ∈ Y \ M.image Prod.snd ∧ x i + y i ∈ (M.image (out x) ∪ R)ᶜ)
    (hy : Set.InjOn y U) (hz : Set.InjOn (fun i : ↥(univ \ M.image Prod.fst) => x i + y i) U)
    (hsize : (Fintype.card (↥(univ \ M.image Prod.fst)) : ℝ) ≤ U.card + b/5) :
    ∃ P : Finset (I × G), Matching x P ∧ P.image Prod.fst = univ ∧ P.image Prod.snd = Y := by
  let X := univ \ M.image Prod.fst
  let W := Y \ M.image Prod.snd
  obtain ⟨Q,hQ,hcard,hX,hW,hZ⟩ := lift_match x X W (M.image (out x) ∪ R)ᶜ U y hw hy hz
  have hcols : M.image Prod.snd ⊆ Y := by
    intro a ha
    obtain ⟨e,he,rfl⟩ := mem_image.mp ha
    exact (hm _ he).1
  have hsame : X.card = W.card := by
    unfold X W
    rw [card_sdiff_of_subset (subset_univ _),card_sdiff_of_subset hcols,card_univ,hY,
      card_image_of_injOn h.rows,card_image_of_injOn h.cols]
  let S := X \ Q.image Prod.fst
  let T := W \ Q.image Prod.snd
  have hs : S.card = X.card - U.card := by
    unfold S
    rw [card_sdiff_of_subset hX,card_image_of_injOn hQ.rows,hcard]
  have ht : T.card = W.card - U.card := by
    unfold T
    rw [card_sdiff_of_subset hW,card_image_of_injOn hQ.cols,hcard]
  have hc (t : G × G) : 5*S.card ≤ (M.filter (free x R t)).card := by
    have hu : U.card ≤ X.card := by
      rw [← hcard, ← card_image_of_injOn hQ.rows]
      exact card_le_card hX
    rw [Fintype.card_coe] at hsize
    change (X.card : ℝ) ≤ _ at hsize
    apply Nat.cast_le (α:=ℝ) |>.mp
    rw [hs,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub hu]
    linarith [hcap t]
  obtain ⟨hsd,hrd,hrc⟩ := partition (subset_univ _) hX
  obtain ⟨htd,hcd,hcc⟩ := partition hcols hW
  obtain ⟨P,hP,hpr,hpc,hpo⟩ := split_pool x M R S T h (fun _ he => (hm _ he).2)
    hsd htd (by rw [hs,ht,hsame]) hc
  have h₁ : Disjoint (P.image Prod.fst) (Q.image Prod.fst) := by rw [hpr]; exact hrd
  have h₂ : Disjoint (P.image Prod.snd) (Q.image Prod.snd) := by rw [hpc]; exact hcd
  have h₃ : Disjoint (P.image (out x)) (Q.image (out x)) :=
    disjoint_left.mpr fun _ hp hq => mem_compl.mp (hZ hq) (hpo hp)
  refine ⟨P ∪ Q,⟨glue_inj hP.rows hQ.rows h₁,glue_inj hP.cols hQ.cols h₂,
    glue_inj hP.outputs hQ.outputs h₃⟩,?_,?_⟩
  · rw [image_union,hpr]; exact hrc
  · rw [image_union,hpc]; exact hcc

#print axioms complete_pool
end Any

/-- A perfect occurrence matching is an ordering in the original formulation. -/
theorem matching_ordering {n k : ℕ} (x : Fin k → ZMod n) (Y : Finset (ZMod n))
    (P : Finset (Fin k × ZMod n)) (h : Matching x P) (hr : P.image Prod.fst = univ)
    (hc : P.image Prod.snd = Y) : DistinctSums.Ordering x Y := by
  have hex (i : Fin k) : ∃ y, (i,y) ∈ P := by
    obtain ⟨e,he,hf⟩ := mem_image.mp (show i ∈ P.image Prod.fst by rw [hr]; exact mem_univ _)
    exact ⟨e.2,by rw [← hf,Prod.mk.eta]; exact he⟩
  choose y hy using hex
  have hi : Function.Injective y := fun i j he =>
    (Prod.mk.inj (h.cols (hy i) (hy j) he)).1
  have hz : Function.Injective (fun i => x i+y i) := fun i j he =>
    (Prod.mk.inj (h.outputs (hy i) (hy j) he)).1
  refine ⟨y,hi,?_,hz⟩
  rw [← hc]
  apply Subset.antisymm
  · intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact mem_image_of_mem Prod.snd (hy i)
  · intro a ha
    obtain ⟨e,he,rfl⟩ := mem_image.mp ha
    exact mem_image.mpr ⟨e.1,mem_univ _,congrArg Prod.snd (h.rows (hy e.1) he rfl)⟩

#print axioms matching_ordering
end Reserve

/- Source: ManyHoles.lean -/
/-! The many-hole branch, including the application of cyclic rounding. -/
namespace Reserve
open Finset

/-- Lemma 5 for all positive margins. The output set remains unrestricted.
The number of unused outputs is measured against the full modulus. -/
theorem many_holes (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n → ∀ k : ℕ, 1 ≤ k → k < n →
      δ*n ≤ (n : ℝ)-k →
      ∀ x : Fin k → ZMod n, (1/2+ε)*n ≤ ((univ.image x).card : ℝ) →
      ∀ Y : Finset (ZMod n), Y.card = k → DistinctSums.Ordering x Y := by
  obtain ⟨α,C,hα,hC,hslack⟩ := slack_fractional (ε/2) δ (by positivity) hδ
  let β := min α (ε/2)
  have hβ : 0 < β := lt_min hα (by positivity)
  obtain ⟨r,hr,N,hpool⟩ := make_pool β hβ
  obtain ⟨L,hL,hround⟩ := CyclicPieces.rounding C (r/5) hC (by positivity)
  refine ⟨max L N,le_trans hL (le_max_left ..),?_⟩
  intro n hn k _ _ hhole x ha Y hY
  let _ : NeZero n := ⟨by omega⟩
  have hn0 : (0:ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hA : (n:ℝ)/2 ≤ (univ.image x).card := by linarith [mul_pos hε hn0]
  have hK : (univ.image x).card ≤ k :=
    card_image_le.trans (by rw [card_univ,Fintype.card_fin])
  have hcol : (n:ℝ)/2 ≤ Y.card := hA.trans (Nat.cast_le.mpr (hY.symm ▸ hK))
  obtain ⟨M,R,h,hm,hbudget,hcap⟩ := hpool n (by omega) (ZMod.card n) x Y hA hcol
  let A := M.image Prod.fst
  let X := univ \ A
  let W := Y \ M.image Prod.snd
  let F := M.image (out x) ∪ R
  let f := fun i : ↥X => x i
  have hrow : A.card = M.card := card_image_of_injOn h.rows
  have hcols : M.image Prod.snd ⊆ Y := by
    intro a h'
    obtain ⟨e,he,rfl⟩ := mem_image.mp h'
    exact (hm _ he).1
  have hsize : W.card = Fintype.card (↥X) := by
    unfold W X
    rw [Fintype.card_coe, card_sdiff_of_subset hcols, card_sdiff_of_subset (subset_univ _),
      card_image_of_injOn h.cols,hrow,card_univ,Fintype.card_fin,hY]
  have hholes : δ*n ≤ (n:ℝ)-W.card := by
    have hk : W.card ≤ k := (card_le_card sdiff_subset).trans hY.le
    exact hhole.trans (sub_le_sub_left (Nat.cast_le.mpr hk) _)
  have hsupport : (1/2+ε/2)*n ≤ (univ.image f).card := by
    have hsup : ((univ.image x).card : ℝ) ≤ (univ.image f).card + (A.card : ℝ) :=
      by exact_mod_cast support_left x A
    rw [hrow] at hsup
    have hb := mul_le_mul_of_nonneg_right (show β ≤ ε/2 from min_le_right ..) hn0.le
    linarith [Nat.cast_nonneg (α:=ℝ) R.card]
  have hF : (F.card : ℝ) ≤ α*n := by
    have hs : F.card ≤ M.card + R.card := (card_union_le ..).trans
      (Nat.add_le_add_right card_image_le _)
    have hb := mul_le_mul_of_nonneg_right (show β ≤ α from min_le_left ..) hn0.le
    exact le_trans (by exact_mod_cast hs : (F.card : ℝ) ≤ M.card + (R.card : ℝ))
      (hbudget.trans hb)
  obtain ⟨w,hw,hwr,hwc,hwz⟩ := hslack n f W F hsize hholes hsupport hF
  have hw' (i y) : if y ∈ W ∧ f i+y ∈ Fᶜ then 0 ≤ w i y ∧ w i y ≤ C/n else w i y = 0 := by
    have hi := hw i y
    split
    next hmem =>
      rw [if_pos hmem] at hi
      exact ⟨le_trans (by positivity) hi.1,hi.2⟩
    next hmem => rwa [if_neg hmem] at hi
  obtain ⟨U,y,hu,hy,hz,hs⟩ := hround n (by omega) f W Fᶜ w hw' hwr
    (fun a h' => (hwc a h').le) (fun z _ => hwz z)
  rw [div_mul_eq_mul_div] at hs
  obtain ⟨P,hP,hpr,hpc⟩ := complete_pool x Y R M (r*n)
    (by rw [Fintype.card_fin,hY]) h hm hcap U y hu hy hz hs
  exact matching_ordering x Y P hP hpr hpc

#print axioms many_holes
end Reserve

/- BalancedFlow.lean -/
/-!
A finite replacement for the infinite series of corrections in Section 4.
The flux along every fixed difference is zero. No order structure or choice
of generators in the finite abelian group is used.
-/

noncomputable section
namespace BalancedFlow
open Finset

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]

def starts (Y : Finset G) (a : G) := Y.filter fun t => t + a ∈ Y

private def center (Y : Finset G) (h : G → ℝ) (a : G) : ℝ :=
  (∑ t ∈ starts Y a, h t) / (starts Y a).card

omit [Fintype G] in
private lemma center_add (Y : Finset G) (f g : G → ℝ) (a : G) :
    center Y (f+g) a = center Y f a + center Y g a := by
  simp only [center, Pi.add_apply, sum_add_distrib, add_div]

omit [Fintype G] in
private lemma center_smul (Y : Finset G) (r : ℝ) (f : G → ℝ) (a : G) :
    center Y (r • f) a = r * center Y f a := by
  simp only [center, Pi.smul_apply, smul_eq_mul, ← mul_sum, mul_div_assoc]

omit [Fintype G] in
private lemma center_le {Y : Finset G} {f : G → ℝ} {D : ℝ}
    (hD : 0 ≤ D) (hf : ∀ x ∈ Y, |f x| ≤ D) (a : G) :
    |center Y f a| ≤ D := by
  unfold center
  by_cases hs : (starts Y a).card = 0
  · simpa [hs] using hD
  rw [abs_div, abs_of_nonneg (Nat.cast_nonneg (starts Y a).card : (0 : ℝ) ≤ _),
    div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs))]
  apply le_trans (abs_sum_le_sum_abs _ _)
  have h := sum_le_sum (s := starts Y a) (fun x hx => hf x (mem_filter.mp hx).1)
  rw [sum_const, nsmul_eq_mul, mul_comm] at h
  exact h

private def error (Y : Finset G) (h : G → ℝ) (x : G) : ℝ :=
  ((∑ y ∈ Y, center Y h (y-x)) - ∑ y ∈ Y, center Y h (x-y)) / Y.card

private def adjust (Y : Finset G) : (G → ℝ) →ₗ[ℝ] (G → ℝ) where
  toFun h x := h x - error Y h x
  map_add' f g := by
    funext x
    simp only [Pi.add_apply, error, center_add, sum_add_distrib]
    ring
  map_smul' r f := by
    funext x
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, error,
      center_smul, ← mul_sum]
    ring

omit [Fintype G] in
private lemma zero_error_sum (Y : Finset G) (h : G → ℝ) :
    ∑ x ∈ Y, error Y h x = 0 := by
  unfold error
  rw [← sum_div, sum_sub_distrib]
  conv => lhs; lhs; lhs; rw [sum_comm]
  simp

private lemma complement_formula (Y : Finset G) (f : G → ℝ) (x : G) :
    (∑ y ∈ Y, f (y-x)) - ∑ y ∈ Y, f (x-y) =
    (∑ y ∈ Yᶜ, f (x-y)) - ∑ y ∈ Yᶜ, f (y-x) := by
  have h₁ : ∑ y, f (y-x) = ∑ y, f y :=
    Equiv.sum_comp (Equiv.subRight x) f
  have h₂ : ∑ y, f (x-y) = ∑ y, f y :=
    Equiv.sum_comp (Equiv.subLeft x) f
  rw [← sum_add_sum_compl Y (fun y => f (y-x))] at h₁
  rw [← sum_add_sum_compl Y (fun y => f (x-y))] at h₂
  linarith

private lemma error_bound {Y : Finset G} {f : G → ℝ} {D : ℝ} (hY : 0 < Y.card)
    (hholes : 4 * Yᶜ.card ≤ Y.card)
    (hD : 0 ≤ D) (hf : ∀ x ∈ Y, |f x| ≤ D) (x : G) :
    |error Y f x| ≤ D/2 := by
  have h₀ : (0:ℝ) < Y.card := Nat.cast_pos.mpr hY
  have hc : 4 * (Yᶜ.card : ℝ) ≤ Y.card := by exact_mod_cast hholes
  have aux (g : G → G) : |∑ y ∈ Yᶜ, center Y f (g y)| ≤ (Yᶜ.card : ℝ) * D := by
    apply le_trans (abs_sum_le_sum_abs _ _)
    simpa only [sum_const, nsmul_eq_mul] using
      (sum_le_sum (s := Yᶜ) (fun y _ => center_le hD hf (g y)))
  rw [error, complement_formula, abs_div, abs_of_pos h₀, div_le_iff₀ h₀]
  exact (abs_sub _ _).trans (by
    linarith [aux (fun y => x-y), aux (fun y => y-x), mul_le_mul_of_nonneg_right hc hD])

private lemma adjust_bound [Nonempty G] {Y : Finset G} {f : G → ℝ} {D : ℝ}
    (hY : 0 < Y.card) (hholes : 4 * Yᶜ.card ≤ Y.card)
    (hf : ∀ x, |adjust Y f x| ≤ D) (x : G) : |f x| ≤ 2*D := by
  obtain ⟨m,_,hm⟩ := exists_max_image univ (fun z => |f z|) univ_nonempty
  have herr := error_bound hY hholes (abs_nonneg (f m))
    (fun y _ => hm y (mem_univ _)) m
  have hl : |f m| ≤ |adjust Y f m| + |error Y f m| := by
    change |f m| ≤ |f m - error Y f m| + |error Y f m|
    simpa using abs_add_le (f m - error Y f m) (error Y f m)
  exact (hm x (mem_univ x)).trans (by linarith [hf m])

private lemma solve {Y : Finset G} {g : G → ℝ} {D : ℝ}
    (hY : 0 < Y.card) (hholes : 4 * Yᶜ.card ≤ Y.card) (hD : 0 ≤ D)
    (hg : ∀ x ∈ Y, |g x| ≤ D) (hs : ∑ x ∈ Y, g x = 0) :
    ∃ f : G → ℝ, (∀ x, |f x| ≤ 2*D) ∧ (∑ x ∈ Y, f x = 0) ∧
      ∀ x ∈ Y, f x - error Y f x = g x := by
  let G₀ := fun x => if x ∈ Y then g x else 0
  have hG₀ (x) : |G₀ x| ≤ D := by
    unfold G₀
    split
    next h => exact hg x h
    next => simpa using hD
  have hin : Function.Injective (adjust Y) := by
    intro a b h
    have hz : adjust Y (a-b) = 0 := by rw [map_sub,h,sub_self]
    have he (x) : |adjust Y (a-b) x| ≤ 0 := by simp [hz]
    funext x
    have hh := adjust_bound hY hholes he x
    simpa [sub_eq_zero] using hh
  obtain ⟨f,hf⟩ := LinearMap.surjective_of_injective hin G₀
  have hres (x) (hx : x ∈ Y) : f x - error Y f x = g x :=
    (congrFun hf x).trans (if_pos hx)
  refine ⟨f,adjust_bound hY hholes (fun x => by rw [hf]; exact hG₀ x),?_,hres⟩
  have he := sum_congr (s₁ := Y) rfl hres
  rw [sum_sub_distrib, zero_error_sum, hs, sub_zero] at he
  exact he

/-- A signed flux with prescribed divergence and zero total along each
difference. Supremum control is uniform in the group and the data. -/
theorem balanced_flow {Y : Finset G} {g : G → ℝ} {D : ℝ}
    (hY : 0 < Y.card) (hholes : 4 * Yᶜ.card ≤ Y.card) (hD : 0 ≤ D)
    (hg : ∀ x ∈ Y, |g x| ≤ D) (hs : ∑ x ∈ Y, g x = 0) :
    ∃ P : G → G → ℝ,
      (∀ x ∈ Y, ∀ y ∈ Y, |P x y| ≤ 4*D / Y.card) ∧
      (∀ x ∈ Y, (∑ y ∈ Y, P x y) - (∑ y ∈ Y, P y x) = g x) ∧
      ∀ a : G, ∑ x ∈ starts Y a, P x (x+a) = 0 := by
  obtain ⟨f,hf,hf0,hres⟩ := solve hY hholes hD hg hs
  let P := fun x y => (f x - center Y f (y-x)) / (Y.card : ℝ)
  have hk : (0:ℝ) < Y.card := Nat.cast_pos.mpr hY
  refine ⟨P,?_,?_,?_⟩
  · intro x _ y _
    unfold P
    rw [abs_div, abs_of_pos hk]
    refine div_le_div_of_nonneg_right ((abs_sub _ _).trans ?_) hk.le
    have hc := center_le (Y := Y) (by positivity : 0 ≤ 2 * D)
      (fun z _ => hf z) (y-x)
    linarith [hf x]
  · intro x hx
    unfold P
    rw [← sum_div, ← sum_div, sum_sub_distrib, sum_sub_distrib, hf0, sum_const,
      nsmul_eq_mul, ← hres x hx, error]
    field_simp
    ring
  · intro a
    unfold P
    simp only [add_sub_cancel_left]
    rw [← sum_div, sum_sub_distrib, sum_const, nsmul_eq_mul]
    by_cases hz : (starts Y a).card = 0
    · simp [card_eq_zero.mp hz]
    have hp : (0:ℝ) < (starts Y a).card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz)
    rw [center, mul_div_cancel₀ _ hp.ne', sub_self, zero_div]

#print axioms balanced_flow


/-- Simultaneously legal intermediate outputs for two columns. -/
def links (A Z : Finset G) (d u v : G) :=
  Z.filter fun w => w+d ∈ Z ∧ w-u ∈ A ∧ w-v ∈ A

omit [AddCommGroup G] in
private lemma meet (U W : Finset G) :
    U.card + W.card ≤ Fintype.card G + (U ∩ W).card := by
  have := card_union_add_card_inter U W
  have := card_le_univ (U ∪ W)
  omega

/-- The link lower bound does not depend on the columns or displacement. -/
theorem links_count (A Z : Finset G) (d u v : G) :
    2*A.card + 2*Z.card ≤ 3*Fintype.card G + (links A Z d u v).card := by
  let U := A.image fun a => a+u
  let V := A.image fun a => a+v
  let W := Z.image fun z => z-d
  have hu : U.card = A.card :=
    card_image_of_injective _ (fun _ _ h => add_right_cancel h)
  have hv : V.card = A.card :=
    card_image_of_injective _ (fun _ _ h => add_right_cancel h)
  have hw : W.card = Z.card :=
    card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)
  have hsub : (U ∩ V) ∩ (Z ∩ W) ⊆ links A Z d u v := by
    intro w h
    obtain ⟨l,r⟩ := mem_inter.mp h
    obtain ⟨l₁,l₂⟩ := mem_inter.mp l
    obtain ⟨r₁,r₂⟩ := mem_inter.mp r
    obtain ⟨a, ha, ha'⟩ := mem_image.mp l₁
    obtain ⟨b, hb, hb'⟩ := mem_image.mp l₂
    obtain ⟨z, hz, hz'⟩ := mem_image.mp r₂
    exact mem_filter.mpr ⟨r₁,by rwa [← hz',sub_add_cancel],
      by rwa [← ha',add_sub_cancel_right],by rwa [← hb',add_sub_cancel_right]⟩
  have h₁ := meet U V
  have h₂ := meet Z W
  have h₃ := meet (U ∩ V) (Z ∩ W)
  have h₄ := card_le_card hsub
  omega

private def term (A Z : Finset G) (P : G → G → ℝ) (d u v w : G) : ℝ :=
  if w ∈ links A Z d u v then
    (P u (u+d) - P v (v+d)) / (links A Z d u v).card else 0

private def net (A Y Z : Finset G) (P : G → G → ℝ) (d u w : G) : ℝ :=
  if u ∈ starts Y d then (∑ v ∈ starts Y d, term A Z P d u v w) / (starts Y d).card else 0

omit [Fintype G] in
private lemma term_skew (A Z : Finset G) (P : G → G → ℝ) (d u v w : G) :
    term A Z P d u v w = -term A Z P d v u w := by
  have h : links A Z d u v = links A Z d v u := by
    ext x
    simp [links, and_left_comm, and_assoc, and_comm]
  unfold term
  rw [h]
  split
  · ring
  · rw [neg_zero]

private lemma net_zero (A Y Z : Finset G) (P : G → G → ℝ) (d w : G) :
    ∑ u, net A Y Z P d u w = 0 := by
  unfold net
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, ← sum_div]
  suffices h : (∑ u ∈ starts Y d, ∑ v ∈ starts Y d, term A Z P d u v w) = 0 by
    rw [h, zero_div]
  have hneg :
      (∑ u ∈ starts Y d, ∑ v ∈ starts Y d, term A Z P d u v w) =
        -∑ u ∈ starts Y d, ∑ v ∈ starts Y d, term A Z P d u v w := by
    conv => rhs; arg 1; rw [sum_comm]
    simp only [← sum_neg_distrib]
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => term_skew A Z P d u v w
  linarith

private lemma net_sum {A Y Z : Finset G} {P : G → G → ℝ}
    (hl : ∀ d u v, 0 < (links A Z d u v).card)
    (hp : ∀ d, ∑ v ∈ starts Y d, P v (v+d) = 0) (d u : G) :
    ∑ w, net A Y Z P d u w = if u ∈ starts Y d then P u (u+d) else 0 := by
  have hterm (v) : ∑ w, term A Z P d u v w = P u (u+d) - P v (v+d) := by
    unfold term
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul,
      mul_div_cancel₀ _ (Nat.cast_pos.mpr (hl d u v) : (0:ℝ) < _).ne']
  by_cases hu : u ∈ starts Y d
  · have hq := (Nat.cast_pos.mpr (card_pos.mpr ⟨u,hu⟩) : (0:ℝ) < _)
    simp only [net, hu, if_true]
    rw [← sum_div, sum_comm]
    simp_rw [hterm]
    rw [sum_sub_distrib, hp, sub_zero, sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hq.ne']
  · simp [net, hu]

omit [Fintype G] in
private lemma net_bound {A Y Z : Finset G} {P : G → G → ℝ} {M C : ℝ}
    (hm : 0 < M) (hC : 0 ≤ C)
    (hl : ∀ d u v, M ≤ (links A Z d u v).card)
    (hp : ∀ x ∈ Y, ∀ y ∈ Y, |P x y| ≤ C) (d u w : G) :
    |net A Y Z P d u w| ≤ 2*C/M := by
  by_cases hu : u ∈ starts Y d
  · have hq := (Nat.cast_pos.mpr (card_pos.mpr ⟨u,hu⟩) : (0:ℝ) < _)
    have hterm (v) (hv : v ∈ starts Y d) : |term A Z P d u v w| ≤ 2*C/M := by
      unfold term
      split
      next =>
        have h₁ := hp u (mem_filter.mp hu).1 _ (mem_filter.mp hu).2
        have h₂ := hp v (mem_filter.mp hv).1 _ (mem_filter.mp hv).2
        rw [abs_div, abs_of_pos (hm.trans_le (hl d u v))]
        exact div_le_div₀ (by positivity) ((abs_sub _ _).trans (by linarith)) hm
          (hl d u v)
      next => rw [abs_zero]; positivity
    rw [net, if_pos hu, abs_div, abs_of_pos hq, div_le_iff₀ hq]
    apply le_trans (abs_sum_le_sum_abs _ _)
    have h := sum_le_sum hterm
    rw [sum_const, nsmul_eq_mul, mul_comm] at h
    exact h
  · rw [net, if_neg hu, abs_zero]; positivity

omit [Fintype G] in
private lemma net_support {A Y Z : Finset G} {P : G → G → ℝ} {d u w : G}
    (h : net A Y Z P d u w ≠ 0) :
    u ∈ Y ∧ u+d ∈ Y ∧ w ∈ Z ∧ w+d ∈ Z ∧ w-u ∈ A := by
  by_cases hu : u ∈ starts Y d
  · obtain ⟨hy,hy'⟩ := mem_filter.mp hu
    refine ⟨hy,hy',?_⟩
    by_contra hn
    have hz (v) : term A Z P d u v w = 0 := by
      apply if_neg
      intro hlink
      obtain ⟨h₁,h₂,h₃,_⟩ := mem_filter.mp hlink
      exact hn ⟨h₁,h₂,h₃⟩
    simp [net, hz] at h
  · simp [net, hu] at h

#print axioms links_count

private def correction (A Y Z : Finset G) (P : G → G → ℝ) (y z : G) : ℝ :=
  ∑ d, (net A Y Z P d y z - net A Y Z P d (y-d) (z-d))

private lemma correction_outputs (A Y Z : Finset G) (P : G → G → ℝ) (z : G) :
    ∑ y, correction A Y Z P y z = 0 := by
  unfold correction
  rw [sum_comm]
  refine sum_eq_zero fun d _ => ?_
  rw [sum_sub_distrib, net_zero]
  have he : ∑ y, net A Y Z P d (y-d) (z-d) = ∑ u, net A Y Z P d u (z-d) :=
    Equiv.sum_comp (Equiv.subRight d) (fun u => net A Y Z P d u (z-d))
  rw [he, net_zero, sub_zero]

private lemma correction_shifts (A Y Z : Finset G) (P : G → G → ℝ) (a : G) :
    ∑ y, correction A Y Z P y (a+y) = 0 := by
  unfold correction
  rw [sum_comm]
  refine sum_eq_zero fun d _ => ?_
  rw [sum_sub_distrib]
  have he : ∑ y, net A Y Z P d (y-d) (a+(y-d)) = ∑ u, net A Y Z P d u (a+u) :=
    Equiv.sum_comp (Equiv.subRight d) (fun u => net A Y Z P d u (a+u))
  simp only [← add_sub_assoc] at he
  rw [he, sub_self]

private lemma correction_columns {A Y Z : Finset G} {P : G → G → ℝ}
    (hl : ∀ d u v, 0 < (links A Z d u v).card)
    (hp : ∀ d, ∑ v ∈ starts Y d, P v (v+d) = 0)
    (y : G) (hy : y ∈ Y) :
    ∑ z, correction A Y Z P y z = (∑ v ∈ Y, P y v) - ∑ v ∈ Y, P v y := by
  have hin (d : G) :
      ∑ z, net A Y Z P d (y-d) (z-d) = if y-d ∈ Y then P (y-d) y else 0 := by
    have he : ∑ z, net A Y Z P d (y-d) (z-d) = ∑ w, net A Y Z P d (y-d) w :=
      Equiv.sum_comp (Equiv.subRight d) (net A Y Z P d (y-d))
    rw [he, net_sum hl hp]
    simp [starts,hy]
  have hout (d : G) : ∑ z, net A Y Z P d y z = if y+d ∈ Y then P y (y+d) else 0 := by
    rw [net_sum hl hp]
    simp [starts,hy]
  have h₁ : (∑ d, if y+d ∈ Y then P y (y+d) else 0) = ∑ v ∈ Y, P y v := by
    have he : (∑ d, if y+d ∈ Y then P y (y+d) else 0) =
        ∑ v, if v ∈ Y then P y v else 0 :=
      Equiv.sum_comp (Equiv.addLeft y) (fun v => if v ∈ Y then P y v else 0)
    rw [he, ← sum_filter, filter_mem_eq_inter, univ_inter]
  have h₂ : (∑ d, if y-d ∈ Y then P (y-d) y else 0) = ∑ v ∈ Y, P v y := by
    have he : (∑ d, if y-d ∈ Y then P (y-d) y else 0) =
        ∑ v, if v ∈ Y then P v y else 0 :=
      Equiv.sum_comp (Equiv.subLeft y) (fun v => if v ∈ Y then P v y else 0)
    rw [he, ← sum_filter, filter_mem_eq_inter, univ_inter]
  unfold correction
  rw [sum_comm]
  simp_rw [sum_sub_distrib, hout, hin, h₁,h₂]

private lemma correction_support {A Y Z : Finset G} {P : G → G → ℝ} {y z : G}
    (h : correction A Y Z P y z ≠ 0) : y ∈ Y ∧ z ∈ Z ∧ z-y ∈ A := by
  by_contra hn
  apply h
  apply sum_eq_zero
  intro d _
  have h₁ : net A Y Z P d y z = 0 := by
    by_contra he
    obtain ⟨h₁,_,h₂,_,h₃⟩ := net_support he
    exact hn ⟨h₁,h₂,h₃⟩
  have h₂ : net A Y Z P d (y-d) (z-d) = 0 := by
    by_contra he
    obtain ⟨_,h₁,_,h₂,h₃⟩ := net_support he
    rw [sub_add_cancel] at h₁ h₂
    rw [sub_sub_sub_cancel_right] at h₃
    exact hn ⟨h₁,h₂,h₃⟩
  rw [h₁,h₂,sub_zero]

/-- Signed correction in (column,output) coordinates. The difference z-y
identifies a representative row. Output sums and all row sums are unchanged.
The size bound is 16 |G| D / (|Y| M), where M is the link lower bound. -/
theorem signed_transfer {A Y Z : Finset G} {g : G → ℝ} {D M : ℝ}
    (hY : 0 < Y.card) (hholes : 4 * Yᶜ.card ≤ Y.card)
    (hD : 0 ≤ D) (hm : 0 < M)
    (hdense : 3 * (Fintype.card G : ℝ) + M ≤ 2*A.card + 2*Z.card)
    (hg : ∀ x ∈ Y, |g x| ≤ D) (hs : ∑ x ∈ Y, g x = 0) :
    ∃ B : G → G → ℝ,
      (∀ y z, B y z ≠ 0 → y ∈ Y ∧ z ∈ Z ∧ z-y ∈ A) ∧
      (∀ z, ∑ y, B y z = 0) ∧
      (∀ a, ∑ y, B y (a+y) = 0) ∧
      (∀ y ∈ Y, ∑ z, B y z = g y) ∧
      ∀ y z, |B y z| ≤ 16 * Fintype.card G * D / (Y.card * M) := by
  obtain ⟨P,hb,hdiv,hbal⟩ := balanced_flow hY hholes hD hg hs
  have hl (d u v) : M ≤ (links A Z d u v).card := by
    have hh : 2*(A.card : ℝ) + 2*Z.card ≤
        3*Fintype.card G + (links A Z d u v).card := by exact_mod_cast links_count A Z d u v
    linarith
  have hl' (d u v) : 0 < (links A Z d u v).card :=
    Nat.cast_pos.mp (hm.trans_le (hl d u v))
  refine ⟨correction A Y Z P, fun _ _ => correction_support, correction_outputs A Y Z P,
    correction_shifts A Y Z P, ?_, ?_⟩
  · intro y hy
    rw [correction_columns hl' hbal y hy, hdiv y hy]
  · intro y z
    have hk : (0:ℝ) < Y.card := Nat.cast_pos.mpr hY
    let C := 4 * D / (Y.card : ℝ)
    have hn := net_bound hm (show 0 ≤ C by unfold C; positivity) hl hb
    have hh (d : G) (_ : d ∈ (univ : Finset G)) :
        |net A Y Z P d y z - net A Y Z P d (y-d) (z-d)| ≤ 4*C/M := by
      apply le_trans (abs_sub _ _)
      exact (add_le_add (hn d y z) (hn d (y-d) (z-d))).trans_eq (by ring)
    apply le_trans (abs_sum_le_sum_abs _ _)
    apply le_trans (sum_le_sum hh)
    rw [sum_const, card_univ, nsmul_eq_mul]
    unfold C
    apply le_of_eq
    ring

#print axioms signed_transfer


/-! Aggregated weights. The entry (y,z) contains all the mass for shift
z-y at column y. We work in units of 1/K until the final conversion. -/

private def col (W : G → G → ℝ) (y : G) := ∑ z, W y z
private def row (W : G → G → ℝ) (a : G) := ∑ y, W y (a+y)
private def tr (W : G → G → ℝ) (z y : G) := W y z
private def rev (m : G → ℝ) (a : G) := m (-a)
private def supp (m : G → ℝ) : Finset G := univ.filter (fun a => 0 < m a)
private def base (m : G → ℝ) (Y Z : Finset G) (y z : G) : ℝ :=
  if y ∈ Y ∧ z ∈ Z then m (z-y) else 0

private structure Data (Y Z : Finset G) (m : G → ℝ) (K s M : ℝ) : Prop where
  sizeY : (Y.card : ℝ) = K
  sizeZ : (Z.card : ℝ) = K
  total : (Fintype.card G : ℝ) = K+s
  kpos : 0 < K
  spos : 0 ≤ s
  mpos : 0 < M
  few : 16*s ≤ K
  margin : 2048*s ≤ M
  dense : 3 * (Fintype.card G : ℝ) + M ≤ 2*(supp m).card + 2*K
  nn : ∀ a, 0 ≤ m a
  unit : ∀ a, m a ≠ 0 → 1 ≤ m a
  mass : ∑ a, m a = K

variable {Y Z : Finset G} {m : G → ℝ} {K s M : ℝ}

omit [DecidableEq G] in
private lemma row_tr (W : G → G → ℝ) (a : G) : row (tr W) a = row W (-a) := by
  have hh : (∑ y, W (a+y) (-a+(a+y))) = ∑ u, W u (-a+u) :=
    Equiv.sum_comp (Equiv.addLeft a) (fun u => W u (-a+u))
  simpa [row,tr] using hh

omit [DecidableEq G] [Fintype G] in
private lemma rev_rev (m : G → ℝ) : rev (rev m) = m := by funext a; simp [rev]

omit [Fintype G] in
private lemma base_rev (m : G → ℝ) (Y Z : Finset G) : base (rev m) Z Y = tr (base m Y Z) := by
  funext z y
  simp [base, rev, tr, and_comm]

private lemma Data.flip (h : Data Y Z m K s M) : Data Z Y (rev m) K s M := by
  have hs : supp (rev m) = (supp m).image Neg.neg := by
    ext a
    constructor
    · intro ha
      exact mem_image.mpr ⟨-a, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2⟩, neg_neg _⟩
    · intro ha
      obtain ⟨b, hb, rfl⟩ := mem_image.mp ha
      exact mem_filter.mpr ⟨mem_univ _, by simpa [rev] using (mem_filter.mp hb).2⟩
  refine ⟨h.sizeZ,h.sizeY,h.total,h.kpos,h.spos,h.mpos,h.few,h.margin,?_,
    fun a => h.nn (-a), fun a => h.unit (-a),?_⟩
  · rw [hs, card_image_of_injective _ neg_injective]
    exact h.dense
  · exact (Equiv.sum_comp (Equiv.neg G) m).trans h.mass

omit [AddCommGroup G] in
private lemma Data.holes (h : Data Y Z m K s M) :
    (Yᶜ.card : ℝ) = s ∧ (Zᶜ.card : ℝ) = s := by
  constructor
  · rw [card_compl, Nat.cast_sub (card_le_univ _), h.total,h.sizeY]; ring
  · rw [card_compl, Nat.cast_sub (card_le_univ _), h.total,h.sizeZ]; ring

private lemma base_row (h : Data Y Z m K s M) (a : G) :
    (K-s) * m a ≤ row (base m Y Z) a ∧ row (base m Y Z) a ≤ K * m a := by
  let T := Y.filter fun y => a+y ∈ Z
  have he : row (base m Y Z) a = (T.card : ℝ) * m a := by
    unfold row base
    simp only [add_sub_cancel_right]
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hu : (univ.filter fun y => y ∈ Y ∧ a+y ∈ Z) = T := by ext; simp [T]
    rw [hu]
  have ht : (T.card : ℝ) ≤ K := by
    rw [← h.sizeY]
    exact Nat.cast_le.mpr (card_filter_le ..)
  let B := Z.image fun z => z-a
  have hb : B.card = Z.card := card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)
  have hu : Y ∩ B ⊆ T := by
    intro y hy
    obtain ⟨hy',hyb⟩ := mem_inter.mp hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hyb
    exact mem_filter.mpr ⟨hy',by rwa [add_sub_cancel]⟩
  have hc : Y.card + Z.card ≤ Fintype.card G + T.card := by
    have := meet Y B
    have := card_le_card hu
    omega
  have hr : (Y.card : ℝ) + Z.card ≤ (Fintype.card G : ℝ) + T.card := by exact_mod_cast hc
  rw [he]
  exact ⟨mul_le_mul_of_nonneg_right (by linarith [h.sizeY,h.sizeZ,h.total]) (h.nn _),
    mul_le_mul_of_nonneg_right ht (h.nn _)⟩

omit [DecidableEq G] in
private lemma total_weight (W : G → G → ℝ) : ∑ a, row W a = ∑ y, col W y := by
  unfold row col
  rw [sum_comm]
  exact sum_congr rfl fun y _ => Equiv.sum_comp (Equiv.addRight y) (W y)

omit [DecidableEq G] in
private lemma sum_restrict (W : G → G → ℝ) (Y : Finset G)
    (hout : ∀ y z, W y z ≠ 0 → y ∈ Y) :
    ∑ y ∈ Y, col W y = ∑ a, row W a := by
  rw [total_weight]
  exact sum_subset (subset_univ _) fun y _ hy => sum_eq_zero fun z _ =>
    by_contra fun h => hy (hout y z h)

private def deficit (m : G → ℝ) (Y Z : Finset G) (y : G) :=
  if y ∈ Y then K - col (base m Y Z) y else 0

private lemma base_cols (h : Data Y Z m K s M) (y : G) :
    0 ≤ col (base m Y Z) y ∧ col (base m Y Z) y ≤ K := by
  unfold col base
  constructor
  · exact sum_nonneg fun z _ => by split; exact h.nn _; exact le_rfl
  · have hh : ∑ z, m (z-y) = K := (Equiv.sum_comp (Equiv.subRight y) m).trans h.mass
    apply le_trans _ hh.le
    exact sum_le_sum fun z _ => by split; exact le_rfl; exact h.nn _

private lemma deficit_bounds (h : Data Y Z m K s M) :
    (∀ y, 0 ≤ deficit (K := K) m Y Z y ∧ deficit (K := K) m Y Z y ≤ K) ∧
    (∑ y, deficit (K := K) m Y Z y) ≤ K*s := by
  constructor
  · intro y
    unfold deficit
    split
    next => exact ⟨sub_nonneg.mpr (base_cols h y).2, sub_le_self _ (base_cols h y).1⟩
    next => exact ⟨le_rfl,h.kpos.le⟩
  · unfold deficit
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_sub_distrib,
      sum_const, nsmul_eq_mul, h.sizeY, sum_restrict]
    · have hh := sum_le_sum (s := univ) fun a _ => (base_row h a).1
      rw [← mul_sum, h.mass] at hh
      linarith
    · intro y z hne
      by_contra hy
      simp [base,hy] at hne

private def nbr (m : G → ℝ) (Z : Finset G) (y : G) :=
  Z.filter fun z => 0 < m (z-y)

private lemma nbr_size (h : Data Y Z m K s M) (y : G) :
    K/2 ≤ ((nbr m Z y).card : ℝ) := by
  let T := (supp m).image fun a => a+y
  have ht : T.card = (supp m).card := card_image_of_injective _ (fun _ _ h => add_right_cancel h)
  have hu : Z ∩ T ⊆ nbr m Z y := by
    intro z hz
    obtain ⟨hz', hzt⟩ := mem_inter.mp hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hzt
    exact mem_filter.mpr ⟨hz',by rw [add_sub_cancel_right]; exact (mem_filter.mp ha).2⟩
  have hc : Z.card + (supp m).card ≤ Fintype.card G + (nbr m Z y).card := by
    have := card_le_card hu
    have := meet Z T
    omega
  have hr : (Z.card : ℝ) + (supp m).card ≤ (Fintype.card G : ℝ) + (nbr m Z y).card := by
    exact_mod_cast hc
  linarith [h.sizeZ,h.total,h.dense,h.spos,h.mpos]

private def boost (m : G → ℝ) (Y Z : Finset G) (K : ℝ) (y z : G) : ℝ :=
  if z ∈ nbr m Z y then deficit (K := K) m Y Z y / (nbr m Z y).card else 0

private lemma boost_point (h : Data Y Z m K s M) (y z : G) :
    0 ≤ boost m Y Z K y z ∧
    K * boost m Y Z K y z ≤ 2 * deficit (K := K) m Y Z y ∧
    (boost m Y Z K y z ≠ 0 → y ∈ Y ∧ z ∈ Z ∧ 0 < m (z-y)) := by
  have hd := (deficit_bounds h).1 y
  have hb := nbr_size h y
  have hk : 0 < ((nbr m Z y).card : ℝ) := by linarith [h.kpos]
  unfold boost
  split
  next hz =>
    refine ⟨div_nonneg hd.1 hk.le,?_,?_⟩
    · rw [← mul_div_assoc, div_le_iff₀ hk]
      nlinarith [mul_le_mul_of_nonneg_right hb hd.1]
    · intro hn
      have hy : y ∈ Y := by
        by_contra hy
        simp [deficit,hy] at hn
      exact ⟨hy,mem_filter.mp hz⟩
  next => exact ⟨le_rfl, by linarith [hd.1],fun hn => (hn rfl).elim⟩

private lemma boost_target (h : Data Y Z m K s M) (y : G) (hy : y ∈ Y) :
    col (base m Y Z) y + col (boost m Y Z K) y = K := by
  have hk : 0 < ((nbr m Z y).card : ℝ) := by linarith [h.kpos,nbr_size h y]
  unfold col boost
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul,
    mul_div_cancel₀ _ hk.ne', deficit, if_pos hy]
  unfold col
  ring

private lemma boost_sum (h : Data Y Z m K s M) (f : G → G) :
    0 ≤ ∑ y, boost m Y Z K y (f y) ∧ (∑ y, boost m Y Z K y (f y)) ≤ 2*s := by
  refine ⟨sum_nonneg fun y _ => (boost_point h y _).1,?_⟩
  apply le_of_mul_le_mul_left _ h.kpos
  rw [mul_sum]
  refine (sum_le_sum fun y _ => (boost_point h y (f y)).2.1).trans ?_
  rw [← mul_sum]
  linarith [(deficit_bounds h).2]

private def pre (m : G → ℝ) (Y Z : Finset G) (K : ℝ) (y z : G) : ℝ :=
  base m Y Z y z + boost m Y Z K y z + boost (rev m) Z Y K z y

private lemma pre_tr : tr (pre m Y Z K) = pre (rev m) Z Y K := by
  funext z y
  unfold tr pre
  rw [rev_rev, base_rev]
  unfold tr
  ring

private lemma pre_col (h : Data Y Z m K s M) (y : G) (hy : y ∈ Y) :
    K ≤ col (pre m Y Z K) y ∧ col (pre m Y Z K) y ≤ K+2*s := by
  have ht := boost_target h y hy
  have hb := boost_sum h.flip (fun _ => y)
  unfold col pre
  rw [sum_add_distrib, sum_add_distrib]
  unfold col at ht
  rw [ht]
  constructor <;> linarith [hb.1,hb.2]

private lemma boost_le (h : Data Y Z m K s M) (y z : G) :
    0 ≤ boost m Y Z K y z ∧ boost m Y Z K y z ≤ 2 * base m Y Z y z := by
  obtain ⟨hn,hu,hp⟩ := boost_point h y z
  refine ⟨hn,?_⟩
  by_cases hz : boost m Y Z K y z = 0
  · rw [hz,base]
    split
    next => have := h.nn (z-y); linarith
    next => norm_num
  obtain ⟨hy,hz',hm⟩ := hp hz
  rw [base, if_pos ⟨hy,hz'⟩]
  have hh : boost m Y Z K y z ≤ 2 := by
    apply le_of_mul_le_mul_left _ h.kpos
    linarith [((deficit_bounds h).1 y).2]
  linarith [h.unit _ hm.ne']

private lemma pre_cell (h : Data Y Z m K s M) (y z : G) :
    0 ≤ base m Y Z y z ∧ base m Y Z y z ≤ pre m Y Z K y z ∧
    pre m Y Z K y z ≤ 5 * base m Y Z y z := by
  obtain ⟨h₁,h₂⟩ := boost_le h y z
  obtain ⟨h₃,h₄⟩ := boost_le h.flip z y
  rw [base_rev] at h₄
  unfold tr at h₄
  unfold pre
  exact ⟨by linarith,by linarith,by linarith⟩

private lemma pre_row (h : Data Y Z m K s M) (a : G) :
    (K-s)*m a ≤ row (pre m Y Z K) a ∧ row (pre m Y Z K) a ≤ K*m a + 4*s := by
  have hb := base_row h a
  have h₁ := boost_sum h (fun y => a+y)
  have h₂ := boost_sum h.flip (fun y => -a+y)
  have he : row (pre m Y Z K) a = row (base m Y Z) a +
      row (boost m Y Z K) a + row (boost (rev m) Z Y K) (-a) := by
    rw [← row_tr]
    unfold row pre tr
    rw [sum_add_distrib, sum_add_distrib]
  rw [he]
  change 0 ≤ row (boost m Y Z K) a ∧ row (boost m Y Z K) a ≤ _ at h₁
  change 0 ≤ row (boost (rev m) Z Y K) (-a) ∧ row (boost (rev m) Z Y K) (-a) ≤ _ at h₂
  constructor <;> linarith [hb.1,hb.2,h₁.1,h₁.2,h₂.1,h₂.2]

private def normed (m : G → ℝ) (Y Z : Finset G) (K : ℝ) (y z : G) : ℝ :=
  pre m Y Z K y z * (K * m (z-y) / row (pre m Y Z K) (z-y))

private lemma normed_tr : tr (normed m Y Z K) = normed (rev m) Z Y K := by
  funext z y
  change normed m Y Z K y z = normed (rev m) Z Y K z y
  unfold normed
  rw [← pre_tr, row_tr, neg_sub]
  change _ = pre m Y Z K y z * (K * m (-(y-z)) / _)
  rw [neg_sub]

private lemma normed_row (h : Data Y Z m K s M) (a : G) :
    row (normed m Y Z K) a = K * m a := by
  unfold row normed
  simp only [add_sub_cancel_right]
  rw [← sum_mul]
  change row (pre m Y Z K) a * (K * m a / row (pre m Y Z K) a) = K * m a
  by_cases ha : m a = 0
  · simp [ha]
  · have hh : 0 < row (pre m Y Z K) a :=
      lt_of_lt_of_le (mul_pos (by linarith [h.few,h.kpos] : 0 < K-s)
        (lt_of_le_of_ne (h.nn a) (Ne.symm ha))) (pre_row h a).1
    exact mul_div_cancel₀ _ hh.ne'

private lemma normed_ratio (h : Data Y Z m K s M) (y z : G) :
    (K-4*s)*pre m Y Z K y z ≤ K*normed m Y Z K y z ∧
    K*normed m Y Z K y z ≤ (K+2*s)*pre m Y Z K y z := by
  obtain ⟨hb,h₁,h₂⟩ := pre_cell h y z
  have hn := hb.trans h₁
  by_cases ha : m (z-y) = 0
  · have hz : base m Y Z y z = 0 := by simp [base,ha]
    have he : pre m Y Z K y z = 0 := by linarith
    simp [normed, he]
  have hm := h.unit _ ha
  have hm0 : 0 < m (z-y) := by linarith
  obtain ⟨hl,hu⟩ := pre_row h (z-y)
  have hr : 0 < row (pre m Y Z K) (z-y) :=
    lt_of_lt_of_le (mul_pos (by linarith [h.few,h.kpos] : 0 < K-s) hm0) hl
  have hu' : row (pre m Y Z K) (z-y) ≤ (K+4*s) * m (z-y) := by
    linarith [mul_le_mul_of_nonneg_left hm h.spos]
  have hleft : K-4*s ≤ K * (K * m (z-y) / row (pre m Y Z K) (z-y)) := by
    rw [← mul_div_assoc, le_div_iff₀ hr]
    linarith [mul_le_mul_of_nonneg_left hu' (show 0 ≤ K-4*s by linarith [h.few,h.kpos]),
      mul_nonneg (sq_nonneg s) hm0.le]
  have hright : K * (K * m (z-y) / row (pre m Y Z K) (z-y)) ≤ K+2*s := by
    rw [← mul_div_assoc, div_le_iff₀ hr]
    have hh : K^2 ≤ (K+2*s)*(K-s) := by
      linarith [mul_le_mul_of_nonneg_right h.few h.spos, sq_nonneg s]
    linarith [mul_le_mul_of_nonneg_right hh hm0.le,
      mul_le_mul_of_nonneg_left hl (show 0 ≤ K+2*s by linarith [h.kpos,h.spos])]
  unfold normed
  constructor
  · linarith [mul_le_mul_of_nonneg_right hleft hn]
  · linarith [mul_le_mul_of_nonneg_right hright hn]

private lemma normed_cell (h : Data Y Z m K s M) (y z : G) :
    base m Y Z y z / 2 ≤ normed m Y Z K y z ∧
    normed m Y Z K y z ≤ 10 * base m Y Z y z := by
  obtain ⟨hb,h₁,h₂⟩ := pre_cell h y z
  have hn := hb.trans h₁
  obtain ⟨hl,hu⟩ := normed_ratio h y z
  constructor
  · apply le_of_mul_le_mul_left _ h.kpos
    linarith [mul_le_mul_of_nonneg_left h₁ h.kpos.le,
      mul_le_mul_of_nonneg_right h.few hn, mul_nonneg h.spos hn]
  · apply le_of_mul_le_mul_left _ h.kpos
    linarith [mul_le_mul_of_nonneg_left h₂ h.kpos.le,
      mul_le_mul_of_nonneg_right h.few hn, mul_nonneg h.spos hn]

private lemma normed_col (h : Data Y Z m K s M) (y : G) (hy : y ∈ Y) :
    |K - col (normed m Y Z K) y| ≤ 8*s := by
  obtain ⟨hl,hu⟩ := pre_col h y hy
  have lo := sum_le_sum (s := univ) fun z _ => (normed_ratio h y z).1
  have up := sum_le_sum (s := univ) fun z _ => (normed_ratio h y z).2
  rw [← mul_sum,← mul_sum] at lo up
  change (K-4*s) * col (pre m Y Z K) y ≤ K * col (normed m Y Z K) y at lo
  change K * col (normed m Y Z K) y ≤ (K+2*s) * col (pre m Y Z K) y at up
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_left _ h.kpos
  · linarith [mul_le_mul_of_nonneg_left hu (by linarith [h.kpos,h.spos] : 0 ≤ K+2*s),
      mul_le_mul_of_nonneg_right h.few h.spos, mul_nonneg h.kpos.le h.spos]
  · linarith [mul_le_mul_of_nonneg_left hl (by linarith [h.kpos,h.few] : 0 ≤ K-4*s),
      mul_nonneg h.kpos.le h.spos]

private lemma one_correction (h : Data Y Z m K s M) :
    ∃ B : G → G → ℝ, (∀ y z, |B y z| ≤ base m Y Z y z / 8) ∧
       (∀ y ∈ Y, col B y = K - col (normed m Y Z K) y) ∧
       (∀ z, col (tr B) z = 0) ∧ (∀ a, row B a = 0) := by
  have hY : 0 < Y.card := Nat.cast_pos.mp (h.sizeY.symm ▸ h.kpos : (0:ℝ) < Y.card)
  have hholes : 4*Yᶜ.card ≤ Y.card := by
    have hh : 4*(Yᶜ.card : ℝ) ≤ Y.card := by linarith [h.holes.1,h.few,h.sizeY,h.spos]
    exact_mod_cast hh
  have hsum : ∑ y ∈ Y, (K - col (normed m Y Z K) y) = 0 := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, h.sizeY, sum_restrict]
    · simp_rw [normed_row h]
      rw [← mul_sum, h.mass, sub_self]
    · intro y z hn
      by_contra hy
      obtain ⟨hl,hu⟩ := normed_cell h y z
      have hz : base m Y Z y z = 0 := by simp [base,hy]
      exact hn (by linarith)
  have hd : 3 * (Fintype.card G : ℝ) + M ≤ 2*(supp m).card + 2*Z.card := by
    rw [h.sizeZ]; exact h.dense
  obtain ⟨B,hsupp,hout,hr,hcol,hb⟩ := signed_transfer hY hholes
    (show 0 ≤ 8*s by linarith [h.spos]) h.mpos hd (normed_col h) hsum
  refine ⟨B,?_,hcol,hout,hr⟩
  intro y z
  by_cases hz : B y z = 0
  · rw [hz, abs_zero]; exact div_nonneg (pre_cell h y z).1 (by norm_num)
  obtain ⟨hy,hz',hm⟩ := hsupp y z hz
  have hm' := h.unit (z-y) (mem_filter.mp hm).2.ne'
  rw [base, if_pos ⟨hy,hz'⟩]
  refine (hb y z).trans ?_
  rw [h.sizeY]
  refine le_trans ?_ (div_le_div_of_nonneg_right hm' (by norm_num : (0:ℝ) ≤ 8))
  rw [div_le_div_iff₀ (mul_pos h.kpos h.mpos) (by norm_num), h.total]
  linarith [mul_le_mul_of_nonneg_left h.margin h.kpos.le,
    mul_le_mul_of_nonneg_right h.few h.spos, mul_nonneg h.kpos.le h.spos]

private lemma aggregate (h : Data Y Z m K s M) :
    ∃ W : G → G → ℝ,
      (∀ y z, base m Y Z y z / 4 ≤ W y z ∧ W y z ≤ 11 * base m Y Z y z) ∧
      (∀ y ∈ Y, col W y = K) ∧ (∀ z ∈ Z, col (tr W) z = K) ∧
      ∀ a, row W a = K*m a := by
  obtain ⟨B,hB,hBy,hBz,hBa⟩ := one_correction h
  obtain ⟨C,hC,hCz,hCy,hCa⟩ := one_correction h.flip
  rw [base_rev] at hC
  rw [← normed_tr] at hCz
  let W := fun y z => normed m Y Z K y z + B y z + C z y
  refine ⟨W,?_,?_,?_,?_⟩
  · intro y z
    obtain ⟨hl,hu⟩ := normed_cell h y z
    have hb := abs_le.mp (hB y z)
    have hc := abs_le.mp (hC z y)
    unfold tr at hc
    unfold W
    constructor <;> linarith [hb.1,hb.2,hc.1,hc.2,(pre_cell h y z).1]
  · intro y hy
    have hh : col W y = col (normed m Y Z K) y + col B y + col (tr C) y := by
      unfold col W tr
      rw [sum_add_distrib, sum_add_distrib]
    rw [hh, hBy y hy, hCy]
    ring
  · intro z hz
    have hh : col (tr W) z = col (tr (normed m Y Z K)) z + col (tr B) z + col C z := by
      unfold col tr W
      rw [sum_add_distrib, sum_add_distrib]
    rw [hh, hCz z hz, hBz]
    ring
  · intro a
    have hh : row W a = row (normed m Y Z K) a + row B a + row (tr C) a := by
      unfold row W tr
      rw [sum_add_distrib, sum_add_distrib]
    rw [hh, normed_row h, hBa, row_tr, hCa, add_zero, add_zero]

variable {I : Type} [Fintype I]

private def mult (x : I → G) (a : G) : ℝ := (univ.filter fun i => x i = a).card

omit [AddCommGroup G] [Fintype G] in
private lemma mult_pos (x : I → G) (i : I) : 0 < mult x (x i) :=
  Nat.cast_pos.mpr (card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩)

omit [AddCommGroup G] in
private lemma mult_supp (x : I → G) : supp (mult x) = univ.image x := by
  ext a
  rw [supp,mem_filter,mult,Nat.cast_pos,card_pos,mem_image]
  simp only [mem_univ,true_and,Finset.Nonempty,mem_filter]

omit [AddCommGroup G] in
private lemma mult_sum (x : I → G) : ∑ a, mult x a = (Fintype.card I : ℝ) := by
  have h := card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := x)
    (fun _ _ => mem_univ _)
  unfold mult
  rw [← Nat.cast_sum,← h,card_univ]

omit [AddCommGroup G] in
private lemma split_mass (x : I → G) (F : G → ℝ) (hF : ∀ a, mult x a = 0 → F a = 0) (K : ℝ) :
    (∑ i, F (x i) / (K * mult x (x i))) = (∑ a, F a) / K := by
  rw [← sum_fiberwise' univ x (fun a => F a / (K * mult x a)), sum_div]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_const,nsmul_eq_mul]
  change mult x a * (F a / (K * mult x a)) = F a / K
  by_cases ha : mult x a = 0
  · simp [ha,hF a ha]
  rw [div_mul_eq_div_div, mul_div_cancel₀ _ ha]

private lemma support_data (x : I → G)
    (hY : Y.card = Fintype.card I) (hZ : Z.card = Fintype.card I)
    {η : ℝ} (hη : 0 < η) (ha : (1/2+η) * (Fintype.card G : ℝ) ≤ (univ.image x).card)
    (hs : 2000 * ((Fintype.card G : ℝ) - Fintype.card I) ≤ η * Fintype.card G) :
    ∃ M : ℝ, Data Y Z (mult x) (Fintype.card I)
      ((Fintype.card G : ℝ) - Fintype.card I) M := by
  let N := (Fintype.card G : ℝ)
  let K := (Fintype.card I : ℝ)
  let s := N-K
  have hn : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hk : K ≤ N := by
    unfold K N
    exact Nat.cast_le.mpr (hY ▸ card_le_univ Y)
  have hu : ((univ.image x).card : ℝ) ≤ N := Nat.cast_le.mpr (card_le_univ _)
  have hpos : 0 < η*N := mul_pos hη hn
  change (1/2+η)*N ≤ _ at ha
  change 2000*s ≤ η*N at hs
  have hf : 16*s ≤ K := by unfold s at *; linarith
  have hk0 : 0 < K := by unfold s at *; linarith
  have hm : 0 < 2*η*N - 2*s := by linarith
  refine ⟨2*η*N-2*s, by exact_mod_cast hY, by exact_mod_cast hZ, by ring,
    hk0, sub_nonneg.mpr hk,hm,hf,by linarith,?_,?_,?_,mult_sum x⟩
  · rw [mult_supp]
    change 3*N + _ ≤ _ + 2*K
    unfold s
    linarith
  · intro a; unfold mult; positivity
  · intro a h
    unfold mult at *
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.cast_ne_zero.mp h)

/-- Perfect fractional matching in the nearly full regime, for every finite
abelian group. Rows are arbitrary occurrences. All allowed cell weights
lie between 1/(4K) and 11/K, with K the number of occurrences. -/
theorem dense_fractional (x : I → G) (Y Z : Finset G)
    (hY : Y.card = Fintype.card I) (hZ : Z.card = Fintype.card I)
    {η : ℝ} (hη : 0 < η) (ha : (1/2+η) * (Fintype.card G : ℝ) ≤ (univ.image x).card)
    (hs : 2000 * ((Fintype.card G : ℝ) - Fintype.card I) ≤ η * Fintype.card G) :
    ∃ w : I → G → ℝ,
      (∀ i y, if y ∈ Y ∧ x i + y ∈ Z then
        1 / (4 * (Fintype.card I : ℝ)) ≤ w i y ∧ w i y ≤ 11 / Fintype.card I
        else w i y = 0) ∧
      (∀ i, ∑ y, w i y = 1) ∧
      (∀ y ∈ Y, ∑ i, w i y = 1) ∧
      (∀ z ∈ Z, ∑ i, w i (z - x i) = 1) := by
  obtain ⟨M,h⟩ := support_data x hY hZ hη ha hs
  obtain ⟨W,hcell,hc,ho,hr⟩ := aggregate h
  let K := (Fintype.card I : ℝ)
  let w := fun i y => W y (x i + y) / (K * mult x (x i))
  have hk : 0 < K := h.kpos
  have hzero (y z : G) (hz : mult x (z-y) = 0) : W y z = 0 := by
    have hb : base (mult x) Y Z y z = 0 := by simp [base,hz]
    obtain ⟨hl,hu⟩ := hcell y z
    linarith
  refine ⟨w,?_,?_,?_,?_⟩
  · intro i y
    have hmi := mult_pos x i
    obtain ⟨hl,hu⟩ := hcell y (x i+y)
    have hd := mul_pos hk hmi
    unfold w
    split
    next hmem =>
      rw [base, if_pos hmem, add_sub_cancel_right] at hl hu
      change 1 / (4*K) ≤ _ ∧ _ ≤ 11 / K
      rw [div_le_div_iff₀ (by positivity) hd, div_le_div_iff₀ hd hk]
      constructor <;> linarith [mul_le_mul_of_nonneg_right hl hk.le,
        mul_le_mul_of_nonneg_right hu hk.le]
    next hn =>
      rw [base,if_neg hn] at hl hu
      rw [show W y (x i+y) = 0 by linarith, zero_div]
  · intro i
    unfold w
    rw [← sum_div]
    change row W (x i) / _ = 1
    rw [hr]
    exact div_self (mul_pos hk (mult_pos x i)).ne'
  · intro y hy
    have he : ∑ a, W y (a+y) = K :=
      (Equiv.sum_comp (Equiv.addRight y) (W y)).trans (hc y hy)
    have hz (a : G) (ha' : mult x a = 0) : W y (a+y) = 0 :=
      hzero y _ (by rwa [add_sub_cancel_right])
    unfold w
    rw [split_mass x (fun a => W y (a+y)) hz K, he, div_self hk.ne']
  · intro z hz
    have he : ∑ a, W (z-a) z = K :=
      (Equiv.sum_comp (Equiv.subLeft z) (fun y => W y z)).trans (ho z hz)
    have h₀ (a : G) (ha' : mult x a = 0) : W (z-a) z = 0 :=
      hzero _ z (by rwa [sub_sub_cancel])
    unfold w
    simp only [add_sub_cancel]
    rw [split_mass x (fun a => W (z-a) z) h₀ K, he, div_self hk.ne']

#print axioms dense_fractional

end BalancedFlow
end

/- Absorbers.lean -/
/- Template.lean -/
/-!
A bounded-degree robust matching template. All counts use finite sets
and natural numbers. The Hall reduction is checked again here from
the exact source of VerifiedCore.lean.
-/
open Finset

namespace Absorbers.Hall

/-- Expansion into the permanent half on both sides and the absence of large
empty rectangles imply a matching after balanced deletions of flexible slots. -/
theorem template_after_deletions {I J : Type} [DecidableEq I] [DecidableEq J]
    (E : I → J → Prop) [DecidableRel E]
    (L R : Finset I) (P Q : Finset J) (d : ℕ)
    (hl : L ⊆ R) (hp : P ⊆ Q) (heq : R.card = Q.card)
    (smallL : ∀ U : Finset I, U ⊆ R → U.card ≤ d →
      U.card ≤ (P.filter fun y => ∃ x ∈ U, E x y).card)
    (smallR : ∀ V : Finset J, V ⊆ Q → V.card ≤ d →
      V.card ≤ (L.filter fun x => ∃ y ∈ V, E x y).card)
    (large : ∀ U : Finset I, U ⊆ R → ∀ V : Finset J, V ⊆ Q →
      d < U.card → d < V.card → ∃ x ∈ U, ∃ y ∈ V, E x y) :
    ∃ f : (↥R) ≃ (↥Q), ∀ x : ↥R, E x (f x) := by
  classical
  have hall (U : Finset I) (hu : U ⊆ R) :
      U.card ≤ (Q.filter fun y => ∃ x ∈ U, E x y).card := by
    let W := Q.filter (fun y => ∃ x ∈ U, E x y)
    let V := Q \ W
    have hv : V ⊆ Q := sdiff_subset
    have hw : W ⊆ Q := filter_subset _ _
    have hno (x : I) (hx : x ∈ U) (y : J) (hy : y ∈ V) : ¬E x y := by
      intro he
      exact (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨hv hy, x,hx,he⟩)
    change U.card ≤ W.card
    by_cases hs : U.card ≤ d
    · apply (smallL U hu hs).trans
      exact card_le_card (filter_subset_filter _ hp)
    by_cases ht : V.card ≤ d
    · have hsub : (L.filter fun x => ∃ y ∈ V, E x y) ⊆ R \ U := by
        intro x hx
        obtain ⟨hxl, y, hy, hex⟩ := mem_filter.mp hx
        exact mem_sdiff.mpr ⟨hl hxl, fun h => hno x h y hy hex⟩
      have h₁ := (smallR V hv ht).trans (card_le_card hsub)
      have h₂ : V.card + W.card = Q.card := card_sdiff_add_card_eq_card hw
      have h₃ := card_sdiff_add_card_eq_card hu
      omega
    obtain ⟨x,hx,y,hy,h⟩ := large U hu V hv (by omega) (by omega)
    exact (hno x hx y hy h).elim
  let nb := fun x : ↥R => Q.filter (fun y => E x y)
  have hall' (T : Finset (↥R)) : T.card ≤ (T.biUnion nb).card := by
    let U := T.image Subtype.val
    have hu : U ⊆ R := by
      intro x hx
      obtain ⟨u, _, rfl⟩ := mem_image.mp hx
      exact u.property
    have hcard : U.card = T.card := card_image_of_injective _ Subtype.val_injective
    rw [← hcard]
    apply (hall U hu).trans
    apply card_le_card
    intro y hy
    obtain ⟨hyQ, x, hxu, he⟩ := mem_filter.mp hy
    obtain ⟨x', hx', rfl⟩ := mem_image.mp hxu
    exact mem_biUnion.mpr ⟨x',hx',mem_filter.mpr ⟨hyQ,he⟩⟩
  obtain ⟨f, hf, hE⟩ := (all_card_le_biUnion_card_iff_existsInjective' nb).mp hall'
  let g : (↥R) → (↥Q) := fun x => ⟨f x, (mem_filter.mp (hE x)).1⟩
  have hg : Function.Injective g := fun _ _ h => hf (congrArg Subtype.val h)
  have hb := (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg, by simpa using heq⟩
  exact ⟨Equiv.ofBijective g hb, fun x => (mem_filter.mp (hE x)).2⟩

#print axioms template_after_deletions

end Absorbers.Hall

namespace Absorbers
noncomputable section
open scoped Classical

private lemma choose_ratio (a b t n : ℕ) (hab : b ≤ a) (h : a*t ≤ b*n) (j : ℕ) :
    a^j * t.choose j ≤ b^j * n.choose j := by
  induction j with
  | zero => simp
  | succ i ih =>
    have hstep : a * (t-i) ≤ b * (n-i) := by
      rw [Nat.mul_sub, Nat.mul_sub]
      have hi := Nat.mul_le_mul_right i hab
      omega
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos i)
    rw [Nat.mul_assoc, Nat.mul_assoc (b^_), Nat.choose_succ_right_eq,
        Nat.choose_succ_right_eq, pow_succ, pow_succ]
    calc
      _ = (a ^ i * t.choose i) * (a * (t - i)) := by ac_rfl
      _ ≤ (b ^ i * n.choose i) * (b * (n - i)) := Nat.mul_le_mul ih hstep
      _ = _ := by ac_rfl

private lemma small_arith (N j t : ℕ) (hj : 8*j ≤ N) (ht : t ≤ 2*j) :
    2^j * (N.choose j)^2 * (t.choose j)^128 ≤ (N.choose j)^128 := by
  let A := t.choose j
  let B := N.choose j
  have hA : A ≤ (2^j)^2 := by
    rw [← pow_mul, mul_comm j]
    exact (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) ht)
  have hratio : 2^j * A ≤ B := by
    simpa only [one_pow, one_mul] using choose_ratio 2 1 t N (by decide) (by omega) j
  have hpow : 2^j * A^2 ≤ (2^j)^126 := by
    calc
      _ ≤ 2^j * ((2^j)^2)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hA _)
      _ = (2^j)^5 := by rw [← pow_mul, ← pow_succ']
      _ ≤ _ := Nat.pow_le_pow_right (by positivity) (by decide)
  change 2^j * B^2 * A^128 ≤ B^128
  rw [show (128 : ℕ) = 2 + 126 from rfl, pow_add, pow_add]
  calc
    _ = B^2 * ((2^j * A^2) * A^126) := by ac_rfl
    _ ≤ B^2 * ((2^j)^126 * A^126) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpow)
    _ ≤ _ := by rw [← mul_pow]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hratio _)

private lemma large_arith (N j t : ℕ) (hj : N ≤ 8*j) (ht : 8*t ≤ 7*N) :
    2^j * (N.choose j)^2 * (t.choose j)^128 ≤ (N.choose j)^128 := by
  let A := t.choose j
  let B := N.choose j
  have hB : B ≤ (2^8)^j := by
    rw [← pow_mul]
    exact (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) hj)
  have hconst : 2^j * B^2 * (7^j)^128 ≤ (8^j)^128 := by
    calc
      _ ≤ 2^j * ((2^8)^j)^2 * (7^j)^128 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left hB _))
      _ = (2 * (2^8)^2 * 7^128)^j := by
        rw [mul_pow, mul_pow]
        simp only [← pow_mul, mul_comm j 128]
        rw [mul_right_comm 8 j]
      _ ≤ (8^128)^j := Nat.pow_le_pow_left (by decide) j
      _ = _ := by rw [← pow_mul, ← pow_mul, mul_comm]
  have hratio : 8^j * A ≤ 7^j * B := choose_ratio 8 7 t N (by decide) ht j
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (8^j)^128 by positivity)
  change 2^j * B^2 * A^128 * (8^j)^128 ≤ B^128 * (8^j)^128
  calc
    _ = 2^j * B^2 * (8^j * A)^128 := by rw [mul_pow, mul_assoc _ (A^128), mul_comm (A^128)]
    _ ≤ 2^j * B^2 * (7^j * B)^128 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hratio _)
    _ = B^128 * (2^j * B^2 * (7^j)^128) := by rw [mul_pow, ← mul_assoc, mul_comm _ (B^128)]
    _ ≤ _ := Nat.mul_le_mul_left _ hconst

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

private abbrev Layers (X : Type) := Fin 128 → Equiv.Perm X

private def orbit (U : Finset X) (σ : Equiv.Perm X) := U.map σ.toEmbedding

private def hit (U T : Finset X) : Finset (Equiv.Perm X) :=
  univ.filter fun σ => orbit U σ ⊆ T

private lemma uniform_image (U : Finset X) :
    ∃ c : ℕ, ∀ T : Finset X, (hit U T).card = T.card.choose U.card * c := by
  let F := fun W => univ.filter (fun σ : Equiv.Perm X => orbit U σ = W)
  have heq (W : Finset X) (hw : W.card = U.card) : (F W).card = (F U).card := by
    obtain ⟨τ,hτ⟩ := Equiv.Perm.exists_map_finset_eq W U hw
    let e : Equiv.Perm (Equiv.Perm X) :=
      ⟨fun σ => σ.trans τ, fun σ => σ.trans τ.symm, by intro σ; ext; simp,
        by intro σ; ext; simp⟩
    refine card_equiv e fun σ => ?_
    have he : orbit U (e σ) = (orbit U σ).map τ.toEmbedding := by
      unfold orbit
      rw [map_map]
      rfl
    simp only [F, mem_filter, mem_univ, true_and, he]
    exact ((map_injective τ.toEmbedding).eq_iff' hτ).symm
  refine ⟨(F U).card, fun T => ?_⟩
  have hfilter : hit U T =
      univ.filter fun σ : Equiv.Perm X => orbit U σ ∈ T.powersetCard U.card := by
    ext σ
    rw [hit, mem_filter, mem_filter, mem_powersetCard]
    simp [orbit]
  rw [hfilter, ← sum_card_fiberwise_eq_card_filter, ← card_powersetCard]
  exact sum_const_nat fun W hw => heq W (mem_powersetCard.mp hw).2

private def excluded (U T : Finset X) : Finset (Layers X) :=
  Fintype.piFinset fun _ : Fin 128 => hit U T

private lemma excluded_size (U T : Finset X) (j : ℕ) (hu : U.card = j)
    (h : 2^j * ((Fintype.card X).choose j)^2 * (T.card.choose j)^128 ≤
      ((Fintype.card X).choose j)^128) :
    2^j * ((Fintype.card X).choose j)^2 * (excluded U T).card ≤ Fintype.card (Layers X) := by
  obtain ⟨c,hc⟩ := uniform_image U
  have htot : Fintype.card (Equiv.Perm X) = (Fintype.card X).choose j * c := by
    have e := hc univ
    have hu' : hit U univ = univ := by ext; simp [hit]
    rwa [hu', card_univ, card_univ, hu] at e
  rw [excluded, Fintype.card_piFinset_const, hc T, hu, mul_pow, ← mul_assoc]
  unfold Layers
  rw [Fintype.card_fun, Fintype.card_fin, htot, mul_pow]
  exact Nat.mul_le_mul_right _ h

private def pairs (X Y : Type) [Fintype X] [Fintype Y] (j : ℕ) :=
  (univ : Finset X).powersetCard j ×ˢ (univ : Finset Y).powersetCard j

private def bad (R : Finset Y → Finset X) (j : ℕ) : Finset (Layers X) :=
  (pairs X Y j).biUnion fun p => excluded p.1 (R p.2)

omit [DecidableEq Y] in
private lemma bad_size (e : Fintype.card Y = Fintype.card X)
    (R : Finset Y → Finset X) (j : ℕ)
    (h : ∀ V : Finset Y, V.card = j →
      2^j * ((Fintype.card X).choose j)^2 * ((R V).card.choose j)^128 ≤
      ((Fintype.card X).choose j)^128) :
    2^j * (bad R j).card ≤ Fintype.card (Layers X) := by
  by_cases hj : j ≤ Fintype.card X
  · have hpos : 0 < ((Fintype.card X).choose j)^2 := by
      exact Nat.pow_pos (Nat.choose_pos hj)
    apply Nat.le_of_mul_le_mul_left _ hpos
    have hp : (pairs X Y j).card = ((Fintype.card X).choose j)^2 := by
      rw [pairs, card_product, card_powersetCard, card_powersetCard,
        card_univ, card_univ, e, sq]
    rw [← mul_assoc, mul_comm _ (2^j)]
    apply le_trans (Nat.mul_le_mul_left _ (card_biUnion_le (s := pairs X Y j)
      (t := fun p => excluded p.1 (R p.2))))
    rw [mul_sum]
    conv => rhs; rw [← hp, ← Nat.nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun p hmem => ?_
    obtain ⟨h₁,h₂⟩ := mem_product.mp hmem
    exact excluded_size p.1 (R p.2) j (mem_powersetCard.mp h₁).2
      (h p.2 (mem_powersetCard.mp h₂).2)
  · have hz : (univ : Finset X).powersetCard j = ∅ :=
      powersetCard_eq_empty.mpr (by rw [card_univ]; omega)
    simp [bad, pairs, hz]

omit [DecidableEq Y] in
private lemma avoid {R : Finset Y → Finset X} {σ : Layers X} {j : ℕ}
    (h : σ ∉ bad R j) (U : Finset X) (V : Finset Y) (hu : U.card = j) (hv : V.card = j) :
    ∃ i, ∃ x ∈ U, σ i x ∉ R V := by
  by_contra! he
  apply h
  refine mem_biUnion.mpr ⟨(U,V), mem_product.mpr
    ⟨mem_powersetCard.mpr ⟨subset_univ _,hu⟩, mem_powersetCard.mpr ⟨subset_univ _,hv⟩⟩,
    Fintype.mem_piFinset.mpr fun i => mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
  exact he i x hx

private lemma geometric (f : ℕ → ℕ) (M k : ℕ) (hm : 0 < M)
    (hf : ∀ i < k, 2^(i+1) * f i ≤ M) :
    (∑ i ∈ range k, f i) < M := by
  suffices h : 2^k * (∑ i ∈ range k, f i) + M ≤ 2^k * M from by
    exact lt_of_mul_lt_mul_left' (lt_of_lt_of_le (Nat.lt_add_of_pos_right hm) h)
  induction k with
  | zero => simp
  | succ k ih =>
    specialize ih fun i hi => hf i (by omega)
    rw [sum_range_succ, mul_add]
    have h := hf k (by omega)
    rw [pow_succ] at h ⊢
    simp only [mul_right_comm _ 2] at h ⊢
    omega

private lemma outside {Ω : Type} [Fintype Ω] (B : Finset Ω) (h : B.card < Fintype.card Ω) :
    ∃ x, x ∉ B := by
  by_contra! he
  have hu : univ ⊆ B := fun i _ => he i
  exact (not_le.mpr h) (by simpa using card_le_card hu)

omit [DecidableEq X] [Fintype Y] in
private lemma fold_half (P : Finset Y) (e : Fintype.card X = 2 * P.card) :
    ∃ f : X → Y, (∀ x, f x ∈ P) ∧
      ∀ V : Finset Y, (univ.filter fun x => f x ∈ V).card ≤ 2 * V.card := by
  let g : X ≃ Fin 2 × (↥P) := Fintype.equivOfCardEq (by simp [e])
  let f := fun x => (g x).2.val
  refine ⟨f, fun x => (g x).2.property, fun V => ?_⟩
  let k := fun x => ((g x).1,f x)
  have hk : Function.Injective k := by
    intro x y h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    exact g.injective (Prod.ext h₁ (Subtype.ext h₂))
  have hs : (univ.filter fun x => f x ∈ V).image k ⊆ (univ : Finset (Fin 2)) ×ˢ V := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    exact mem_product.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
  have hc := card_le_card hs
  rwa [card_image_of_injective _ hk,card_product,card_univ,Fintype.card_fin] at hc

private lemma spread_half (P : Finset Y) (e : Fintype.card Y = Fintype.card X)
    (hP : Fintype.card X = 2 * P.card) :
    ∃ g : Fin 128 → X → Y, (∀ i y, (univ.filter fun x => g i x = y).card ≤ 2) ∧
      ∀ U : Finset X, U.card ≤ Fintype.card X / 8 →
        U.card ≤ (P.filter fun y => ∃ x ∈ U, ∃ i, g i x = y).card := by
  obtain ⟨f,hf,hpre⟩ := fold_half P hP
  let R := fun V : Finset Y => univ.filter fun x => f x ∈ V
  let k := Fintype.card X / 8
  let B := (range k).biUnion fun i => bad R (i+1)
  have hb : B.card < Fintype.card (Layers X) := by
    refine lt_of_le_of_lt card_biUnion_le
      (geometric (fun i => (bad R (i+1)).card) _ k Fintype.card_pos ?_)
    intro i hi
    unfold k at hi
    exact bad_size e R _ fun V hv => small_arith _ _ _ (by omega) (by rw [← hv]; exact hpre V)
  obtain ⟨σ,hσ⟩ := outside B hb
  refine ⟨fun i x => f (σ i x), ?_, ?_⟩
  · intro i y
    have hh := hpre {y}
    simp only [mem_singleton, card_singleton, mul_one] at hh
    refine le_trans (le_of_eq ?_) hh
    exact card_equiv (σ i) (by simp)
  · intro U hu
    let V := P.filter fun y => ∃ x ∈ U, ∃ i, f (σ i x) = y
    change U.card ≤ V.card
    by_contra! hlt
    obtain ⟨W,hw,_,hwc⟩ := exists_subsuperset_card_eq (show V ⊆ P from filter_subset _ _)
      hlt.le (show U.card ≤ P.card by omega)
    have hn : σ ∉ bad R U.card := by
      intro hm
      apply hσ
      exact mem_biUnion.mpr ⟨U.card-1,mem_range.mpr (by unfold k; omega),
        by rwa [Nat.sub_add_cancel (by omega : 1 ≤ U.card)]⟩
    obtain ⟨i,x,hx,hnx⟩ := avoid hn U W rfl hwc
    exact hnx (mem_filter.mpr ⟨mem_univ _, hw (mem_filter.mpr ⟨hf _, x,hx,i,rfl⟩)⟩)

omit [DecidableEq Y] in
private lemma rectangles (e : Fintype.card Y = Fintype.card X) :
    ∃ g : Fin 128 → X ≃ Y, ∀ U : Finset X, ∀ V : Finset Y,
      Fintype.card X / 8 < U.card → Fintype.card X / 8 < V.card →
      ∃ x ∈ U, ∃ y ∈ V, ∃ i, g i x = y := by
  let j := Fintype.card X / 8 + 1
  let b : X ≃ Y := Fintype.equivOfCardEq e.symm
  let R := fun V : Finset Y => (V.map b.symm.toEmbedding)ᶜ
  have hh := bad_size e R j (fun V hV => large_arith _ _ _ (by unfold j; omega) (by
    unfold R
    rw [card_compl, card_map, hV]
    unfold j
    omega))
  have hb : (bad R j).card < Fintype.card (Layers X) := by
    have hj : 2 ≤ 2^j := Nat.le_self_pow (by unfold j; omega) 2
    have h := Fintype.card_pos (α := Layers X)
    have h' := (Nat.mul_le_mul_right (bad R j).card hj).trans hh
    omega
  obtain ⟨σ,hσ⟩ := outside _ hb
  refine ⟨fun i => (σ i).trans b,fun U V hu hv => ?_⟩
  obtain ⟨U',hu',huc⟩ := exists_subset_card_eq (show j ≤ U.card from hu)
  obtain ⟨V',hv',hvc⟩ := exists_subset_card_eq (show j ≤ V.card from hv)
  obtain ⟨i,x,hx,hnx⟩ := avoid hσ U' V' huc hvc
  have hmem : σ i x ∈ V'.map b.symm.toEmbedding := not_not.mp (mt mem_compl.mpr hnx)
  obtain ⟨y,hy,hy'⟩ := mem_map.mp hmem
  exact ⟨x,hu' hx,y,hv' hy,i,b.eq_symm_apply.mp hy'.symm⟩

private lemma degree {T : Type} [Fintype T] [DecidableEq T] (p : T → Prop)
    (a b : Fin 128 → T) (C : Fin 128 → Finset T)
    (hc : ∀ i, (C i).card ≤ 2)
    (hf : ∀ t, p t → (∃ i, a i = t) ∨ (∃ i, t ∈ C i) ∨ (∃ i, b i = t)) :
    (univ.filter p).card ≤ 512 := by
  let U := univ.image a
  let V := univ.biUnion C
  let W := univ.image b
  have hsub : univ.filter p ⊆ U ∪ V ∪ W := by
    intro t ht
    rcases hf t (mem_filter.mp ht).2 with ⟨i,hi⟩|⟨i,hi⟩|⟨i,hi⟩
    · exact mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨i,mem_univ _,hi⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,hi⟩))
    · exact mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,hi⟩)
  have hu : U.card ≤ 128 := card_image_le.trans (by simp)
  have hw : W.card ≤ 128 := card_image_le.trans (by simp)
  have hv : V.card ≤ 256 := by
    refine card_biUnion_le.trans ((sum_le_sum (fun i _ => hc i)).trans ?_)
    simp
  have h₁ := (card_le_card hsub).trans (card_union_le (U ∪ V) W)
  have h₂ := card_union_le U V
  omega

/-- A bipartite relation of maximum degree at most 512. L and P specify
the permanent vertices. The surviving sides can be any equal-sized
supersets of the permanent vertices. -/
structure Robust (L : Finset X) (P : Finset Y) (E : X → Y → Prop) : Prop where
  left : ∀ x, (univ.filter fun y => E x y).card ≤ 512
  right : ∀ y, (univ.filter fun x => E x y).card ≤ 512
  matching : ∀ (R : Finset X) (Q : Finset Y), L ⊆ R → P ⊆ Q → R.card = Q.card →
    ∃ f : (↥R) ≃ (↥Q), ∀ x : ↥R, E x (f x)

/-- Claim 8 with D = 128, including all finite m, arbitrary vertex types
and arbitrary designations of the permanent halves. -/
theorem template (m : ℕ) (L : Finset X) (P : Finset Y)
    (hx : Fintype.card X = 2*m) (hy : Fintype.card Y = 2*m)
    (hl : L.card = m) (hp : P.card = m) :
    ∃ E : X → Y → Prop, Robust L P E := by
  have e := hy.trans hx.symm
  obtain ⟨g,hg,sg⟩ := spread_half P e (by omega)
  obtain ⟨f,hf,sf⟩ := spread_half L e.symm (by omega)
  obtain ⟨b,hb⟩ := rectangles e
  let E := fun x y => (∃ i, g i x = y) ∨ (∃ i, f i y = x) ∨ (∃ i, b i x = y)
  refine ⟨E, ?_, ?_, ?_⟩
  · intro x
    refine degree (fun y => E x y) (fun i => g i x) (fun i => b i x)
      (fun i => univ.filter fun y => f i y = x) (fun i => hf i x) ?_
    intro y h
    rcases h with h|⟨i,h⟩|h
    · exact .inl h
    · exact .inr (.inl ⟨i, mem_filter.mpr ⟨mem_univ _,h⟩⟩)
    · exact .inr (.inr h)
  · intro y
    refine degree (fun x => E x y) (fun i => f i y) (fun i => (b i).symm y)
      (fun i => univ.filter fun x => g i x = y) (fun i => hg i y) ?_
    intro x h
    rcases h with ⟨i,h⟩|h|⟨i,h⟩
    · exact .inr (.inl ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩)
    · exact .inl h
    · exact .inr (.inr ⟨i, (b i).symm_apply_eq.mpr h.symm⟩)
  · intro R Q hr hq he
    refine Absorbers.Hall.template_after_deletions E L R P Q (Fintype.card X/8) hr hq he ?_ ?_ ?_
    · intro U _ hu
      apply (sg U hu).trans
      apply card_le_card
      intro y h
      obtain ⟨h₁,x,hx',h₂⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨h₁,x,hx',.inl h₂⟩
    · intro V _ hv
      apply (sf V (by rwa [e])).trans
      apply card_le_card
      intro x h
      obtain ⟨h₁,y,hy',h₂⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨h₁,y,hy',.inr (.inl h₂)⟩
    · intro U _ V _ hu hv
      obtain ⟨x,hx',y,hy',h⟩ := hb U V hu hv
      exact ⟨x,hx',y,hy',.inr (.inr h)⟩

#print axioms template

section Completion

variable {C Z : Type} [Fintype C] [DecidableEq C] [Fintype Z] [DecidableEq Z]

/-- Disjoint union indexed by center. -/
def stack (A : C → Finset X) : Finset (C × X) :=
  univ.filter fun p => p.2 ∈ A p.1

omit [DecidableEq C] in
private lemma stack_mem (A : C → Finset X) (p : C × X) :
    p ∈ stack A ↔ p.2 ∈ A p.1 := by simp [stack]

omit [DecidableEq C] in
theorem stack_card (A : C → Finset X) : (stack A).card = ∑ c, (A c).card := by
  rw [stack, card_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun c _ => ?_
  simp

#print axioms stack_card

omit [DecidableEq C] in
private lemma stack_mono {A B : C → Finset X} (h : ∀ c, A c ⊆ B c) :
    stack A ⊆ stack B :=
  fun z hz => (stack_mem B z).mpr (h z.1 ((stack_mem A z).mp hz))

private def joinMap {A : C → Finset X} {B : C → Finset Z}
    (f : ∀ c, (↥(A c)) ≃ (↥(B c))) (x : ↥(stack A)) : ↥(stack B) :=
  ⟨(x.val.1, (f x.val.1 ⟨x.val.2, (stack_mem A _).mp x.property⟩).val),
    (stack_mem B _).mpr (f _ _).property⟩

omit [DecidableEq C] in
private lemma join_inv {A : C → Finset X} {B : C → Finset Z}
    (f : ∀ c, (↥(A c)) ≃ (↥(B c))) :
    Function.LeftInverse (joinMap (fun c => (f c).symm)) (joinMap f) := by
  rintro ⟨⟨c,x⟩,hx⟩
  apply Subtype.ext
  simp [joinMap]
  exact congrArg Subtype.val ((f c).symm_apply_apply ⟨x,(stack_mem A _).mp hx⟩)

private def joinEquiv {A : C → Finset X} {B : C → Finset Z}
    (f : ∀ c, (↥(A c)) ≃ (↥(B c))) : (↥(stack A)) ≃ (↥(stack B)) :=
  ⟨joinMap f, joinMap (fun c => (f c).symm), join_inv f, join_inv (fun c => (f c).symm)⟩

/-- The two-template construction. A triple ((s,x),y,z) uses output
slot (s,z). L, P, Q denote the permanent halves in the respective
classes. R, S, T are the surviving slots, including all permanent ones.
Rows and outputs balance center by center, columns only in total. -/
theorem two_templates (m : ℕ) (L : C → Finset X) (P : Finset Y) (Q : C → Finset Z)
    (hx : Fintype.card X = 2*m) (hy : Fintype.card Y = 2*Fintype.card C*m)
    (hz : Fintype.card Z = 2*m)
    (hl : ∀ c, (L c).card = m) (hp : P.card = Fintype.card C*m)
    (hq : ∀ c, (Q c).card = m) :
    ∃ H : Finset ((C × X) × Y × Z), H.card ≤ 2*Fintype.card C*m*512^2 ∧
      ∀ (R : C → Finset X) (S : Finset Y) (T : C → Finset Z),
        (∀ c, L c ⊆ R c) → P ⊆ S → (∀ c, Q c ⊆ T c) →
        (∀ c, (R c).card = (T c).card) → (stack R).card = S.card →
        ∃ (f : (↥(stack R)) ≃ (↥S)) (g : (↥(stack R)) ≃ (↥(stack T))),
          ∀ x : ↥(stack R), (g x).val.1 = x.val.1 ∧
            (x.val, (f x).val, (g x).val.2) ∈ H := by
  have hxy : Fintype.card (C × X) = 2 * (Fintype.card C * m) := by
    rw [Fintype.card_prod, hx]; ring
  have hL : (stack L).card = Fintype.card C * m := by
    simp [stack_card, hl]
  obtain ⟨E,he⟩ := template _ (stack L) P hxy (by rw [hy, mul_assoc]) hL hp
  have hparts (c : C) := template m (L c) (Q c) hx hz (hl c) (hq c)
  choose F hf using hparts
  let cols := fun x => univ.filter fun y => E x y
  let outs := fun x : C × X => univ.filter fun z => F x.1 x.2 z
  let stars := fun x => (cols x ×ˢ outs x).image (fun yz => (x, yz))
  refine ⟨univ.biUnion stars, ?_, ?_⟩
  · have hdeg (x) : (stars x).card ≤ 512^2 := by
      refine card_image_le.trans ?_
      rw [card_product, sq]
      exact Nat.mul_le_mul (he.left x) ((hf x.1).left x.2)
    apply card_biUnion_le.trans
    apply (sum_le_sum (fun x _ => hdeg x)).trans
    rw [sum_const, Nat.nsmul_eq_mul, card_univ, hxy, ← mul_assoc 2 (Fintype.card C)]
  · intro R S T hr hs ht hrt hrs
    obtain ⟨f,hf'⟩ := he.matching (stack R) S (stack_mono hr) hs hrs
    choose g hg using fun c => (hf c).matching (R c) (T c) (hr c) (ht c) (hrt c)
    refine ⟨f,joinEquiv g,fun x => ⟨rfl,?_⟩⟩
    refine mem_biUnion.mpr ⟨x.val, mem_univ _, mem_image.mpr ⟨((f x).val,
      ((joinEquiv g) x).val.2), mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,hf' x⟩,
      mem_filter.mpr ⟨mem_univ _,?_⟩⟩,rfl⟩⟩
    exact hg x.val.1 ⟨x.val.2, (stack_mem R _).mp x.property⟩

#print axioms two_templates

/-- The per-class budget, including at most 20 auxiliary vertices per
candidate triple and two endpoints per slot. -/
theorem template_budget (l m e : ℕ) (he : e ≤ 2*l*m*512^2) :
    2*(2*l*m) + 20*e ≤ (4 + 40*512^2)*l*m := by
  calc
    _ ≤ 2*(2*l*m) + 20*(2*l*m*512^2) := Nat.add_le_add_left (Nat.mul_le_mul_left 20 he) _
    _ = _ := by ring

#print axioms template_budget

end Completion
end
end Absorbers

/- Private.lean -/
/-!
Private absorbers for a prescribed list of triples. Labels in the row
multiset may repeat. A cover records one matched cell per occurrence.
-/
open Finset
noncomputable section
namespace Absorbers.Private
open scoped Classical

variable {n : ℕ}

private theorem intersection_bound [NeZero n] (S T : Finset (ZMod n)) :
    S.card + T.card ≤ n + (S ∩ T).card := by
  have hu := card_le_univ (S ∪ T)
  rw [ZMod.card] at hu
  have := card_union_add_card_inter S T
  omega

/-- Number of legal w in a column switch, including the two output tests. -/
theorem switch_count [NeZero n] (A Z : Finset (ZMod n)) (r s d : ZMod n) :
    2 * A.card + 2 * Z.card ≤ 3 * n +
      (Z.filter (fun w => w + d ∈ Z ∧ w - r ∈ A ∧ w - s ∈ A)).card := by
  let R := A.image (fun a => a + r)
  let S := A.image (fun a => a + s)
  let T := Z.image (fun z => z - d)
  have hR : R.card = A.card := card_image_of_injective _ (by
    intro a b hab
    exact add_right_cancel hab)
  have hS : S.card = A.card := card_image_of_injective _ (by
    intro a b hab
    exact add_right_cancel hab)
  have hT : T.card = Z.card := card_image_of_injective _ (by
    intro a b hab
    exact sub_left_inj.mp hab)
  have hu : ((R ∩ S) ∩ (Z ∩ T)) ⊆
      Z.filter (fun w => w + d ∈ Z ∧ w - r ∈ A ∧ w - s ∈ A) := by
    intro w hw
    obtain ⟨hrs, hzt⟩ := mem_inter.mp hw
    obtain ⟨hr, hs⟩ := mem_inter.mp hrs
    obtain ⟨hz, ht⟩ := mem_inter.mp hzt
    obtain ⟨a, ha, har⟩ := mem_image.mp hr
    obtain ⟨b, hb, hbs⟩ := mem_image.mp hs
    obtain ⟨z, hzz, hzd⟩ := mem_image.mp ht
    exact mem_filter.mpr ⟨hz, by rwa [← hzd, sub_add_cancel],
      by rwa [← har, add_sub_cancel_right], by rwa [← hbs, add_sub_cancel_right]⟩
  have h₁ := intersection_bound R S
  have h₂ := intersection_bound Z T
  have h₃ := intersection_bound (R ∩ S) (Z ∩ T)
  have h₄ := card_le_card hu
  omega

/-- All four cells of the switch are legitimate additions. -/
theorem switch_cells (r s w d : ZMod n) :
    (w-r) + r = w ∧ (w-s) + (s+d) = w+d ∧
    (w-r) + (r+d) = w+d ∧ (w-s) + s = w := by
  constructor
  · abel
  constructor
  · abel
  constructor <;> abel

/-- The two directed column differences extracted from one triple carry its charge. -/
theorem initial_differences (x y z a b u : ZMod n) :
    ((x+u-a)-u) + ((a+y-b)-(z-b)) = x+y-z := by abel

/-- The reflected partner of a matched edge is another edge. -/
theorem partner (a b c s : ZMod n) (h : a+b = c) :
    (s-a) + (-b) = s-c := by rw [← h]; abel

#print axioms switch_count
#print axioms switch_cells
#print axioms initial_differences
#print axioms partner

variable [NeZero n]

/-- Multiplication by two has fibres of size at most two. -/
theorem double_bound (z : ZMod n) :
    (univ.filter fun a : ZMod n => a+a = z).card ≤ 2 := by
  let f := fun a : ZMod n => decide (n ≤ a.val + a.val)
  have hi : Set.InjOn f (↑(univ.filter fun a : ZMod n => a+a = z) : Set (ZMod n)) := by
    intro a ha b hb he
    have h := congrArg ZMod.val ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
    apply ZMod.val_injective
    by_cases h₁ : n ≤ a.val + a.val <;> by_cases h₂ : n ≤ b.val + b.val
    · rw [ZMod.val_add_of_le h₁, ZMod.val_add_of_le h₂] at h
      omega
    · simp [f,h₁,h₂] at he
    · simp [f,h₁,h₂] at he
    · rw [ZMod.val_add_of_lt (by omega : a.val+a.val < n),
        ZMod.val_add_of_lt (by omega : b.val+b.val < n)] at h
      omega
  exact (card_le_card_of_injOn f (fun a _ => mem_univ _) hi).trans (by simp)

#print axioms double_bound

omit [NeZero n] in
private lemma find_off (S B : Finset (ZMod n)) (h : B.card < S.card) : ∃ a ∈ S, a ∉ B :=
  not_subset.mp fun he => (not_le.mpr h) (card_le_card he)

omit [NeZero n] in
private lemma diff_size (S B : Finset (ZMod n)) : S.card ≤ (S \ B).card + B.card :=
  by rw [card_sdiff_add_card]; exact card_le_card subset_union_left

private lemma miss_bound (Y : Finset (ZMod n)) (f : ZMod n → ZMod n)
    (hi : Function.Injective f) :
    (univ.filter fun x => f x ∉ Y).card ≤ n - Y.card := by
  apply le_trans _ (show Yᶜ.card ≤ n-Y.card by rw [card_compl,ZMod.card])
  exact card_le_card_of_injOn f (fun _ hx => mem_compl.mpr (mem_filter.mp hx).2) hi.injOn

/-- Translate arbitrary offsets into Y, with no collisions up to a
change of sign. One extra translate must lie in Z. The translating
parameter must lie in S. -/
theorem translate (S Y Z P : Finset (ZMod n)) (x : ZMod n)
    (h : (n-Z.card) + P.card*(n-Y.card) + 2*P.card*P.card < S.card) :
    ∃ u ∈ S, x+u ∈ Z ∧ (∀ p ∈ P, u+p ∈ Y) ∧
      ∀ p ∈ P, ∀ q ∈ P, u+p ≠ -(u+q) := by
  let B := univ.filter fun u => x+u ∉ Z
  let D := fun p : ZMod n => univ.filter fun u => u+p ∉ Y
  let F := fun t : ZMod n × ZMod n => univ.filter fun u => u+u = -(t.1+t.2)
  have hb : B.card ≤ n-Z.card := miss_bound Z _ (fun _ _ h => add_left_cancel h)
  have hd : (P.biUnion D).card ≤ P.card*(n-Y.card) := by
    apply card_biUnion_le.trans
    simpa using sum_le_sum (s := P) (fun p _ => miss_bound Y (fun u => u+p)
      (fun _ _ h => add_right_cancel h))
  have hf : ((P ×ˢ P).biUnion F).card ≤ 2*P.card*P.card := by
    apply card_biUnion_le.trans
    have hu := sum_le_sum (s := P ×ˢ P) (fun t _ => double_bound (-(t.1+t.2)))
    rw [sum_const, Nat.nsmul_eq_mul,card_product, mul_comm _ 2, ← mul_assoc] at hu
    exact hu
  obtain ⟨u,hu,hev⟩ := find_off S (B ∪ P.biUnion D ∪ (P ×ˢ P).biUnion F)
    (lt_of_le_of_lt ((card_union_le ..).trans (Nat.add_le_add
      ((card_union_le ..).trans (Nat.add_le_add hb hd)) hf)) h)
  refine ⟨u,hu,?_,?_,?_⟩
  · by_contra hn
    exact hev (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hn⟩)))
  · intro p hp
    by_contra hn
    exact hev (mem_union_left _ (mem_union_right _
      (mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨mem_univ _,hn⟩⟩)))
  · intro p hp q hq he
    have heq : u+u = -(p+q) := by
      have h' := eq_neg_iff_add_eq_zero.mp he
      calc
        _ = (u+p+(u+q)) - (p+q) := by abel
        _ = _ := by rw [h',zero_sub]
    exact hev (mem_union_right _ (mem_biUnion.mpr
      ⟨(p,q),mem_product.mpr ⟨hp,hq⟩,mem_filter.mpr ⟨mem_univ _,heq⟩⟩))

#print axioms translate

/-- Available first vertices of slots with prescribed center s. -/
def starts (A : Finset (ZMod n)) (s : ZMod n) :=
  A.filter fun a => s-a ∈ A ∧ a ≠ s-a

theorem starts_count (A : Finset (ZMod n)) (s : ZMod n) :
    2*A.card ≤ n + (starts A s).card + 2 := by
  let B := A.image fun a => s-a
  let D := univ.filter fun a : ZMod n => a+a = s
  have hb : B.card = A.card := card_image_of_injective _
    (fun _ _ h => sub_right_inj.mp h)
  have hh : (A ∩ B) \ D ⊆ starts A s := by
    intro a ha
    obtain ⟨hab,hd⟩ := mem_sdiff.mp ha
    obtain ⟨ha',hb'⟩ := mem_inter.mp hab
    obtain ⟨b,hb'',hba⟩ := mem_image.mp hb'
    refine mem_filter.mpr ⟨ha',by rwa [← hba,sub_sub_cancel],fun h => ?_⟩
    exact hd (mem_filter.mpr ⟨mem_univ _, eq_sub_iff_add_eq.mp h⟩)
  have hx := card_le_card hh
  have hy := diff_size (A ∩ B) D
  have hz : D.card ≤ 2 := double_bound s
  have hw := intersection_bound A B
  omega

#print axioms starts_count

omit [NeZero n] in
/-- A resource lies in the available set without repeated labels. -/
def Clean (A : Finset (ZMod n)) (U : Multiset (ZMod n)) : Prop :=
  U.Nodup ∧ ∀ x ∈ U, x ∈ A

omit [NeZero n] in
private lemma clean_two {A : Finset (ZMod n)} {u v : ZMod n}
    (hu : u ∈ A) (hv : v ∈ A) (hne : u ≠ v) :
    Clean A ({u} + {v}) := by
  simp [Clean,hu,hv,hne]

omit [NeZero n] in
private lemma clean_append {A : Finset (ZMod n)} {U W : Multiset (ZMod n)}
    (hu : Clean A U) (hw : Clean (A \ U.toFinset) W) : Clean A (U+W) := by
  refine ⟨Multiset.nodup_add.mpr ⟨hu.1,hw.1,Multiset.disjoint_left.mpr ?_⟩,?_⟩
  · exact fun h h' => (mem_sdiff.mp (hw.2 _ h')).2 (Multiset.mem_toFinset.mpr h)
  · intro a ha
    rcases Multiset.mem_add.mp ha with h|h
    · exact hu.2 _ h
    · exact (mem_sdiff.mp (hw.2 _ h)).1

omit [NeZero n] in
private lemma after_bound (A : Finset (ZMod n)) (U : Multiset (ZMod n)) :
    A.card ≤ (A \ U.toFinset).card + U.card := by
  exact (diff_size _ _).trans (Nat.add_le_add_left (Multiset.toFinset_card_le _) _)

omit [NeZero n] in
def Signed (U : Multiset (ZMod n)) : Prop := ∀ a ∈ U, ∀ b ∈ U, a ≠ -b

omit [NeZero n] in
private lemma signed_two {u v : ZMod n} (hu : u ≠ -u) (hv : v ≠ -v) (huv : u ≠ -v) :
    Signed ({u}+{v}) := by
  have hvu : v ≠ -u := fun h => huv (by rw [h,neg_neg])
  simp [Signed,hu,hv,huv,hvu]

omit [NeZero n] in
private lemma signed_append {U W : Multiset (ZMod n)} (hu : Signed U) (hw : Signed W)
    (h : ∀ x ∈ W, ∀ y ∈ U, x ≠ -y) : Signed (U+W) := by
  intro x hx y hy
  rcases Multiset.mem_add.mp hx with h₁|h₁ <;> rcases Multiset.mem_add.mp hy with h₂|h₂
  · exact hu x h₁ y h₂
  · exact fun he => h y h₂ x h₁ (by rw [he,neg_neg])
  · exact h x h₁ y h₂
  · exact hw x h₁ y h₂

private lemma select_a (A Z : Finset (ZMod n)) (x y z : ZMod n)
    (h : n-Z.card + 2 < A.card) :
    ∃ a ∈ A, a+y ∈ Z ∧ a ≠ x ∧ a+y ≠ z := by
  let B := univ.filter fun t => t+y ∉ Z
  have hb : B.card ≤ n-Z.card := miss_bound Z _ (fun _ _ h => add_right_cancel h)
  have hc : ({x,z-y} : Finset (ZMod n)).card ≤ 2 := card_le_two
  obtain ⟨a,ha,hn⟩ := find_off A (B ∪ {x,z-y})
    (lt_of_le_of_lt ((card_union_le ..).trans (Nat.add_le_add hb hc)) h)
  simp [B] at hn
  exact ⟨a,ha,hn.2.2,hn.1,fun he => hn.2.1 (eq_sub_iff_add_eq.mpr he)⟩

private lemma select_b (A Y : Finset (ZMod n)) (a z q : ZMod n) (hneq : q ≠ z)
    (h : 2*(n-Y.card) + 9 < A.card) :
    ∃ b ∈ A, a ≠ b ∧ Clean Y ({z-b}+{q-b}) ∧ Signed ({z-b}+{q-b}) := by
  let S := (A.erase a).image Neg.neg
  have hh : A.card ≤ S.card + 1 := by
    unfold S
    rw [card_image_of_injective _ neg_injective]
    by_cases hm : a ∈ A
    · rw [card_erase_of_mem hm]; omega
    · rw [erase_eq_of_notMem hm]; omega
  have hp : ({z,q} : Finset (ZMod n)).card = 2 := by simp [Ne.symm hneq]
  obtain ⟨t,ht,_,hm,hs⟩ := translate S Y univ {z,q} 0 (by
    rw [hp, card_univ, ZMod.card]; omega)
  obtain ⟨b,hb,rfl⟩ := mem_image.mp ht
  have hz : z ∈ ({z,q} : Finset (ZMod n)) := by simp
  have hq : q ∈ ({z,q} : Finset (ZMod n)) := by simp
  simp only [neg_add_eq_sub] at hm hs
  refine ⟨b,(mem_erase.mp hb).2,(mem_erase.mp hb).1.symm,
    clean_two (hm _ hz) (hm _ hq) (fun he => hneq (sub_left_inj.mp he.symm)),
    signed_two (hs _ hz _ hz) (hs _ hq _ hq) (hs _ hz _ hq)⟩

private lemma select_u (Y Z : Finset (ZMod n)) (a x v e q : ZMod n) (hneq : a ≠ x)
    (h : 2*(n-Y.card) + (n-Z.card) + 18 < n) :
    ∃ u : ZMod n, x+u ∈ Z ∧ x+u ≠ q ∧
      Clean (Y \ ({v}+{e} : Multiset (ZMod n)).toFinset) ({u}+{x+u-a}) ∧
      Signed ({u}+{x+u-a}) ∧
      (∀ r ∈ ({u}+{x+u-a} : Multiset (ZMod n)),
        ∀ s ∈ ({v}+{e} : Multiset (ZMod n)), r ≠ -s) := by
  let B : Finset (ZMod n) := {v,e,-v,-e}
  let P : Finset (ZMod n) := {0,x-a}
  have hB : B.card ≤ 4 := by
    refine (card_insert_le ..).trans (Nat.add_le_add_right ?_ 1)
    exact (card_insert_le ..).trans (Nat.add_le_add_right card_le_two 1)
  have hp : P.card = 2 := by simp [P,Ne.symm (sub_ne_zero.mpr hneq.symm)]
  have he := diff_size Y B
  have hz : Z.card ≤ (Z.erase q).card + 1 := by
    by_cases hm : q ∈ Z
    · rw [card_erase_of_mem hm]; omega
    · rw [erase_eq_of_notMem hm]; omega
  obtain ⟨u,_,hp',hm,hs⟩ := translate univ (Y \ B) (Z.erase q) P x
    (by rw [hp,card_univ,ZMod.card]; omega)
  have h₁ : 0 ∈ P := by simp [P]
  have h₂ : x-a ∈ P := by simp [P]
  have hc : u + (x-a) = x+u-a := by abel
  have hu := hm _ h₁
  have hw := hm _ h₂
  have h₃ := hs _ h₁ _ h₁
  have h₄ := hs _ h₂ _ h₂
  have h₅ := hs _ h₁ _ h₂
  simp only [hc,add_zero] at hu hw h₃ h₄ h₅
  have hne : u ≠ x+u-a := by
    intro hh
    exact hneq (add_right_cancel ((add_comm a u).trans (eq_sub_iff_add_eq.mp hh)))
  obtain ⟨hneq',hp''⟩ := mem_erase.mp hp'
  simp [B] at hu hw
  refine ⟨u,hp'',hneq',clean_two ?_ ?_ hne,signed_two h₃ h₄ h₅,?_⟩
  · simp [hu]
  · simp [hw]
  · simp [hu,hw]

/-- Initial step for any three labels. The four new columns are
distinct up to sign, including exclusion of self-negatives. -/
theorem initial (A Y Z : Finset (ZMod n)) (x y z : ZMod n)
    (h : 2*(n-Y.card)+(n-Z.card)+18 < A.card) :
    ∃ a b u : ZMod n, Clean A ({a}+{b}) ∧ Clean Z ({x+u}+{a+y}) ∧
      Clean Y (({u}+{z-b})+({x+u-a}+{a+y-b})) ∧
      Signed (({u}+{z-b})+({x+u-a}+{a+y-b})) := by
  obtain ⟨a,ha,hq,hax,hqz⟩ := select_a A Z x y z (by omega)
  obtain ⟨b,hb,hab,hv,sv⟩ := select_b A Y a z (a+y) hqz (by omega)
  have hA := card_le_univ A
  rw [ZMod.card] at hA
  obtain ⟨u,hp,hpq,hu,su,hs⟩ := select_u Y Z a x (z-b) (a+y-b) (a+y) hax (by omega)
  have he : (({u}+{z-b})+({x+u-a}+{a+y-b}) : Multiset (ZMod n)) =
      ({z-b}+{a+y-b})+({u}+{x+u-a}) := by ac_rfl
  refine ⟨a,b,u,clean_two ha hb hab,clean_two hp hq hpq,?_,?_⟩
  · rw [he]; exact clean_append hv hu
  · rw [he]; exact signed_append sv su hs

#print axioms initial

/-- A perfect matching on the specified multisets, so no row label is
required to be unique. The constructors record only valid cells. -/
inductive Covers : Multiset (ZMod n) → Multiset (ZMod n) → Multiset (ZMod n) → Prop
  | nil : Covers 0 0 0
  | cell (a b : ZMod n) : Covers {a} {b} {a+b}
  | add {X Y Z U V W} : Covers X Y Z → Covers U V W → Covers (X+U) (Y+V) (Z+W)

omit [NeZero n] in
theorem counts {X Y Z : Multiset (ZMod n)} (h : Covers X Y Z) :
    X.card = Y.card ∧ X.card = Z.card ∧ X.sum + Y.sum = Z.sum := by
  induction h with
  | nil => simp
  | cell => simp
  | add _ _ hx hy =>
    simp only [Multiset.card_add,Multiset.sum_add]
    exact ⟨by omega,by omega,by rw [← hx.2.2, ← hy.2.2]; ac_rfl⟩

#print axioms counts

omit [NeZero n] in
private lemma cell {x y z : ZMod n} (h : x+y=z) : Covers {x} {y} {z} :=
  h ▸ Covers.cell x y

/-- Explicit slack for k more deletions in each part. -/
structure Room (A Y Z : Finset (ZMod n)) (k : ℕ) : Prop where
  init : 2*(n-Y.card)+(n-Z.card)+18+4*k < A.card
  walk : 3*(n-Y.card)+20+3*k < n
  swap : 3*n+4*k < 2*A.card + 2*Z.card

omit [NeZero n] in
private lemma restrict {A Y Z : Finset (ZMod n)} {k : ℕ} (hr : Room A Y Z (4*(k+1)))
    {X W O : Multiset (ZMod n)}
    (hx : X.card ≤ 4) (hw : W.card ≤ 4) (ho : O.card ≤ 4) :
    Room (A \ X.toFinset) (Y \ W.toFinset) (Z \ O.toFinset) (4*k) := by
  have := after_bound A X
  have := after_bound Y W
  have := after_bound Z O
  obtain ⟨hi,hw',hs⟩ := hr
  constructor <;> omega

/-- One switch. The two new row and output labels are fresh when A
and Z have already had the forbidden labels removed. -/
theorem swap (A Z : Finset (ZMod n)) (r u s v : ZMod n)
    (hr : r ≠ u) (hc : r ≠ v) (hopp : u-r = s-v)
    (h : 3*n < 2*A.card + 2*Z.card) :
    ∃ X O : Multiset (ZMod n), Clean A X ∧ Clean Z O ∧ X.card = 2 ∧ O.card = 2 ∧
      Covers X ({r}+{s}) O ∧ Covers X ({u}+{v}) O := by
  let d := u-r
  have hd : d ≠ 0 := sub_ne_zero.mpr hr.symm
  have h₁ : r+d = u := add_sub_cancel .. 
  have h₂ : v+d = s := by unfold d; rw [hopp,add_sub_cancel]
  have hh := switch_count A Z r v d
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 <
    (Z.filter fun w => w+d ∈ Z ∧ w-r ∈ A ∧ w-v ∈ A).card by omega)
  obtain ⟨hw,hwd,hf,hg⟩ := mem_filter.mp hw
  have hfg : w-r ≠ w-v := fun h => hc (sub_right_inj.mp h)
  have hww : w ≠ w+d := fun h => hd (add_left_cancel (h.symm.trans (add_zero w).symm))
  obtain ⟨e₁,e₂,e₃,e₄⟩ := switch_cells r v w d
  rw [h₁] at e₃
  rw [h₂] at e₂
  refine ⟨_,_,clean_two hf hg hfg,clean_two hw hwd hww,by simp,by simp,
    (cell e₁).add (cell e₂),?_⟩
  rw [add_comm ({w} : Multiset (ZMod n))]
  exact (cell e₃).add (cell e₄)

#print axioms swap

/-- Three consecutive translated walk positions. The final position
can coincide with the first. A and B are the two previous tails. -/
theorem walk (Y : Finset (ZMod n)) (r s d e : ZMod n)
    (hd : d ≠ 0) (he : e ≠ 0) (h : 3*(n-Y.card) + 20 < n) :
    ∃ a b c : ZMod n, a ∈ Y ∧ b ∈ Y ∧ c ∈ Y ∧ r ≠ a ∧ s ≠ b ∧
      a ≠ b ∧ b ≠ c ∧ b-a = d ∧ c-b = e ∧ Signed (({a}+{b})+{c}) := by
  let P : Finset (ZMod n) := {0,d,d+e}
  have hp : P.card ≤ 3 := (card_insert_le ..).trans (Nat.add_le_add_right card_le_two 1)
  let S : Finset (ZMod n) := univ \ {r,s-d}
  have hs : n ≤ S.card + 2 := by
    have hu := diff_size univ ({r,s-d} : Finset (ZMod n))
    rw [card_univ,ZMod.card] at hu
    exact hu.trans (Nat.add_le_add_left card_le_two _)
  have hu : (n-(univ : Finset (ZMod n)).card) + P.card*(n-Y.card) + 2*P.card*P.card < S.card := by
    have h₁ := Nat.mul_le_mul_right (n-Y.card) hp
    have h₂ := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hp) hp
    rw [card_univ,ZMod.card]
    omega
  obtain ⟨a,ha,_,hm,hsg⟩ := translate S Y univ P 0 hu
  have h₀ : 0 ∈ P := by simp [P]
  have h₁ : d ∈ P := by simp [P]
  have h₂ : d+e ∈ P := by simp [P]
  have has := mem_sdiff.mp ha
  have har : r ≠ a := fun heq => has.2 (by simp [heq])
  have hsb : s ≠ a+d := fun heq => has.2 (by simp [heq])
  have hab : a ≠ a+d := fun heq => hd (add_left_cancel (heq.symm.trans (add_zero a).symm))
  have hbc : a+d ≠ a+(d+e) := fun heq =>
    he (add_left_cancel ((add_left_cancel heq.symm).trans (add_zero d).symm))
  refine ⟨a,a+d,a+(d+e),by simpa using hm _ h₀,hm _ h₁,hm _ h₂,
    har,hsb,hab,hbc,by abel,by abel,?_⟩
  have lift (x) (hx : x ∈ (({a}+{a+d})+{a+(d+e)} : Multiset (ZMod n))) :
      ∃ p ∈ P, x = a+p := by
    simp only [Multiset.mem_add,Multiset.mem_singleton] at hx
    rcases hx with (rfl|rfl)|rfl
    · exact ⟨_,h₀,(add_zero _).symm⟩
    · exact ⟨_,h₁,rfl⟩
    · exact ⟨_,h₂,rfl⟩
  intro x hx y hy
  obtain ⟨p,hp',rfl⟩ := lift x hx
  obtain ⟨q,hq',rfl⟩ := lift y hy
  exact hsg _ hp' _ hq'

#print axioms walk

abbrev Arrow (n : ℕ) := ZMod n × ZMod n
abbrev Triple (n : ℕ) := ZMod n × ZMod n × ZMod n

def collect {ι : Type} (f : ι → ZMod n) : List ι → Multiset (ZMod n)
  | [] => 0
  | a :: l => {f a} + collect f l

def tails (l : List (Arrow n)) := collect Prod.fst l
def heads (l : List (Arrow n)) := collect Prod.snd l
def delta (l : List (Arrow n)) := (heads l).sum - (tails l).sum
def regular (l : List (Arrow n)) := ∀ p ∈ l, p.1 ≠ p.2

omit [NeZero n] in
private lemma collect_append {ι : Type} (f : ι → ZMod n) (l r : List ι) :
    collect f (l++r) = collect f l + collect f r := by
  induction l with
  | nil => simp [collect]
  | cons a l ih => simp [collect,ih]

omit [NeZero n] in
private lemma delta_append (l r : List (Arrow n)) :
    delta (l++r) = delta l + delta r := by
  simp only [delta,tails,heads,collect_append,Multiset.sum_add]
  abel

omit [NeZero n] in
private lemma delta_step (p : Arrow n) (l : List (Arrow n)) :
    delta (p::l) = p.2-p.1 + delta l := by
  simp only [delta,tails,heads,collect,Multiset.sum_add,Multiset.sum_singleton]
  abel

omit [NeZero n] in
private lemma regular_cons (p : Arrow n) (l : List (Arrow n)) :
    regular (p::l) ↔ p.1 ≠ p.2 ∧ regular l := by simp [regular]

omit [NeZero n] in
private lemma covers_congr {X Y Z X' Y' Z' : Multiset (ZMod n)}
    (h : Covers X Y Z) (hx : X = X') (hy : Y = Y') (hz : Z = Z') : Covers X' Y' Z' := by
  rwa [← hx,← hy,← hz]

/-- Reduce two non-loop pairs to at most one. We introduce the walk
a → b → c with the two input differences. Each input is switched
against the reverse of its corresponding step. The only unserved
directed pair is a → c, omitted when a = c. -/
private lemma reduce_two (A Y Z : Finset (ZMod n)) (r u s v : ZMod n)
    (hr : r ≠ u) (hs : s ≠ v) (hw : 3*(n-Y.card)+20 < n)
    (hroom : 3*n+8 < 2*A.card+2*Z.card) :
    ∃ (X W O B J : Multiset (ZMod n)) (L : List (Arrow n)),
      Clean A X ∧ Clean Y W ∧ Clean Z O ∧ X.card = 4 ∧ W.card ≤ 3 ∧ O.card = 4 ∧
      L.length ≤ 1 ∧ regular L ∧ delta L = (u-r)+(v-s) ∧
      B + tails L = W ∧ J + heads L = W ∧
      Covers X (({r}+{s}) + B) O ∧ Covers X (({u}+{v}) + J) O := by
  obtain ⟨a,b,c,ha,hb,hc,hra,hsb,hab,hbc,hba,hcb,_⟩ :=
    walk Y r s (u-r) (v-s) (sub_ne_zero.mpr hr.symm) (sub_ne_zero.mpr hs.symm) hw
  obtain ⟨X,O,hx,ho,h2x,h2o,hb₁,hj₁⟩ := swap A Z r u b a hr hra hba.symm (by omega)
  have hA := after_bound A X
  have hZ := after_bound Z O
  obtain ⟨X',O',hx',ho',h2x',h2o',hb₂,hj₂⟩ :=
    swap (A \ X.toFinset) (Z \ O.toFinset) s v c b hs hsb hcb.symm (by omega)
  have hbase : Covers (X+X') (({r}+{s})+({b}+{c})) (O+O') :=
    covers_congr (hb₁.add hb₂) rfl (by ac_rfl) rfl
  have haug : Covers (X+X') (({u}+{v})+({a}+{b})) (O+O') :=
    covers_congr (hj₁.add hj₂) rfl (by ac_rfl) rfl
  have h4x : (X+X').card = 4 := by rw [Multiset.card_add,h2x,h2x']
  have h4o : (O+O').card = 4 := by rw [Multiset.card_add,h2o,h2o']
  have he : (u-r)+(v-s) = c-a := by rw [← hba, ← hcb]; abel
  by_cases hac : a = c
  · subst c
    refine ⟨_,_,_,_,_,[],clean_append hx hx',clean_two ha hb hab,clean_append ho ho',
      h4x,by simp,h4o,by simp,by simp [regular],?_,?_,?_,hbase,haug⟩
    · simp [he,delta,heads,tails,collect]
    · simp only [tails,collect,add_zero]; ac_rfl
    · simp [heads,collect]
  · have hclean : Clean Y (({a}+{b})+{c}) := by
      apply clean_append (clean_two ha hb hab)
      simp [Clean,hc,Ne.symm hac,hbc.symm]
    refine ⟨_,_,_,_,_,[(a,c)],clean_append hx hx',hclean,clean_append ho ho',
      h4x,by simp,h4o,by simp,by simp [regular,hac],?_,?_,?_,hbase,haug⟩
    · simp [he,delta,heads,tails,collect]
    · simp only [tails,collect,add_zero]; ac_rfl
    · simp [heads,collect]

omit [NeZero n] in
private lemma combine {A B X X' W W' O O' :
    Multiset (ZMod n)} {r s : ZMod n}
    (h : Covers X (({r}+{s})+B) O)
    (h' : Covers X' ((A+W')+W) O') :
    Covers (X+X') (({r}+({s}+W'))+((B+A)+W)) (O+O') := by
  exact covers_congr (h.add h') rfl (by ac_rfl) rfl

/-- Discharge any zero-sum list of nonloop demands using at most four
new rows and outputs per demand. No ordering assumptions are needed. -/
theorem cancel_pairs (k : ℕ) (A Y Z : Finset (ZMod n)) (l : List (Arrow n))
    (hk : l.length ≤ k) (hroom : Room A Y Z (4*k)) (hr : regular l) (hz : delta l = 0) :
    ∃ X W O : Multiset (ZMod n), Clean A X ∧ Clean Y W ∧ Clean Z O ∧
      X.card ≤ 4*l.length ∧ Covers X (tails l + W) O ∧ Covers X (heads l + W) O := by
  induction k generalizing A Y Z l with
  | zero =>
    have hl : l = [] := List.length_eq_zero_iff.mp (by omega)
    subst l
    exact ⟨0,0,0,by simp [Clean,tails,heads,collect,Covers.nil]⟩
  | succ k ih =>
    match l with
    | [] => exact ⟨0,0,0,by simp [Clean,tails,heads,collect,Covers.nil]⟩
    | [(r,u)] =>
      have hn : r ≠ u := (regular_cons ..).mp hr |>.1
      simp [delta,heads,tails,collect] at hz
      exact (hn (sub_eq_zero.mp hz).symm).elim
    | (r,u)::(s,v)::ps =>
      obtain ⟨hr₁,hr₂⟩ := (regular_cons ..).mp hr
      obtain ⟨hs₁,hs₂⟩ := (regular_cons ..).mp hr₂
      obtain ⟨X,W,O,B,J,L,hx,hw,ho,h4x,h3w,h4o,hl,hlr,hld,hb,hj,hbase,haug⟩ :=
        reduce_two A Y Z r u s v hr₁ hs₁ (by have := hroom.walk; omega)
          (by have := hroom.swap; omega)
      have hroom' := restrict (X := X) (W := W) (O := O) hroom (by omega) (by omega) (by omega)
      have hreg : regular (L++ps) := by
        intro p hp
        rcases List.mem_append.mp hp with h|h
        · exact hlr p h
        · exact hs₂ p h
      have hzero : delta (L++ps) = 0 := by
        rw [delta_append, hld, add_assoc]
        rwa [delta_step, delta_step] at hz
      simp only [List.length_cons] at hk ⊢
      obtain ⟨X',W',O',hx',hw',ho',hcnt,hbase',haug'⟩ :=
        ih _ _ _ (L++ps) (by rw [List.length_append]; omega) hroom' hreg hzero
      rw [List.length_append] at hcnt
      refine ⟨_,_,_,clean_append hx hx', clean_append hw hw',clean_append ho ho',?_,?_,?_⟩
      · rw [Multiset.card_add]; omega
      · rw [show tails (L++ps) = tails L + tails ps from collect_append ..] at hbase'
        have h := combine hbase hbase'
        rw [hb] at h
        exact h
      · rw [show heads (L++ps) = heads L + heads ps from collect_append ..] at haug'
        have h := combine haug haug'
        rw [hj] at h
        exact h

#print axioms cancel_pairs

def rows (S : List (Triple n)) := collect Prod.fst S
def cols (S : List (Triple n)) := collect (fun t => t.2.1) S
def outs (S : List (Triple n)) := collect (fun t => t.2.2) S
def charge (S : List (Triple n)) := (rows S).sum + (cols S).sum - (outs S).sum

omit [NeZero n] in
private lemma charge_step (x y z : ZMod n) (S : List (Triple n)) :
    charge ((x,y,z)::S) = (x+y-z)+charge S := by
  simp only [charge,rows,cols,outs,collect,Multiset.sum_add,Multiset.sum_singleton]
  abel

omit [NeZero n] in
private lemma nonloops {u v c e : ZMod n} {Y : Finset (ZMod n)}
    (hy : Clean Y (({u}+{v}) + ({c}+{e}))) : u ≠ c ∧ v ≠ e := by
  have hd : ∀ {p : ZMod n}, p ∈ ({u}+{v} : Multiset _) → p ∉ ({c}+{e} : Multiset _) :=
    Multiset.disjoint_left.mp (Multiset.nodup_add.mp hy.1).2.2
  exact ⟨fun h => hd (show u ∈ ({u}+{v} : Multiset _) by simp) (by simp [h]),
    fun h => hd (show v ∈ ({u}+{v} : Multiset _) by simp) (by simp [h])⟩

omit [NeZero n] in
private lemma attach_base (a b c e p q u v : ZMod n) (ha : a+c = p) (hb : b+e = q)
    (X W O T : Multiset (ZMod n)) (h : Covers X (({u}+({v}+T))+W) O) :
    Covers (({a}+{b})+X) (T+((({u}+{v})+({c}+{e}))+W)) (({p}+{q})+O) :=
  covers_congr (((cell ha).add (cell hb)).add h) rfl (by ac_rfl) rfl

omit [NeZero n] in
private lemma attach_aug (x y z a b c e p q u v : ZMod n) (hx : x+u = p) (ha : a+y = q)
    (hb : b+v = z) (X W O T L M N : Multiset (ZMod n))
    (h : Covers (X+L) ((({c}+({e}+T))+W)+M) (O+N)) :
    Covers ((({a}+{b})+X)+({x}+L)) ((T+((({u}+{v})+({c}+{e}))+W))+({y}+M))
      ((({p}+{q})+O)+({z}+N)) :=
  covers_congr ((((cell hx).add (cell ha)).add (cell hb)).add h)
    (by ac_rfl) (by ac_rfl) (by ac_rfl)

private lemma with_demands (S : List (Triple n)) (l : List (Arrow n)) (A Y Z : Finset (ZMod n))
    (hr : Room A Y Z (4*(3*S.length + l.length))) (hreg : regular l)
    (hz : charge S + delta l = 0) :
    ∃ X W O : Multiset (ZMod n), Clean A X ∧ Clean Y W ∧ Clean Z O ∧
      X.card ≤ 10*S.length + 4*l.length ∧ Covers X (tails l + W) O ∧
      Covers (X + rows S) ((heads l + W) + cols S) (O + outs S) := by
  induction S generalizing l A Y Z with
  | nil =>
    have hd : delta l = 0 := by simpa [charge,rows,cols,outs,collect] using hz
    simp only [List.length_nil,mul_zero,zero_add] at hr
    simpa [rows,cols,outs,collect] using cancel_pairs l.length A Y Z l le_rfl hr hreg hd
  | cons t S ih =>
    obtain ⟨x,y,z⟩ := t
    obtain ⟨a,b,u,hx,ho,hw,_⟩ := initial A Y Z x y z (by have := hr.init; omega)
    let v := z-b
    let c := x+u-a
    let e := a+y-b
    let X : Multiset (ZMod n) := {a}+{b}
    let W : Multiset (ZMod n) := ({u}+{v})+({c}+{e})
    let O : Multiset (ZMod n) := {x+u}+{a+y}
    let l' : List (Arrow n) := (u,c)::(v,e)::l
    have hlen : l'.length = l.length + 2 := by simp [l']
    have hh : 3*((x,y,z)::S).length+l.length = 3*S.length+l'.length+1 := by
      rw [List.length_cons]; omega
    rw [hh] at hr
    have hroom := restrict (X := X) (W := W) (O := O) hr (by simp [X]) (by simp [W])
      (by simp [O])
    obtain ⟨huc,hve⟩ := nonloops hw
    have hreg' : regular l' := (regular_cons ..).mpr ⟨huc,(regular_cons ..).mpr ⟨hve,hreg⟩⟩
    have hzero : charge S + delta l' = 0 := by
      rw [charge_step] at hz
      unfold l'
      rw [delta_step,delta_step]
      change charge S + ((c-u)+((e-v)+delta l)) = 0
      have hd : (c-u)+(e-v) = x+y-z := initial_differences x y z a b u
      rw [← add_assoc (c-u),hd]
      calc
        _ = (x+y-z+charge S)+delta l := by ac_rfl
        _ = 0 := hz
    obtain ⟨X',W',O',hx',hw',ho',hcnt,hbase,haug⟩ := ih l' _ _ _ hroom hreg' hzero
    refine ⟨X+X',W+W',O+O',clean_append hx hx',clean_append hw hw',
      clean_append ho ho',?_,?_,?_⟩
    · rw [Multiset.card_add,show X.card = 2 by simp [X],List.length_cons]
      omega
    · exact attach_base a b c e _ _ u v (add_sub_cancel ..) (add_sub_cancel ..)
        X' W' O' (tails l) hbase
    · exact attach_aug x y z a b c e _ _ u v rfl rfl (add_sub_cancel ..)
        X' W' O' (heads l) (rows S) (cols S) (outs S) haug

/-- A prescribed zero-charge list can be absorbed with at most ten
auxiliary vertices per triple per part. A, Y, Z are the currently
available labels, so prescribed and previously reserved labels may
all be removed before invocation. The three slack inequalities in
Room are checked only once, before any choices are made. -/
theorem private_absorber (S : List (Triple n)) (A Y Z : Finset (ZMod n))
    (hr : Room A Y Z (12*S.length)) (hz : charge S = 0) :
    ∃ X W O : Multiset (ZMod n), Clean A X ∧ Clean Y W ∧ Clean Z O ∧
      X.card = W.card ∧ X.card = O.card ∧ X.card ≤ 10*S.length ∧
      Covers X W O ∧ Covers (X+rows S) (W+cols S) (O+outs S) := by
  obtain ⟨X,W,O,hx,hw,ho,hc,hbase,haug⟩ := with_demands S [] A Y Z
    (by simpa [← mul_assoc] using hr) (by simp [regular])
    (by simp [hz,delta,heads,tails,collect])
  simp only [tails,heads,collect,zero_add] at hbase haug
  exact ⟨X,W,O,hx,hw,ho,(counts hbase).1,(counts hbase).2.1,by simpa using hc,hbase,haug⟩

#print axioms private_absorber

omit [NeZero n] in
/-- Every potential template triple has charge zero, regardless of
whether the three first labels make a cell. -/
theorem reflected_charge (s x y z : ZMod n) :
    charge [(x,y,z),(s-x,-y,s-z)] = 0 := by
  rw [charge_step,charge_step]
  simp only [charge,rows,cols,outs,collect,Multiset.sum_zero]
  abel

#print axioms reflected_charge

omit [NeZero n] in
private lemma spend {A Y Z : Finset (ZMod n)} {a b : ℕ} (hr : Room A Y Z a)
    {X W O : Multiset (ZMod n)}
    (hx : X.card+b ≤ a) (hw : W.card+b ≤ a) (ho : O.card+b ≤ a) :
    Room (A \ X.toFinset) (Y \ W.toFinset) (Z \ O.toFinset) b := by
  have := after_bound A X
  have := after_bound Y W
  have := after_bound Z O
  obtain ⟨hi,hw',hs⟩ := hr
  constructor <;> omega

/-- Reserve one disjoint private absorber for every candidate edge
before its use is known. For every selected subfamily the same bank
admits a cover enlarged by exactly the corresponding slot endpoints.
The caller removes all slot labels from A, Y, Z once, before reservation. -/
theorem private_bank {E : Type} [DecidableEq E] (F : Finset E) (S : E → List (Triple n))
    (hS : ∀ i ∈ F, (S i).length = 2 ∧ charge (S i) = 0)
    (A Y Z : Finset (ZMod n)) (h : Room A Y Z (20*F.card+24)) :
    ∃ X W O : Multiset (ZMod n), Clean A X ∧ Clean Y W ∧ Clean Z O ∧
      X.card = W.card ∧ X.card = O.card ∧ X.card ≤ 20*F.card ∧
      ∀ D ⊆ F, Covers (X+∑ i ∈ D, rows (S i)) (W+∑ i ∈ D, cols (S i))
        (O+∑ i ∈ D, outs (S i)) := by
  induction F using Finset.induction_on generalizing A Y Z with
  | empty =>
    refine ⟨0,0,0,by simp [Clean],by simp [Clean],by simp [Clean],rfl,rfl,by simp,?_⟩
    intro D hd
    have := subset_empty.mp hd
    subst D
    simp [Covers.nil]
  | @insert e F he ih =>
    rw [card_insert_of_notMem he] at h ⊢
    obtain ⟨hlen,hz⟩ := hS e (mem_insert_self ..)
    have hroom : Room A Y Z (12*(S e).length) := by
      rw [hlen]
      obtain ⟨hi,hw,hs⟩ := h
      constructor <;> omega
    obtain ⟨X,W,O,hx,hw,ho,hxw,hxo,hc,hbase,haug⟩ := private_absorber (S e) A Y Z hroom hz
    rw [hlen] at hc
    have hrem := spend (b := 20*F.card+24) (X := X) (W := W) (O := O) h
      (by omega) (by omega) (by omega)
    obtain ⟨X',W',O',hx',hw',ho',hxw',hxo',hc',huse⟩ :=
      ih (fun i hi => hS i (mem_insert_of_mem hi)) _ _ _ hrem
    refine ⟨_,_,_,clean_append hx hx',clean_append hw hw',clean_append ho ho',
      by simp only [Multiset.card_add]; omega,by simp only [Multiset.card_add]; omega,
      by rw [Multiset.card_add]; omega,?_⟩
    intro D hd
    by_cases hm : e ∈ D
    · have he' : D.erase e ⊆ F := by
        intro i hi
        exact (mem_insert.mp (hd (mem_erase.mp hi).2)).resolve_left (mem_erase.mp hi).1
      have h' := haug.add (huse _ he')
      rw [show (∑ i ∈ D, outs (S i)) = outs (S e) + ∑ i ∈ D.erase e, outs (S i)
        from (add_sum_erase D _ hm).symm,
        show (∑ i ∈ D, rows (S i)) = rows (S e) + ∑ i ∈ D.erase e, rows (S i)
        from (add_sum_erase D _ hm).symm,
        show (∑ i ∈ D, cols (S i)) = cols (S e) + ∑ i ∈ D.erase e, cols (S i)
        from (add_sum_erase D _ hm).symm]
      exact covers_congr h' (by ac_rfl) (by ac_rfl) (by ac_rfl)
    · have he' : D ⊆ F := by
        intro i hi
        exact (mem_insert.mp (hd hi)).resolve_left (fun heq => hm (heq ▸ hi))
      exact covers_congr (hbase.add (huse _ he')) (by ac_rfl) (by ac_rfl) (by ac_rfl)

#print axioms private_bank

end Absorbers.Private
end

/- Centers.lean -/
/-! Deterministic selection of distinct reflection centers and partners. -/
open Finset Filter
noncomputable section
namespace Absorbers.Centers

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]

def choices (A C : Finset G) (a : G) := C.filter fun s => s-a ∈ A

private def weight (A C : Finset G) (a : G) : ℝ :=
  (1/2 : ℝ) ^ (choices A C a).card

private lemma improve (A C : Finset G) (ha : Fintype.card G ≤ 2*A.card)
    (hc : 4*C.card ≤ Fintype.card G) :
    ∃ s ∉ C, ∑ a ∈ A, weight A (insert s C) a ≤ (7/8) * ∑ a ∈ A, weight A C a := by
  let N := Fintype.card G
  let W := ∑ a ∈ A, weight A C a
  have hn : 0 < N := Fintype.card_pos
  have hw : 0 < W := by
    apply sum_pos (fun a _ => pow_pos (by norm_num : (0:ℝ) < 1/2) _)
    exact card_pos.mp (by unfold N at hn; omega)
  let gain := fun (s : G) => ∑ a ∈ A, if s ∉ C ∧ s-a ∈ A then weight A C a else 0
  have hmean (a) (_ : a ∈ A) :
      (N:ℝ)/4 * weight A C a ≤
        ∑ s : G, if s ∉ C ∧ s-a ∈ A then weight A C a else 0 := by
    let T := A.image fun b => b+a
    have ht : T.card = A.card := card_image_of_injective _ (fun _ _ h => add_right_cancel h)
    have hs : T \ C ⊆ univ.filter (fun s => s ∉ C ∧ s-a ∈ A) := by
      intro s h
      obtain ⟨ht',hn'⟩ := mem_sdiff.mp h
      obtain ⟨b,hb,rfl⟩ := mem_image.mp ht'
      exact mem_filter.mpr ⟨mem_univ _,hn',by simpa using hb⟩
    have hh : N ≤ 4 * (univ.filter (fun s => s ∉ C ∧ s-a ∈ A)).card := by
      have := card_le_card hs
      have := card_sdiff_add_card T C
      have := card_le_card (show T ⊆ T ∪ C from subset_union_left)
      unfold N
      omega
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by unfold weight; positivity)
    rw [div_le_iff₀ (by norm_num),mul_comm]
    exact_mod_cast hh
  obtain ⟨s,_,hs⟩ := exists_max_image univ gain univ_nonempty
  have hm : (N:ℝ)/4 * W ≤ ∑ t, gain t := by
    unfold W gain
    rw [mul_sum, sum_comm (s := univ)]
    exact sum_le_sum hmean
  have hu : (∑ t, gain t) ≤ (N:ℝ)*gain s := by
    simpa only [sum_const, nsmul_eq_mul, card_univ] using sum_le_sum hs
  have hlo : W/4 ≤ gain s := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < N by positivity)
    linarith
  have hsc : s ∉ C := by
    intro h
    have hz : gain s = 0 := by simp [gain,h]
    linarith
  have he (a) (_ : a ∈ A) :
      weight A (insert s C) a =
        weight A C a - (1/2) * (if s ∉ C ∧ s-a ∈ A then weight A C a else 0) := by
    unfold weight choices
    by_cases hx : s-a ∈ A
    · simp [hx,hsc, filter_insert,card_insert_of_notMem,pow_succ]
      ring
    · simp [hx,filter_insert]
  refine ⟨s,hsc,?_⟩
  rw [sum_congr rfl he, sum_sub_distrib, ← mul_sum]
  change W - 1/2 * gain s ≤ 7/8 * W
  linarith

private lemma iterate (A : Finset G) (ha : Fintype.card G ≤ 2*A.card)
    (l : ℕ) (hl : 4*l ≤ Fintype.card G) :
    ∃ C : Finset G, C.card = l ∧
      ∑ a ∈ A, weight A C a ≤ (7/8 : ℝ)^l * Fintype.card G := by
  induction l with
  | zero =>
    refine ⟨∅,rfl,?_⟩
    simpa [weight,choices] using (Nat.cast_le (α := ℝ)).mpr (card_le_univ A)
  | succ l ih =>
    obtain ⟨C,hc,h⟩ := ih (by omega)
    obtain ⟨s,hs,hh⟩ := improve A C ha (by omega)
    refine ⟨insert s C, by rw [card_insert_of_notMem hs,hc], hh.trans ?_⟩
    rw [pow_succ',mul_assoc]
    exact mul_le_mul_of_nonneg_left h (by norm_num)

/-- Choose ℓ before the group or the support. Each retained label has at
least 40 distinct centers reflecting it into A. The discarded labels
cost at most η |G|/2. -/
theorem centers (η : ℝ) (hη : 0 < η) :
    ∃ l : ℕ, 40 ≤ l ∧ ∀ {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G],
      ∀ A : Finset G, 4*l ≤ Fintype.card G → Fintype.card G ≤ 2*A.card →
      ∃ C A' : Finset G, C.card = l ∧ A' ⊆ A ∧
        ((A \ A').card : ℝ) ≤ η*Fintype.card G/2 ∧ ∀ a ∈ A', 40 ≤ (choices A C a).card := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 7/8) (by norm_num)
  obtain ⟨l,hl,h40⟩ := ((ht.eventually (gt_mem_nhds
    (show 0 < (1/2:ℝ)^40 * (η/2) by positivity))).and (eventually_ge_atTop 40)).exists
  refine ⟨l,h40,?_⟩
  intro G _ _ _ A hn ha
  obtain ⟨C,hc,hw⟩ := iterate A ha l hn
  let A' := A.filter fun a => 40 ≤ (choices A C a).card
  refine ⟨C,A',hc,filter_subset _ _,?_,fun _ h => (mem_filter.mp h).2⟩
  have hlow (a) (h : a ∈ A \ A') : (1/2:ℝ)^40 ≤ weight A C a := by
    have hlt : ¬ 40 ≤ (choices A C a).card :=
      fun hu => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨(mem_sdiff.mp h).1, hu⟩)
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have h := (sum_le_sum hlow).trans ((sum_le_sum_of_subset_of_nonneg sdiff_subset
    (fun a _ _ => by unfold weight; positivity)).trans hw)
  rw [sum_const,nsmul_eq_mul] at h
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < (1/2:ℝ)^40)
  change (7/8:ℝ)^l < _ at hl
  linarith [mul_le_mul_of_nonneg_right hl.le (Nat.cast_nonneg (Fintype.card G) :
    (0:ℝ) ≤ _)]

#print axioms centers

/-- All labels whose partners under all specified centers lie in Z. -/
def core (Z C : Finset G) :=
  Z.filter fun z => ∀ s ∈ C, s-z ∈ Z

theorem core_loss (Z C : Finset G) :
    (core Z C)ᶜ.card ≤ (C.card+1)*Zᶜ.card := by
  let bad := fun s : G => Zᶜ.image fun z => s-z
  have hsub : (core Z C)ᶜ ⊆ C.biUnion bad ∪ Zᶜ := by
    intro z hz
    by_cases h : z ∈ Z
    · have hf : ¬ ∀ s ∈ C, s-z ∈ Z :=
        fun he => mem_compl.mp hz (mem_filter.mpr ⟨h,he⟩)
      push Not at hf
      obtain ⟨s,hs,hn⟩ := hf
      exact mem_union_left _ (mem_biUnion.mpr ⟨s,hs,mem_image.mpr
        ⟨s-z,mem_compl.mpr hn,sub_sub_cancel ..⟩⟩)
    · exact mem_union_right _ (mem_compl.mpr h)
  apply ((card_le_card hsub).trans (card_union_le ..)).trans
  rw [add_mul,one_mul]
  refine Nat.add_le_add_right (card_biUnion_le.trans ?_) _
  simpa using sum_le_sum (s := C) (fun s _ => show (bad s).card ≤ Zᶜ.card from card_image_le)

#print axioms core_loss

/-- Pick a common center for one row and one output. A collision
in either class rules out at most one of the available centers. -/
theorem partner_choice (A Z C B D : Finset G) (a z : G)
    (hz : z ∈ core Z C) (h : B.card + D.card < (choices A C a).card) :
    ∃ s ∈ C, s-a ∈ A ∧ s-z ∈ Z ∧ s-a ∉ B ∧ s-z ∉ D := by
  let U := B.image fun u => u + a
  let V := D.image fun v => v + z
  have hu : U.card ≤ B.card := card_image_le
  have hv : V.card ≤ D.card := card_image_le
  have hs : ¬ choices A C a ⊆ U ∪ V := fun hsub =>
    (not_le.mpr h) ((card_le_card hsub).trans ((card_union_le ..).trans (Nat.add_le_add hu hv)))
  obtain ⟨s,hs',hn⟩ := not_subset.mp hs
  obtain ⟨hc,ha⟩ := mem_filter.mp hs'
  refine ⟨s,hc,ha,(mem_filter.mp hz).2 s hc,?_,?_⟩
  · intro hm
    exact hn (mem_union_left _ (mem_image.mpr ⟨s-a,hm,sub_add_cancel ..⟩))
  · intro hm
    exact hn (mem_union_right _ (mem_image.mpr ⟨s-z,hm,sub_add_cancel ..⟩))

#print axioms partner_choice

end Absorbers.Centers
end

/- Slots.lean -/
/-!
Simultaneous reservation for polynomially many families. Distinct
families can use the same slots. Independence is used only within one
family. The random experiment is an explicit finite product of laws.
-/
open Finset Filter
noncomputable section
namespace Absorbers.Slots
open scoped Classical

section Average
variable {Ω I : Type} [Fintype Ω]
private def mean (μ : Ω → ℝ) (f : Ω → ℝ) := ∑ o, μ o * f o

private lemma mean_const {μ : Ω → ℝ} (hs : ∑ o, μ o = 1) (r : ℝ) :
    mean μ (fun _ => r) = r := by rw [mean, ← sum_mul, hs, one_mul]

private lemma mean_add (μ f g : Ω → ℝ) :
    mean μ (fun o => f o + g o) = mean μ f + mean μ g := by
  simp only [mean, mul_add, sum_add_distrib]

private lemma mean_scale (μ f : Ω → ℝ) (r : ℝ) :
    mean μ (fun o => r * f o) = r * mean μ f := by
  simp only [mean, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

private lemma mean_sum (μ : Ω → ℝ) (s : Finset I) (f : I → Ω → ℝ) :
    mean μ (fun o => ∑ i ∈ s, f i o) = ∑ i ∈ s, mean μ (f i) := by
  simp only [mean, mul_sum]
  rw [sum_comm]

private lemma good_choice {μ f : Ω → ℝ} (hp : ∀ o, 0 ≤ μ o)
    (hs : ∑ o, μ o = 1) (h : mean μ f < 1) : ∃ o, f o < 1 := by
  by_contra! hn
  have he : (∑ o, μ o) ≤ mean μ f :=
    sum_le_sum fun o _ => le_mul_of_one_le_right (hp o) (hn o)
  linarith

end Average

section Independent
variable {V M J : Type} [Fintype V] [DecidableEq V] [Fintype M]

private def law (d : M → ℝ) (o : V → M) := ∏ v, d (o v)

omit [DecidableEq V] [Fintype M] in
private lemma law_nonneg {d : M → ℝ} (hd : ∀ x, 0 ≤ d x) (o : V → M) :
    0 ≤ law d o := prod_nonneg fun _ _ => hd _

private lemma law_sum {d : M → ℝ} (hs : ∑ x, d x = 1) :
    ∑ o : V → M, law d o = 1 := by
  unfold law
  rw [← Fintype.prod_sum (fun _ : V => d)]
  simp [hs]

private lemma one_coord {d : M → ℝ} (hs : ∑ x, d x = 1) (v : V) (f : M → ℝ) :
    mean (law d) (fun o => f (o v)) = mean d f := by
  let F := fun (w : V) (x : M) => if v = w then d x * f x else d x
  have he (o : V → M) : law d o * f (o v) = ∏ w, F w (o w) := by
    have hh (w : V) : F w (o w) = d (o w) * if v = w then f (o w) else 1 := by
      simp [F, mul_ite]
    simp_rw [hh]
    rw [prod_mul_distrib]
    simp [law]
  unfold mean
  simp_rw [he]
  rw [← Fintype.prod_sum F, prod_eq_single v]
  · simp [F]
  · intro w _ hw
    simpa [F, Ne.symm hw] using hs
  · simp

private def flipOn (U : Finset V) (o p : V → M) (v : V) := if v ∈ U then p v else o v

private def exchange (U : Finset V) : Equiv.Perm ((V → M) × (V → M)) :=
  let f := fun op : (V → M) × (V → M) => (flipOn U op.1 op.2,flipOn U op.2 op.1)
  have hi : Function.Involutive f := by
    intro op
    ext v <;> simp only [f,flipOn] <;> split <;> rfl
  ⟨f,f,hi,hi⟩

private def Reads (U : Finset V) (f : (V → M) → ℝ) : Prop :=
  ∀ o p, (∀ v ∈ U, o v = p v) → f o = f p

private lemma separate {d : M → ℝ} (hs : ∑ x, d x = 1)
    {U W : Finset V} {f g : (V → M) → ℝ}
    (hf : Reads U f) (hg : Reads W g) (hd : Disjoint U W) :
    mean (law d) (fun o => f o * g o) = mean (law d) f * mean (law d) g := by
  let a := fun op : (V → M) × (V → M) =>
    (law d op.1 * f op.1) * (law d op.2 * g op.2)
  have hw (o p : V → M) : law d (flipOn U o p) * law d (flipOn U p o) = law d o * law d p := by
    unfold law
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun v _ => ?_
    unfold flipOn
    split <;> simp [mul_comm]
  have he (o p : V → M) : a (exchange U (o,p)) = law d o * (law d p * (f p * g p)) := by
    have h₁ : f (flipOn U o p) = f p := hf _ _ fun v hv => if_pos hv
    have h₂ : g (flipOn U p o) = g p := hg _ _ fun v hv => if_neg (disjoint_right.mp hd hv)
    change law d (flipOn U o p) * f (flipOn U o p) *
      (law d (flipOn U p o) * g (flipOn U p o)) = _
    rw [h₁,h₂, mul_mul_mul_comm, hw, mul_assoc]
  have h := Equiv.sum_comp (exchange U) a
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  simp_rw [he, ← mul_sum, ← sum_mul, law_sum hs, one_mul] at h
  unfold mean
  simpa only [a, ← mul_sum, ← sum_mul] using h

private lemma independent_prod {d : M → ℝ} (hs : ∑ x, d x = 1)
    (s : Finset J) (U : J → Finset V) (f : J → (V → M) → ℝ)
    (hf : ∀ j ∈ s, Reads (U j) (f j))
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (U i) (U j)) :
    mean (law d) (fun o => ∏ j ∈ s, f j o) = ∏ j ∈ s, mean (law d) (f j) := by
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty, mean_const (law_sum hs)]
  | @insert i s hi ih =>
    have hg : Reads (s.biUnion U) (fun o => ∏ j ∈ s, f j o) := by
      intro o p h
      refine prod_congr rfl fun j hj => hf j (mem_insert_of_mem hj) o p ?_
      exact fun v hv => h v (mem_biUnion.mpr ⟨j,hj,hv⟩)
    have hdis : Disjoint (U i) (s.biUnion U) := by
      refine disjoint_left.mpr fun v hv hv' => ?_
      obtain ⟨j,hj,hj'⟩ := mem_biUnion.mp hv'
      exact disjoint_left.mp (hd i (mem_insert_self ..) j (mem_insert_of_mem hj)
        (by rintro rfl; contradiction)) hv hj'
    simp_rw [prod_insert hi]
    rw [separate hs (hf i (mem_insert_self ..)) hg hdis,
      ih (fun j hj => hf j (mem_insert_of_mem hj))
        (fun a ha b hb => hd a (mem_insert_of_mem ha) b (mem_insert_of_mem hb))]

private def rate : ℝ := 1/2 - Real.exp (-1)

private lemma rate_pos : 0 < rate := by
  unfold rate
  rw [Real.exp_neg, sub_pos, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
  have h := Real.add_one_lt_exp (show (1:ℝ) ≠ 0 by norm_num)
  norm_num at h ⊢
  linarith

private def score (p : ℝ) (s : Finset J) (a : J → (V → M) → ℝ) (o : V → M) :=
  Real.exp (s.card * (p/2) - ∑ j ∈ s, a j o)

private lemma exp_bound {d : M → ℝ} (hs : ∑ x, d x = 1)
    {p : ℝ} {f : (V → M) → ℝ} (hf : ∀ o, f o = 0 ∨ f o = 1)
    (hp : p ≤ mean (law d) f) :
    mean (law d) (fun o => Real.exp (p/2 - f o)) ≤ Real.exp (-rate*p) := by
  have h (o) : Real.exp (p/2 - f o) =
      Real.exp (p/2) * (1 + (Real.exp (-1) - 1) * f o) := by
    rcases hf o with ho|ho
    · simp [ho]
    · rw [ho, sub_eq_add_neg (p/2), Real.exp_add]
      ring
  simp_rw [h]
  rw [mean_scale, mean_add, mean_const (law_sum hs), mean_scale]
  have h₁ : Real.exp (-1) - 1 ≤ 0 := by
    have := rate_pos
    unfold rate at this
    linarith
  have h₂ := mul_le_mul_of_nonpos_left hp h₁
  calc
    _ ≤ Real.exp (p/2) * Real.exp ((Real.exp (-1) - 1) * p) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      linarith [Real.add_one_le_exp ((Real.exp (-1) - 1) * p)]
    _ = _ := by rw [← Real.exp_add]; congr 1; unfold rate; ring

private lemma score_bound {d : M → ℝ} (hd : ∀ x, 0 ≤ d x) (hs : ∑ x, d x = 1)
    (p : ℝ) (s : Finset J) (U : J → Finset V) (a : J → (V → M) → ℝ)
    (ha : ∀ j ∈ s, Reads (U j) (a j))
    (hbin : ∀ j ∈ s, ∀ o, a j o = 0 ∨ a j o = 1)
    (hp : ∀ j ∈ s, p ≤ mean (law d) (a j))
    (hdis : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (U i) (U j)) :
    mean (law d) (score p s a) ≤ Real.exp (s.card * (-rate*p)) := by
  let f := fun j o => Real.exp (p/2 - a j o)
  have he : score p s a = fun o => ∏ j ∈ s, f j o := by
    funext o
    unfold score f
    rw [← Real.exp_sum, sum_sub_distrib, sum_const,nsmul_eq_mul]
  have hf (j) (hj : j ∈ s) : Reads (U j) (f j) := by
    intro o q h
    unfold f
    rw [ha j hj o q h]
  rw [he, independent_prod hs s U f hf hdis, Real.exp_nat_mul, ← prod_const]
  refine prod_le_prod (fun j _ => sum_nonneg (fun o _ => ?_))
    (fun j hj => exp_bound hs (hbin j hj) (hp j hj))
  exact mul_nonneg (law_nonneg hd _) (Real.exp_pos _).le

end Independent

variable {S T V I J : Type} [DecidableEq V]

/-- A type is a reflection together with its vertex class. The two
coordinate maps must each be injective when the type is fixed. -/
structure System (S T V : Type) where
  kind : S → T
  first : S → V
  last : S → V
  distinct : ∀ s, first s ≠ last s
  first_inj : ∀ s u, kind s = kind u → first s = first u → s = u
  last_inj : ∀ s u, kind s = kind u → last s = last u → s = u

variable (D : System S T V)

def ends (s : S) := ({D.first s, D.last s} : Finset V)

def Separated (R : Finset S) : Prop :=
  ∀ s ∈ R, ∀ u ∈ R, s ≠ u → Disjoint (ends D s) (ends D u)

def support (R : Finset S) := R.biUnion (ends D)

variable [Fintype S] [Fintype T] [Fintype V] [DecidableEq T] [DecidableEq S]

private abbrev Color (T : Type) := Option (T × Bool)

private def paint (β : ℝ) : Color T → ℝ
  | none => 1 - 2 * Fintype.card T * β
  | some _ => β

omit [DecidableEq T] in
private lemma paint_sum (β : ℝ) : ∑ c : Color T, paint β c = 1 := by
  unfold Color
  rw [Fintype.sum_option]
  simp [paint]
  ring

omit [DecidableEq T] in
private lemma paint_pos {β : ℝ} (hb : 0 < β) (hc : 2 * Fintype.card T * β ≤ 1)
    (c : Color T) : 0 ≤ paint β c := by
  cases c
  · exact sub_nonneg.mpr hc
  · exact hb.le

private def kept (s : S) (o : V → Color T) : Prop :=
  o (D.first s) = some (D.kind s,true) ∧ o (D.last s) = some (D.kind s,false)

private def live (s : S) (o : V → Color T) : ℝ := if kept D s o then 1 else 0

private def selected (o : V → Color T) : Finset S := univ.filter fun s => kept D s o

omit [Fintype V] [Fintype T] [DecidableEq S] [DecidableEq T] in
private lemma selected_sep (o : V → Color T) : Separated D (selected D o) := by
  intro s hs u hu hne
  obtain ⟨h₁,h₂⟩ := (mem_filter.mp hs).2
  obtain ⟨h₃,h₄⟩ := (mem_filter.mp hu).2
  refine disjoint_left.mpr fun v hvs hvu => ?_
  simp only [ends,mem_insert,mem_singleton] at hvs hvu
  rcases hvs with rfl|rfl <;> rcases hvu with hv|hv
  · have h := h₁.symm.trans ((congrArg o hv).trans h₃)
    exact hne (D.first_inj _ _ (congrArg Prod.fst (Option.some.inj h)) hv)
  · have h := h₁.symm.trans ((congrArg o hv).trans h₄)
    simp at h
  · have h := h₂.symm.trans ((congrArg o hv).trans h₃)
    simp at h
  · have h := h₂.symm.trans ((congrArg o hv).trans h₄)
    exact hne (D.last_inj _ _ (congrArg Prod.fst (Option.some.inj h)) hv)

omit [Fintype S] [Fintype V] [Fintype T] [DecidableEq S] [DecidableEq T] in
private lemma live_reads (s : S) : Reads (ends D s) (live D s) := by
  intro o q h
  have he : kept D s o ↔ kept D s q := by
    unfold kept
    rw [h (D.first s) (by simp [ends]), h (D.last s) (by simp [ends])]
  by_cases hp : kept D s o
  · rw [live, live, if_pos hp, if_pos (he.mp hp)]
  · rw [live, live, if_neg hp, if_neg (mt he.mpr hp)]

omit [Fintype S] [DecidableEq S] in
private lemma live_mean (β : ℝ) (s : S) : mean (law (paint β)) (live D s) = β^2 := by
  let a := fun (b : Bool) (c : Color T) => if c = some (D.kind s,b) then (1:ℝ) else 0
  have he : live D s = fun o => a true (o (D.first s)) * a false (o (D.last s)) := by
    funext o
    by_cases h₁ : o (D.first s) = some (D.kind s,true) <;>
      by_cases h₂ : o (D.last s) = some (D.kind s,false) <;> simp [live, kept, a, h₁, h₂]
  have hr (v : V) (b : Bool) : Reads {v} (fun o => a b (o v)) :=
    fun _ _ h => congrArg (a b) (h v (mem_singleton_self _))
  have hav (b : Bool) : mean (paint β) (a b) = β := by simp [mean, a, mul_ite, paint]
  rw [he, separate (paint_sum β) (hr _ _) (hr _ _) (by simp [D.distinct]),
    one_coord (paint_sum β) _ (a true), one_coord (paint_sum β) _ (a false), hav,hav,sq]

private def allKept (R : Finset S) (o : V → Color T) := ∏ s ∈ R, live D s o

omit [Fintype S] [Fintype V] [Fintype T] [DecidableEq S] [DecidableEq T] in
private lemma all_reads (R : Finset S) : Reads (support D R) (allKept D R) := by
  intro o q h
  refine prod_congr rfl fun s hs => live_reads D s o q ?_
  exact fun v hv => h v (mem_biUnion.mpr ⟨s,hs,hv⟩)

omit [Fintype V] [Fintype T] [DecidableEq T] [DecidableEq V] in
private lemma all_iff (R : Finset S) (o : V → Color T) :
    allKept D R o = if R ⊆ selected D o then 1 else 0 := by
  split
  next h =>
    exact prod_eq_one fun s hs => if_pos (mem_filter.mp (h hs)).2
  next h =>
    obtain ⟨s,hs,hs'⟩ := not_subset.mp h
    exact prod_eq_zero hs (if_neg fun hk => hs' (mem_filter.mpr ⟨mem_univ _,hk⟩))

omit [Fintype S] [DecidableEq S] in
private lemma all_mean {β : ℝ} (hb : 0 < β) (hu : β ≤ 1) (R : Finset S)
    (hr : Separated D R) (hn : R.card ≤ 8) :
    β^16 ≤ mean (law (paint β)) (allKept D R) := by
  unfold allKept
  rw [independent_prod (paint_sum β) R (ends D) (live D) (fun s _ => live_reads D s) hr]
  simp_rw [live_mean, prod_const, ← pow_mul]
  exact pow_le_pow_of_le_one hb.le hu (by omega)

omit [DecidableEq S] in
private lemma family_mean {β ω : ℝ} {n : ℕ}
    (hb : 0 < β) (hu : β ≤ 1) (hc : 2 * Fintype.card T * β ≤ 1)
    (s : Finset J) (A : J → Finset S) (hs : ω*n ≤ (s.card : ℝ))
    (ha : ∀ j ∈ s, Separated D (A j) ∧ (A j).card ≤ 8)
    (hd : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → Disjoint (support D (A j)) (support D (A k))) :
    mean (law (paint β)) (score (β^16) s (fun j => allKept D (A j))) ≤
      Real.exp (ω * (-rate*β^16)) ^ n := by
  have hbin (j) (_ : j ∈ s) (o) : allKept D (A j) o = 0 ∨ allKept D (A j) o = 1 := by
    classical
    rw [all_iff]
    split <;> simp
  refine (score_bound (paint_pos hb hc) (paint_sum β) (β^16) s (fun j => support D (A j))
    (fun j => allKept D (A j)) (fun j _ => all_reads D (A j)) hbin
    (fun j hj => all_mean D hb hu _ (ha j hj).1 (ha j hj).2) hd).trans ?_
  rw [← Real.exp_nat_mul, Real.exp_le_exp]
  have hneg : -rate*β^16 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr rate_pos.le) (by positivity)
  linarith [mul_le_mul_of_nonpos_right hs hneg]

omit [DecidableEq V] [DecidableEq S] [Fintype T] [Fintype V] [DecidableEq T] in
private lemma selected_count (o : V → Color T) :
    ((selected D o).card : ℝ) = ∑ s, live D s o := by
  unfold selected live
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]

omit [DecidableEq S] in
private lemma cap_mean {β : ℝ} {n : ℕ} (hb : 0 < β) (hn : 0 < n)
    (hc : 2 * Fintype.card T * β ≤ 1) (hs : Fintype.card S ≤ Fintype.card T * n) :
    mean (law (paint β)) (fun o => (β*n)⁻¹ * (selected D o).card) ≤ 1/2 := by
  simp_rw [selected_count]
  rw [mean_scale,mean_sum]
  simp_rw [live_mean, sum_const, card_univ, nsmul_eq_mul]
  have h : (Fintype.card S : ℝ) ≤ Fintype.card T * (n : ℝ) := by exact_mod_cast hs
  rw [inv_mul_le_iff₀ (by positivity : 0 < β*n)]
  linarith [mul_le_mul_of_nonneg_right h (sq_nonneg β), mul_le_mul_of_nonneg_right hc
    (show 0 ≤ β*n by positivity)]

private lemma cutoff (β ω : ℝ) (hb : 0 < β) (hw : 0 < ω) :
    ∃ N : ℕ, ∀ n ≥ N, 0 < n ∧
      3 * (n : ℝ)^4 * Real.exp (ω * (-rate*β^16)) ^ n < 1/2 := by
  let r := Real.exp (ω * (-rate*β^16))
  have hr : r < 1 := Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg hw
    (mul_neg_of_neg_of_pos (neg_neg_of_pos rate_pos) (by positivity)))
  have h := tendsto_pow_const_mul_const_pow_of_lt_one 4 (Real.exp_pos _).le hr
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h.eventually
    (gt_mem_nhds (show (0:ℝ) < 1/6 by norm_num)))
  refine ⟨N+1,fun n hn => ⟨by omega,?_⟩⟩
  have hx : (n : ℝ)^4 * r^n < 1/6 := hN n (by omega)
  unfold r at hx
  linarith

/-- A single reservation for up to 3 n⁴ families. Every family supplies
at least ω n alternatives, each containing at most eight disjoint
slots. Alternatives within a family have disjoint endpoints. Only the
total number of candidate slots is bounded, by n times the number of
types. The conclusion bounds the total reservation, hence every type.
The cutoff depends only on β and ω. -/
theorem simultaneous (β ω : ℝ) (hb : 0 < β) (hu : β ≤ 1) (hw : 0 < ω) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ {S T V I J : Type}
      [Fintype S] [Fintype T] [Fintype V] [Fintype I]
      [DecidableEq V] [DecidableEq T] [DecidableEq S],
      ∀ (D : System S T V) (F : I → Finset J) (A : I → J → Finset S),
      2 * Fintype.card T * β ≤ 1 → Fintype.card S ≤ Fintype.card T * n →
      Fintype.card I ≤ 3*n^4 →
      (∀ i, ω*n ≤ ((F i).card : ℝ)) →
      (∀ i, ∀ j ∈ F i, Separated D (A i j) ∧ (A i j).card ≤ 8) →
      (∀ i, ∀ j ∈ F i, ∀ k ∈ F i, j ≠ k →
        Disjoint (support D (A i j)) (support D (A i k))) →
      ∃ R : Finset S, Separated D R ∧ (R.card : ℝ) ≤ β*n ∧
        ∀ i, ω*β^16*n/2 ≤ (((F i).filter fun j => A i j ⊆ R).card : ℝ) := by
  obtain ⟨N,hN⟩ := cutoff β ω hb hw
  refine ⟨N, ?_⟩
  intro n hn S T V I J _ _ _ _ _ _ _ D F A hc hs hi hf ha hd
  obtain ⟨hn',htail⟩ := hN n hn
  let μ : (V → Color T) → ℝ := law (paint β)
  let cost := fun o : V → Color T => (β*n)⁻¹ * (selected D o).card
  let pen := fun i => score (β^16) (F i) (fun j => allKept D (A i j))
  have hcost : mean μ cost ≤ 1/2 := cap_mean D hb hn' hc hs
  have hpen : mean μ (fun o => ∑ i, pen i o) < 1/2 := by
    rw [mean_sum]
    have h (i) (_ : i ∈ (univ : Finset I)) := family_mean D hb hu hc (F i) (A i)
      (hf i) (ha i) (hd i)
    apply lt_of_le_of_lt (sum_le_sum h)
    rw [sum_const, nsmul_eq_mul, card_univ]
    apply lt_of_le_of_lt _ htail
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (by positivity)
  have ht : mean μ (fun o => cost o + ∑ i, pen i o) < 1 := by rw [mean_add]; linarith
  obtain ⟨o,ho⟩ := good_choice (law_nonneg (paint_pos hb hc)) (law_sum (paint_sum β)) ht
  have hcost' : 0 ≤ cost o := by unfold cost; positivity
  have hpen' (i) (_ : i ∈ (univ : Finset I)) : 0 ≤ pen i o := (Real.exp_pos _).le
  refine ⟨selected D o,selected_sep D o,?_,?_⟩
  · have h : cost o ≤ 1 := by linarith [sum_nonneg hpen']
    unfold cost at h
    rwa [inv_mul_le_iff₀ (by positivity : 0 < β*n),mul_one] at h
  · intro i
    have h : pen i o < 1 := by linarith [single_le_sum hpen' (mem_univ i)]
    unfold pen score at h
    rw [Real.exp_lt_one_iff,sub_neg] at h
    simp_rw [all_iff, ← sum_filter, sum_const,nsmul_eq_mul,mul_one] at h
    linarith [mul_le_mul_of_nonneg_right (hf i) (show 0 ≤ β^16 by positivity)]

#print axioms simultaneous

omit [Fintype S] [Fintype T] [Fintype V] [DecidableEq T] [DecidableEq S] in
theorem support_size (R : Finset S) : (support D R).card ≤ 2 * R.card := by
  apply card_biUnion_le.trans
  have h (s : S) (_ : s ∈ R) : (ends D s).card ≤ 2 := by simp [ends,D.distinct]
  simpa [mul_comm] using sum_le_sum h

#print axioms support_size

omit [Fintype S] [Fintype T] [Fintype V] [DecidableEq T] in
private lemma pack (P : Finset S → Prop) (k : ℕ)
    (h : ∀ B : Finset V, B.card ≤ 16*k →
      ∃ A : Finset S, P A ∧ Separated D A ∧ 1 ≤ A.card ∧ A.card ≤ 8 ∧ Disjoint (support D A) B) :
    ∃ F : Finset (Finset S), F.card = k ∧
      (∀ A ∈ F, P A ∧ Separated D A ∧ A.card ≤ 8) ∧
      ∀ A ∈ F, ∀ A' ∈ F, A ≠ A' → Disjoint (support D A) (support D A') := by
  induction k with
  | zero => exact ⟨∅, by simp⟩
  | succ k ih =>
    obtain ⟨F,hk,hF,hdis⟩ := ih (fun B hb => h B (by omega))
    let B := F.biUnion (support D)
    have hb : B.card ≤ 16*(k+1) := by
      apply card_biUnion_le.trans
      have hs (A) (ha : A ∈ F) : (support D A).card ≤ 16 :=
        (support_size D _).trans (by have := (hF A ha).2.2; omega)
      have hu := sum_le_sum hs
      rw [sum_const,Nat.nsmul_eq_mul,hk] at hu
      omega
    obtain ⟨A,hp,ha,hn,hu,hd⟩ := h B hb
    have hs (W) (hw : W ∈ F) : Disjoint (support D A) (support D W) :=
      hd.mono_right (fun v hv => mem_biUnion.mpr ⟨W,hw,hv⟩)
    have hnot : A ∉ F := by
      intro hmem
      obtain ⟨s,hsm⟩ := card_pos.mp hn
      have hvs : D.first s ∈ support D A := mem_biUnion.mpr ⟨s,hsm,by simp [ends]⟩
      exact disjoint_left.mp (hs A hmem) hvs hvs
    refine ⟨insert A F,by rw [card_insert_of_notMem hnot,hk],?_,?_⟩
    · intro W hw
      rcases mem_insert.mp hw with rfl|hw
      · exact ⟨hp,ha,hu⟩
      · exact hF _ hw
    · intro W hw W' hw' hne
      rcases mem_insert.mp hw with h₁|h₁ <;> rcases mem_insert.mp hw' with h₂|h₂
      · exact (hne (h₁.trans h₂.symm)).elim
      · rw [h₁]; exact hs _ h₂
      · rw [h₂]; exact (hs _ h₁).symm
      · exact hdis _ h₁ _ h₂ hne

private lemma free_choice {A B : Type} [DecidableEq B] (s : Finset A) (U : A → Finset B)
    (d : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (U i) (U j))
    (b : Finset B) (h : b.card < s.card) : ∃ i ∈ s, Disjoint (U i) b := by
  by_contra! hn
  have hg (i : ↥s) : ∃ v : ↥b, v.val ∈ U i.val := by
    obtain ⟨v,hv,hvb⟩ := not_disjoint_iff.mp (hn i i.property)
    exact ⟨⟨v,hvb⟩,hv⟩
  choose g hg' using hg
  have hi : Function.Injective g := by
    intro i j he
    by_contra hne
    exact disjoint_left.mp (d i i.property j j.property (fun hx => hne (Subtype.ext hx)))
      (hg' i) (by rw [he]; exact hg' j)
  have hcard := Fintype.card_le_of_injective g hi
  simp only [Fintype.card_coe] at hcard
  omega

/-- The input is a local choice oracle robust to at most
16 ceil(ωn) forbidden endpoints. The output is a single disjoint
reservation with an oracle for choices internal to it, simultaneously
for all inputs and all subsequent lists of forbidden vertices. -/
theorem buffered_reservation (β ω : ℝ) (hb : 0 < β) (hu : β ≤ 1) (hw : 0 < ω) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ {S T V I : Type}
      [Fintype S] [Fintype T] [Fintype V] [Fintype I]
      [DecidableEq V] [DecidableEq T] [DecidableEq S],
      ∀ (D : System S T V) (P : I → Finset S → Prop),
      2 * Fintype.card T * β ≤ 1 → Fintype.card S ≤ Fintype.card T * n →
      Fintype.card I ≤ 3*n^4 →
      (∀ i, ∀ B : Finset V, B.card ≤ 16*⌈ω*n⌉₊ →
        ∃ A : Finset S, P i A ∧ Separated D A ∧ 1 ≤ A.card ∧ A.card ≤ 8 ∧
          Disjoint (support D A) B) →
      ∃ R : Finset S, Separated D R ∧ (R.card : ℝ) ≤ β*n ∧
        ∀ i, ∀ B : Finset V, (B.card : ℝ) < ω*β^16*n/2 →
          ∃ A ⊆ R, P i A ∧ A.card ≤ 8 ∧ Disjoint (support D A) B := by
  obtain ⟨N,hN⟩ := simultaneous β ω hb hu hw
  refine ⟨N,?_⟩
  intro n hn S T V I _ _ _ _ _ _ _ D P hc hs hi h
  choose F hf ha hd using fun i => pack D (P i) _ (h i)
  have hsize (i) : ω*n ≤ ((F i).card : ℝ) := by rw [hf]; exact Nat.le_ceil _
  obtain ⟨R,hr,hb',hgood⟩ := hN n hn D F (fun _ A => A) hc hs hi hsize
    (fun i A hA => (ha i A hA).2) hd
  refine ⟨R,hr,hb',?_⟩
  intro i B hB
  have hcount := Nat.cast_lt.mp (hB.trans_le (hgood i))
  obtain ⟨A,hA,hdis⟩ := free_choice _ (support D) (fun a ha' b hb'' =>
    hd i a (mem_filter.mp ha').1 b (mem_filter.mp hb'').1) B hcount
  obtain ⟨hmem,hsub⟩ := mem_filter.mp hA
  exact ⟨A,hsub,(ha i A hmem).1,(ha i A hmem).2.2,hdis⟩

#print axioms buffered_reservation

omit [Fintype T] [Fintype V] [DecidableEq S] in
private lemma fresh (t : T) (B : Finset V)
    (h : 2*B.card < (univ.filter fun s => D.kind s = t).card) :
    ∃ s, D.kind s = t ∧ Disjoint (ends D s) B := by
  let A := univ.filter fun s => D.kind s = t
  have avoid (f : S → V) (hf : ∀ s u, D.kind s = D.kind u → f s = f u → s = u) :
      (A.filter fun s => f s ∈ B).card ≤ B.card := by
    refine card_le_card_of_injOn f (fun s hs => (mem_filter.mp hs).2) ?_
    intro s hs u hu hsu
    exact hf _ _ (((mem_filter.mp (mem_filter.mp hs).1).2).trans
      (mem_filter.mp (mem_filter.mp hu).1).2.symm) hsu
  by_contra! hn
  have hsub : A ⊆ (A.filter fun s => D.first s ∈ B) ∪ (A.filter fun s => D.last s ∈ B) := by
    intro s hs
    obtain ⟨v,hv,hb⟩ := not_disjoint_iff.mp (hn s (mem_filter.mp hs).2)
    simp only [ends, mem_insert, mem_singleton] at hv
    rcases hv with rfl|rfl
    · exact mem_union_left _ (mem_filter.mpr ⟨hs,hb⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hs,hb⟩)
  have hh := ((card_le_card hsub).trans (card_union_le ..)).trans
    (Nat.add_le_add (avoid D.first D.first_inj) (avoid D.last D.last_inj))
  change 2*B.card < A.card at h
  omega

omit [Fintype S] [Fintype T] [Fintype V] [DecidableEq T] in
private lemma add_fresh {s : S} {R : Finset S} (h : Separated D R)
    (hd : Disjoint (ends D s) (support D R)) :
    s ∉ R ∧ Separated D (insert s R) := by
  have hh (a) (ha : a ∈ R) : Disjoint (ends D s) (ends D a) :=
    hd.mono_right fun v hv => mem_biUnion.mpr ⟨a,ha,hv⟩
  constructor
  · intro hs
    have h₁ : D.first s ∈ ends D s := by simp [ends]
    exact disjoint_left.mp (hh s hs) h₁ h₁
  · intro a ha b hb hne
    rcases mem_insert.mp ha with h₁|h₁ <;> rcases mem_insert.mp hb with h₂|h₂
    · exact (hne (h₁.trans h₂.symm)).elim
    · rw [h₁]; exact hh _ h₂
    · rw [h₂]; exact (hh _ h₁).symm
    · exact h _ h₁ _ h₂ hne

omit [Fintype V] in
/-- Extend a separated reservation to prescribed sizes 2m(t), with
all reserved slots flexible. At any stage there are at most 4∑m(t)
endpoints. Each endpoint destroys at most two starts of each type. -/
theorem extend (m : T → ℕ) (R : Finset S) (hr : Separated D R)
    (hcap : ∀ t, (R.filter fun s => D.kind s = t).card ≤ m t)
    (hav : ∀ t, 8 * (∑ u, m u) < (univ.filter fun s => D.kind s = t).card) :
    ∃ Q : Finset S, R ⊆ Q ∧ Separated D Q ∧ Q.card = 2 * (∑ u, m u) ∧
      ∀ t, (Q.filter fun s => D.kind s = t).card = 2*m t ∧
        ∃ L ⊆ Q.filter (fun s => D.kind s = t), L.card = m t ∧ Disjoint L R := by
  let ok := fun Q : Finset S => R ⊆ Q ∧ Separated D Q ∧
    ∀ t, (Q.filter fun s => D.kind s = t).card ≤ 2*m t
  let F := univ.filter ok
  have hn : F.Nonempty :=
    ⟨R, mem_filter.mpr ⟨mem_univ _,Subset.rfl, hr, fun t => (hcap t).trans (by omega)⟩⟩
  obtain ⟨Q,hQ,hmax⟩ := exists_max_image F card hn
  obtain ⟨hsub,hsep,hcnt⟩ := (mem_filter.mp hQ).2
  have he : Q.card = ∑ t, (Q.filter fun s => D.kind s = t).card :=
    card_eq_sum_card_fiberwise fun _ _ => mem_univ _
  have hsize : Q.card ≤ 2 * (∑ u, m u) := by
    rw [he, mul_sum]
    exact sum_le_sum fun _ _ => hcnt _
  have hfull (t) : (Q.filter fun s => D.kind s = t).card = 2*m t := by
    apply le_antisymm (hcnt t)
    by_contra! hlt
    obtain ⟨s,ht,hd⟩ := fresh D t (support D Q)
      (lt_of_le_of_lt (by have := support_size D Q; omega) (hav t))
    obtain ⟨hs,hsep'⟩ := add_fresh D hsep hd
    have hnew : insert s Q ∈ F := by
      refine mem_filter.mpr ⟨mem_univ _, hsub.trans (subset_insert ..),hsep',?_⟩
      intro u
      rw [filter_insert]
      split
      next hu =>
        have hut := hu.symm.trans ht
        rw [hut, card_insert_of_notMem (by simp [hs])]
        omega
      next => exact hcnt u
    have hm := hmax _ hnew
    rw [card_insert_of_notMem hs] at hm
    omega
  refine ⟨Q,hsub,hsep,by simp_rw [he,hfull,← mul_sum],fun t => ⟨hfull t,?_⟩⟩
  let A := Q.filter fun s => D.kind s = t
  let B := R.filter fun s => D.kind s = t
  have hb : B ⊆ A := filter_subset_filter _ hsub
  have hc := card_sdiff_add_card_eq_card hb
  have ha : A.card = 2*m t := hfull t
  have ht : B.card ≤ m t := hcap t
  obtain ⟨L,hl,hsize'⟩ := exists_subset_card_eq (show m t ≤ (A \ B).card by omega)
  refine ⟨L,hl.trans sdiff_subset,hsize',disjoint_left.mpr ?_⟩
  intro s hs hR
  obtain ⟨hA,hB⟩ := mem_sdiff.mp (hl hs)
  exact hB (mem_filter.mpr ⟨hR,(mem_filter.mp hA).2⟩)

#print axioms extend

end Absorbers.Slots
end

/- Marked.lean.in -/
/-! Carry centers through the private recursion. -/
namespace Absorbers.Private
noncomputable section
open Finset
variable {n : ℕ}

def reflect (f : ZMod n → ZMod n) (u : Multiset (ZMod n)) :=
  u.map (fun a => f a - a)

def opposite (u : Multiset (ZMod n)) := u.map Neg.neg

/-- The baseline, its reflected cover, and the exact equality of row
and output center multiplicities. -/
structure Aligned (f g : ZMod n → ZMod n) (X W O : Multiset (ZMod n)) : Prop where
  base : Covers X W O
  mate : Covers (reflect f X) (opposite W) (reflect g O)
  balance : X.map f = O.map g

variable {f g : ZMod n → ZMod n}

private lemma Aligned.nil : Aligned f g 0 0 0 := by
  exact ⟨Covers.nil,by simp [reflect,opposite,Covers.nil],by simp⟩

private lemma Aligned.add {X W O X' W' O' : Multiset (ZMod n)}
    (h : Aligned f g X W O) (h' : Aligned f g X' W' O') :
    Aligned f g (X+X') (W+W') (O+O') := by
  refine ⟨h.base.add h'.base,?_,?_⟩
  · simpa only [reflect,opposite,Multiset.map_add] using h.mate.add h'.mate
  · rw [Multiset.map_add, Multiset.map_add, h.balance, h'.balance]

private lemma aligned_cell {x y z : ZMod n} (h : x+y=z) (hc : f x = g z) :
    Aligned f g {x} {y} {z} := by
  refine ⟨cell h,?_,by simp [hc]⟩
  simp only [reflect,opposite,Multiset.map_singleton,← hc]
  exact cell (partner x y z (f x) h)

private lemma aligned_congr {X Y Z X' Y' Z' : Multiset (ZMod n)}
    (h : Aligned f g X Y Z) (hx : X = X') (hy : Y = Y') (hz : Z = Z') : Aligned f g X' Y' Z' := by
  rwa [← hx,← hy,← hz]

/-- Local availability on a set of retained first labels. Only initial
and switch steps prescribe center equalities. -/
structure Local (f g : ZMod n → ZMod n) (A Y Z : Finset (ZMod n)) : Prop where
  init : ∀ x y z, ∃ a b u : ZMod n, Clean A ({a}+{b}) ∧ Clean Z ({x+u}+{a+y}) ∧
    Clean Y (({u}+{z-b})+({x+u-a}+{a+y-b})) ∧ f a = g (x+u) ∧ f b = g (a+y)
  path : ∀ r s d e : ZMod n, d ≠ 0 → e ≠ 0 →
    ∃ a b c : ZMod n, a ∈ Y ∧ b ∈ Y ∧ c ∈ Y ∧ r ≠ a ∧ s ≠ b ∧
      a ≠ b ∧ b ≠ c ∧ b-a = d ∧ c-b = e
  swap : ∀ r u s v : ZMod n, r ≠ u → r ≠ v → u-r = s-v →
    ∃ X O : Multiset (ZMod n), Clean A X ∧ Clean Z O ∧ X.card = 2 ∧ O.card = 2 ∧
      Aligned f g X ({r}+{s}) O ∧ Covers X ({u}+{v}) O

/-- Robustness to k deleted first labels in each of the three classes. -/
def Ready (f g : ZMod n → ZMod n) (A Y Z : Finset (ZMod n)) (k : ℕ) : Prop :=
  ∀ A' Y' Z', A' ⊆ A → Y' ⊆ Y → Z' ⊆ Z → A.card ≤ A'.card+k →
    Y.card ≤ Y'.card+k → Z.card ≤ Z'.card+k → Local f g A' Y' Z'

private lemma Ready.now {A Y Z : Finset (ZMod n)} {k : ℕ}
    (h : Ready f g A Y Z k) : Local f g A Y Z :=
  h A Y Z Subset.rfl Subset.rfl Subset.rfl (by omega) (by omega) (by omega)

private lemma Ready.less {A Y Z : Finset (ZMod n)} {k : ℕ}
    (h : Ready f g A Y Z (4*(k+1))) {X W O : Multiset (ZMod n)}
    (hx : X.card ≤ 4) (hw : W.card ≤ 4) (ho : O.card ≤ 4) :
    Ready f g (A \ X.toFinset) (Y \ W.toFinset) (Z \ O.toFinset) (4*k) := by
  intro A' Y' Z' ha hy hz hA hY hZ
  have := after_bound A X
  have := after_bound Y W
  have := after_bound Z O
  exact h _ _ _ (ha.trans sdiff_subset) (hy.trans sdiff_subset) (hz.trans sdiff_subset)
    (by omega) (by omega) (by omega)

private lemma marked_reduce (A Y Z : Finset (ZMod n)) (r u s v : ZMod n)
    (hr : r ≠ u) (hs : s ≠ v) {k : ℕ} (h : Ready f g A Y Z (4*(k+1))) :
    ∃ (X W O B J : Multiset (ZMod n)) (L : List (Arrow n)),
      Clean A X ∧ Clean Y W ∧ Clean Z O ∧ X.card = 4 ∧ W.card ≤ 3 ∧ O.card = 4 ∧
      L.length ≤ 1 ∧ regular L ∧ delta L = (u-r)+(v-s) ∧
      B + tails L = W ∧ J + heads L = W ∧
      Aligned f g X (({r}+{s}) + B) O ∧ Covers X (({u}+{v}) + J) O := by
  obtain ⟨a,b,c,ha,hb,hc,hra,hsb,hab,hbc,hba,hcb⟩ :=
    h.now.path r s (u-r) (v-s) (sub_ne_zero.mpr hr.symm) (sub_ne_zero.mpr hs.symm)
  obtain ⟨X,O,hx,ho,h2x,h2o,hb₁,hj₁⟩ := h.now.swap r u b a hr hra hba.symm
  have h' := h.less (X := X) (W := 0) (O := O) (by omega) (by simp) (by omega)
  obtain ⟨X',O',hx',ho',h2x',h2o',hb₂,hj₂⟩ := h'.now.swap s v c b hs hsb hcb.symm
  have hbase : Aligned f g (X+X') (({r}+{s})+({b}+{c})) (O+O') :=
    aligned_congr (hb₁.add hb₂) rfl (by ac_rfl) rfl
  have haug : Covers (X+X') (({u}+{v})+({a}+{b})) (O+O') :=
    covers_congr (hj₁.add hj₂) rfl (by ac_rfl) rfl
  have h4x : (X+X').card = 4 := by rw [Multiset.card_add,h2x,h2x']
  have h4o : (O+O').card = 4 := by rw [Multiset.card_add,h2o,h2o']
  have he : (u-r)+(v-s) = c-a := by rw [← hba, ← hcb]; abel
  by_cases hac : a = c
  · subst c
    refine ⟨_,_,_,_,_,[],clean_append hx hx',clean_two ha hb hab,clean_append ho ho',
      h4x,by simp,h4o,by simp,by simp [regular],?_,?_,?_,hbase,haug⟩
    · simp [he,delta,heads,tails,collect]
    · simp only [tails,collect,add_zero]; ac_rfl
    · simp [heads,collect]
  · have hclean : Clean Y (({a}+{b})+{c}) := by
      apply clean_append (clean_two ha hb hab)
      simp [Clean,hc,Ne.symm hac,hbc.symm]
    refine ⟨_,_,_,_,_,[(a,c)],clean_append hx hx',hclean,clean_append ho ho',
      h4x,by simp,h4o,by simp,by simp [regular,hac],?_,?_,?_,hbase,haug⟩
    · simp [he,delta,heads,tails,collect]
    · simp only [tails,collect,add_zero]; ac_rfl
    · simp [heads,collect]

private lemma combine_marked {A B X X' W W' O O' :
    Multiset (ZMod n)} {r s : ZMod n}
    (h : Aligned f g X (({r}+{s})+B) O)
    (h' : Aligned f g X' ((A+W')+W) O') :
    Aligned f g (X+X') (({r}+({s}+W'))+((B+A)+W)) (O+O') := by
  exact aligned_congr (h.add h') rfl (by ac_rfl) rfl

private lemma marked_pairs (k : ℕ) (A Y Z : Finset (ZMod n)) (l : List (Arrow n))
    (hk : l.length ≤ k) (hroom : Ready f g A Y Z (4*k)) (hr : regular l) (hz : delta l = 0) :
    ∃ X W O : Multiset (ZMod n), Clean A X ∧ Clean Y W ∧ Clean Z O ∧
      X.card ≤ 4*l.length ∧ Aligned f g X (tails l + W) O ∧ Covers X (heads l + W) O := by
  induction k generalizing A Y Z l with
  | zero =>
    have hl : l = [] := List.length_eq_zero_iff.mp (by omega)
    subst l
    exact ⟨0,0,0,by simp [Clean,tails,heads,collect,Covers.nil,Aligned.nil]⟩
  | succ k ih =>
    match l with
    | [] => exact ⟨0,0,0,by simp [Clean,tails,heads,collect,Covers.nil,Aligned.nil]⟩
    | [(r,u)] =>
      have hn : r ≠ u := (regular_cons ..).mp hr |>.1
      simp [delta,heads,tails,collect] at hz
      exact (hn (sub_eq_zero.mp hz).symm).elim
    | (r,u)::(s,v)::ps =>
      obtain ⟨hr₁,hr₂⟩ := (regular_cons ..).mp hr
      obtain ⟨hs₁,hs₂⟩ := (regular_cons ..).mp hr₂
      obtain ⟨X,W,O,B,J,L,hx,hw,ho,h4x,h3w,h4o,hl,hlr,hld,hb,hj,hbase,haug⟩ :=
        marked_reduce A Y Z r u s v hr₁ hs₁ hroom
      have hroom' := Ready.less (X := X) (W := W) (O := O) hroom (by omega) (by omega) (by omega)
      have hreg : regular (L++ps) := by
        intro p hp
        rcases List.mem_append.mp hp with h|h
        · exact hlr p h
        · exact hs₂ p h
      have hzero : delta (L++ps) = 0 := by
        rw [delta_append, hld, add_assoc]
        rwa [delta_step, delta_step] at hz
      simp only [List.length_cons] at hk ⊢
      obtain ⟨X',W',O',hx',hw',ho',hcnt,hbase',haug'⟩ :=
        ih _ _ _ (L++ps) (by rw [List.length_append]; omega) hroom' hreg hzero
      rw [List.length_append] at hcnt
      refine ⟨_,_,_,clean_append hx hx', clean_append hw hw',clean_append ho ho',?_,?_,?_⟩
      · rw [Multiset.card_add]; omega
      · rw [show tails (L++ps) = tails L + tails ps from collect_append ..] at hbase'
        have h := combine_marked hbase hbase'
        rw [hb] at h
        exact h
      · rw [show heads (L++ps) = heads L + heads ps from collect_append ..] at haug'
        have h := combine haug haug'
        rw [hj] at h
        exact h

private lemma attach_marked (a b c e p q u v : ZMod n) (ha : a+c = p) (hb : b+e = q)
    (h₁ : f a = g p) (h₂ : f b = g q) (X W O T : Multiset (ZMod n)) (h : Aligned f g X (({u}+({v}+T))+W) O) :
    Aligned f g (({a}+{b})+X) (T+((({u}+{v})+({c}+{e}))+W)) (({p}+{q})+O) :=
  aligned_congr (((aligned_cell ha h₁).add (aligned_cell hb h₂)).add h) rfl (by ac_rfl) rfl

private lemma marked_demands (S : List (Triple n)) (l : List (Arrow n)) (A Y Z : Finset (ZMod n))
    (hr : Ready f g A Y Z (4*(3*S.length + l.length))) (hreg : regular l)
    (hz : charge S + delta l = 0) :
    ∃ X W O : Multiset (ZMod n), Clean A X ∧ Clean Y W ∧ Clean Z O ∧
      X.card ≤ 10*S.length + 4*l.length ∧ Aligned f g X (tails l + W) O ∧
      Covers (X + rows S) ((heads l + W) + cols S) (O + outs S) := by
  induction S generalizing l A Y Z with
  | nil =>
    have hd : delta l = 0 := by simpa [charge,rows,cols,outs,collect] using hz
    simp only [List.length_nil,mul_zero,zero_add] at hr
    simpa [rows,cols,outs,collect] using marked_pairs l.length A Y Z l le_rfl hr hreg hd
  | cons t S ih =>
    obtain ⟨x,y,z⟩ := t
    obtain ⟨a,b,u,hx,ho,hw,h₁,h₂⟩ := hr.now.init x y z
    let v := z-b
    let c := x+u-a
    let e := a+y-b
    let X : Multiset (ZMod n) := {a}+{b}
    let W : Multiset (ZMod n) := ({u}+{v})+({c}+{e})
    let O : Multiset (ZMod n) := {x+u}+{a+y}
    let l' : List (Arrow n) := (u,c)::(v,e)::l
    have hlen : l'.length = l.length + 2 := by simp [l']
    have hh : 3*((x,y,z)::S).length+l.length = 3*S.length+l'.length+1 := by
      rw [List.length_cons]; omega
    rw [hh] at hr
    have hroom := Ready.less (X := X) (W := W) (O := O) hr (by simp [X]) (by simp [W])
      (by simp [O])
    obtain ⟨huc,hve⟩ := nonloops hw
    have hreg' : regular l' := (regular_cons ..).mpr ⟨huc,(regular_cons ..).mpr ⟨hve,hreg⟩⟩
    have hzero : charge S + delta l' = 0 := by
      rw [charge_step] at hz
      unfold l'
      rw [delta_step,delta_step]
      change charge S + ((c-u)+((e-v)+delta l)) = 0
      have hd : (c-u)+(e-v) = x+y-z := initial_differences x y z a b u
      rw [← add_assoc (c-u),hd]
      calc
        _ = (x+y-z+charge S)+delta l := by ac_rfl
        _ = 0 := hz
    obtain ⟨X',W',O',hx',hw',ho',hcnt,hbase,haug⟩ := ih l' _ _ _ hroom hreg' hzero
    refine ⟨X+X',W+W',O+O',clean_append hx hx',clean_append hw hw',
      clean_append ho ho',?_,?_,?_⟩
    · rw [Multiset.card_add,show X.card = 2 by simp [X],List.length_cons]
      omega
    · exact attach_marked a b c e _ _ u v (add_sub_cancel ..) (add_sub_cancel ..)
        h₁ h₂ X' W' O' (tails l) hbase
    · exact attach_aug x y z a b c e _ _ u v rfl rfl (add_sub_cancel ..)
        X' W' O' (heads l) (rows S) (cols S) (outs S) haug

/-- Use only retained first vertices. Equal center multiplicities
justify the per-center template deletions. Include the reflected
baseline in both covers to absorb S on whole slots. -/
theorem marked_absorber (S : List (Triple n)) (A Y Z : Finset (ZMod n))
    (hr : Ready f g A Y Z (12*S.length)) (hz : charge S = 0) :
    ∃ X W O : Multiset (ZMod n), Clean A X ∧ Clean Y W ∧ Clean Z O ∧
      X.card = W.card ∧ X.card = O.card ∧ X.card ≤ 10*S.length ∧ X.map f = O.map g ∧
      Covers (X+reflect f X) (W+opposite W) (O+reflect g O) ∧
      Covers ((X+reflect f X)+rows S) ((W+opposite W)+cols S) ((O+reflect g O)+outs S) := by
  obtain ⟨X,W,O,hx,hw,ho,hc,hbase,haug⟩ := marked_demands S [] A Y Z
    (by simpa [← mul_assoc] using hr) (by simp [regular])
    (by simp [hz,delta,heads,tails,collect])
  simp only [tails,heads,collect,zero_add] at hbase haug
  exact ⟨X,W,O,hx,hw,ho,(counts hbase.base).1,(counts hbase.base).2.1,
    by simpa using hc,hbase.balance,hbase.base.add hbase.mate,
    covers_congr (haug.add hbase.mate) (by ac_rfl) (by ac_rfl) (by ac_rfl)⟩

#print axioms marked_absorber

end
end Absorbers.Private

/- Assembly.lean.in -/
/-! The two templates realized by actual disjoint private absorbers. -/
open Finset
noncomputable section
namespace Absorbers
open Private
open scoped Classical

variable {n m : ℕ} [NeZero n]
variable {C X Y Z : Type} [Fintype C] [Fintype X] [Fintype Y] [Fintype Z]
variable [DecidableEq C] [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

def endsAt (s x : ZMod n) : Multiset (ZMod n) := {x}+{s-x}

def prescriptions (center : C → ZMod n) (x : C × X → ZMod n)
    (y : Y → ZMod n) (z : C × Z → ZMod n)
    (e : (C × X) × Y × Z) : List (Triple n) :=
  let s := center e.1.1
  let a := x e.1
  let b := y e.2.1
  let c := z (e.1.1,e.2.2)
  [(a,b,c),(s-a,-b,s-c)]

private lemma image_sum {α β γ : Type} [DecidableEq α] [DecidableEq β] [AddCommMonoid γ]
    (R : Finset α) (φ : ↥R → β) (hi : Function.Injective φ) (f : β → γ) :
    (∑ t ∈ univ.image φ, f t) = ∑ i : ↥R, f (φ i) := sum_image hi.injOn

private lemma subtype_sum {α γ : Type} [AddCommMonoid γ] (R : Finset α) (f : α → γ) :
    (∑ i : ↥R, f i) = ∑ i ∈ R, f i := by
  exact sum_attach R f

omit [NeZero n] [Fintype Y] [DecidableEq C] [DecidableEq Y] in
private lemma profile (center : C → ZMod n) (x : C × X → ZMod n)
    (y : Y → ZMod n) (z : C × Z → ZMod n)
    (R : C → Finset X) (S : Finset Y) (T : C → Finset Z)
    (f : (↥(stack R)) ≃ (↥S)) (g : (↥(stack R)) ≃ (↥(stack T)))
    (hg : ∀ i, (g i).val.1 = i.val.1) (i : ↥(stack R)) :
    let e := (i.val,(f i).val,(g i).val.2)
    let U := prescriptions center x y z e
    rows U = endsAt (center i.val.1) (x i.val) ∧
    cols U = endsAt 0 (y (f i).val) ∧
    outs U = endsAt (center (g i).val.1) (z (g i).val) := by
  have he : (i.val.1,(g i).val.2) = (g i).val := Prod.ext (hg i).symm rfl
  simp only [rows,cols,outs,collect,prescriptions,endsAt,add_zero,zero_sub,he]
  rw [hg]
  exact ⟨trivial,trivial,rfl⟩

omit [NeZero n] in
private lemma reindex {α β γ : Type} [DecidableEq α] [DecidableEq γ]
    (R : Finset α) (S : Finset β) (e : ↥R ≃ ↥S)
    (φ : ↥R → γ) (hi : Function.Injective φ) (f : γ → Multiset (ZMod n))
    (g : β → Multiset (ZMod n)) (h : ∀ i, f (φ i) = g (e i).val) :
    (∑ t ∈ univ.image φ, f t) = ∑ i ∈ S, g i := by
  rw [image_sum _ _ hi]
  exact (sum_congr rfl (fun i _ => h i)).trans
    ((Equiv.sum_comp e (fun j => g j.val)).trans (subtype_sum S g))

/-- A single bank of auxiliary labels serves every surviving subfamily
with balanced deletions. The label sets A, B, D are available for
auxiliaries and must already exclude every slot endpoint when the result
is interpreted as a vertex matching. No label of a slot is used in
choosing the template graph. -/
theorem realized_templates (m : ℕ) (L : C → Finset X) (P : Finset Y) (Q : C → Finset Z)
    (hx : Fintype.card X = 2*m) (hy : Fintype.card Y = 2*Fintype.card C*m)
    (hz : Fintype.card Z = 2*m)
    (hl : ∀ c, (L c).card = m) (hp : P.card = Fintype.card C*m)
    (hq : ∀ c, (Q c).card = m)
    (center : C → ZMod n) (x : C × X → ZMod n) (y : Y → ZMod n) (z : C × Z → ZMod n)
    (A B D : Finset (ZMod n))
    (h : Room A B D (20*(2*Fintype.card C*m*512^2)+24)) :
    ∃ U V W : Multiset (ZMod n), Clean A U ∧ Clean B V ∧ Clean D W ∧
      U.card = V.card ∧ U.card = W.card ∧
      2*(2*Fintype.card C*m) + U.card ≤ (4+40*512^2)*Fintype.card C*m ∧
      ∀ (R : C → Finset X) (S : Finset Y) (T : C → Finset Z),
        (∀ c, L c ⊆ R c) → P ⊆ S → (∀ c, Q c ⊆ T c) →
        (∀ c, (R c).card = (T c).card) → (stack R).card = S.card →
        Covers (U+∑ i ∈ stack R, endsAt (center i.1) (x i))
          (V+∑ j ∈ S, endsAt 0 (y j))
          (W+∑ k ∈ stack T, endsAt (center k.1) (z k)) := by
  obtain ⟨H,hh,hm⟩ := two_templates m L P Q hx hy hz hl hp hq
  let f := prescriptions center x y z
  have hs (e) (_ : e ∈ H) : (f e).length = 2 ∧ charge (f e) = 0 :=
    ⟨rfl,reflected_charge ..⟩
  have hsmall : Room A B D (20*H.card+24) := by
    obtain ⟨h₁,h₂,h₃⟩ := h
    constructor <;> omega
  obtain ⟨U,V,W,hu,hv,hw,huv,huw,hcnt,huse⟩ := private_bank H f hs A B D hsmall
  refine ⟨U,V,W,hu,hv,hw,huv,huw,?_,?_⟩
  · exact (Nat.add_le_add_left hcnt _).trans (template_budget _ _ _ hh)
  intro R S T hr hs' ht hrt hrs
  obtain ⟨a,b,hpair⟩ := hm R S T hr hs' ht hrt hrs
  let φ := fun i : ↥(stack R) => (i.val,(a i).val,(b i).val.2)
  have hin : Function.Injective φ := fun i j he => Subtype.ext (congrArg Prod.fst he)
  have hsub : univ.image φ ⊆ H := by
    intro e he
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    exact (hpair i).2
  have hprof := profile center x y z R S T a b (fun i => (hpair i).1)
  have h₁ := reindex (stack R) (stack R) (Equiv.refl _) φ hin (fun e => rows (f e))
    (fun i => endsAt (center i.1) (x i)) (fun i => (hprof i).1)
  have h₂ := reindex (stack R) S a φ hin (fun e => cols (f e))
    (fun i => endsAt 0 (y i)) (fun i => (hprof i).2.1)
  have h₃ := reindex (stack R) (stack T) b φ hin (fun e => outs (f e))
    (fun i => endsAt (center i.1) (z i)) (fun i => (hprof i).2.2)
  have hmatched := huse _ hsub
  rwa [h₁,h₂,h₃] at hmatched

#print axioms realized_templates

end Absorbers
end

/- Pool.lean.in -/
/-! A concrete cyclic slot catalogue. Rows, columns and outputs are
indexed by 0, 1 and 2. Columns are pooled but carry an auxiliary index
for marking. Every column reflection is still the negation map. -/
namespace Absorbers.Pool
noncomputable section
open Finset Private Slots
open scoped Classical

variable {n : ℕ}

structure Ground (n : ℕ) where
  A : Finset (ZMod n)
  Y : Finset (ZMod n)
  Z : Finset (ZMod n)
  C : Finset (ZMod n)

abbrev G (n : ℕ) := ZMod n
abbrev Side := Fin 3
abbrev Vertex (n : ℕ) := Side × G n

variable (P : Ground n)
abbrev Kind := Side × ↥P.C
def labels (i : Side) := if i = 0 then P.A else if i = 1 then P.Y else P.Z
def center (t : Kind P) := if t.1 = 1 then (0 : G n) else t.2.val
abbrev Item := (t : Kind P) × ↥(starts (labels P t.1) (center P t))

def slots : System (Item P) (Kind P) (Vertex n) where
  kind s := s.1
  first s := (s.1.1,s.2.val)
  last s := (s.1.1,center P s.1-s.2.val)
  distinct s h := (mem_filter.mp s.2.property).2.2 (congrArg Prod.snd h)
  first_inj := by
    rintro ⟨t,a⟩ ⟨u,b⟩ h h'
    change t = u at h
    subst u
    have he : a.val = b.val := congrArg Prod.snd h'
    rw [show a = b from Subtype.ext he]
  last_inj := by
    rintro ⟨t,a⟩ ⟨u,b⟩ h h'
    change t = u at h
    subst u
    have he : center P t-a.val = center P t-b.val := congrArg Prod.snd h'
    rw [show a = b from Subtype.ext (sub_right_inj.mp he)]

variable [NeZero n]

private lemma catalogue_size : Fintype.card (Item P) ≤ Fintype.card (Kind P)*n := by
  rw [Fintype.card_sigma]
  have h (t : Kind P) (_ : t ∈ (univ : Finset (Kind P))) :
      Fintype.card (↥(starts (labels P t.1) (center P t))) ≤ n := by
    rw [Fintype.card_coe]
    simpa only [ZMod.card] using (card_le_univ (starts (labels P t.1) (center P t)))
  simpa using sum_le_sum h

omit [NeZero n] in
private lemma type_supply (t : Kind P) :
    (starts (labels P t.1) (center P t)).card ≤
      (univ.filter fun u => (slots P).kind u = t).card := by
  let f := fun a : ↥(starts (labels P t.1) (center P t)) => (⟨t,a⟩ : Item P)
  have hi : Function.Injective f := fun _ _ h => eq_of_heq (Sigma.mk.inj h).2
  have hs : univ.image f ⊆ univ.filter fun u => (slots P).kind u = t := by
    intro u hu
    obtain ⟨a,_,rfl⟩ := mem_image.mp hu
    exact mem_filter.mpr ⟨mem_univ _,rfl⟩
  have hh := card_le_card hs
  rwa [card_image_of_injective _ hi,card_univ,Fintype.card_coe] at hh

/-- A first label and its specified center are available together. -/
def Has (R : Finset (Item P)) (i : Side) (a s : G n) : Prop :=
  ∃ u ∈ R, (slots P).first u = (i,a) ∧ center P u.1 = s

def Present (R : Finset (Item P)) (i : Side) (a : G n) := ∃ s, Has P R i a s

def Used (R : Finset (Item P)) (i : Side) :=
  univ.filter fun a => Present P R i a

def tag (R : Finset (Item P)) (i : Side) (a : G n) :=
  if h : Present P R i a then Classical.choose h else 0

omit [NeZero n] in
private lemma tag_unique (R : Finset (Item P)) (hr : Separated (slots P) R)
    {i : Side} {a s : G n} (h : Has P R i a s) : tag P R i a = s := by
  have hp : Present P R i a := ⟨_,h⟩
  rw [tag,dif_pos hp]
  obtain ⟨u,hu,hua,huc⟩ := Classical.choose_spec hp
  obtain ⟨v,hv,hva,hvc⟩ := h
  have he : u = v := by
    by_contra hne
    exact disjoint_left.mp (hr _ hu _ hv hne) (show (i,a) ∈ ends (slots P) u by simp [ends,hua])
      (by simp [ends,hva])
  exact huc.symm.trans (he ▸ hvc)

omit [NeZero n] in
private lemma present_sub {F R : Finset (Item P)} {i : Side} {a : G n}
    (h : F ⊆ R) (ha : Present P F i a) : Present P R i a := by
  obtain ⟨s,u,hu,he,hs⟩ := ha
  exact ⟨s,u,h hu,he,hs⟩

omit [NeZero n] in
private lemma has_sub {F R : Finset (Item P)} {i : Side} {a s : G n}
    (h : F ⊆ R) (ha : Has P F i a s) : Has P R i a s := by
  obtain ⟨u,hu,he,hs⟩ := ha
  exact ⟨u,h hu,he,hs⟩

def Linked (R : Finset (Item P)) (a p : G n) :=
  ∃ s, Has P R 0 a s ∧ Has P R 2 p s

def ColsIn (R : Finset (Item P)) (U : Multiset (G n)) :=
  ∀ x ∈ U, Present P R 1 x

/-- Index only meaningful walks and switches. -/
abbrev Four (n : ℕ) := G n × G n × G n × G n
def legal (p : Four n) : Prop :=
  p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2.2 ∧ p.2.1-p.1 = p.2.2.1-p.2.2.2

abbrev Query (n : ℕ) := Triple n ⊕ {p : Four n // p.2.2.1 ≠ 0 ∧ p.2.2.2 ≠ 0} ⊕
  {p : Four n // legal p}

def Request : Query n → Finset (Item P) → Prop
  | .inl (x,y,z), R =>
    ∃ a b u : G n, a ≠ b ∧ x+u ≠ a+y ∧
      (({u}+{z-b}+({x+u-a}+{a+y-b})) : Multiset (G n)).Nodup ∧
      Linked P R a (x+u) ∧ Linked P R b (a+y) ∧
      ColsIn P R (({u}+{z-b})+({x+u-a}+{a+y-b}))
  | .inr (.inl ⟨(r,s,d,e),_⟩), R =>
    ∃ a b c : G n, r ≠ a ∧ s ≠ b ∧ a ≠ b ∧ b ≠ c ∧ b-a = d ∧ c-b = e ∧
      ColsIn P R (({a}+{b})+{c})
  | .inr (.inr ⟨(r,u,_,v),_⟩), R =>
    ∃ w : G n, Linked P R (w-r) w ∧ Linked P R (w-v) (w+(u-r))

private lemma query_size (n : ℕ) [NeZero n] : Fintype.card (Query n) ≤ 3*n^4 := by
  have h₁ := Fintype.card_subtype_le (fun p : Four n => p.2.2.1 ≠ 0 ∧ p.2.2.2 ≠ 0)
  have h₂ := Fintype.card_subtype_le (legal (n := n))
  have hthree : Fintype.card (Triple n) ≤ n^4 := by
    simp only [Triple,Fintype.card_prod,ZMod.card]
    calc
      _ = n^3 := by ring
      _ ≤ n^4 := Nat.pow_le_pow_right (NeZero.pos n) (by decide)
  have hfour : Fintype.card (Four n) = n^4 := by
    simp only [Four,G,Fintype.card_prod,ZMod.card]
    ring
  unfold Query
  rw [Fintype.card_sum,Fintype.card_sum]
  omega

end
end Absorbers.Pool

/- Offers.lean.in -/
namespace Absorbers.Pool
noncomputable section
open Finset Private Slots
open scoped Classical
variable {n : ℕ} [NeZero n] (P : Ground n)

private lemma available {R : Finset (Item P)} {F : Finset (Item P)} (hsub : F ⊆ R)
    {B : Finset (Vertex n)} (hd : Disjoint (support (slots P) F) B)
    {U : Finset (G n)} {i : Side}
    (h : ((Used P R i \ U).image fun a => (i,a)) ⊆ B)
    {a : G n} (ha : Present P F i a) : a ∈ U := by
  by_contra hn
  have hm : a ∈ Used P R i := mem_filter.mpr ⟨mem_univ _, present_sub P hsub ha⟩
  have hb := h (mem_image.mpr ⟨a,mem_sdiff.mpr ⟨hm,hn⟩,rfl⟩)
  obtain ⟨s,u,hu,he,_⟩ := ha
  exact disjoint_left.mp hd (mem_biUnion.mpr ⟨u,hu,by simp [ends,he]⟩) hb

private lemma pullback (R : Finset (Item P)) (hsep : Separated (slots P) R)
    (A Y Z : Finset (G n)) (B : Finset (Vertex n))
    (hA : ((Used P R 0 \ A).image fun a => (0,a)) ⊆ B)
    (hY : ((Used P R 1 \ Y).image fun a => (1,a)) ⊆ B)
    (hZ : ((Used P R 2 \ Z).image fun a => (2,a)) ⊆ B)
    (hreq : ∀ i : Query n, ∃ F ⊆ R, Request P i F ∧ Disjoint (support (slots P) F) B) :
    Local (tag P R 0) (tag P R 2) A Y Z := by
  have unpack {F : Finset (Item P)} (hs : F ⊆ R) (hd : Disjoint (support (slots P) F) B)
      {a z} (h : Linked P F a z) : a ∈ A ∧ z ∈ Z ∧ tag P R 0 a = tag P R 2 z := by
    obtain ⟨c,h₁,h₂⟩ := h
    exact ⟨available P hs hd hA ⟨c,h₁⟩, available P hs hd hZ ⟨c,h₂⟩,
      (tag_unique P R hsep (has_sub P hs h₁)).trans (tag_unique P R hsep (has_sub P hs h₂)).symm⟩
  constructor
  · intro x y z
    obtain ⟨F,hs,h,hd⟩ := hreq (.inl (x,y,z))
    obtain ⟨a,b,u,hab,hpq,hn,ha,hb,hy⟩ := h
    obtain ⟨ha',hp,h₁⟩ := unpack hs hd ha
    obtain ⟨hb',hq,h₂⟩ := unpack hs hd hb
    exact ⟨a,b,u,clean_two ha' hb' hab,clean_two hp hq hpq,
      ⟨hn,fun v hv => available P hs hd hY (hy v hv)⟩,h₁,h₂⟩
  · intro r s d e hd he
    obtain ⟨F,hs,h,hd'⟩ := hreq (.inr (.inl ⟨(r,s,d,e),hd,he⟩))
    obtain ⟨a,b,c,h₁,h₂,h₃,h₄,h₅,h₆,hy⟩ := h
    have hy' := fun x hx => available P hs hd' hY (hy x hx)
    exact ⟨a,b,c,hy' _ (by simp),hy' _ (by simp),hy' _ (by simp),h₁,h₂,h₃,h₄,h₅,h₆⟩
  · intro r u s v hr hv hopp
    obtain ⟨F,hs,h,hd⟩ := hreq (.inr (.inr ⟨(r,u,s,v),hr,hv,hopp⟩))
    obtain ⟨w,hf,hg⟩ := h
    obtain ⟨hf',hw,h₁⟩ := unpack hs hd hf
    obtain ⟨hg',hw',h₂⟩ := unpack hs hd hg
    have hfg : w-r ≠ w-v := fun h => hv (sub_right_inj.mp h)
    have hww : w ≠ w + (u-r) := fun h =>
      hr (sub_eq_zero.mp (add_left_cancel (h.symm.trans (add_zero w).symm))).symm
    obtain ⟨e₁,e₂,e₃,e₄⟩ := switch_cells r v w (u-r)
    rw [add_sub_cancel] at e₃
    rw [show v+(u-r) = s by rw [hopp,add_sub_cancel]] at e₂
    refine ⟨_,_,clean_two hf' hg' hfg,clean_two hw hw' hww,by simp,by simp,
      (aligned_cell e₁ h₁).add (aligned_cell e₂ h₂),?_⟩
    rw [add_comm ({w} : Multiset (G n))]
    exact (cell e₃).add (cell e₄)

/-- A uniform bound on forbidden endpoints converts simultaneous
requests into the exact oracle consumed by marked_absorber. -/
theorem requests_ready (R : Finset (Item P)) (hsep : Separated (slots P) R) (k : ℕ)
    (h : ∀ i : Query n, ∀ B : Finset (Vertex n), B.card ≤ 3*k →
      ∃ F ⊆ R, Request P i F ∧ Disjoint (support (slots P) F) B) :
    Ready (tag P R 0) (tag P R 2) (Used P R 0) (Used P R 1) (Used P R 2) k := by
  intro A Y Z ha hy hz hA hY hZ
  let U := (Used P R 0 \ A).image (fun a => ((0 : Side),a))
  let V := (Used P R 1 \ Y).image (fun a => ((1 : Side),a))
  let W := (Used P R 2 \ Z).image (fun a => ((2 : Side),a))
  have h₁ : U.card ≤ k := card_image_le.trans (by have := card_sdiff_add_card_eq_card ha; omega)
  have h₂ : V.card ≤ k := card_image_le.trans (by have := card_sdiff_add_card_eq_card hy; omega)
  have h₃ : W.card ≤ k := card_image_le.trans (by have := card_sdiff_add_card_eq_card hz; omega)
  have hc : (U ∪ V ∪ W).card ≤ 3*k := by
    have := card_union_le U V
    have := card_union_le (U ∪ V) W
    omega
  exact pullback P R hsep A Y Z (U ∪ V ∪ W)
    (subset_union_left.trans subset_union_left) (subset_union_right.trans subset_union_left)
    subset_union_right (fun i => h i _ hc)

#print axioms requests_ready

end
end Absorbers.Pool

/- Candidates.lean.in -/
namespace Absorbers.Pool
noncomputable section
open Finset Private Slots Centers
open scoped Classical
variable {n : ℕ} (P : Ground n)

def excluded (B : Finset (Vertex n)) : Finset (G n) :=
  let F := B.image Prod.snd
  F ∪ (insert 0 P.C).biUnion fun s => F.image (fun a => s-a)

private lemma excluded_bound (B : Finset (Vertex n)) :
    (excluded P B).card ≤ (P.C.card+2)*B.card := by
  let F := B.image Prod.snd
  have hf : F.card ≤ B.card := card_image_le
  have hh : ((insert 0 P.C).biUnion fun s => F.image (fun a => s-a)).card ≤
      (P.C.card+1)*B.card := by
    apply card_biUnion_le.trans
    have h := sum_le_sum (s := insert 0 P.C) fun s _ =>
      show (F.image fun a => s-a).card ≤ B.card from card_image_le.trans hf
    rw [sum_const,Nat.nsmul_eq_mul] at h
    exact h.trans (Nat.mul_le_mul_right _ (card_insert_le ..))
  refine ((card_union_le ..).trans (Nat.add_le_add hf hh)).trans ?_
  rw [add_mul,add_mul,one_mul,two_mul]
  omega

private lemma ends_out {B : Finset (Vertex n)} (u : Item P) (h : u.2.val ∉ excluded P B) :
    Disjoint (ends (slots P) u) B := by
  have hc : center P u.1 ∈ insert 0 P.C := by
    unfold center
    split
    · exact mem_insert_self ..
    · exact mem_insert_of_mem u.1.2.property
  refine disjoint_left.mpr fun v hv hb => h ?_
  simp only [ends,mem_insert,mem_singleton] at hv
  rcases hv with rfl|rfl
  · exact mem_union_left _ (mem_image.mpr ⟨_,hb,rfl⟩)
  · exact mem_union_right _ (mem_biUnion.mpr ⟨_,hc,mem_image.mpr
      ⟨_,mem_image.mpr ⟨_,hb,rfl⟩,sub_sub_cancel ..⟩⟩)

def Good (B : Finset (Vertex n)) (R : Finset (Item P)) :=
  Separated (slots P) R ∧ Disjoint (support (slots P) R) B

def SideAt (R : Finset (Item P)) (i : Side) := ∀ u ∈ R, u.1.1 = i

private lemma side_of {R : Finset (Item P)} {i : Side}
    (h : SideAt P R i) {v : Vertex n} (hv : v ∈ support (slots P) R) : v.1 = i := by
  obtain ⟨u,hu,he⟩ := mem_biUnion.mp hv
  simp only [ends,mem_insert,mem_singleton] at he
  rcases he with rfl|rfl <;> exact h u hu

private lemma good_join {B : Finset (Vertex n)} {R S : Finset (Item P)}
    (hr : Good P B R) (hs : Good P B S)
    (hd : Disjoint (support (slots P) R) (support (slots P) S)) :
    Good P B (R ∪ S) := by
  have cross (u) (hu : u ∈ R) (v) (hv : v ∈ S) :
      Disjoint (ends (slots P) u) (ends (slots P) v) :=
    hd.mono (fun _ h => mem_biUnion.mpr ⟨u,hu,h⟩) (fun _ h => mem_biUnion.mpr ⟨v,hv,h⟩)
  constructor
  · intro u hu v hv hne
    rcases mem_union.mp hu with h₁|h₁ <;> rcases mem_union.mp hv with h₂|h₂
    · exact hr.1 _ h₁ _ h₂ hne
    · exact cross _ h₁ _ h₂
    · exact (cross _ h₂ _ h₁).symm
    · exact hs.1 _ h₁ _ h₂ hne
  · rw [support,union_biUnion,disjoint_union_left]
    exact ⟨hr.2,hs.2⟩

private lemma two_slots (B : Finset (Vertex n)) (i : Side)
    {a b s t : G n} (hs : s ∈ P.C) (ht : t ∈ P.C) (hi : i ≠ 1)
    (ha : a ∈ labels P i) (hb : b ∈ labels P i)
    (ha' : s-a ∈ labels P i) (hb' : t-b ∈ labels P i)
    (hna : a ∉ excluded P B) (hnb : b ∉ excluded P B) (hab : a ≠ b)
    (hs' : s-a ∉ ({a,b} : Finset (G n)))
    (ht' : t-b ∉ ({a,b,s-a} : Finset (G n))) :
    ∃ R : Finset (Item P), Good P B R ∧ SideAt P R i ∧ R.card = 2 ∧
      Has P R i a s ∧ Has P R i b t := by
  simp only [mem_insert,mem_singleton,not_or] at hs' ht'
  let u : Item P := ⟨(i,⟨s,hs⟩),⟨a,mem_filter.mpr ⟨ha,by simp [center,hi]; exact ha',
    by simp [center,hi]; exact Ne.symm hs'.1⟩⟩⟩
  let v : Item P := ⟨(i,⟨t,ht⟩),⟨b,mem_filter.mpr ⟨hb,by simp [center,hi]; exact hb',
    by simp [center,hi]; exact Ne.symm ht'.2.1⟩⟩⟩
  have huv : u ≠ v := fun h => hab (congrArg (fun w : Item P => w.2.val) h)
  have hd : Disjoint (ends (slots P) u) (ends (slots P) v) := by
    change Disjoint ({(i,a),(i,center P u.1 - a)} : Finset (Vertex n))
      ({(i,b),(i,center P v.1 - b)} : Finset (Vertex n))
    simp [center,u,v,hi]
    exact ⟨⟨hab.symm,Ne.symm hs'.2⟩,ht'.1,ht'.2.2⟩
  refine ⟨{u,v},⟨?_,?_⟩,?_,by simp [huv],
    ⟨u,by simp,rfl,by simp [u,center,hi]⟩,⟨v,by simp,rfl,by simp [v,center,hi]⟩⟩
  · intro x hx y hy hne
    simp only [mem_insert,mem_singleton] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with h|h
    · exact (hne h.symm).elim
    · rw [h]; exact hd
    · rw [h]; exact hd.symm
    · exact (hne h.symm).elim
  · unfold support
    rw [biUnion_insert,singleton_biUnion,disjoint_union_left]
    exact ⟨ends_out P u hna,ends_out P v hnb⟩
  · intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl <;> rfl

variable [NeZero n]

private lemma double_link (B : Finset (Vertex n)) (A : Finset (G n))
    (ha : A ⊆ P.A) (hc : ∀ a ∈ A, 40 ≤ (choices P.A P.C a).card)
    {a b p q : G n} (hra : Clean (A \ excluded P B) ({a}+{b}))
    (hzo : Clean (core P.Z P.C \ excluded P B) ({p}+{q})) :
    ∃ R : Finset (Item P), Good P B R ∧ R.card ≤ 4 ∧ 1 ≤ R.card ∧
      Linked P R a p ∧ Linked P R b q ∧
      (∀ v ∈ support (slots P) R, v.1 ≠ 1) := by
  obtain ⟨ha₁,hna⟩ := mem_sdiff.mp (hra.2 a (by simp))
  obtain ⟨hb₁,hnb⟩ := mem_sdiff.mp (hra.2 b (by simp))
  obtain ⟨hp₁,hnp⟩ := mem_sdiff.mp (hzo.2 p (by simp))
  obtain ⟨hq₁,hnq⟩ := mem_sdiff.mp (hzo.2 q (by simp))
  have hab : a ≠ b := by simpa using hra.1
  have hpq : p ≠ q := by simpa using hzo.1
  obtain ⟨s,hs,hsa,hsp,hsa',hsp'⟩ := partner_choice P.A P.Z P.C {a,b} {p,q} a p hp₁
    (by have := hc _ ha₁; rw [card_pair hab, card_pair hpq]; omega)
  have hbnd (x y z : G n) : ({x,y,z} : Finset (G n)).card ≤ 3 :=
    (card_insert_le ..).trans (Nat.add_le_add_right card_le_two 1)
  obtain ⟨t,ht,htb,htq,htb',htq'⟩ := partner_choice P.A P.Z P.C {a,b,s-a} {p,q,s-p} b q hq₁
    (by have := hc _ hb₁; have := hbnd a b (s-a); have := hbnd p q (s-p); omega)
  obtain ⟨R,hr,hR,hrc,hr₁,hr₂⟩ :=
    two_slots P B 0 hs ht (by decide) (ha ha₁) (ha hb₁) hsa htb hna hnb hab hsa' htb'
  obtain ⟨S,hs',hS,hsc,hs₁,hs₂⟩ :=
    two_slots P B 2 hs ht (by decide) (mem_filter.mp hp₁).1 (mem_filter.mp hq₁).1
      hsp htq hnp hnq hpq hsp' htq'
  have hd : Disjoint (support (slots P) R) (support (slots P) S) :=
    disjoint_left.mpr fun v hv hv' => (by decide : (0:Side) ≠ 2)
      ((side_of P hR hv).symm.trans (side_of P hS hv'))
  refine ⟨R∪S,good_join P hr hs' hd,by have := card_union_le R S; omega,
    by have := card_le_card (show R ⊆ R ∪ S from subset_union_left); omega,
    ⟨s,has_sub P subset_union_left hr₁,has_sub P subset_union_right hs₁⟩,
    ⟨t,has_sub P subset_union_left hr₂,has_sub P subset_union_right hs₂⟩,?_⟩
  intro v hv
  rw [support,union_biUnion] at hv
  rcases mem_union.mp hv with h|h
  · rw [side_of P hR h]; decide
  · rw [side_of P hS h]; decide

private lemma columns (B : Finset (Vertex n)) (hC : P.C.Nonempty)
    (U : Multiset (G n)) (hpos : 0 < U.card)
    (hm : ∀ u ∈ U, u ∈ core P.Y {0} \ excluded P B) (hs : Signed U) :
    ∃ R : Finset (Item P), Good P B R ∧ SideAt P R 1 ∧
      R.card ≤ U.card ∧ 1 ≤ R.card ∧ ColsIn P R U := by
  obtain ⟨t,ht⟩ := hC
  let k : Kind P := (1,⟨t,ht⟩)
  have hk : center P k = 0 := by simp [center,k]
  have hu (x : ↥U.toFinset) : x.val ∈ U := Multiset.mem_toFinset.mp x.property
  have legal' (x : ↥U.toFinset) : x.val ∈ starts (labels P 1) (center P k) := by
    have h := mem_filter.mp (mem_sdiff.mp (hm _ (hu x))).1
    rw [hk]
    exact mem_filter.mpr ⟨h.1,h.2 0 (mem_singleton_self _),by
      rw [zero_sub]; exact hs _ (hu x) _ (hu x)⟩
  let u := fun x : ↥U.toFinset => (⟨k,⟨x.val,legal' x⟩⟩ : Item P)
  let R := univ.image u
  have hi : Function.Injective u := by
    intro x y he
    exact Subtype.ext (congrArg (fun v : Item P => v.2.val) he)
  have hc : R.card = U.toFinset.card := by
    unfold R
    rw [card_image_of_injective _ hi,card_univ,Fintype.card_coe]
  refine ⟨R,⟨?_,?_⟩,?_,hc.le.trans (Multiset.toFinset_card_le _),?_,?_⟩
  · intro a ha b hb hne
    obtain ⟨x,_,rfl⟩ := mem_image.mp ha
    obtain ⟨y,_,rfl⟩ := mem_image.mp hb
    have hxy : x ≠ y := fun h => hne (congrArg u h)
    change Disjoint ({(1,x.val),(1,center P k-x.val)} : Finset (Vertex n))
      ({(1,y.val),(1,center P k-y.val)} : Finset (Vertex n))
    simp [hk]
    exact ⟨⟨hxy.symm,hs _ (hu y) _ (hu x)⟩,
      Ne.symm (hs _ (hu x) _ (hu y)),hxy.symm⟩
  · refine disjoint_left.mpr fun v hv hb => ?_
    obtain ⟨a,ha,hv'⟩ := mem_biUnion.mp hv
    obtain ⟨x,_,rfl⟩ := mem_image.mp ha
    exact disjoint_left.mp (ends_out P (u x) (mem_sdiff.mp (hm _ (hu x))).2) hv' hb
  · intro a ha
    obtain ⟨x,_,rfl⟩ := mem_image.mp ha
    rfl
  · rw [hc]
    have hx : U ≠ 0 := fun h => by simp [h] at hpos
    exact card_pos.mpr (by simpa [Multiset.toFinset_nonempty] using hx)
  · intro a ha
    let x : ↥U.toFinset := ⟨a,Multiset.mem_toFinset.mpr ha⟩
    exact ⟨0,u x,mem_image_of_mem u (mem_univ x),rfl,hk⟩

omit [NeZero n] in
private lemma combine_sides {B : Finset (Vertex n)} {R S : Finset (Item P)}
    (hr : Good P B R) (hs : Good P B S)
    (h : ∀ v ∈ support (slots P) R, v.1 ≠ 1) (hy : SideAt P S 1) :
    Good P B (R ∪ S) :=
  good_join P hr hs (disjoint_left.mpr fun _ hv hw => h _ hv (side_of P hy hw))

omit [NeZero n] in
private lemma linked_mono {R S : Finset (Item P)} (hs : R ⊆ S) {a b : G n}
    (h : Linked P R a b) : Linked P S a b := by
  obtain ⟨t,hx,hz⟩ := h
  exact ⟨t,has_sub P hs hx,has_sub P hs hz⟩

end
end Absorbers.Pool

/- Reserve.lean.in -/
namespace Absorbers.Pool
noncomputable section
open Finset Private Slots Centers
open scoped Classical
variable {n : ℕ} [NeZero n] (P : Ground n)

/-- Exact local inputs before random marking. The original ground
sets are used for mates. AA and the two cores are used for first labels.
A forbidden vertex costs at most |C|+2 labels in each role. -/
theorem offer (AA : Finset (G n)) (ha : AA ⊆ P.A) (hc : P.C.Nonempty)
    (hgood : ∀ a ∈ AA, 40 ≤ (choices P.A P.C a).card)
    (k : ℕ) (hr : Room AA (core P.Y {0}) (core P.Z P.C) ((P.C.card+2)*k))
    (i : Query n) (B : Finset (Vertex n)) (hb : B.card ≤ k) :
    ∃ R : Finset (Item P), Request P i R ∧ Separated (slots P) R ∧
      1 ≤ R.card ∧ R.card ≤ 8 ∧ Disjoint (support (slots P) R) B := by
  let E := excluded P B
  let A := AA \ E
  let Y := core P.Y {0} \ E
  let Z := core P.Z P.C \ E
  have he : E.card ≤ (P.C.card+2)*k := (excluded_bound P B).trans (Nat.mul_le_mul_left _ hb)
  have h₁ : AA.card ≤ A.card + E.card := diff_size _ _
  have h₂ : (core P.Y {0}).card ≤ Y.card + E.card := diff_size _ _
  have h₃ : (core P.Z P.C).card ≤ Z.card + E.card := diff_size _ _
  rcases i with ⟨x,y,z⟩|⟨⟨r,s,d,e⟩,hd,hf⟩|⟨⟨r,u,s,v⟩,hr',hv,hopp⟩
  · obtain ⟨a,b,u,hx,ho,hw,hs⟩ := initial A Y Z x y z (by have := hr.init; omega)
    obtain ⟨R,hR,hcR,hR',ha',hb',hside⟩ := double_link P B AA ha hgood hx ho
    obtain ⟨S,hS,hside',hcS,_,hcols⟩ := columns P B hc _ (by simp) hw.2 hs
    obtain ⟨hsep,hdis⟩ := combine_sides P hR hS hside hside'
    refine ⟨R ∪ S, ⟨a,b,u,by simpa using hx.1,by simpa using ho.1,hw.1,
      linked_mono P subset_union_left ha', linked_mono P subset_union_left hb',
      fun t ht => present_sub P subset_union_right (hcols t ht)⟩,hsep,?_,?_,hdis⟩
    · exact hR'.trans (card_le_card subset_union_left)
    · simp only [Multiset.card_add,Multiset.card_singleton] at hcS
      have := card_union_le R S
      omega
  · obtain ⟨a,b,c,ha',hb',hc',hra,hsb,hab,hbc,hba,hcb,hs⟩ :=
      walk Y r s d e hd hf (by have := hr.walk; omega)
    have hm : ∀ u ∈ (({a}+{b})+{c} : Multiset (G n)), u ∈ Y := by simp [ha',hb',hc']
    obtain ⟨R,hR,_,hcR,hR',hcols⟩ := columns P B hc _ (by simp) hm hs
    refine ⟨R,⟨a,b,c,hra,hsb,hab,hbc,hba,hcb,hcols⟩,hR.1,hR',?_,hR.2⟩
    simp only [Multiset.card_add,Multiset.card_singleton] at hcR
    omega
  · let d := u-r
    have hd : d ≠ 0 := sub_ne_zero.mpr (Ne.symm hr')
    have hcount := switch_count A Z r v d
    have more {a b : ℕ} (h : a < a+b) : 0 < b := by omega
    have hgrow : 3*n < 2*A.card + 2*Z.card := by have := hr.swap; omega
    obtain ⟨w,hw⟩ := card_pos.mp (more (hgrow.trans_le hcount))
    obtain ⟨hw',hwd,hf,hg⟩ := mem_filter.mp hw
    have hfg : w-r ≠ w-v := fun h => hv (sub_right_inj.mp h)
    have hww : w ≠ w+d := fun h => hd (add_left_cancel (h.symm.trans (add_zero _).symm))
    obtain ⟨R,hR,hcR,hR',ha',hb',_⟩ := double_link P B AA ha hgood
      (clean_two hf hg hfg) (clean_two hw' hwd hww)
    exact ⟨R,⟨w,ha',hb'⟩,hR.1,hR',by omega,hR.2⟩

#print axioms offer

/-- All three types of local requests share one separated set of slots.
A single uniform cutoff works for arbitrary center and label sets.
The choice of β must permit the 3|C| types, using the auxiliary column
index. The deletion budget k can be any integer with 3k < ω β^16 n / 2. -/
theorem reserve (β ω : ℝ) (hb : 0 < β) (hu : β ≤ 1) (hw : 0 < ω) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ [NeZero n], ∀ (P : Ground n) (AA : Finset (G n)) (k : ℕ),
      AA ⊆ P.A → P.C.Nonempty → (∀ a ∈ AA, 40 ≤ (choices P.A P.C a).card) →
      6 * P.C.card * β ≤ 1 →
      Room AA (core P.Y {0}) (core P.Z P.C) ((P.C.card+2)*(16*⌈ω*n⌉₊)) →
      3 * (k : ℝ) < ω*β^16*n/2 →
      ∃ R : Finset (Item P), Separated (slots P) R ∧ (R.card : ℝ) ≤ β*n ∧
        Ready (tag P R 0) (tag P R 2) (Used P R 0) (Used P R 1) (Used P R 2) k := by
  obtain ⟨N,hN⟩ := buffered_reservation β ω hb hu hw
  refine ⟨N,?_⟩
  intro n hn _ P AA k ha hc hgood hβ hr hk
  have hC : Fintype.card (Kind P) = 3 * P.C.card := by simp [Kind, Side]
  have hβ' : 2 * Fintype.card (Kind P) * β ≤ 1 := by
    rw [hC,Nat.cast_mul,Nat.cast_ofNat]
    linarith
  obtain ⟨R,hsep,hsize,hh⟩ := hN n hn (slots P) (Request P) hβ' (catalogue_size P)
    (query_size n) (offer P AA ha hc hgood _ hr)
  refine ⟨R,hsep,hsize,requests_ready P R hsep k ?_⟩
  intro i B hB
  have hle : (B.card : ℝ) ≤ 3*(k : ℝ) := by exact_mod_cast hB
  obtain ⟨F,hsub,he,_,hd⟩ := hh i B (hle.trans_lt hk)
  exact ⟨F,hsub,he,hd⟩

#print axioms reserve

end
end Absorbers.Pool

/- Board.lean.in -/
namespace Absorbers.Pool
noncomputable section
open Finset Private Slots
open scoped Classical
variable {n : ℕ} (P : Ground n) (m : ℕ)
abbrev Pos := ↥P.C × Fin (2*m)
abbrev Name := Side → Pos P m → G n
abbrev Fixed := Side → ↥P.C → Finset (Fin (2*m))

def markAt (i : Side) (j : Pos P m) := center P (i,j.1)
def stock (x : Name P m) (i : Side) :=
  ∑ j, endsAt (markAt P m i j) (x i j)

variable [NeZero n]

/-- Coordinate description of an extended reservation. The slot
identifiers repeat neither endvertex in a class. -/
structure Board (R : Finset (Item P)) (x : Name P m) (L : Fixed P m) : Prop where
  count : ∀ i c, (L i c).card = m
  fresh : ∀ i, Clean (labels P i) (stock P m x i)
  live : ∀ i, ∀ a ∈ Used P R i, ∃ j : Pos P m, j.2 ∉ L i j.1 ∧
    x i j = a ∧ markAt P m i j = tag P R i a

omit [NeZero n] in
private lemma stock_count (x : Name P m) (i : Side) :
    (stock P m x i).card = 4*P.C.card*m := by
  have h (s : Finset (Pos P m)) : (∑ j ∈ s, endsAt (markAt P m i j) (x i j)).card = 2*s.card := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [sum_insert hj,Multiset.card_add,ih,card_insert_of_notMem hj]
      simp [endsAt]
      omega
  rw [stock,h,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe]
  ring

omit [NeZero n] in
private lemma clean_sum {ι : Type} (s : Finset ι) (A : Finset (G n))
    (f : ι → Multiset (G n)) (hc : ∀ j, Clean A (f j))
    (hd : ∀ j k, j ≠ k → Disjoint (f j) (f k)) : Clean A (∑ j ∈ s, f j) := by
  refine ⟨?_,?_⟩
  · induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [sum_insert hj, Multiset.nodup_add]
      refine ⟨(hc j).1,ih,Multiset.disjoint_left.mpr ?_⟩
      intro a ha h
      obtain ⟨k,hk,hk'⟩ := Multiset.mem_sum.mp h
      exact Multiset.disjoint_left.mp (hd j k (fun he => hj (he ▸ hk))) ha hk'
  · intro a ha
    obtain ⟨j,_,hj⟩ := Multiset.mem_sum.mp ha
    exact (hc j).2 _ hj

private lemma board_of_extension (R Q : Finset (Item P))
    (hr : R ⊆ Q) (hsep : Separated (slots P) R) (hq : Separated (slots P) Q)
    (he : ∀ t, (Q.filter fun s => (slots P).kind s = t).card = 2*m ∧
      ∃ L ⊆ Q.filter (fun s => (slots P).kind s = t), L.card = m ∧ Disjoint L R) :
    ∃ x : Name P m, ∃ L : Fixed P m, Board P m R x L := by
  let F := fun t => Q.filter fun s => (slots P).kind s = t
  let e := fun t => Fintype.equivOfCardEq (α := Fin (2*m)) (β := ↥(F t))
    (by rw [Fintype.card_fin,Fintype.card_coe]; exact (he t).1.symm)
  choose D hD hsize hdis using fun t => (he t).2
  let u := fun (i : Side) (j : Pos P m) => (e (i,j.1) j.2).val
  let x := fun i j => (u i j).2.val
  let L := fun i c => (univ : Finset (Fin (2*m))).filter fun b => u i (c,b) ∈ D (i,c)
  have hu (i) (j) : u i j ∈ Q ∧ (u i j).1 = (i,j.1) :=
    mem_filter.mp (e (i,j.1) j.2).property
  have hin (i) : Function.Injective (u i) := by
    rintro ⟨c,b⟩ ⟨c',b'⟩ h
    have hh := (hu i (c,b)).2.symm.trans ((congrArg Sigma.fst h).trans (hu i (c',b')).2)
    have heq : c = c' := congrArg Prod.snd hh
    subst c'
    have hb : b = b' := (e (i,c)).injective (Subtype.ext h)
    rw [hb]
  have hspec (i) (j) : x i j ∈ starts (labels P i) (markAt P m i j) := by
    have hg := (u i j).2.property
    change x i j ∈ starts (labels P (u i j).1.1) (center P (u i j).1) at hg
    rw [(hu i j).2] at hg
    exact hg
  have hmem (i j a) (h : a ∈ endsAt (markAt P m i j) (x i j)) :
      (i,a) ∈ ends (slots P) (u i j) := by
    change (i,a) ∈ ({((u i j).1.1,x i j),((u i j).1.1,center P (u i j).1 - x i j)} :
      Finset (Vertex n))
    rw [(hu i j).2]
    simpa [endsAt,markAt] using h
  refine ⟨x,L,?_,?_,?_⟩
  · intro i c
    have hj : (L i c).image (fun b => u i (c,b)) = D (i,c) := by
      ext s
      constructor
      · intro hs
        obtain ⟨b,hb,rfl⟩ := mem_image.mp hs
        exact (mem_filter.mp hb).2
      · intro hs
        obtain ⟨b,hb⟩ := (e (i,c)).surjective ⟨s,hD _ hs⟩
        have hv : u i (c,b) = s := congrArg Subtype.val hb
        exact mem_image.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,by rwa [hv]⟩,hv⟩
    have hk : Function.Injective (fun b => u i (c,b)) :=
      fun _ _ h => congrArg Prod.snd (hin i h)
    rw [← card_image_of_injective (L i c) hk,hj,hsize]
  · intro i
    refine clean_sum _ _ _ (fun j => ?_) ?_
    · obtain ⟨hx,hx',hne⟩ := mem_filter.mp (hspec i j)
      exact clean_two hx hx' hne
    · intro j k hne
      have hd := hq _ (hu i j).1 _ (hu i k).1 (fun h => hne (hin i h))
      exact Multiset.disjoint_left.mpr fun ha hb =>
        disjoint_left.mp hd (hmem _ _ _ ha) (hmem _ _ _ hb)
  · intro i a ha
    obtain ⟨s,w,hw,hf,hc⟩ := (mem_filter.mp ha).2
    have hw' : w.1.1 = i := congrArg Prod.fst hf
    let c := w.1.2
    have hk : w.1 = (i,c) := Prod.ext hw' rfl
    obtain ⟨b,hb⟩ := (e (i,c)).surjective ⟨w,mem_filter.mpr ⟨hr hw,hk⟩⟩
    have hv : u i (c,b) = w := congrArg Subtype.val hb
    refine ⟨(c,b),?_,?_,?_⟩
    · intro hm
      have h₁ : u i (c,b) ∈ D (i,c) := (mem_filter.mp hm).2
      rw [hv] at h₁
      exact disjoint_left.mp (hdis _) h₁ hw
    · unfold x
      rw [hv]
      exact congrArg Prod.snd hf
    · have ht := tag_unique P R hsep (show Has P R i a s from ⟨w,hw,hf,hc⟩)
      exact ((congrArg (center P) hk).symm.trans hc).trans ht.symm

end
end Absorbers.Pool

/- Cuts.lean.in -/
namespace Absorbers.Pool
noncomputable section
open Finset Private Slots
open scoped Classical
variable {n m : ℕ}

private lemma sum_nodup {A : Type} [DecidableEq A] {U : Multiset A} (hu : U.Nodup)
    (f : A → G n) :
    (∑ a : ↥U.toFinset, ({f a.val} : Multiset (G n))) = U.map f := by
  rw [subtype_sum _ (fun x => ({f x} : Multiset (G n)))]
  rw [sum_eq_multiset_sum, ← Multiset.sum_map_singleton (U.map f)]
  rw [Multiset.map_map, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hu]
  rfl

private lemma count_singletons {ι : Type} (s : Finset ι) (f : ι → G n) (a : G n) :
    (∑ j ∈ s, ({f j} : Multiset (G n))).count a = (s.filter fun j => a = f j).card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [sum_insert hj,Multiset.count_add,ih,filter_insert]
    by_cases h : a = f j
    · simp [h,hj,add_comm]
    · simp [h]

variable (P : Ground n) (m : ℕ)

private lemma cut_at (D : Finset (Pos P m)) (c : ↥P.C) :
    (D.filter fun j => c.val = j.1.val).card +
      (univ.filter fun j => (c,j) ∉ D).card = 2*m := by
  have h : D.filter (fun j => c.val = j.1.val) =
      (univ.filter (fun j => (c,j) ∈ D)).image (fun j => (c,j)) := by
    ext p
    rcases p with ⟨d,j⟩
    simp [and_comm]
    rintro rfl; rfl
  rw [h,card_image_of_injective _ (fun _ _ he => congrArg Prod.snd he),
    card_filter_add_card_filter_not,card_univ,Fintype.card_fin]

private lemma complement_stack (D : Finset (Pos P m)) :
    stack (fun c => univ.filter fun j => (c,j) ∉ D) = Dᶜ := by
  ext i
  simp [stack]

variable [NeZero n]

private lemma cut {R : Finset (Item P)} {x : Name P m} {L : Fixed P m}
    (hB : Board P m R x L) (i : Side) {U : Multiset (G n)} (hu : Clean (Used P R i) U) :
    ∃ S : ↥P.C → Finset (Fin (2*m)), (∀ c, L i c ⊆ S c) ∧
      (stack S).card + U.card = P.C.card*(2*m) ∧
      (i ≠ 1 → ∀ c, (U.map (tag P R i)).count c.val + (S c).card = 2*m) ∧
      stock P m x i = (U + reflect (tag P R i) U) +
        ∑ j ∈ stack S, endsAt (markAt P m i j) (x i j) := by
  have hv (a : ↥U.toFinset) := hB.live i a.val (hu.2 _ (Multiset.mem_toFinset.mp a.property))
  choose p hp hx ht using hv
  have hin : Function.Injective p := by
    intro a b he
    exact Subtype.ext ((hx a).symm.trans ((congrArg (x i) he).trans (hx b)))
  let D := univ.image p
  let S := fun c : ↥P.C => univ.filter fun j => (c,j) ∉ D
  have hs : stack S = Dᶜ := complement_stack P m D
  refine ⟨S,?_,?_,?_,?_⟩
  · intro c j hj
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro hd
    obtain ⟨a,_,ha⟩ := mem_image.mp hd
    have hh := hp a
    rw [ha] at hh
    exact hh hj
  · have hd : D.card = U.card := by
      rw [show D = univ.image p from rfl,card_image_of_injective _ hin,card_univ,Fintype.card_coe,
        Multiset.toFinset_card_of_nodup hu.1]
    rw [hs,← hd,card_compl,Nat.sub_add_cancel (card_le_univ _),
      Fintype.card_prod,Fintype.card_fin,Fintype.card_coe]
  · intro hi c
    have he : U.map (tag P R i) = ∑ j ∈ D, ({j.1.val} : Multiset (G n)) := by
      rw [← sum_nodup hu.1 (tag P R i), show D = _ from rfl, sum_image hin.injOn]
      refine sum_congr rfl fun a _ => ?_
      have hh := ht a
      simp [markAt,center,hi] at hh
      rw [hh]
    rw [he,count_singletons]
    exact cut_at P m D c
  · have hsum : (∑ j ∈ D, endsAt (markAt P m i j) (x i j)) =
        U + reflect (tag P R i) U := by
      rw [show D = _ from rfl, sum_image hin.injOn]
      simp only [endsAt,hx,ht,sum_add_distrib]
      have hid := sum_nodup (n := n) hu.1 id
      rw [Multiset.map_id] at hid
      simp only [id_eq] at hid
      rw [hid]
      exact congrArg (U+·) (sum_nodup hu.1 (fun a => tag P R i a - a))
    rw [hs,← hsum, sum_add_sum_compl]
    rfl

end
end Absorbers.Pool

/- Closure.lean.in -/
namespace Absorbers.Pool
noncomputable section
open Finset Private Slots Centers
open scoped Classical
variable {n : ℕ} [NeZero n] (P : Ground n) (m : ℕ)

/-- The total bound per class. -/
def budget (l m : ℕ) := (4 + 40*512^2)*l*m

private lemma enough (h : Room P.A P.Y P.Z (budget P.C.card m+24)) (t : Kind P) :
    8 * (∑ _ : Kind P, m) < (univ.filter fun u => (slots P).kind u = t).card := by
  apply lt_of_lt_of_le _ (type_supply P t)
  have hc : Fintype.card (Kind P) = 3 * P.C.card := by simp [Kind, Side]
  rw [sum_const,card_univ,Nat.nsmul_eq_mul,hc,mul_assoc 3]
  have hbound := starts_count (labels P t.1) (center P t)
  obtain ⟨hi,hy,hz⟩ := h
  have ha := card_le_univ P.A
  have hd := card_le_univ P.Z
  rw [ZMod.card] at ha hd
  unfold budget at hy hz
  rw [mul_assoc (4+40*512^2)] at hy hz
  unfold labels at hbound ⊢
  split_ifs at hbound ⊢ <;> omega

private lemma get_board {R : Finset (Item P)}
    (h : Room P.A P.Y P.Z (budget P.C.card m+24))
    (hr : Separated (slots P) R) (hs : R.card ≤ m) :
    ∃ x : Name P m, ∃ L : Fixed P m, Board P m R x L := by
  obtain ⟨Q,hsub,hsep,_,hfull⟩ := Slots.extend (slots P) (fun _ => m) R hr
    (fun t => (card_filter_le _ _).trans hs) (enough P m h)
  exact board_of_extension P m R Q hsub hr hsep hfull

omit [NeZero n] in
private lemma ready_le {A Y Z : Finset (G n)} {f g : G n → G n} {k t : ℕ}
    (h : Ready f g A Y Z k) (ht : t ≤ k) : Ready f g A Y Z t := by
  intro A' Y' Z' ha hy hz h₁ h₂ h₃
  exact h _ _ _ ha hy hz (by omega) (by omega) (by omega)

private lemma tag_column {R : Finset (Item P)} {U : Multiset (G n)}
    (h : Clean (Used P R 1) U) :
    reflect (tag P R 1) U = opposite U := by
  refine Multiset.map_congr rfl ?_
  intro a ha
  have ha' : Present P R 1 a := (mem_filter.mp (h.2 a ha)).2
  obtain ⟨u,_,hu,hc⟩ := Classical.choose_spec ha'
  have he : u.1.1 = 1 := congrArg Prod.fst hu
  rw [tag,dif_pos ha',← hc]
  simp [center,he]

/-- A fixed bank for all admissible balanced cuts of an indexed
reservation. The bound includes the entire stock of paired slots. -/
private lemma fill {R : Finset (Item P)} {x : Name P m} {L : Fixed P m}
    (h : Room P.A P.Y P.Z (budget P.C.card m+24)) (hB : Board P m R x L) :
    ∃ U V W : Multiset (G n), Clean P.A (stock P m x 0 + U) ∧
      Clean P.Y (stock P m x 1 + V) ∧ Clean P.Z (stock P m x 2 + W) ∧
      (stock P m x 0 + U).card ≤ budget P.C.card m ∧
      ∀ (I J K : ↥P.C → Finset (Fin (2*m))), (∀ c, L 0 c ⊆ I c) →
        (∀ c, L 1 c ⊆ J c) → (∀ c, L 2 c ⊆ K c) →
        (∀ c, (I c).card = (K c).card) → (stack I).card = (stack J).card →
        Covers (U+∑ i ∈ stack I, endsAt (markAt P m 0 i) (x 0 i))
          (V+∑ j ∈ stack J, endsAt (markAt P m 1 j) (x 1 j))
          (W+∑ k ∈ stack K, endsAt (markAt P m 2 k) (x 2 k)) := by
  have hroom : Room (P.A \ (stock P m x 0).toFinset) (P.Y \ (stock P m x 1).toFinset)
      (P.Z \ (stock P m x 2).toFinset)
      (20*(2*Fintype.card (↥P.C)*m*512^2)+24) := by
    apply spend h
    all_goals rw [stock_count,Fintype.card_coe]; unfold budget; exact le_of_eq (by ring)
  have hp : (stack (L 1)).card = Fintype.card (↥P.C)*m := by
    simp [stack_card,hB.count]
  have hpos : Fintype.card (Pos P m) = 2 * Fintype.card (↥P.C)*m := by
    rw [Fintype.card_prod,Fintype.card_fin]; ring
  obtain ⟨U,V,W,hu,hv,hw,_,_,hsize,hmatch⟩ :=
    realized_templates m (L 0) (stack (L 1)) (L 2) (Fintype.card_fin _) hpos
      (Fintype.card_fin _) (hB.count 0) hp (hB.count 2) Subtype.val (x 0) (x 1) (x 2)
      _ _ _ hroom
  refine ⟨U,V,W,clean_append (hB.fresh 0) hu,clean_append (hB.fresh 1) hv,
    clean_append (hB.fresh 2) hw,?_,?_⟩
  · rw [Multiset.card_add,stock_count]
    rw [Fintype.card_coe] at hsize
    unfold budget
    rw [show 4*P.C.card*m = 2*(2*P.C.card*m) by ring]
    exact hsize
  · intro I J K hi hj hk he hc
    exact hmatch I (stack J) K hi (stack_mono hj) hk he hc

/-- Multiset formulation of universal absorption, counting every
occurrence. The rows of the bank use distinct labels. The remainder
may contain repeats. Concatenation of multisets keeps all occurrences. -/
def Universal (A Y Z : Finset (G n)) (b t : ℕ) : Prop :=
  ∃ X W O : Multiset (G n), Clean A X ∧ Clean Y W ∧ Clean Z O ∧
    X.card = W.card ∧ X.card = O.card ∧ X.card ≤ b ∧ Covers X W O ∧
    ∀ S : List (Triple n), S.length ≤ t → charge S = 0 →
      Covers (X+rows S) (W+cols S) (O+outs S)

/-- Deterministic completion from a single simultaneous reservation.
The flexible vertices needed for an input list of size t can be chosen
adaptively. All private auxiliaries are fixed before the list arrives. -/
theorem complete (R : Finset (Item P)) (t : ℕ)
    (h : Room P.A P.Y P.Z (budget P.C.card m+24))
    (hr : Separated (slots P) R) (hs : R.card ≤ m)
    (hready : Ready (tag P R 0) (tag P R 2) (Used P R 0) (Used P R 1) (Used P R 2) (12*t)) :
    Universal P.A P.Y P.Z (budget P.C.card m) t := by
  obtain ⟨x,L,hB⟩ := get_board P m h hr hs
  obtain ⟨U,V,W,hu,hv,hw,hsize,huse⟩ := fill P m h hB
  have htotal (S : List (Triple n)) (ht : S.length ≤ t) (hz : charge S = 0) :
      Covers ((stock P m x 0+U)+rows S) ((stock P m x 1+V)+cols S) ((stock P m x 2+W)+outs S) := by
    obtain ⟨X,Y,Z,hx,hy,hz',hxy,_,_,hbal,_,haug⟩ := marked_absorber S _ _ _
      (ready_le hready (Nat.mul_le_mul_left _ ht)) hz
    obtain ⟨I,hI,hci,hix,hex⟩ := cut P m hB 0 hx
    obtain ⟨J,hJ,hcj,_,hey⟩ := cut P m hB 1 hy
    obtain ⟨K,hK,_,hkz,hez⟩ := cut P m hB 2 hz'
    have hik (c : ↥P.C) : (I c).card = (K c).card := by
      have h₁ := hix (by decide) c
      have h₂ := hkz (by decide) c
      rw [hbal] at h₁
      omega
    have hf := huse I J K hI hJ hK hik (by omega)
    rw [tag_column P hy] at hey
    rw [hex,hey,hez]
    exact covers_congr (hf.add haug) (by ac_rfl) (by ac_rfl) (by ac_rfl)
  have hbase : Covers (stock P m x 0+U) (stock P m x 1+V) (stock P m x 2+W) := by
    simpa [rows,cols,outs,collect] using htotal [] (by simp)
      (by simp [charge,rows,cols,outs,collect])
  exact ⟨_,_,_,hu,hv,hw,(counts hbase).1,(counts hbase).2.1,hsize,hbase,htotal⟩

#print axioms complete

end
end Absorbers.Pool

/- Scale.lean.in -/
namespace Absorbers.Pool
noncomputable section
open Finset Private Centers
open scoped Classical
variable {n : ℕ} [NeZero n]

private lemma room_of (A Y Z : Finset (G n)) (k : ℕ) (r : ℝ)
    (hr : 100 ≤ r) (hn : 20*r ≤ n)
    (ha : (n:ℝ)+20*r ≤ 2*A.card) (hy : (n:ℝ)-Y.card ≤ r)
    (hz : (n:ℝ)-Z.card ≤ r) (hk : (k:ℝ) ≤ r) : Room A Y Z k := by
  have hY := card_le_univ Y
  have hZ := card_le_univ Z
  rw [ZMod.card] at hY hZ
  have hy' : ((n-Y.card : ℕ) : ℝ) ≤ r := by rwa [Nat.cast_sub hY]
  have hz' : ((n-Z.card : ℕ) : ℝ) ≤ r := by rwa [Nat.cast_sub hZ]
  constructor
  · exact_mod_cast (show 2*((n-Y.card : ℕ) : ℝ) + ((n-Z.card : ℕ) : ℝ) + 18 + 4*k < A.card
      by linarith)
  · exact_mod_cast (show 3*((n-Y.card : ℕ) : ℝ) + 20 + 3*k < n by linarith)
  · exact_mod_cast (show 3*(n:ℝ)+4*k < 2*A.card+2*Z.card by linarith)

private lemma holes_core (Z C : Finset (G n)) (l : ℕ) (hl : C.card ≤ l)
    {δ : ℝ} (hz : (1-δ/((l:ℝ)+1))*n ≤ Z.card) :
    (n:ℝ) - (core Z C).card ≤ δ*n := by
  have he := (core_loss Z C).trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right hl 1))
  have hc (T : Finset (G n)) : Tᶜ.card + T.card = n := by
    rw [card_compl, Nat.sub_add_cancel (card_le_univ _), ZMod.card]
  have cast (T : Finset (G n)) : (Tᶜ.card:ℝ) + T.card = n := by exact_mod_cast hc T
  have he' : ((core Z C)ᶜ.card:ℝ) ≤ ((l:ℝ)+1)*Zᶜ.card := by exact_mod_cast he
  have hh : (Zᶜ.card:ℝ) ≤ δ/((l:ℝ)+1)*n := by linarith [cast Z]
  have hm := he'.trans (mul_le_mul_of_nonneg_left hh (by positivity))
  rw [← mul_assoc,mul_div_cancel₀ _ (by positivity)] at hm
  linarith [cast (core Z C)]

private lemma eventual (r c : ℝ) (hr : 0 < r) :
    ∃ N : ℕ, ∀ n ≥ N, c ≤ r*(n:ℝ) := by
  refine ⟨⌈c / r⌉₊,fun n hn => ?_⟩
  rw [mul_comm]
  exact (div_le_iff₀ hr).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn))

private lemma ceil_two {x : ℝ} (hx : 1 ≤ x) : (⌈x⌉₊:ℝ) ≤ 2*x := by
  have := Nat.ceil_lt_add_one (show 0 ≤ x by linarith)
  linarith

private lemma scales (l : ℕ) (hl : 40 ≤ l) (δ α : ℝ) (hd : 0 < δ) (ha : 0 < α) :
    ∃ β ω ξ : ℝ, 0 < β ∧ β ≤ 1 ∧ 6 * l * β ≤ 1 ∧ 0 < ω ∧ 0 < ξ ∧
      ∃ N : ℕ, ∀ n ≥ N, 100 ≤ δ*(n:ℝ) ∧
        (((l+2)*(16*⌈ω*n⌉₊) : ℕ) : ℝ) ≤ δ*n ∧
        ((budget l ⌈β*n⌉₊ + 24 : ℕ) : ℝ) ≤ δ*n ∧
        (budget l ⌈β*n⌉₊ : ℝ) ≤ α*n ∧
        3*((12*⌊ξ*n⌋₊ : ℕ) : ℝ) < ω*β^16*n/2 := by
  let d := (4+40*512^2)*l
  have hl' : (0 : ℝ) < l := Nat.cast_pos.mpr (by omega)
  have hd' : (0 : ℝ) < d := by unfold d; positivity
  let β := min 1 (min (1/(6*l : ℝ)) (min α δ / (4*d)))
  let ω := δ / (64*(l+2 : ℝ))
  let ξ := ω * β^16 / 100
  have hb : 0 < β := lt_min zero_lt_one (lt_min (by positivity)
    (div_pos (lt_min ha hd) (by positivity)))
  have hw : 0 < ω := by unfold ω; positivity
  have hξ : 0 < ξ := by unfold ξ; positivity
  have hb' : β ≤ 1/(6*l : ℝ) := (min_le_right ..).trans (min_le_left ..)
  have hb'' : β ≤ min α δ / (4*d) := (min_le_right ..).trans (min_le_right ..)
  have hβ := (le_div_iff₀ (by positivity : 0 < 4*(d:ℝ))).mp hb''
  have hω : ω * (64*(l+2 : ℝ)) = δ := div_mul_cancel₀ _ (by positivity)
  obtain ⟨N,hN⟩ := eventual δ 100 hd
  obtain ⟨M,hM⟩ := eventual β 1 hb
  obtain ⟨K,hK⟩ := eventual ω 1 hw
  refine ⟨β,ω,ξ,hb,min_le_left ..,?_,hw,hξ,N+M+K+1,?_⟩
  · rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 6*(l:ℝ))).mp hb'
  intro n hn
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1 := hN n (by omega)
  have hm := ceil_two (hM n (by omega))
  have hk := ceil_two (hK n (by omega))
  have hbd : (budget l ⌈β*n⌉₊ : ℝ) ≤ (min α δ)*n/2 := by
    change ((d * ⌈β*n⌉₊ : ℕ) : ℝ) ≤ _
    rw [Nat.cast_mul]
    linarith [mul_le_mul_of_nonneg_left hm hd'.le, mul_le_mul_of_nonneg_right hβ hn'.le]
  refine ⟨hn1,?_,?_,?_,?_⟩
  · push_cast
    linarith [mul_le_mul_of_nonneg_left hk (show (0:ℝ) ≤ l+2 by positivity),
      congrArg (fun x : ℝ => x*n) hω]
  · rw [Nat.cast_add,Nat.cast_ofNat]
    linarith [mul_le_mul_of_nonneg_right (min_le_right α δ) hn'.le]
  · linarith [mul_le_mul_of_nonneg_right (min_le_left α δ) hn'.le, mul_pos ha hn']
  · have hfl := Nat.floor_le (show 0 ≤ ξ*n by positivity)
    rw [Nat.cast_mul,Nat.cast_ofNat]
    unfold ξ at hfl
    linarith [show 0 < ω*β^16*n by positivity]

/-- Universal private absorber in multiset coordinates, with the
quantifier order and support threshold of Lemma 7. The full slot
and auxiliary sizes are bounded by αn, uniformly over all inputs.
The input list ranges over all triples of labels, with arbitrary
multiplicities, and has no prescribed pairing constraint. -/
theorem universal_absorber (η : ℝ) (hη : 0 < η) :
    ∃ ν : ℝ, 0 < ν ∧ ∀ α : ℝ, 0 < α → ∃ ξ : ℝ, 0 < ξ ∧ ∃ N : ℕ,
      ∀ n ≥ N, ∀ [NeZero n], ∀ A Y Z : Finset (ZMod n),
        (1/2+η)*n ≤ (A.card : ℝ) → (1-ν)*n ≤ (Y.card : ℝ) → (1-ν)*n ≤ (Z.card : ℝ) →
        Universal A Y Z ⌊α*n⌋₊ ⌊ξ*n⌋₊ := by
  obtain ⟨l,hl,hcenter⟩ := centers η hη
  let δ := min (η/100) (1/100)
  have hd : 0 < δ := lt_min (by positivity) (by norm_num)
  let ν := δ / ((l:ℝ)+1)
  refine ⟨ν,by unfold ν; positivity,?_⟩
  intro α ha
  obtain ⟨β,ω,ξ,hb,hu,hβ,hw,hξ,N,hN⟩ := scales l hl δ α hd ha
  obtain ⟨M,hM⟩ := reserve β ω hb hu hw
  refine ⟨ξ,hξ,N+M+4*l,?_⟩
  intro n hn _ A Y Z hA hY hZ
  obtain ⟨hr,havoid,hbank,hbudget,hscale⟩ := hN n (by omega)
  have hn' : (0:ℝ) ≤ n := by positivity
  have hd' : 20*δ ≤ η := by have := min_le_left (η/100) (1/100); unfold δ; linarith
  have small : 20*(δ*n) ≤ (n:ℝ) := by
    linarith [mul_le_mul_of_nonneg_right (show δ ≤ 1/100 from min_le_right ..) hn']
  have hA' : Fintype.card (ZMod n) ≤ 2*A.card := by
    rw [ZMod.card]
    exact_mod_cast (show (n:ℝ) ≤ 2*(A.card:ℝ) by linarith [mul_nonneg hη.le hn'])
  obtain ⟨C,AA,hc,hsub,hloss,hg⟩ := hcenter A (by rw [ZMod.card]; omega) hA'
  rw [ZMod.card] at hloss
  have hC : C.Nonempty := card_pos.mp (by omega)
  have hAA : (n:ℝ)+20*(δ*n) ≤ 2*AA.card := by
    have hsum : ((A \ AA).card:ℝ)+AA.card = A.card := by
      exact_mod_cast card_sdiff_add_card_eq_card hsub
    linarith [mul_le_mul_of_nonneg_right hd' hn']
  have hy := holes_core Y {0} l (by rw [card_singleton]; omega) hY
  have hz := holes_core Z C l hc.le hZ
  let P : Ground n := ⟨A,Y,Z,C⟩
  have hroom : Room AA (core Y {0}) (core Z C) ((C.card+2)*(16*⌈ω*n⌉₊)) := by
    rw [hc]
    exact room_of _ _ _ _ _ hr small hAA hy hz havoid
  obtain ⟨R,hsep,hs,hready⟩ := hM n (by omega) P AA (12*⌊ξ*n⌋₊) hsub hC hg
    (by change 6*C.card*β ≤ 1; rwa [hc]) hroom hscale
  have hreg (T : Finset (G n)) (ht : (n:ℝ) - (core T C).card ≤ δ*n) :
      (n:ℝ)-T.card ≤ δ*n := by
    have hle : ((core T C).card : ℝ) ≤ T.card := Nat.cast_le.mpr (card_filter_le ..)
    linarith
  have hY' : (n:ℝ)-Y.card ≤ δ*n := by
    have hle : ((core Y {0}).card : ℝ) ≤ Y.card := Nat.cast_le.mpr (card_filter_le ..)
    linarith
  have hroom' : Room A Y Z (budget C.card ⌈β*n⌉₊+24) := by
    rw [hc]
    exact room_of _ _ _ _ _ hr small (hAA.trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hsub)) (by norm_num)))
      hY' (hreg Z hz) hbank
  have hcount : R.card ≤ ⌈β*n⌉₊ := Nat.cast_le.mp (hs.trans (Nat.le_ceil _))
  obtain ⟨X,W,O,hx,hw',ho,hxw,hxo,hcnt,hcov,hall⟩ :=
    complete P _ R _ hroom' hsep hcount hready
  change X.card ≤ budget C.card _ at hcnt
  rw [hc] at hcnt
  exact ⟨X,W,O,hx,hw',ho,hxw,hxo,hcnt.trans (Nat.le_floor hbudget),hcov,hall⟩

#print axioms universal_absorber

end
end Absorbers.Pool

/- Occurrences.lean.in -/
/-! From label multisets to matching actual row occurrences. -/
namespace Absorbers
noncomputable section
open Finset Private Pool
open scoped Classical
variable {n : ℕ} {I : Type}

private lemma cells {X W O : Multiset (ZMod n)} (h : Covers X W O) :
    ∃ M : Multiset (ZMod n × ZMod n), M.map Prod.fst = X ∧ M.map Prod.snd = W ∧
      M.map (fun p => p.1+p.2) = O := by
  induction h with
  | nil => exact ⟨0,by simp⟩
  | cell a b => exact ⟨{(a,b)},by simp⟩
  | add _ _ ih ih' =>
    obtain ⟨M,h₁,h₂,h₃⟩ := ih
    obtain ⟨N,h₄,h₅,h₆⟩ := ih'
    exact ⟨M+N,by simp [Multiset.map_add,h₁,h₂,h₃,h₄,h₅,h₆]⟩

private lemma assign (x : I → ZMod n) (U : Finset I) (M : Multiset (ZMod n × ZMod n))
    (h : M.map Prod.fst = U.val.map x) :
    ∃ y : I → ZMod n, U.val.map (fun i => (x i,y i)) = M := by
  induction U using Finset.induction_on generalizing M with
  | empty =>
    have hM : M = 0 := by simpa using h
    exact ⟨fun _ => 0,by simp [hM]⟩
  | @insert i U hi ih =>
    rw [insert_val_of_notMem hi,Multiset.map_cons] at h
    obtain ⟨a,ha,hx,ht⟩ := (Multiset.map_eq_cons ..).mpr h
    obtain ⟨y,hy⟩ := ih _ ht
    let y' := fun j => if j = i then a.2 else y j
    have he : U.val.map (fun j => (x j,y' j)) = M.erase a := by
      rw [← hy]
      exact Multiset.map_congr rfl fun j hj => by
        have hne : j ≠ i := fun e => hi (e ▸ hj)
        simp [y',hne]
    refine ⟨y',?_⟩
    rw [insert_val_of_notMem hi,Multiset.map_cons,he,
      show (x i,y' i) = a by rw [← hx]; simp [y'],Multiset.cons_erase ha]

/-- A perfect matching on occurrence indices, columns and outputs.
Both maps are injective on the selected row indices, and both images
are prescribed. -/
def Perfect (x : I → ZMod n) (U : Finset I) (Y Z : Finset (ZMod n)) : Prop :=
  ∃ y : I → ZMod n, Set.InjOn y U ∧ U.image y = Y ∧
    Set.InjOn (fun i => x i+y i) U ∧ U.image (fun i => x i+y i) = Z

private lemma mapped {U : Finset I} {Y : Finset (ZMod n)} (y : I → ZMod n)
    (h : U.val.map y = Y.val) : Set.InjOn y U ∧ U.image y = Y := by
  have hn : (U.val.map y).Nodup := h.symm ▸ Y.nodup
  refine ⟨fun i hi j hj he => Multiset.inj_on_of_nodup_map hn i hi j hj he,?_⟩
  ext a
  change a ∈ U.image y ↔ a ∈ Y.val
  rw [← h,Multiset.mem_map,mem_image]
  rfl

theorem covers_perfect (x : I → ZMod n) (U : Finset I) (Y Z : Finset (ZMod n))
    (h : Covers (U.val.map x) Y.val Z.val) : Perfect x U Y Z := by
  obtain ⟨M,hx,hy,hz⟩ := cells h
  obtain ⟨y,he⟩ := assign x U M hx
  rw [← he,Multiset.map_map] at hy hz
  have h₁ := mapped (Y := Y) (U := U) y hy
  have h₂ := mapped (Y := Z) (U := U) (fun i => x i+y i) hz
  exact ⟨y,h₁.1,h₁.2,h₂⟩

#print axioms covers_perfect

private lemma collect_map {α : Type} (S : List α) (f : α → ZMod n) :
    collect f S = (S : Multiset α).map f := by
  induction S with
  | nil => simp [collect]
  | cons i S ih => simp [collect,ih]

private lemma equiv_map {α : Type} (A : Finset α) (B : Finset (ZMod n)) (e : ↥A ≃ ↥B) :
    A.attach.val.map (fun i => (e i).val) = B.val := by
  have h := Equiv.sum_comp e (fun j => ({j.val} : Multiset (ZMod n)))
  rw [subtype_sum B (fun j => ({j} : Multiset (ZMod n))),sum_multiset_singleton] at h
  rw [← h]
  change (univ : Finset (↥A)).val.map (fun i => (e i).val) = _
  rw [sum_eq_multiset_sum,← Multiset.sum_map_singleton
    ((univ : Finset (↥A)).val.map (fun i => (e i).val)),Multiset.map_map]
  rfl

private lemma input_list (x : I → ZMod n) (U : Finset I) (Y Z : Finset (ZMod n))
    (hy : U.card = Y.card) (hz : U.card = Z.card)
    (h : (∑ i ∈ U, x i) + (∑ y ∈ Y, y) = ∑ z ∈ Z, z) :
    ∃ S : List (Triple n), S.length = U.card ∧ charge S = 0 ∧
      rows S = U.val.map x ∧ cols S = Y.val ∧ outs S = Z.val := by
  let f := U.equivOfCardEq hy
  let g := U.equivOfCardEq hz
  let S := U.attach.toList.map fun i => (x i.val,(f i).val,(g i).val)
  have hr : rows S = U.val.map x := by
    rw [rows,collect_map]
    unfold S
    rw [← Multiset.map_coe, Finset.coe_toList,Multiset.map_map]
    exact Multiset.attach_map_val' U.val x
  have hc : cols S = Y.val := by
    rw [cols,collect_map]
    unfold S
    rw [← Multiset.map_coe,Finset.coe_toList,Multiset.map_map]
    exact equiv_map U Y f
  have ho : outs S = Z.val := by
    rw [outs,collect_map]
    unfold S
    rw [← Multiset.map_coe,Finset.coe_toList,Multiset.map_map]
    exact equiv_map U Z g
  refine ⟨S,by simp [S],?_,hr,hc,ho⟩
  rw [charge,hr,hc,ho,sub_eq_zero]
  simpa only [sum_eq_multiset_sum,Multiset.map_id'] using h

private lemma representatives [Fintype I] [DecidableEq I] (x : I → ZMod n)
    (X : Multiset (ZMod n)) (hx : Clean (univ.image x) X) :
    ∃ U : Finset I, U.val.map x = X ∧ Set.InjOn x U := by
  have hv (a : ↥X.toFinset) : ∃ i : I, x i = a.val := by
    obtain ⟨i,_,hi⟩ := mem_image.mp (hx.2 _ (Multiset.mem_toFinset.mp a.property))
    exact ⟨i,hi⟩
  choose r hr using hv
  have hi : Function.Injective r := fun a b he =>
    Subtype.ext ((hr a).symm.trans ((congrArg x he).trans (hr b)))
  let U := univ.image r
  have he : U.val.map x = X := by
    have hs : U.val.map x = ∑ i ∈ U, ({x i} : Multiset (ZMod n)) := by
      rw [sum_eq_multiset_sum, ← Multiset.sum_map_singleton (U.val.map x), Multiset.map_map]
      rfl
    rw [hs,show U = univ.image r from rfl,sum_image hi.injOn]
    simp_rw [hr]
    rw [subtype_sum X.toFinset (fun a => ({a} : Multiset (ZMod n))),
      sum_multiset_singleton,Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hx.1]
  exact ⟨U,he,fun i ha j hb hij =>
    Multiset.inj_on_of_nodup_map (show (U.val.map x).Nodup by rw [he]; exact hx.1) i ha j hb hij⟩

private lemma val_union {α : Type} [DecidableEq α] {U V : Finset α} (h : Disjoint U V) :
    (U ∪ V).val = U.val + V.val := by
  rw [← Finset.disjUnion_eq_union U V h]
  rfl

/-- A bank uses actual row indices and subsets of the prescribed
column and output classes. All admissible disjoint remainders can be
matched together with the bank. The used row representatives are
pairwise distinct in label, even when the remainder has repeated labels. -/
def Absorbing [DecidableEq I] (x : I → ZMod n) (Y Z : Finset (ZMod n))
    (b t : ℕ) : Prop :=
  ∃ (U : Finset I) (V W : Finset (ZMod n)), V ⊆ Y ∧ W ⊆ Z ∧
    U.card = V.card ∧ U.card = W.card ∧ U.card ≤ b ∧ Set.InjOn x U ∧ Perfect x U V W ∧
    ∀ (R : Finset I) (S T : Finset (ZMod n)), S ⊆ Y → T ⊆ Z →
      Disjoint U R → Disjoint V S → Disjoint W T →
      R.card = S.card → R.card = T.card → R.card ≤ t →
      (∑ i ∈ R, x i) + (∑ s ∈ S, s) = ∑ z ∈ T, z →
      Perfect x (U ∪ R) (V ∪ S) (W ∪ T)

theorem universal_occurrences [Fintype I] [DecidableEq I] (x : I → ZMod n)
    (Y Z : Finset (ZMod n)) (b t : ℕ)
    (h : Universal (univ.image x) Y Z b t) : Absorbing x Y Z b t := by
  obtain ⟨X,V,W,hx,hv,hw,hxv,hxw,hb,hbase,habs⟩ := h
  obtain ⟨U,hu,hi⟩ := representatives x X hx
  let Y' : Finset (ZMod n) := ⟨V,hv.1⟩
  let Z' : Finset (ZMod n) := ⟨W,hw.1⟩
  have hc : U.card = X.card := by rw [← hu,Multiset.card_map]; rfl
  refine ⟨U,Y',Z',fun _ he => hv.2 _ he,fun _ he => hw.2 _ he,hc.trans hxv,
    hc.trans hxw,hc.le.trans hb,hi,covers_perfect x U Y' Z' (by rw [hu]; exact hbase),?_⟩
  intro R S T _ _ hr hs ht h₁ h₂ h₃ h₄
  obtain ⟨L,hl,hz,hxr,hys,hzt⟩ := input_list x R S T h₁ h₂ h₄
  have h' := habs L (hl.le.trans h₃) hz
  rw [hxr,hys,hzt] at h'
  apply covers_perfect
  rw [val_union hr, Multiset.map_add, hu, val_union hs, val_union ht]
  exact h'

#print axioms universal_occurrences

/-- Exact occurrence interface of the universal absorber. -/
theorem absorption (η : ℝ) (hη : 0 < η) :
    ∃ ν : ℝ, 0 < ν ∧ ∀ α : ℝ, 0 < α → ∃ ξ : ℝ, 0 < ξ ∧ ∃ N : ℕ,
      ∀ n ≥ N, ∀ [NeZero n], ∀ {I : Type} [Fintype I] [DecidableEq I],
      ∀ (x : I → ZMod n) (Y Z : Finset (ZMod n)),
        (1/2+η)*n ≤ ((univ.image x).card : ℝ) →
        (1-ν)*n ≤ (Y.card : ℝ) → (1-ν)*n ≤ (Z.card : ℝ) →
        Absorbing x Y Z ⌊α*n⌋₊ ⌊ξ*n⌋₊ := by
  obtain ⟨ν,hν,h⟩ := universal_absorber η hη
  refine ⟨ν,hν,fun α hα => ?_⟩
  obtain ⟨ξ,hξ,N,hN⟩ := h α hα
  refine ⟨ξ,hξ,N,?_⟩
  intro n hn _ I _ _ x Y Z ha hy hz
  exact universal_occurrences x Y Z _ _ (hN n hn _ _ _ ha hy hz)

#print axioms absorption

end
end Absorbers

/- Transfer.lean -/
/-!
The absorber records covers with multiplicities.  Take out one edge
over each prescribed occurrence to recover a function on the original
index set.  Conversely a matching on a subset gives a multiset cover.
-/
namespace Integration
open Finset Absorbers.Private

variable {n k : ℕ} {I : Type}

/-- Arbitrary repeats are preserved when converting a multiset cover
to a prescribed-output ordering on the original occurrence indices. -/
theorem realize (x : Fin k → ZMod n) (Y Z : Finset (ZMod n))
    (h : Covers (univ.val.map x) Y.val Z.val) :
    ∃ y : Fin k → ZMod n, Function.Injective y ∧ univ.image y = Y ∧
      Function.Injective (fun i => x i + y i) ∧ univ.image (fun i => x i + y i) = Z := by
  obtain ⟨y,hi,he,hj,hz⟩ := Absorbers.covers_perfect x univ Y Z h
  rw [coe_univ,Set.injOn_univ] at hi hj
  exact ⟨y,hi,he,hj,hz⟩

#print axioms realize

private lemma cells (x y : I → ZMod n) (U : Finset I) :
    Covers (U.val.map x) (U.val.map y) (U.val.map (fun i => x i + y i)) := by
  classical
  induction U using Finset.induction_on with
  | empty => simpa only [empty_val,Multiset.map_zero] using (Covers.nil (n := n))
  | @insert i U hi ih =>
    rw [insert_val_of_notMem hi,Multiset.map_cons,Multiset.map_cons,Multiset.map_cons]
    simp only [← Multiset.singleton_add]
    exact (Covers.cell _ _).add ih

private lemma pack (X Y Z : Multiset (ZMod n)) (hy : X.card = Y.card) (hz : X.card = Z.card) :
    ∃ S : List (Triple n), S.length = X.card ∧ rows S = X ∧ cols S = Y ∧ outs S = Z := by
  induction X using Multiset.induction_on generalizing Y Z with
  | empty =>
    have hY := Multiset.card_eq_zero.mp hy.symm
    have hZ := Multiset.card_eq_zero.mp hz.symm
    exact ⟨[],rfl,rfl,hY.symm,hZ.symm⟩
  | cons a X ih =>
    rw [Multiset.card_cons] at hy hz
    obtain ⟨b,hb⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < Y.card by omega)
    obtain ⟨c,hc⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < Z.card by omega)
    obtain ⟨Y',rfl⟩ := Multiset.exists_cons_of_mem hb
    obtain ⟨Z',rfl⟩ := Multiset.exists_cons_of_mem hc
    rw [Multiset.card_cons] at hy hz
    obtain ⟨S,hs,hr,hq,ho⟩ := ih Y' Z' (by omega) (by omega)
    refine ⟨(a,b,c)::S,by simp [hs],?_,?_,?_⟩
    · change {a} + rows S = _
      rw [hr,Multiset.singleton_add]
    · change {b} + cols S = _
      rw [hq,Multiset.singleton_add]
    · change {c} + outs S = _
      rw [ho,Multiset.singleton_add]

/-- Both the reserved bank and the rounded matching carry zero charge.
Subtracting them leaves a list eligible for this particular bank. -/
theorem finish {B C D R W O P Q T : Multiset (ZMod n)} {t : ℕ}
    (hB : Covers B C D)
    (absorb : ∀ S : List (Triple n), S.length ≤ t → charge S = 0 →
      Covers (B+rows S) (C+cols S) (D+outs S))
    (hP : Covers P Q T) (hp : P ≤ R) (hq : Q ≤ W) (ht : T ≤ O)
    (hy : (B+R).card = (C+W).card) (hz : (B+R).card = (D+O).card)
    (hs : (B+R).sum + (C+W).sum = (D+O).sum) (hsmall : (R-P).card ≤ t) :
    Covers (B+R) (C+W) (D+O) := by
  obtain ⟨hb₁,hb₂,hb₃⟩ := counts hB
  obtain ⟨hp₁,hp₂,hp₃⟩ := counts hP
  simp only [Multiset.card_add] at hy hz
  obtain ⟨S,hlen,hr,hw,ho⟩ := pack (R-P) (W-Q) (O-T)
    (by rw [Multiset.card_sub hp,Multiset.card_sub hq]; omega)
    (by rw [Multiset.card_sub hp,Multiset.card_sub ht]; omega)
  have hzero : charge S = 0 := by
    rw [charge,hr,hw,ho,sub_eq_zero]
    rw [← Multiset.sub_add_cancel hp,← Multiset.sub_add_cancel hq,
      ← Multiset.sub_add_cancel ht] at hs
    simp only [Multiset.sum_add] at hs
    exact add_left_cancel (a := D.sum + T.sum) (by
      rw [← hb₃,← hp₃]
      rw [← hb₃,← hp₃] at hs
      calc
        _ = (B.sum + ((R-P).sum + P.sum)) + (C.sum + ((W-Q).sum + Q.sum)) := by ac_rfl
        _ = _ := hs.trans (by ac_rfl))
  have h := (absorb S (hlen.le.trans hsmall) hzero).add hP
  rwa [hr,hw,ho,add_assoc,add_assoc C,add_assoc D,Multiset.sub_add_cancel hp,
    Multiset.sub_add_cancel hq,Multiset.sub_add_cancel ht] at h

#print axioms finish

end Integration

/- NearFull.lean -/
/-!
Near-full matching with prescribed outputs.  The finite type associated
with a multiset has one index for every copy of each element.
-/
namespace Integration
open Finset Absorbers.Private

variable {n : ℕ}

private lemma image_le {I : Type} {U : Finset I} {W : Finset (ZMod n)}
    {y : I → ZMod n} (hi : Set.InjOn y U) (hu : ∀ i ∈ U, y i ∈ W) :
    U.val.map y ≤ W.val := by
  rw [← image_val_of_injOn hi,val_le_iff]
  intro a ha
  obtain ⟨i,h,rfl⟩ := mem_image.mp ha
  exact hu i h

/-- After deleting the bank, match all but at most ξn occurrences
in each class. The threshold is uniform in the multiset and the sets. -/
theorem almost_full (η ξ : ℝ) (hη : 0 < η) (hξ : 0 < ξ) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ [NeZero n] (R : Multiset (ZMod n))
      (W O : Finset (ZMod n)), W.card = R.card → O.card = R.card →
      (1/2+η)*n ≤ (R.toFinset.card : ℝ) →
      2000*((n : ℝ)-R.card) ≤ η*n →
      ∃ P Q T : Multiset (ZMod n), Covers P Q T ∧ P ≤ R ∧ Q ≤ W.val ∧ T ≤ O.val ∧
        (R-P).card ≤ ⌊ξ*n⌋₊ := by
  obtain ⟨N,hN,rounding⟩ := CyclicPieces.rounding 22 ξ (by norm_num) hξ
  refine ⟨N,hN,?_⟩
  intro n hn _ R W O hW hO ha hs
  let x := fun i : R => (i : ZMod n)
  have hrow : univ.val.map x = R := Multiset.map_univ_coe R
  have hsup : univ.image x = R.toFinset := congrArg Multiset.toFinset hrow
  have hk : Fintype.card R = R.card := Multiset.card_coe R
  obtain ⟨w,hw,hr,hc,ho⟩ := BalancedFlow.dense_fractional x W O
    (hW.trans hk.symm) (hO.trans hk.symm) hη
    (by rwa [ZMod.card,hsup]) (by rwa [ZMod.card,hk])
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hhalf : (n : ℝ)/2 ≤ Fintype.card R := by
    rw [hk]
    have hle : (R.toFinset.card : ℝ) ≤ R.card := Nat.cast_le.mpr R.toFinset_card_le
    linarith [mul_pos hη hn']
  have hk' : (0 : ℝ) < Fintype.card R := by linarith
  have hupper : 11 / (Fintype.card R : ℝ) ≤ 22 / n := by
    rw [div_le_div_iff₀ hk' hn']
    linarith
  have bound (i y) : if y ∈ W ∧ x i+y ∈ O then 0 ≤ w i y ∧ w i y ≤ 22/n
      else w i y = 0 := by
    have hi := hw i y
    split
    next h =>
      rw [if_pos h] at hi
      exact ⟨le_trans (by positivity) hi.1,hi.2.trans hupper⟩
    next h => rwa [if_neg h] at hi
  obtain ⟨U,y,hu,hy,hz,hsize⟩ := rounding n hn x W O w bound hr
    (fun a h => (hc a h).le) (fun b h => (ho b h).le)
  have hp : U.val.map x ≤ R :=
    (Multiset.map_le_map (val_le_iff.mpr (subset_univ U))).trans hrow.le
  refine ⟨_,_,_,cells x y U,hp,image_le hy (fun i h => (hu i h).1),
    image_le hz (fun i h => (hu i h).2),?_⟩
  apply Nat.le_floor
  rw [Multiset.card_sub hp,Nat.cast_sub (Multiset.card_le_card hp),Multiset.card_map]
  change (R.card : ℝ) - U.card ≤ ξ*n
  rw [hk] at hsize
  linarith

#print axioms almost_full

private lemma clean_le {Y : Finset (ZMod n)} {V : Multiset (ZMod n)}
    (h : Clean Y V) : V ≤ Y.val :=
  (Multiset.le_iff_subset h.1).mpr (fun _ ha => h.2 _ ha)

private lemma after_delete (Y : Finset (ZMod n)) (C : Multiset (ZMod n))
    (h : Clean Y C) : ∃ W : Finset (ZMod n), C + W.val = Y.val := by
  refine ⟨⟨Y.val-C,Multiset.nodup_of_le (Multiset.sub_le_self ..) Y.nodup⟩,?_⟩
  exact (add_comm _ _).trans (Multiset.sub_add_cancel (clean_le h))

private lemma residual_support {B R : Multiset (ZMod n)} :
    (B+R).toFinset.card ≤ B.card + R.toFinset.card := by
  rw [Multiset.toFinset_add]
  exact (card_union_le ..).trans (Nat.add_le_add_right B.toFinset_card_le _)

/-- Every prescribed set of the right sum works when the number
of holes is at most δn, for a fixed δ chosen from the support margin. -/
theorem near_full (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ k : ℕ,
      (n : ℝ)-k ≤ δ*n →
      ∀ x : Fin k → ZMod n, (1/2+ε)*n ≤ ((univ.image x).card : ℝ) →
      ∀ Y Z : Finset (ZMod n), Y.card = k → Z.card = k →
      (∑ z ∈ Z, z) = (∑ i, x i) + ∑ y ∈ Y, y →
      ∃ y : Fin k → ZMod n, Function.Injective y ∧ univ.image y = Y ∧
        Function.Injective (fun i => x i + y i) ∧ univ.image (fun i => x i + y i) = Z := by
  obtain ⟨ν,hν,bank⟩ := Absorbers.Pool.universal_absorber ε hε
  let α := ε/8000
  have hα : 0 < α := by unfold α; positivity
  obtain ⟨ξ,hξ,M,hbank⟩ := bank α hα
  obtain ⟨L,hL,rounding⟩ := almost_full (ε/2) ξ (by positivity) hξ
  let δ := min ν α
  refine ⟨δ,lt_min hν hα,max L M,hL.trans (le_max_left ..),?_⟩
  intro n hn k hhole x ha Y Z hY hZ hsum
  let _ : NeZero n := ⟨by omega⟩
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hνk : (1-ν)*n ≤ (k : ℝ) := by
    linarith [mul_le_mul_of_nonneg_right (show δ ≤ ν from min_le_left ..) hn'.le]
  obtain ⟨B,C,D,hb,hc,hd,hbc,hbd,hbound,hbase,habs⟩ :=
    hbank n (by omega) (univ.image x) Y Z ha (by rwa [hY]) (by rwa [hZ])
  let X := univ.val.map x
  have hX : X.card = k := by simp [X]
  have hB : B ≤ X := by
    apply (Multiset.le_iff_subset hb.1).mpr
    intro a h
    obtain ⟨i,hi,he⟩ := mem_image.mp (hb.2 a h)
    exact Multiset.mem_map.mpr ⟨i,hi,he⟩
  let R := X-B
  have hr : B+R = X := (add_comm ..).trans (Multiset.sub_add_cancel hB)
  obtain ⟨W,hw⟩ := after_delete Y C hc
  obtain ⟨O,ho⟩ := after_delete Z D hd
  have hrk : (B+R).card = k := by rw [hr]; exact hX
  have hwk : (C+W.val).card = k := by rw [hw]; exact hY
  have hok : (D+O.val).card = k := by rw [ho]; exact hZ
  have hk : B.card + R.card = k := (Multiset.card_add ..).symm.trans hrk
  have hW : W.card = R.card := by
    rw [Multiset.card_add,← hbc] at hwk
    exact Nat.add_left_cancel (hwk.trans hk.symm)
  have hO : O.card = R.card := by
    rw [Multiset.card_add,← hbd] at hok
    exact Nat.add_left_cancel (hok.trans hk.symm)
  have hreal : (B.card : ℝ) + R.card = k := by exact_mod_cast hk
  have hcost : (B.card : ℝ) ≤ ε/8000*n :=
    (Nat.cast_le.mpr hbound).trans (Nat.floor_le (mul_nonneg hα.le hn'.le))
  have hs : (1/2+ε/2)*n ≤ (R.toFinset.card : ℝ) := by
    have hdrop := residual_support (B := B) (R := R)
    rw [hr] at hdrop
    have he : ((univ.image x).card : ℝ) ≤ B.card + (R.toFinset.card : ℝ) := by
      exact_mod_cast hdrop
    linarith [mul_pos hε hn']
  have hh : 2000*((n : ℝ)-R.card) ≤ ε/2*n := by
    have hd' : δ*n ≤ ε/8000*n :=
      mul_le_mul_of_nonneg_right (show δ ≤ α from min_le_right ..) hn'.le
    linarith
  obtain ⟨P,Q,T,hP,hp,hq,ht,hl⟩ := rounding n (by omega) R W O hW hO hs hh
  have hzero : (B+R).sum + (C+W.val).sum = (D+O.val).sum := by
    rw [hr,hw,ho]
    simpa only [sum_eq_multiset_sum,Multiset.map_id'] using hsum.symm
  have hcover := finish hbase habs hP hp hq ht (hrk.trans hwk.symm) (hrk.trans hok.symm)
    hzero hl
  rw [hr,hw,ho] at hcover
  exact realize x Y Z hcover

#print axioms near_full

end Integration

namespace DistinctSums
open Finset

/-- Lu–Wang–Zhang, Conjecture 8.13. The number of holes determines
which of the two constructions gives the required ordering. -/
theorem lu_wang_zhang : Conjecture := by
  intro ε hε
  obtain ⟨δ,hδ,L,hl,near⟩ := Integration.near_full ε hε
  obtain ⟨M,_,many⟩ := Reserve.many_holes ε δ hε hδ
  refine ⟨max L M,?_⟩
  intro n hn k hk hkn x ha Y hY
  rcases le_total (δ*n) ((n : ℝ)-k) with h|h
  · exact many n (by omega) k hk hkn h x ha Y hY
  · let _ : NeZero n := ⟨by omega⟩
    obtain ⟨Z,hZ,hs⟩ := choose_output_set hk hkn ((∑ i, x i) + ∑ y ∈ Y, y)
    obtain ⟨y,hi,he,hj,_⟩ := near n (by omega) k h x ha Y Z hY hZ hs
    exact ⟨y,hi,he,hj⟩

#print axioms lu_wang_zhang

end DistinctSums
