import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Data.Int.ModEq
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Han's Conjecture 2.1 on the unshifted base-two Mahler product

The coefficient computation separates the two precisions at multiples and
nonmultiples of m. The determinant proof isolates one permutation using
a row and a column weight.
-/

noncomputable section

namespace HanA1

open Polynomial Finset

/-- The product of the first L factors, as an integer polynomial. -/
def prefixProduct (ρ : ℤ[X]) (L : ℕ) : ℤ[X] :=
  ∏ k ∈ range L, expand ℤ (2 ^ k) ρ

/-- The stable coefficient in degree d. -/
def g (ρ : ℤ[X]) (d : ℕ) : ℤ := (prefixProduct ρ d).coeff d

/-- The formal series with the stable coefficients of the finite products. -/
def G (ρ : ℤ[X]) : PowerSeries ℤ := PowerSeries.mk (g ρ)

/-- The unshifted Hankel determinant. -/
def H (ρ : ℤ[X]) (n : ℕ) : ℤ :=
  Matrix.det (fun i j : Fin n => g ρ (i.val + j.val))

/-- Distance to the nearest multiple, using Euclidean residues on both sides. -/
def distMod (m n : ℕ) : ℕ := min (n % m) ((-(n : ℤ) % (m : ℤ)).toNat)

private theorem coeff_step (ρ : ℤ[X]) (hρ : ρ.coeff 0 = 1)
    (L d : ℕ) (hd : d < 2 ^ L) :
    (prefixProduct ρ (L + 1)).coeff d = (prefixProduct ρ L).coeff d := by
  rw [prefixProduct, prod_range_succ, coeff_mul]
  rw [sum_eq_single_of_mem (d, 0) (by simp)]
  · simp [coeff_expand (show 0 < 2 ^ L by positivity), hρ, prefixProduct]
  · rintro ⟨i,j⟩ hij hne
    simp only [mem_antidiagonal] at hij
    have hj : j ≠ 0 := by
      intro hj
      apply hne
      simp only [Prod.mk.injEq]
      omega
    have hnj : ¬ 2 ^ L ∣ j := fun hh => by
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hj) hh
      omega
    simp [coeff_expand (show 0 < 2 ^ L by positivity), hnj]

private theorem coeff_extend (ρ : ℤ[X]) (hρ : ρ.coeff 0 = 1)
    {L K d : ℕ} (hd : d < 2 ^ L) (h : L ≤ K) :
    (prefixProduct ρ K).coeff d = (prefixProduct ρ L).coeff d := by
  induction K, h using Nat.le_induction with
  | base => rfl
  | succ K h ih =>
    rw [coeff_step ρ hρ K d (hd.trans_le (Nat.pow_le_pow_right (by decide) h)), ih]

private theorem coeff_stable (ρ : ℤ[X]) (hρ : ρ.coeff 0 = 1)
    {L d : ℕ} (hd : d < 2 ^ L) :
    g ρ d = (prefixProduct ρ L).coeff d := by
  rcases le_total d L with h | h
  · exact (coeff_extend ρ hρ Nat.lt_two_pow_self h).symm
  · exact coeff_extend ρ hρ hd h

/-- In each degree, *every* sufficiently long initial product gives G. -/
theorem coeff_G_product (ρ : ℤ[X]) (hρ : ρ.coeff 0 = 1)
    (L d : ℕ) (hd : d < 2 ^ L) :
    PowerSeries.coeff d (G ρ) = (∏ k ∈ range L, expand ℤ (2 ^ k) ρ).coeff d := by
  rw [G, PowerSeries.coeff_mk]
  exact coeff_stable ρ hρ hd

private theorem prefix_shift (ρ : ℤ[X]) (L : ℕ) :
    prefixProduct ρ (L + 1) = ρ * expand ℤ 2 (prefixProduct ρ L) := by
  simp only [prefixProduct, prod_range_succ', pow_zero, expand_one, map_prod,
    expand_expand, pow_succ']
  rw [mul_comm]

/-- The exact coefficient form of G(x) = ρ(x) G(x²). -/
theorem mahler_coeff (ρ : ℤ[X]) (hρ : ρ.coeff 0 = 1) (d : ℕ) :
    g ρ d = ∑ ij ∈ antidiagonal d, ρ.coeff ij.1 *
      (if 2 ∣ ij.2 then g ρ (ij.2 / 2) else 0) := by
  have hd : d < 2 ^ d := Nat.lt_two_pow_self
  rw [coeff_stable ρ hρ (L := d + 1) (hd.trans_le (Nat.pow_le_pow_right (by decide)
      (Nat.le_succ d))), prefix_shift, coeff_mul]
  refine sum_congr rfl ?_
  rintro ⟨i,j⟩ hij
  simp only [mem_antidiagonal] at hij
  have hj : j / 2 < 2 ^ d := by omega
  rw [coeff_expand (by decide : 0 < 2)]
  simp only [coeff_stable ρ hρ hj]

private theorem g_zero (ρ : ℤ[X]) (hρ : ρ.coeff 0 = 1) : g ρ 0 = 1 := by
  rw [coeff_stable ρ hρ (L := 1) (by decide)]
  simp [prefixProduct, hρ]

/-- The finite sum of the dyadic monomials. -/
private def dyadicSum (L : ℕ) : ℤ[X] := ∑ k ∈ range L, X ^ (2 ^ k : ℕ)
private def Dyadic (d : ℕ) : Prop := ∃ k : ℕ, d = 2 ^ k

private theorem dyadic_digit {L d : ℕ} (hd : d < 2 ^ L) :
    Odd ((dyadicSum L).coeff d) ↔ Dyadic d := by
  rw [dyadicSum, finsetSum_coeff]
  by_cases h : Dyadic d
  · obtain ⟨k,hk⟩ := h
    have hkL : k < L := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (hk ▸ hd)
    rw [sum_eq_single_of_mem k (mem_range.mpr hkL)]
    · simp [coeff_X_pow, hk, Dyadic, odd_one]
    · intro b _ hbk
      have hn : d ≠ 2 ^ b := fun e => hbk (Nat.pow_right_injective
        (by decide : 2 ≤ (2 : ℕ)) (e.symm.trans hk))
      simp [coeff_X_pow, hn]
  · rw [sum_eq_zero]
    · simp [h]
    · intro k _
      have hn : d ≠ 2 ^ k := fun e => h ⟨k,e⟩
      simp [coeff_X_pow, hn]

/- Keep all products involving only the x^m terms inside expand m.
   Any product involving an x term and a second nonconstant choice
   contributes to the even error in the second summand. -/
private theorem product_split (ρ : ℤ[X]) (m : ℕ) (a c p q : ℤ)
    (hp : 2 ∣ p) (hq : 2 ∣ q) (E : ℤ[X])
    (hρ : ρ = 1 + C p * (C c * X ^ m) + C q * (C a * X + C 2 * E))
    (L : ℕ) :
    ∃ U V : ℤ[X], prefixProduct ρ L =
      1 + C p * expand ℤ m (C c * dyadicSum L + C 2 * U)
        + C q * (C a * dyadicSum L + C 2 * V) := by
  obtain ⟨p',rfl⟩ := hp
  obtain ⟨q',rfl⟩ := hq
  induction L with
  | zero => exact ⟨0, 0, by simp [prefixProduct, dyadicSum]⟩
  | succ L ih =>
    obtain ⟨U,V,HUV⟩ := ih
    let A := C c * dyadicSum L + C 2 * U
    let B := C a * dyadicSum L + C 2 * V
    let F := C c * X ^ (2 ^ L : ℕ)
    let D := C a * X ^ (2 ^ L : ℕ) + C 2 * expand ℤ (2 ^ L) E
    have hr : expand ℤ (2 ^ L) ρ =
        1 + C (2*p') * expand ℤ m F + C (2*q') * D := by
      rw [hρ]
      simp only [F, D, map_add, map_one, map_mul, expand_C, map_pow, expand_X,
        ← pow_mul, Nat.mul_comm m (2^L)]
    have hs : dyadicSum (L+1) = dyadicSum L + X ^ (2 ^ L : ℕ) := sum_range_succ _ _
    have hP : prefixProduct ρ (L + 1) = prefixProduct ρ L * expand ℤ (2 ^ L) ρ :=
      prod_range_succ _ _
    refine ⟨U + C p' * A * F, V + expand ℤ (2 ^ L) E +
      C p' * (expand ℤ m A * D + B * expand ℤ m F) + C q' * B * D, ?_⟩
    rw [hP, hr, HUV, hs]
    simp only [A, B, D, F, map_add, map_mul, expand_C, map_pow, expand_X]
    ring

private def price (m t u d : ℕ) : ℕ :=
  if d = 0 then 0 else if m ∣ d then t else t + u

private theorem dyadic_div {m d r : ℕ} (hm : m = 2 ^ r) (hmd : m ∣ d) :
    Dyadic (d / m) ↔ Dyadic d := by
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨r + k, by rw [pow_add, ← hm, ← hk, Nat.mul_div_cancel' hmd]⟩
  · rintro ⟨k,hk⟩
    subst d
    subst m
    have hrk := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp hmd
    refine ⟨k - r, ?_⟩
    conv => lhs; arg 1; rw [← Nat.add_sub_of_le hrk, pow_add]
    exact Nat.mul_div_cancel_left _ (by positivity)

private theorem odd_digit {z : ℤ} (hz : Odd z) (b y : ℤ) :
    Odd (z * b + 2 * y) ↔ Odd b := by
  rw [Int.odd_add, Int.odd_mul, and_iff_right hz]
  simp [even_iff_two_dvd]

private theorem coeff_price (ρ : ℤ[X]) (hzero : ρ.coeff 0 = 1) {m r t u : ℕ} {a c : ℤ}
    (hm : m = 2 ^ r) (ht : 1 ≤ t) (hu : 1 ≤ u) (ha : Odd a) (hc : Odd c)
    (hcong : ∀ i, ρ.coeff i ≡
      (1 + C (2 ^ (t+u) * a) * X + C (2 ^ t * c) * X ^ m).coeff i
        [ZMOD 2 ^ (t+u+1)]) (d : ℕ) :
    ∃ z : ℤ, g ρ d = 2 ^ price m t u d * z ∧
      (Odd z ↔ d = 0 ∨ Dyadic d) := by
  by_cases hd : d = 0
  · subst d
    exact ⟨1, by simp [g_zero ρ hzero, price], by simp [odd_one]⟩
  have hmpos : 0 < m := by rw [hm]; positivity
  have he : C ((2 : ℤ) ^ (t+u+1)) ∣
      ρ - (1 + C (2 ^ (t+u) * a) * X + C (2 ^ t * c) * X ^ m) := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    rw [coeff_sub]
    exact Int.modEq_iff_dvd.mp (hcong i).symm
  obtain ⟨E,hE⟩ := he
  have hρ : ρ = 1 + C ((2 : ℤ) ^ t) * (C c * X ^ m) +
      C ((2 : ℤ) ^ (t+u)) * (C a * X + C 2 * E) := by
    rw [sub_eq_iff_eq_add.mp hE, pow_succ]
    simp only [map_mul]
    ring
  have hp : (2 : ℤ) ∣ 2 ^ t := dvd_pow_self _ (by omega)
  have hq : (2 : ℤ) ∣ 2 ^ (t+u) := dvd_pow_self _ (by omega)
  obtain ⟨U,V,h⟩ := product_split ρ m a c _ _ hp hq E hρ d
  unfold g
  rw [h, coeff_add, coeff_add, coeff_one, if_neg hd, zero_add, coeff_C_mul,
    coeff_expand hmpos, coeff_C_mul]
  simp only [coeff_add, coeff_C_mul, price, hd, if_false, false_or]
  by_cases hmd : m ∣ d
  · rw [if_pos hmd, if_pos hmd]
    obtain ⟨v,hv⟩ : (2 : ℤ) ∣ 2 ^ u := dvd_pow_self _ (by omega)
    refine ⟨c * (dyadicSum d).coeff (d / m) +
      2 * (U.coeff (d / m) + v * (a * (dyadicSum d).coeff d + 2 * V.coeff d)), ?_, ?_⟩
    · rw [pow_add, hv]
      ring
    · rw [odd_digit hc, dyadic_digit ((Nat.div_le_self d m).trans_lt Nat.lt_two_pow_self),
        dyadic_div hm hmd]
  · rw [if_neg hmd, if_neg hmd, mul_zero, zero_add]
    exact ⟨_, rfl, (odd_digit ha _ _).trans (dyadic_digit Nat.lt_two_pow_self)⟩

/- The special permutation of a dyadic Hankel matrix, as in the proof of
   Theorem 2.1 of J. Cigler, arXiv:1803.05164v2. Existence proceeds by
   reflection. For uniqueness we compare permutations and their inverses
   at a largest index of disagreement. -/
private def Edge (i j : ℕ) : Prop :=
  (i = 0 ∧ j = 0) ∨ (0 < i ∧ 0 < j ∧ Dyadic (i + j))

private def Good {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i, Edge i.val (σ i).val

private theorem existence_nat (n : ℕ) :
    ∃ f : ℕ → ℕ, ∀ i < n, f i < n ∧ f (f i) = i ∧ Edge i (f i) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ 1
    · refine ⟨id, fun i hi => ⟨hi, rfl, Or.inl ?_⟩⟩
      simp only [id_eq]
      omega
    let l := Nat.log 2 (n-1)
    let p := 2 ^ (l+1)
    have hlo : 2 ^ l ≤ n-1 := Nat.pow_log_le_self 2 (by omega)
    have hp : p ≤ 2 * (n-1) := by
      rw [show p = 2 ^ l * 2 from pow_succ 2 l]
      omega
    have hp' : n-1 < p := Nat.lt_pow_succ_log_self (by decide) _
    let k := p + 1 - n
    have hk : k < n := by omega
    obtain ⟨f,hf⟩ := ih k hk
    refine ⟨fun i => if i < k then f i else p - i, ?_⟩
    intro i hi
    by_cases hik : i < k
    · obtain ⟨hfi,hff,hed⟩ := hf i hik
      simp only [if_pos hik, if_pos hfi]
      exact ⟨hfi.trans hk, hff, hed⟩
    · have hpi : ¬ p-i < k := by omega
      simp only [if_neg hik, if_neg hpi]
      exact ⟨by omega, by omega, Or.inr ⟨by omega, by omega, l+1,
        show i + (p-i) = p by omega⟩⟩

private theorem good_exists (n : ℕ) : ∃ σ : Equiv.Perm (Fin n), Good σ := by
  obtain ⟨f,hf⟩ := existence_nat n
  let u : Fin n → Fin n := fun i => ⟨f i.val, (hf i.val i.isLt).1⟩
  have hi : Function.Involutive u := fun i => Fin.ext (hf i.val i.isLt).2.1
  exact ⟨⟨u,u,hi,hi⟩, fun i => (hf i.val i.isLt).2.2⟩

private theorem dyadic_gap {x y : ℕ} (hx : Dyadic x) (hy : Dyadic y) (h : x < y) :
    2 * x ≤ y := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by decide)
    ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h)

private theorem edge_forced {i j k : ℕ} (hj : Edge i j) (hk : Edge i k)
    (hji : j ≤ i) (hki : k ≤ i) : j = k := by
  rcases hj with ⟨rfl,rfl⟩ | ⟨hi,hj,hij⟩
  · omega
  rcases hk with ⟨hi',_⟩ | ⟨_,hk,hik⟩
  · omega
  rcases lt_trichotomy (i+j) (i+k) with h | h | h
  · have := dyadic_gap hij hik h
    omega
  · omega
  · have := dyadic_gap hik hij h
    omega

private theorem good_symm {n : ℕ} {σ : Equiv.Perm (Fin n)} (h : Good σ) :
    Good σ.symm := by
  intro i
  have h' := h (σ.symm i)
  rw [σ.apply_symm_apply] at h'
  rcases h' with ⟨h₁,h₂⟩ | ⟨h₁,h₂,h₃⟩
  · exact Or.inl ⟨h₂,h₁⟩
  · exact Or.inr ⟨h₂,h₁, by rw [add_comm]; exact h₃⟩

private theorem forced_at {n : ℕ} {σ τ : Equiv.Perm (Fin n)}
    (hs : Good σ) (ht : Good τ) (i : Fin n)
    (h : ∀ j : Fin n, i.val < j.val → σ.symm j = τ.symm j) : σ i = τ i := by
  by_cases ha : i.val < (σ i).val
  · have e := h (σ i) ha
    rw [σ.symm_apply_apply] at e
    exact (τ.symm.injective (by rw [τ.symm_apply_apply]; exact e.symm))
  by_cases hb : i.val < (τ i).val
  · have e := h (τ i) hb
    rw [τ.symm_apply_apply] at e
    exact (σ.symm.injective (by rw [σ.symm_apply_apply]; exact e.symm))
  exact Fin.ext (edge_forced (hs i) (ht i) (le_of_not_gt ha) (le_of_not_gt hb))

private theorem good_unique {n : ℕ} {σ τ : Equiv.Perm (Fin n)}
    (hs : Good σ) (ht : Good τ) : σ = τ := by
  classical
  let S := univ.filter fun i => σ i ≠ τ i ∨ σ.symm i ≠ τ.symm i
  by_cases he : S.Nonempty
  · obtain ⟨i,hi,hmax⟩ := exists_max_image S Fin.val he
    have hh (j : Fin n) (hj : i.val < j.val) : σ j = τ j ∧ σ.symm j = τ.symm j := by
      have hj' : j ∉ S := fun e => (not_le_of_gt hj) (hmax j e)
      simpa [S] using hj'
    have he₁ := forced_at hs ht i (fun j hj => (hh j hj).2)
    have he₂ := forced_at (good_symm hs) (good_symm ht) i (fun j hj => (hh j hj).1)
    exact False.elim (((mem_filter.mp hi).2).elim (fun h => h he₁) (fun h => h he₂))
  · apply Equiv.ext
    intro i
    by_contra hi
    exact he ⟨i, mem_filter.mpr ⟨mem_univ i, Or.inl hi⟩⟩

/- Row and column weights. Distinct residues equidistant from zero
   contribute opposite changes in the running total. -/
private def low (m i : ℕ) : ℕ :=
  if 0 < i % m ∧ 2 * (i % m) < m then 1 else 0

private def high (m i : ℕ) : ℕ :=
  if m < 2 * (i % m) then 1 else 0

private def gap (m N : ℕ) : ℕ := min (N % m) (m - 1 - N % m)

private theorem residue_next {m : ℕ} (hm : 0 < m) (N : ℕ) :
    (N+1) % m = if N % m + 1 = m then 0 else N % m + 1 := by
  have hlt := Nat.mod_lt N hm
  rw [← Nat.mod_add_mod N m 1]
  split
  · rename_i h
    rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

private theorem dist_simplify (m n : ℕ) :
    distMod m n = min (n % m) (m - n % m) := by
  unfold distMod
  simp only [Int.neg_emod, Int.natCast_dvd_natCast, Int.natAbs_natCast, ← Int.natCast_emod]
  by_cases h : m ∣ n
  · simp [h, Nat.mod_eq_zero_of_dvd h]
  · rw [if_neg h, Int.toNat_sub]

private theorem gap_dist {m : ℕ} (hm : 0 < m) (N : ℕ) :
    gap m N = min (distMod m (N+1)) (distMod m N) := by
  unfold gap
  rw [dist_simplify m, dist_simplify m, residue_next hm]
  have := Nat.mod_lt N hm
  split <;> omega

private theorem gap_step {m : ℕ} (hm : 0 < m) (N : ℕ) :
    gap m (N+1) + high m (N+1) = gap m N + low m (N+1) := by
  unfold gap high low
  rw [residue_next hm]
  have := Nat.mod_lt N hm
  split_ifs <;> omega

private def rowCost (m t u i : ℕ) : ℕ :=
  (if i = 0 then 0 else t) + u * low m i

private def colCost (m u j : ℕ) : ℕ := u * high m j

private theorem weight_total {m : ℕ} (hm : 0 < m) (t u N : ℕ) :
    (∑ i : Fin (N+1), rowCost m t u i.val) =
      t * N + u * gap m N + (∑ i : Fin (N+1), colCost m u i.val) := by
  induction N with
  | zero => simp [gap, rowCost, colCost, low, high]
  | succ N ih =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc (fun i : Fin (N+1+1) => colCost m u i.val)]
    simp only [Fin.val_castSucc, Fin.val_last, ih]
    simp only [rowCost, colCost, Nat.succ_ne_zero, if_false]
    have h := congrArg (fun x => u * x) (gap_step hm N)
    simp only [Nat.mul_add] at h
    rw [Nat.mul_succ]
    omega

private theorem complementary {m i j : ℕ} (hm : 0 < m) (h : m ∣ i + j) :
    low m i = high m j := by
  have hi := Nat.mod_lt i hm
  have hj := Nat.mod_lt j hm
  have hz := Nat.mod_eq_zero_of_dvd h
  rw [Nat.add_mod] at hz
  have hs : i % m + j % m = 0 ∨ i % m + j % m = m := by
    by_cases hh : i % m + j % m = 0
    · exact Or.inl hh
    · exact Or.inr (Nat.eq_of_dvd_of_lt_two_mul hh (Nat.dvd_of_mod_eq_zero hz) (by omega))
  unfold low high
  split_ifs <;> omega

private theorem price_bound {m : ℕ} (hm : 0 < m) (t u i j : ℕ) :
    rowCost m t u i ≤ price m t u (i+j) + colCost m u j := by
  unfold rowCost price colCost
  by_cases hi : i = 0
  · simp [hi, low]
  rw [if_neg hi, if_neg (by omega : i+j ≠ 0)]
  by_cases hd : m ∣ i + j
  · rw [if_pos hd, complementary hm hd]
  · rw [if_neg hd]
    unfold low
    split <;> simp
    omega

private theorem price_sharp {m r : ℕ} (hm : m = 2 ^ r) (t u : ℕ)
    {i j : ℕ} (he : Edge i j) :
    rowCost m t u i = price m t u (i+j) + colCost m u j := by
  have hm0 : 0 < m := by rw [hm]; positivity
  rcases he with ⟨rfl,rfl⟩ | ⟨hi,hj,hd⟩
  · simp [rowCost, price, colCost, low, high]
  unfold rowCost price colCost
  rw [if_neg (by omega : i ≠ 0), if_neg (by omega : i+j ≠ 0)]
  by_cases h : m ∣ i+j
  · rw [if_pos h, complementary hm0 h]
  · rw [if_neg h]
    have hlt : i+j < m := by
      obtain ⟨k,hk⟩ := hd
      rw [hm,hk] at h
      rw [hm,hk]
      exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr
        (lt_of_not_ge (fun h' => h (pow_dvd_pow 2 h')))
    have hhalf := dyadic_gap hd (show Dyadic m from ⟨r,hm⟩) hlt
    unfold low high
    rw [Nat.mod_eq_of_lt (by omega : i < m), Nat.mod_eq_of_lt (by omega : j < m),
      if_pos (by omega), if_neg (by omega)]
    simp

/- Sum the entry inequalities over a permutation. Moving zero forces a
   strict inequality. Every edge of the distinguished permutation is tight. -/
private def score (m t u : ℕ) {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  ∑ i, price m t u (i.val + (σ i).val)

private theorem score_bounds {m r t : ℕ} (hm : m = 2 ^ r) (ht : 1 ≤ t) (u N : ℕ)
    (σ : Equiv.Perm (Fin (N+1))) :
    t * N + u * gap m N ≤ score m t u σ ∧
    (score m t u σ = t * N + u * gap m N → σ 0 = 0) ∧
    (Good σ → score m t u σ = t * N + u * gap m N) := by
  have hm0 : 0 < m := by rw [hm]; positivity
  let R (i : Fin (N+1)) := rowCost m t u i.val
  let W (i : Fin (N+1)) := price m t u (i.val + (σ i).val) + colCost m u (σ i).val
  let S := ∑ i : Fin (N+1), colCost m u i.val
  have hR : ∑ i, R i = t * N + u * gap m N + S := weight_total hm0 t u N
  have hW : ∑ i, W i = score m t u σ + S := by
    unfold W
    rw [sum_add_distrib, Equiv.sum_comp σ (fun j => colCost m u j.val)]
    rfl
  have hle (i) (_ : i ∈ univ) : R i ≤ W i := price_bound hm0 t u _ _
  refine ⟨?_, ?_, ?_⟩
  · have h := sum_le_sum hle
    rw [hR,hW] at h
    omega
  · intro he
    by_contra h0
    have hne : (σ 0).val ≠ 0 := fun h => h0 (Fin.ext h)
    have hlt : R 0 < W 0 := by
      simp only [R, W, rowCost, low, Fin.val_zero, Nat.zero_mod, lt_self_iff_false,
        false_and, if_false, if_true, zero_add, Nat.mul_zero, price, if_neg hne]
      split <;> omega
    have h := sum_lt_sum hle ⟨0, mem_univ _, hlt⟩
    rw [hR,hW] at h
    omega
  · intro hg
    have he : ∑ i, R i = ∑ i, W i := sum_congr rfl (fun i _ => price_sharp hm t u (hg i))
    rw [hR,hW] at he
    omega

private theorem odd_prod {ι : Type} (s : Finset ι) (f : ι → ℤ) :
    Odd (∏ i ∈ s, f i) ↔ ∀ i ∈ s, Odd (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [odd_one]
  | @insert a s ha ih => simp [ha, Int.odd_mul, ih]

private theorem odd_sign {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Odd (Equiv.Perm.sign σ : ℤ) := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
    rw [h] <;> norm_num [Int.odd_iff]

private theorem odd_sum_unique {ι : Type} [Fintype ι] (f : ι → ℤ)
    (i : ι) (hi : Odd (f i)) (hu : ∀ j, Odd (f j) → j = i) : Odd (∑ j, f j) := by
  classical
  have he : Even (∑ j ∈ univ.erase i, f j) := by
    rw [even_iff_two_dvd]
    refine dvd_sum (fun j hj => ?_)
    rw [← even_iff_two_dvd, ← Int.not_odd_iff_even]
    exact fun ho => (ne_of_mem_erase hj) (hu j ho)
  rw [← sum_erase_add univ f (mem_univ i), add_comm, Int.odd_add]
  exact iff_of_true hi he

/- The signed Leibniz term after dividing by the common power of two.
   The lower bound in score_bounds ensures that the subtraction is exact. -/
private def term (m t u N : ℕ) (z : ℕ → ℤ) (σ : Equiv.Perm (Fin (N+1))) : ℤ :=
  (Equiv.Perm.sign σ : ℤ) *
    (2 ^ (score m t u σ - (t*N + u*gap m N)) * ∏ i, z (i.val + (σ i).val))

private theorem term_odd {m r t : ℕ} (hm : m = 2 ^ r) (ht : 1 ≤ t) (u N : ℕ)
    (z : ℕ → ℤ) (hz : ∀ d, Odd (z d) ↔ d = 0 ∨ Dyadic d)
    (σ : Equiv.Perm (Fin (N+1))) :
    Odd (term m t u N z σ) ↔ Good σ := by
  obtain ⟨hmin,hfix,hgood⟩ := score_bounds hm ht u N σ
  have h2 : ¬ Odd (2 : ℤ) := by norm_num [Int.odd_iff]
  rw [term, Int.odd_mul, and_iff_right (odd_sign σ), Int.odd_mul, Int.odd_pow,
    or_iff_right h2, Nat.sub_eq_zero_iff_le, odd_prod]
  simp only [mem_univ, forall_true_left, hz]
  constructor
  · rintro ⟨hle,hz'⟩
    have h0 := hfix (le_antisymm hle hmin)
    intro i
    by_cases hi : i = 0
    · subst i
      exact Or.inl ⟨rfl,by rw [h0]; rfl⟩
    have hi' : i.val ≠ 0 := fun he => hi (Fin.ext he)
    have hj' : (σ i).val ≠ 0 := fun he => hi (σ.injective ((Fin.ext he).trans h0.symm))
    exact Or.inr ⟨by omega, by omega, (hz' i).resolve_left (by omega)⟩
  · intro h
    refine ⟨(hgood h).le, ?_⟩
    intro i
    rcases h i with ⟨hi,hj⟩ | ⟨_,_,hd⟩
    · exact Or.inl (by omega)
    · exact Or.inr hd

private theorem det_factor {m r t : ℕ} (hm : m = 2 ^ r) (ht : 1 ≤ t) (u N : ℕ)
    (ρ : ℤ[X]) (z : ℕ → ℤ) (hz : ∀ d, g ρ d = 2 ^ price m t u d * z d) :
    H ρ (N+1) = 2 ^ (t*N + u*gap m N) * ∑ σ, term m t u N z σ := by
  let M : Matrix (Fin (N+1)) (Fin (N+1)) ℤ := fun i j => g ρ (i.val + j.val)
  change M.det = _
  rw [Matrix.det_apply', Finset.mul_sum]
  refine sum_congr rfl ?_
  intro σ _
  have hentries : (∏ i, g ρ ((σ i).val + i.val)) =
      (2 : ℤ) ^ score m t u σ * ∏ i, z (i.val + (σ i).val) := by
    rw [score, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    refine prod_congr rfl (fun i _ => ?_)
    rw [Nat.add_comm (σ i).val i.val, hz]
  have hp : (2 : ℤ) ^ score m t u σ =
      2 ^ (t*N + u*gap m N) * 2 ^ (score m t u σ - (t*N + u*gap m N)) := by
    rw [← pow_add, Nat.add_sub_of_le (score_bounds hm ht u N σ).1]
  dsimp only [M]
  rw [hentries, hp, term, Int.cast_id]
  ring

/-- The full determinant is the indicated power of two times an odd integer.
In particular it never vanishes, including at order one. -/
theorem hankel_odd_part (ρ : ℤ[X]) (m r t u : ℕ) (a c : ℤ)
    (hzero : ρ.coeff 0 = 1) (hm : m = 2 ^ r) (hm4 : 4 ≤ m)
    (ht : 1 ≤ t) (hu : 1 ≤ u) (ha : Odd a) (hc : Odd c)
    (hcong : ∀ i, ρ.coeff i ≡
      (1 + C (2 ^ (t+u) * a) * X + C (2 ^ t * c) * X ^ m).coeff i
        [ZMOD 2 ^ (t+u+1)]) (n : ℕ) (hn : 1 ≤ n) :
    ∃ z : ℤ, Odd z ∧ H ρ n =
      2 ^ (t * (n-1) + u * min (distMod m n) (distMod m (n-1))) * z := by
  cases n with
  | zero => omega
  | succ N =>
    let Hc := coeff_price ρ hzero hm ht hu ha hc hcong
    let z := fun d => Classical.choose (Hc d)
    have hz (d : ℕ) := Classical.choose_spec (Hc d)
    have hodd := term_odd hm ht u N z (fun d => (hz d).2)
    obtain ⟨σ,hσ⟩ := good_exists (N+1)
    refine ⟨∑ τ, term m t u N z τ, ?_, ?_⟩
    · exact odd_sum_unique _ σ ((hodd σ).mpr hσ)
        (fun τ hτ => good_unique ((hodd τ).mp hτ) hσ)
    · rw [Nat.succ_sub_one, ← gap_dist (by omega : 0 < m)]
      exact det_factor hm ht u N ρ z (fun d => (hz d).1)

private theorem valuation_odd_part (e : ℕ) {z : ℤ} (hz : Odd z) :
    padicValInt 2 (2 ^ e * z) = e := by
  have hne : z ≠ 0 := by
    intro h
    rw [h] at hz
    exact (by norm_num [Int.odd_iff] : ¬ Odd (0 : ℤ)) hz
  have hn : ¬ (2 : ℤ) ∣ z := by
    rw [← even_iff_two_dvd, Int.not_even_iff_odd]
    exact hz
  rw [padicValInt.mul (by positivity) hne, padicValInt.eq_zero_of_not_dvd (z := z) (by simpa using hn),
    Nat.add_zero]
  rw [show (2 : ℤ) ^ e = ((2 ^ e : ℕ) : ℤ) by simp, padicValInt.of_nat,
    padicValNat.prime_pow]

/-- Guo-Niu Han, Conjecture 2.1 (A1), arXiv:2612.42464v1. -/
theorem han_conjecture_A1 (ρ : ℤ[X]) (m r t u : ℕ) (a c : ℤ)
    (hzero : ρ.coeff 0 = 1) (hm : m = 2 ^ r) (hm4 : 4 ≤ m)
    (ht : 1 ≤ t) (hu : 1 ≤ u) (ha : Odd a) (hc : Odd c)
    (hcong : ∀ i, ρ.coeff i ≡
      (1 + C (2 ^ (t+u) * a) * X + C (2 ^ t * c) * X ^ m).coeff i
        [ZMOD 2 ^ (t+u+1)]) (n : ℕ) (hn : 1 ≤ n) :
    padicValInt 2 (H ρ n) =
      t * (n-1) + u * min (distMod m n) (distMod m (n-1)) := by
  obtain ⟨z,hz,he⟩ := hankel_odd_part ρ m r t u a c hzero hm hm4 ht hu ha hc hcong n hn
  rw [he, valuation_odd_part _ hz]

/-- A coefficientwise perturbation by multiples of 2^(t+u+1) preserving the
constant coefficient keeps every determinant nonzero with the same valuation. -/
theorem hankel_stability (ρ ρ' : ℤ[X]) (m r t u : ℕ) (a c : ℤ)
    (hzero : ρ.coeff 0 = 1) (hzero' : ρ'.coeff 0 = 1)
    (hm : m = 2 ^ r) (hm4 : 4 ≤ m) (ht : 1 ≤ t) (hu : 1 ≤ u) (ha : Odd a) (hc : Odd c)
    (hcong : ∀ i, ρ.coeff i ≡
      (1 + C (2 ^ (t+u) * a) * X + C (2 ^ t * c) * X ^ m).coeff i
        [ZMOD 2 ^ (t+u+1)])
    (hpert : ∀ i, ρ'.coeff i ≡ ρ.coeff i [ZMOD 2 ^ (t+u+1)])
    (n : ℕ) (hn : 1 ≤ n) :
    H ρ' n ≠ 0 ∧ padicValInt 2 (H ρ' n) = padicValInt 2 (H ρ n) := by
  obtain ⟨z,hz,he⟩ := hankel_odd_part ρ' m r t u a c hzero' hm hm4 ht hu ha hc
    (fun i => (hpert i).trans (hcong i)) n hn
  rw [he, valuation_odd_part _ hz,
    han_conjecture_A1 ρ m r t u a c hzero hm hm4 ht hu ha hc hcong n hn]
  have hne : z ≠ 0 := by
    intro h
    rw [h] at hz
    exact (by norm_num [Int.odd_iff] : ¬ Odd (0 : ℤ)) hz
  exact ⟨mul_ne_zero (by positivity) hne, rfl⟩

end HanA1

#print axioms HanA1.coeff_G_product
#print axioms HanA1.mahler_coeff
#print axioms HanA1.hankel_odd_part
#print axioms HanA1.han_conjecture_A1
#print axioms HanA1.hankel_stability
