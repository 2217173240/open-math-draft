import Mathlib.Algebra.Polynomial.Expand
import Mathlib.RingTheory.PowerSeries.PiTopology
import Mathlib.Topology.Instances.Int
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Han's 3-adic valuation law for binary Mahler products

The main result is `HanA4.han_A4`, Conjecture 2.3 of arXiv:2612.42464v1.
A reflection in the last supported anti-diagonal proves the required
nonsingularity. We then establish convergence of the product, telescope its
linear term modulo nine, and extract the exact power of three from its rows.
-/

open Polynomial Finset
open scoped PowerSeries.WithPiTopology Classical
noncomputable section
namespace HanA4

/- The exceptional exponents 1 and 2 survive the telescoping sum. -/
private def marked (d : ℕ) : Prop :=
  d = 1 ∨ d = 2 ∨ ∃ k : ℕ, d = 3 * 2 ^ k

private def digit (d : ℕ) : ℤ := if marked d then -1 else 0

private def w (d : ℕ) : ZMod 3 := (digit d : ZMod 3)

private lemma w_of_marked {d : ℕ} (h : marked d) : w d = -1 := by
  simp [w, digit, h]

private lemma marked_of_w {d : ℕ} (h : w d ≠ 0) : marked d := by
  by_contra hn
  simp [w, digit, hn] at h

private lemma dyadic_interval (m : ℕ) (hm : 2 ≤ m) :
    ∃ a : ℕ, m < 3 * 2 ^ a ∧ 3 * 2 ^ a ≤ 2 * m := by
  induction m, hm using Nat.le_induction with
  | base => exact ⟨0, by decide⟩
  | succ m _ ih =>
    obtain ⟨a, ha, hb⟩ := ih
    by_cases h : m + 1 < 3 * 2 ^ a
    · exact ⟨a, h, by omega⟩
    · refine ⟨a + 1, ?_⟩
      rw [pow_succ]
      omega

/-- A last marked anti-diagonal and a sharp bound for all the others.
The extra one in the bound handles the adjacent marks 2 and 3. -/
private lemma pivot (m : ℕ) (hm : 0 < m) :
    ∃ p : ℕ, m < p ∧ p ≤ 2 * m ∧ w p = -1 ∧
      ∀ d, d ≤ 2 * m → w d ≠ 0 → d ≠ p → 2 * d ≤ p + 1 := by
  by_cases h : m = 1
  · subst m
    refine ⟨2, by decide, by decide, w_of_marked (.inr (.inl rfl)), ?_⟩
    intro d hd _ hne
    omega
  obtain ⟨a, ha, hb⟩ := dyadic_interval m (by omega)
  refine ⟨3 * 2 ^ a, ha, hb, w_of_marked (.inr (.inr ⟨a, rfl⟩)), ?_⟩
  intro d hd hw hne
  rcases marked_of_w hw with rfl | rfl | ⟨b, rfl⟩
  · omega
  · omega
  rcases lt_trichotomy b a with hba | hba | hba
  · have hh := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt hba)
    rw [pow_succ] at hh
    omega
  · exact (hne (by rw [hba])).elim
  · have hh := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt hba)
    rw [pow_succ] at hh
    omega

/-- Reflect columns in the last marked anti-diagonal. First remove the
middle columns, then the leading square, then the remaining columns. -/
private lemma kernel_zero (m : ℕ) (v : ℕ → ZMod 3)
    (hv : ∀ i < m, ∑ j ∈ range m, w (i + j + 2) * v j = 0) :
    ∀ j < m, v j = 0 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m = 0
    · omega
    obtain ⟨p, hp, hpm, hw, gap⟩ := pivot m (by omega)
    let r := p - m - 1
    have hr : r < m := by omega
    have reflect (j : ℕ) (hj : j < m) (hrj : r ≤ j)
        (hz : ∀ t < m, 2 * t + p ≤ 2 * j + 1 → v t = 0) : v j = 0 := by
      let i := p - j - 2
      have hi : i < m := by omega
      have hij : i + j + 2 = p := by omega
      have row := hv i hi
      rw [sum_eq_single_of_mem j (mem_range.mpr hj), hij, hw, neg_one_mul, neg_eq_zero] at row
      · exact row
      intro t ht htj
      have htm := mem_range.mp ht
      by_cases hwt : w (i + t + 2) = 0
      · rw [hwt, zero_mul]
      have hgap := gap (i + t + 2) (by omega) hwt (by omega)
      rw [hz t htm (by omega), mul_zero]
    have middle (j : ℕ) (hj : j < m) (hrj : r ≤ j) (hsmall : 2 * j + 2 ≤ p) :
        v j = 0 := by
      apply reflect j hj hrj
      intro t ht he
      omega
    have first : ∀ j < r, v j = 0 := by
      apply ih r hr
      intro i hi
      refine (sum_subset (range_mono hr.le) ?_).trans (hv i (by omega))
      intro t ht htr
      have htm := mem_range.mp ht
      have hrt : r ≤ t := le_of_not_gt (mt mem_range.mpr htr)
      by_cases hwt : w (i + t + 2) = 0
      · rw [hwt, zero_mul]
      have hgap := gap (i + t + 2) (by omega) hwt (by omega)
      rw [middle t htm hrt (by omega), mul_zero]
    intro j hj
    by_cases hjr : j < r
    · exact first j hjr
    apply reflect j hj (by omega)
    intro t ht hsmall
    by_cases htr : t < r
    · exact first t htr
    exact middle t ht (by omega) (by omega)

private def reduced (m : ℕ) : Matrix (Fin m) (Fin m) (ZMod 3) :=
  Matrix.of fun i j => w (i.val + j.val + 2)

private lemma reduced_ne (m : ℕ) : (reduced m).det ≠ 0 := by
  intro h
  obtain ⟨x, hx, hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  let v (j : ℕ) := if h : j < m then x ⟨j, h⟩ else 0
  have hv : ∀ i < m, ∑ j ∈ range m, w (i + j + 2) * v j = 0 := by
    intro i hi
    rw [← Fin.sum_univ_eq_sum_range (fun j => w (i + j + 2) * v j) m]
    simpa [v, Matrix.mulVec, dotProduct, reduced] using congrFun hker ⟨i, hi⟩
  apply hx
  funext j
  simpa [v] using kernel_zero m v hv j.val j.isLt

/-- The infinite Mahler product in the topology of coefficientwise convergence. -/
def mahler (ρ : ℤ[X]) : PowerSeries ℤ :=
  ∏' k : ℕ, (expand ℤ (2 ^ k) ρ : PowerSeries ℤ)

/-- Unshifted Hankel determinant, with both indices starting at zero. -/
def hankel (G : PowerSeries ℤ) (n : ℕ) : ℤ :=
  (Matrix.of fun i j : Fin n => PowerSeries.coeff (i.val + j.val) G).det

private def initial (ρ : ℤ[X]) (N : ℕ) : ℤ[X] :=
  ∏ k ∈ range N, expand ℤ (2 ^ k) ρ

private lemma tail_order (ρ : ℤ[X]) (h₀ : ρ.coeff 0 = 1) (k d : ℕ) (hd : d ≤ k) :
    (d : ℕ∞) < (1 - (expand ℤ (2 ^ k) ρ : PowerSeries ℤ)).order := by
  have hdk := lt_of_le_of_lt hd (Nat.lt_two_pow_self (n := k))
  refine lt_of_lt_of_le (show (d : ℕ∞) < ↑(2 ^ k : ℕ) by exact_mod_cast hdk)
    (PowerSeries.le_order _ _ ?_)
  intro i hi
  have hik : i < 2 ^ k := by exact_mod_cast hi
  rw [map_sub, PowerSeries.coeff_one, coeff_coe, coeff_expand (by positivity)]
  by_cases hi0 : i = 0
  · simp [hi0, h₀]
  · have hn : ¬ 2 ^ k ∣ i := fun h => hik.not_ge (Nat.le_of_dvd (by omega) h)
    simp [hn, hi0]

/-- Finite subproducts containing the first d factors already give coefficient d. -/
private lemma has_product (ρ : ℤ[X]) (h₀ : ρ.coeff 0 = 1) :
    HasProd (fun k : ℕ => (expand ℤ (2 ^ k) ρ : PowerSeries ℤ))
      (PowerSeries.mk fun d => (initial ρ d).coeff d) := by
  change Filter.Tendsto
    (fun s : Finset ℕ => ∏ k ∈ s, (expand ℤ (2 ^ k) ρ : PowerSeries ℤ))
    Filter.atTop (nhds _)
  rw [PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  intro d
  rw [PowerSeries.coeff_mk]
  refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨range d, ?_⟩)
  intro s hs
  change (initial ρ d).coeff d =
    PowerSeries.coeff d (∏ k ∈ s, (expand ℤ (2 ^ k) ρ : PowerSeries ℤ))
  rw [← prod_sdiff (f := fun k => (expand ℤ (2 ^ k) ρ : PowerSeries ℤ)) hs, mul_comm]
  have hcast : (∏ k ∈ range d, (expand ℤ (2 ^ k) ρ : PowerSeries ℤ)) =
      (initial ρ d : PowerSeries ℤ) :=
    (map_prod (coeToPowerSeries.ringHom (R := ℤ)) (fun k => expand ℤ (2 ^ k) ρ) (range d)).symm
  rw [hcast, ← coeff_coe]
  have ht := PowerSeries.coeff_mul_prod_one_sub_of_lt_order d (s \ range d)
    (initial ρ d : PowerSeries ℤ) (fun k => 1 - (expand ℤ (2 ^ k) ρ : PowerSeries ℤ))
    (fun k hk => tail_order ρ h₀ k d (le_of_not_gt (mt mem_range.mpr (mem_sdiff.mp hk).2)))
  simpa only [sub_sub_cancel] using ht.symm

private lemma coeff_mahler (ρ : ℤ[X]) (h₀ : ρ.coeff 0 = 1) (d : ℕ) :
    PowerSeries.coeff d (mahler ρ) = (initial ρ d).coeff d := by
  rw [mahler, (has_product ρ h₀).tprod_eq, PowerSeries.coeff_mk]

/-- The linear term left after telescoping a product with N factors. -/
private def linearPart (N : ℕ) : ℤ[X] :=
  X + X ^ 2 + (∑ k ∈ range N, X ^ (3 * 2 ^ k)) - X ^ (2 ^ N) - X ^ (2 ^ N * 2)

private lemma linearPart_succ (N : ℕ) :
    linearPart (N + 1) = linearPart N + expand ℤ (2 ^ N) (X + X ^ 3 - X ^ 4) := by
  simp only [linearPart, sum_range_succ, map_sub, map_add, map_pow, expand_X, ← pow_mul]
  rw [pow_succ (2 : ℕ) N, show 2 ^ N * 2 * 2 = 2 ^ N * 4 by omega,
    mul_comm (3 : ℕ) (2 ^ N)]
  ring

private lemma split_rho (ρ : ℤ[X])
    (hρ : ∀ d, ρ.coeff d ≡ (1 + 6 * X + 6 * X ^ 3 + 3 * X ^ 4 : ℤ[X]).coeff d [ZMOD 9]) :
    ∃ τ : ℤ[X], ρ = 1 - 3 * (X + X ^ 3 - X ^ 4) + 9 * τ := by
  have hd : C (9 : ℤ) ∣ ρ - (1 + 6 * X + 6 * X ^ 3 + 3 * X ^ 4) := by
    rw [C_dvd_iff_dvd_coeff]
    intro d
    rw [coeff_sub]
    exact Int.modEq_iff_dvd.mp (hρ d).symm
  obtain ⟨σ, hσ⟩ := hd
  rw [map_ofNat] at hσ
  refine ⟨σ + X + X ^ 3, ?_⟩
  rw [sub_eq_iff_eq_add.mp hσ]
  ring

private lemma linearize (ρ τ : ℤ[X])
    (hρ : ρ = 1 - 3 * (X + X ^ 3 - X ^ 4) + 9 * τ) (N : ℕ) :
    ∃ R : ℤ[X], initial ρ N = 1 - 3 * linearPart N + 9 * R := by
  induction N with
  | zero =>
    refine ⟨0, ?_⟩
    simp [initial, linearPart]
  | succ N ih =>
    obtain ⟨R, hR⟩ := ih
    let A := linearPart N
    let B := expand ℤ (2 ^ N) (X + X ^ 3 - X ^ 4)
    let T := expand ℤ (2 ^ N) τ
    have he : expand ℤ (2 ^ N) ρ = 1 - 3 * B + 9 * T := by
      rw [hρ, map_add, map_mul, map_ofNat, map_sub, map_one, map_mul, map_ofNat]
    refine ⟨A * B + R * (1 - 3 * B) + (1 - 3 * A + 9 * R) * T, ?_⟩
    rw [show initial ρ (N + 1) = initial ρ N * expand ℤ (2 ^ N) ρ from
      prod_range_succ _ _, hR, he, linearPart_succ]
    change (1 - 3 * A + 9 * R) * (1 - 3 * B + 9 * T) =
      1 - 3 * (A + B) + 9 * (A * B + R * (1 - 3 * B) + (1 - 3 * A + 9 * R) * T)
    ring

private lemma lacunary_coeff (d : ℕ) :
    (∑ k ∈ range d, (X : ℤ[X]) ^ (3 * 2 ^ k)).coeff d =
      if ∃ k : ℕ, d = 3 * 2 ^ k then 1 else 0 := by
  rw [finsetSum_coeff]
  by_cases h : ∃ k : ℕ, d = 3 * 2 ^ k
  · rw [if_pos h]
    obtain ⟨k, hk⟩ := h
    have hkd : k < d := by have := Nat.lt_two_pow_self (n := k); omega
    rw [sum_eq_single_of_mem k (mem_range.mpr hkd), coeff_X_pow, if_pos hk]
    intro b _ hbk
    rw [coeff_X_pow, if_neg]
    intro he
    exact hbk (Nat.pow_right_injective (by decide : 2 ≤ 2) (by change 2 ^ b = 2 ^ k; omega))
  · rw [if_neg h]
    exact sum_eq_zero fun k _ => by rw [coeff_X_pow, if_neg (fun he => h ⟨k, he⟩)]

private lemma coeff_linearPart (d : ℕ) : (linearPart d).coeff d = -digit d := by
  have hpow := Nat.lt_two_pow_self (n := d)
  rw [linearPart, coeff_sub, coeff_sub, coeff_add, coeff_add, coeff_X, coeff_X_pow,
    lacunary_coeff, coeff_X_pow, coeff_X_pow, if_neg hpow.ne, if_neg (show d ≠ 2 ^ d * 2 by omega)]
  have hl : (∃ k : ℕ, d = 3 * 2 ^ k) → 2 < d := by
    rintro ⟨k, rfl⟩
    have := Nat.lt_two_pow_self (n := k)
    omega
  unfold digit marked
  split_ifs <;> grind

private lemma scaled_coeff (ρ : ℤ[X]) (h₀ : ρ.coeff 0 = 1)
    (hρ : ∀ d, ρ.coeff d ≡ (1 + 6 * X + 6 * X ^ 3 + 3 * X ^ 4 : ℤ[X]).coeff d [ZMOD 9])
    (d : ℕ) (hd : 0 < d) :
    ∃ z : ℤ, PowerSeries.coeff d (mahler ρ) = 3 * z ∧ (z : ZMod 3) = w d := by
  obtain ⟨τ, hτ⟩ := split_rho ρ hρ
  obtain ⟨R, hR⟩ := linearize ρ τ hτ d
  refine ⟨digit d + 3 * R.coeff d, ?_, ?_⟩
  · rw [coeff_mahler ρ h₀, hR, coeff_add, coeff_sub, coeff_one, if_neg hd.ne',
      coeff_ofNat_mul, coeff_ofNat_mul, coeff_linearPart]
    ring
  · simp [w, show (3 : ZMod 3) = 0 by decide]

/-- Extract 3 from each row after the first, then expand the determinant
along the first row after reduction to the residue field. -/
private lemma extract_rows (G : PowerSeries ℤ) (hg : PowerSeries.coeff 0 G = 1)
    (h : ∀ d : ℕ, 0 < d →
      ∃ z : ℤ, PowerSeries.coeff d G = 3 * z ∧ (z : ZMod 3) = w d) (m : ℕ) :
    ∃ u : ℤ, hankel G (m + 1) = 3 ^ m * u ∧ (u : ZMod 3) ≠ 0 := by
  let s (i : Fin (m + 1)) : ℤ := if i.val = 0 then 1 else 3
  let A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
    Matrix.of fun i j => PowerSeries.coeff (i.val + j.val) G / s i
  have hs : (∏ i, s i) = 3 ^ m := by
    rw [Fin.prod_univ_succ]
    simp [s]
  refine ⟨A.det, ?_, ?_⟩
  · rw [← hs, ← Matrix.det_mul_column]
    unfold hankel
    congr 1
    ext i j
    by_cases hi : i.val = 0
    · simp only [Matrix.of_apply, A, s, if_pos hi, one_mul, Int.ediv_one]
    obtain ⟨z, hz, _⟩ := h (i.val + j.val) (by omega)
    simp only [Matrix.of_apply, A, s, if_neg hi, hz]
    omega
  let N := (Int.castRingHom (ZMod 3)).mapMatrix A
  have h00 : N 0 0 = 1 := by
    simp [N, RingHom.mapMatrix_apply, A, s, hg]
  have h0j (j : Fin (m + 1)) (hj : j ≠ 0) : N 0 j = 0 := by
    have hj0 : j.val ≠ 0 := fun e => hj (Fin.ext e)
    obtain ⟨z, hz, _⟩ := h j.val (by omega)
    simp [N, RingHom.mapMatrix_apply, A, s, hz, show (3 : ZMod 3) = 0 by decide]
  have hminor : N.submatrix Fin.succ Fin.succ = reduced m := by
    ext i j
    obtain ⟨z, hz, hw⟩ := h (i.val + j.val + 2) (by omega)
    simp [N, RingHom.mapMatrix_apply, A, s, reduced,
      show i.val + 1 + (j.val + 1) = i.val + j.val + 2 by omega, hz, hw]
  change (Int.castRingHom (ZMod 3)) A.det ≠ 0
  rw [RingHom.map_det]
  change N.det ≠ 0
  rw [Matrix.det_succ_row_zero, sum_eq_single_of_mem 0 (mem_univ _)]
  · rw [Fin.succAbove_zero, h00, hminor]
    simpa using reduced_ne m
  intro j _ hj
  rw [h0j j hj, mul_zero, zero_mul]

private lemma valuation (u : ℤ) (hu : (u : ZMod 3) ≠ 0) (m : ℕ) :
    (3 : ℤ) ^ m * u ≠ 0 ∧ padicValInt 3 (3 ^ m * u) = m := by
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hu
  have h3 : ¬ ((3 : ℕ) : ℤ) ∣ u := mt (ZMod.intCast_zmod_eq_zero_iff_dvd u 3).mpr hu
  have hp : padicValInt 3 (3 ^ m) = m := by
    simpa only [Int.natCast_pow, show ((3 : ℕ) : ℤ) = 3 by decide] using
      (padicValInt.of_nat (p := 3) (n := 3 ^ m)).trans (padicValNat.prime_pow m)
  have hpow : (3 : ℤ) ^ m ≠ 0 := by positivity
  exact ⟨mul_ne_zero hpow hu0, by
    rw [padicValInt.mul hpow hu0, hp, padicValInt.eq_zero_of_not_dvd h3, add_zero]⟩

/-- Han's Conjecture 2.3, including nonvanishing for every positive size.
The congruence is coefficientwise in the integer polynomial ring. -/
theorem han_A4 (ρ : ℤ[X]) (h₀ : ρ.coeff 0 = 1)
    (hρ : ∀ d, ρ.coeff d ≡ (1 + 6 * X + 6 * X ^ 3 + 3 * X ^ 4 : ℤ[X]).coeff d [ZMOD 9])
    (n : ℕ) (hn : 1 ≤ n) :
    hankel (mahler ρ) n ≠ 0 ∧ padicValInt 3 (hankel (mahler ρ) n) = n - 1 := by
  obtain _ | m := n
  · omega
  have hg : PowerSeries.coeff 0 (mahler ρ) = 1 := by
    rw [coeff_mahler ρ h₀]
    simp [initial]
  obtain ⟨u, hu, hunit⟩ := extract_rows (mahler ρ) hg (scaled_coeff ρ h₀ hρ) m
  rw [hu, Nat.add_sub_cancel]
  exact valuation u hunit m

#print axioms han_A4

end HanA4
