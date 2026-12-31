import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.PiTopology
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic

/-!
# Han, Conjecture 2.10, period eight for the shifted binary Mahler product

The product, determinant and reciprocal Toeplitz reduction adapt the corresponding
general lemmas of the local Han E2 formalization. The quartic moment argument and
the two families of gap polynomials are specific to this law.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace HanE1
open Filter Matrix Finset
open scoped PowerSeries.WithPiTopology

open PowerSeries

/-- The k-th factor of the binary Mahler product. -/
def factor (ρ : Polynomial ℤ) (k : ℕ) : PowerSeries ℤ :=
  expand (2 ^ k) (by positivity) (ρ : PowerSeries ℤ)

/-- The product is taken in the topology of coefficientwise convergence. -/
def G (ρ : Polynomial ℤ) : PowerSeries ℤ := ∏' k, factor ρ k

/-- The ordinary Hankel determinant of a series, starting with its constant term. -/
def H (f : PowerSeries ℤ) (n : ℕ) : ℤ :=
  (Matrix.of fun i j : Fin n => coeff (i.val + j.val) f).det

private theorem factor_zero {ρ : Polynomial ℤ} (h : ρ.coeff 0 = 1) (k : ℕ) :
    constantCoeff (factor ρ k) = 1 := by
  rw [factor, constantCoeff_expand, ← coeff_zero_eq_constantCoeff, Polynomial.coeff_coe, h]

/-- Convergence of the unordered product in the coefficientwise topology. -/
theorem mahler_convergence {ρ : Polynomial ℤ} (h : ρ.coeff 0 = 1) :
    HasProd (factor ρ) (G ρ) := by
  suffices Multipliable (factor ρ) from this.hasProd
  let e := fun k => factor ρ k - 1
  have he : Tendsto (fun k => (e k).order) atTop (nhds ⊤) := by
    refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun n =>
      Filter.eventually_atTop.mpr ⟨n, fun k hk => ?_⟩
    have hnk : n < 2 ^ k := lt_of_le_of_lt hk (Nat.lt_two_pow_self)
    refine lt_of_lt_of_le (show (n : ℕ∞) < ↑(2 ^ k : ℕ) by exact_mod_cast hnk)
      (le_order _ _ ?_)
    intro i hi
    have hi' : i < 2 ^ k := by exact_mod_cast hi
    by_cases hz : i = 0
    · simp [e, hz, coeff_zero_eq_constantCoeff, factor_zero h]
    · rw [show e k = factor ρ k - 1 by rfl, map_sub, factor,
        coeff_expand_of_not_dvd _ _ _ (fun hdiv => hi'.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hz) hdiv)),
        coeff_one, if_neg hz, sub_zero]
  simpa [e] using WithPiTopology.multipliable_one_add_of_tendsto_order_atTop_nhds_top ℤ he

private theorem mahler_eq {ρ : Polynomial ℤ} (h : ρ.coeff 0 = 1) :
    constantCoeff (G ρ) = 1 ∧ G ρ = (ρ : PowerSeries ℤ) * expand 2 (by decide) (G ρ) := by
  have hm := (mahler_convergence h).multipliable
  constructor
  · rw [G, hm.map_tprod _ (WithPiTopology.continuous_constantCoeff ℤ)]
    simp [factor_zero h]
  have hcont : Continuous (expand 2 (by decide) (R := ℤ)) := by
    rw [continuous_iff_continuousAt]
    intro x
    rw [ContinuousAt, WithPiTopology.tendsto_iff_coeff_tendsto]
    intro d
    simp only [coeff_expand]
    split_ifs
    · exact (WithPiTopology.continuous_coeff ℤ _).tendsto x
    · exact tendsto_const_nhds
  have ht : HasProd (fun i => factor ρ (i + 1)) (expand 2 (by decide) (G ρ)) := by
    have h' := (mahler_convergence h).map _ hcont
    convert h' using 1
    funext i
    simp only [Function.comp_apply, factor]
    rw [← expand_mul]
    simp only [pow_succ']
  calc
    G ρ = factor ρ 0 * ∏' i, factor ρ (i + 1) := tprod_eq_zero_mul' ht.multipliable
    _ = _ := by rw [ht.tprod_eq]; simp [factor]

#print axioms mahler_convergence

/- A finite triangular congruence for the reciprocal series. -/
private def toe (r : ℕ → ℤ) (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => if j.val ≤ i.val then r (i.val - j.val) else 0

private def conv (r a : ℕ → ℤ) (i : ℕ) := ∑ k ∈ range (i+1), r (i-k) * a k

private theorem toe_sum (r a : ℕ → ℤ) {n : ℕ} (i : Fin n) :
    (∑ k : Fin n, toe r n i k * a k.val) = conv r a i.val := by
  simp only [toe, of_apply, ite_mul, zero_mul]
  rw [Fin.sum_univ_eq_sum_range (fun k => if k ≤ i.val then r (i.val-k)*a k else 0)]
  unfold conv
  rw [← sum_range_add_sum_Ico _ i.isLt]
  have hz : (∑ k ∈ Ico (i.val+1) n, if k ≤ i.val then r (i.val-k)*a k else 0) = 0 :=
    sum_eq_zero fun k hk => if_neg (by have := (mem_Ico.mp hk).1; omega)
  rw [hz, add_zero]
  exact sum_congr rfl fun k hk => if_pos (Nat.le_of_lt_succ (mem_range.mp hk))

private theorem conv_succ (r a : ℕ → ℤ) (i : ℕ) :
    conv r a (i+1) = conv r (fun k => a (k+1)) i + r (i+1) * a 0 := by
  simp [conv, sum_range_succ' (n := i+1)]

private theorem peel {A : ℕ → ℕ → ℤ} (h₀ : ∀ j, A 0 j = if j = 1 then 1 else 0)
    (h₁ : ∀ i, A i 0 = if i = 1 then 1 else 0) (n : ℕ) :
    (Matrix.of fun i j : Fin (n+2) => A i.val j.val).det =
      -(Matrix.of fun i j : Fin n => A (i.val+2) (j.val+2)).det := by
  rw [det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [of_apply, Fin.val_zero, Fin.val_succ, h₀, Nat.zero_ne_one, ↓reduceIte,
    Nat.add_eq_right, Nat.succ_ne_zero, mul_zero, zero_mul, sum_const_zero, add_zero, zero_add,
    pow_one, neg_mul, one_mul]
  rw [det_succ_column_zero, Fin.sum_univ_succ]
  simp [submatrix_apply, Fin.succAbove, h₁, Function.comp_def]
  rfl

/-- Convolving on both sides by the reciprocal series splits off two coordinates.
The remaining block has entries minus the reciprocal coefficients starting at 3. -/
private theorem graft (R g : PowerSeries ℤ) (hr : R * g = 1) (h0 : constantCoeff R = 1)
    (n : ℕ) :
    H (X * g) (n+2) =
      -(Matrix.of fun i j : Fin n => -coeff (i.val+j.val+3) R).det := by
  let r i := coeff i R
  let f i := coeff i (X * g)
  let B i j := conv r (fun k => f (k+j)) i
  let A i j := conv r (fun k => B i k) j
  have r0 : r 0 = 1 := by simpa [r, coeff_zero_eq_constantCoeff]
  have b0 (i) : B i 0 = if i = 1 then 1 else 0 := by
    have he : X * g * R = X := by rw [mul_assoc, mul_comm g, hr, mul_one]
    have e := congrArg (coeff i) he
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun k l => coeff k (X * g) * coeff l R), coeff_X] at e
    rw [← e]
    exact sum_congr rfl fun k _ => by simp [r, f, mul_comm]
  have a0 (i) : A i 0 = if i = 1 then 1 else 0 := by
    simp [A, conv, r0, b0]
  have a1 (j) : A 0 j = if j = 1 then 1 else 0 := by
    have e (k) : B 0 k = f k := by simp [B, conv, r0, f]
    simpa only [A, e] using
      (show conv r f j = if j = 1 then 1 else 0 from b0 j)
  have step (i j) :
      A (i+1) j = A i (j+1) - r (j+1)*B i 0 + r (i+1)*B j 0 := by
    have bs (k) : B (i+1) k = B i (k+1) + r (i+1) * f k := by
      unfold B
      rw [conv_succ]
      simp only [Nat.add_assoc, Nat.add_comm 1, Nat.zero_add, f]
    change conv r (fun k => B (i+1) k) j =
      conv r (fun k => B i k) (j+1) - _ + _ * conv r (fun k => f (k+0)) j
    rw [conv_succ, add_sub_cancel_right]
    simp only [conv, bs, mul_add, sum_add_distrib, Nat.add_zero, mul_sum]
    congr 1
    exact sum_congr rfl fun k _ => by ring
  have tail (i j) : A (i+2) (j+2) = -r (i+j+3) := by
    induction i generalizing j with
    | zero =>
      rw [step 1, step 0, b0, b0, b0, b0, a1]
      simp
    | succ i ih =>
      rw [step, b0, b0, ih (j+1)]
      simp [Nat.add_assoc, Nat.add_comm 1]
  let m := n+2
  let L := toe r m
  let K := Matrix.of fun i j : Fin m => f (i.val+j.val)
  have dl : L.det = 1 := by
    rw [det_of_isLowerTriangular L (by
      intro i j hij
      exact if_neg (not_le.mpr hij))]
    simp [L, toe, r0]
  have lk (i j : Fin m) : (L * K) i j = B i.val j.val := by
    rw [Matrix.mul_apply]
    exact toe_sum r (fun k => f (k+j.val)) i
  have lklt : L * K * Lᵀ = Matrix.of fun i j : Fin m => A i.val j.val := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [transpose_apply, of_apply, lk]
    simp_rw [mul_comm _ (L j _)]
    exact toe_sum r (fun k => B i.val k) j
  change K.det = _
  have e := congrArg Matrix.det lklt
  rw [det_mul, det_mul, det_transpose, dl, one_mul, mul_one] at e
  rw [e, peel a1 a0]
  simp only [tail, r]

local notation "PZ" => Polynomial ℤ
local notation "xx" => (Polynomial.X : PZ)

/- The two differences of successive moments of the reciprocal. -/
private structure Law (b : ℕ → ℤ) : Prop where
  b0 : (b 0 : ZMod 4) = 1
  b1 : (b 1 : ZMod 4) = 1
  b2 : (b 2 : ZMod 4) = 3
  b3 : (b 3 : ZMod 4) = 3
  b4 : (b 4 : ZMod 4) = 3
  b5 : (b 5 : ZMod 4) = 0
  b6 : (b 6 : ZMod 4) = 0
  b7 : (b 7 : ZMod 4) = 3
  flat (k : ℕ) : (b (2*k+4) : ZMod 4) = b (2*k+3)
  jump (k : ℕ) : (b (2*k+9) : ZMod 4) - b (2*k+8) = b (k+3) + 2*b (k+1)

private theorem divide_tail (r : ℕ → ℤ) (h0 : r 0 = 1)
    (h1 : 8 ∣ r 1 - 1) (h2 : 8 ∣ r 2 + 2) (h3 : 8 ∣ r 3 - 2) (h4 : 8 ∣ r 4 - 2)
    (he : ∀ k, 8 ∣ r (2*k+6) - r (2*k+5) + 4*r (2*k+4) - 2*r (2*k+2) - 2*r (2*k+1) - r (k+3))
    (ho : ∀ k, 8 ∣ r (2*k+5) - r (2*k+4) + 4*r (2*k+3) - 2*r (2*k+1) - 2*r (2*k)) :
    ∃ b : ℕ → ℤ, (∀ k, r (k+3) = 2*b k) ∧ Law b := by
  have hd (n : ℕ) : 2 ∣ r (n+3) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases (show n = 0 ∨ n = 1 ∨ (∃ k, n = 2*k+2) ∨ ∃ k, n = 2*k+3 by
        by_cases hn : 2 ∣ n
        · by_cases hz : n = 0
          · exact Or.inl hz
          exact Or.inr (Or.inr (Or.inl ⟨n/2-1, by omega⟩))
        · by_cases hz : n = 1
          · exact Or.inr (Or.inl hz)
          exact Or.inr (Or.inr (Or.inr ⟨n/2-1, by omega⟩))) with
        rfl | rfl | ⟨k,rfl⟩ | ⟨k,rfl⟩
      · norm_num; omega
      · norm_num; omega
      · have a := ih (2*k+1) (by omega)
        have e := ho k
        simp only [Nat.add_assoc, Nat.reduceAdd] at a ⊢
        omega
      · have a := ih (2*k+2) (by omega)
        have c := ih k (by omega)
        have e := he k
        simp only [Nat.add_assoc, Nat.reduceAdd] at a ⊢
        omega
  choose b hb using hd
  have even (k : ℕ) : 4 ∣ b (2*k+5) - b (2*k+4) - 2*b (2*k+1) - 2*b (2*k) - b (k+1) := by
    have e := he (k+1)
    rw [show 2*(k+1) = 2*k+2 by omega] at e
    change 8 ∣ r (2*k+5+3) - r (2*k+4+3) + 4*r (2*k+3+3) -
      2*r (2*k+1+3) - 2*r (2*k+3) - r (k+1+3) at e
    rw [hb, hb, hb, hb, hb, hb] at e
    omega
  have odd (k : ℕ) : 4 ∣ b (2*k+6) - b (2*k+5) - 2*b (2*k+2) - 2*b (2*k+1) := by
    have e := ho (k+2)
    rw [show 2*(k+2) = 2*k+4 by omega] at e
    change 8 ∣ r (2*k+6+3) - r (2*k+5+3) + 4*r (2*k+4+3) -
      2*r (2*k+2+3) - 2*r (2*k+1+3) at e
    rw [hb, hb, hb, hb, hb] at e
    omega
  have a := ho 0
  have c := he 0
  have d := ho 1
  have g := even 0
  have j := odd 0
  have l := even 1
  have e0 := hb 0
  have e1 := hb 1
  have e2 := hb 2
  have e3 := hb 3
  have e4 := hb 4
  norm_num at a c d g j l e0 e1 e2 e3 e4
  refine ⟨b, hb, ?_⟩
  constructor
  case flat =>
    intro k
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
    norm_num
    cases k with
    | zero => norm_num; omega
    | succ k =>
      rw [show 2*(k+1) = 2*k+2 by omega]
      have o := odd k
      cases k with
      | zero => norm_num at *; omega
      | succ k =>
        rw [show 2*(k+1) = 2*k+2 by omega] at o ⊢
        cases k with
        | zero => norm_num at *; omega
        | succ k =>
          rw [show 2*(k+1) = 2*k+2 by omega] at o ⊢
          have t := odd k
          simp only [Nat.add_assoc, Nat.reduceAdd] at o ⊢
          omega
  case jump =>
    intro k
    have u := even k
    have v := even (k+2)
    rw [show 2*(k+2) = 2*k+4 by omega] at v
    simp only [Nat.add_assoc, Nat.reduceAdd] at v
    rw [← Int.cast_sub, ← Int.cast_ofNat (R := ZMod 4) (n := 2),
      ← Int.cast_mul, ← Int.cast_add, ZMod.intCast_eq_intCast_iff_dvd_sub]
    norm_num
    omega
  all_goals
    first
    | rw [← Int.cast_one (R := ZMod 4), ZMod.intCast_eq_intCast_iff_dvd_sub]
    | rw [← Int.cast_ofNat (R := ZMod 4) (n := 3), ZMod.intCast_eq_intCast_iff_dvd_sub]
    | rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    norm_num
    omega

private def target : Polynomial (ZMod 8) :=
  1 - Polynomial.X + Polynomial.C 4 * Polynomial.X^2 -
    Polynomial.C 2 * Polynomial.X^4 - Polynomial.C 2 * Polynomial.X^5

private theorem normalize {ρ : Polynomial ℤ} (hc : ρ.coeff 0 = 1)
    (hρ : ρ.map (Int.castRingHom (ZMod 8)) = target) :
    ∃ b : ℕ → ℤ, Law b ∧ ∀ n, H (X * G ρ) (n+2) =
      -((-2 : ℤ)^n * (Matrix.of fun i j : Fin n => b (i.val+j.val)).det) := by
  obtain ⟨hg0, hg⟩ := mahler_eq hc
  have hu : IsUnit (G ρ) := isUnit_iff_constantCoeff.mpr (by rw [hg0]; exact isUnit_one)
  obtain ⟨R, hr⟩ := hu.exists_left_inv
  have hr0 := congrArg constantCoeff hr
  simp only [map_mul, hg0, mul_one, map_one] at hr0
  have eq : (ρ : PowerSeries ℤ) * R = expand 2 (by decide) R := by
    have hprod := congrArg (expand 2 (by decide)) hr
    rw [map_mul, map_one] at hprod
    calc
      _ = ((ρ : PowerSeries ℤ) * R) * (expand 2 (by decide) R * expand 2 (by decide) (G ρ)) :=
        by rw [hprod, mul_one]
      _ = expand 2 (by decide) R * (R * ((ρ : PowerSeries ℤ) * expand 2 (by decide) (G ρ))) :=
        by ring
      _ = _ := by rw [← hg, hr, mul_one]
  let B := PowerSeries.map (Int.castRingHom (ZMod 8)) R
  have eq8 : B - X * B + C 4 * (X^2 * B) - C 2 * (X^4 * B) - C 2 * (X^5 * B) =
      expand 2 (by decide) B := by
    have e := congrArg (PowerSeries.map (Int.castRingHom (ZMod 8))) eq
    rw [map_mul, ← Polynomial.polynomial_map_coe, hρ, target, map_expand] at e
    simpa only [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_C,
      Polynomial.coe_mul, Polynomial.coe_X, Polynomial.coe_pow, add_mul, sub_mul, one_mul,
      mul_assoc] using e
  let r (i : ℕ) := coeff i R
  have h0 : r 0 = 1 := by simpa only [r, coeff_zero_eq_constantCoeff]
  have rb (i) : coeff i B = (r i : ZMod 8) := rfl
  have he (k) : 8 ∣ r (2*k+6) - r (2*k+5) + 4*r (2*k+4) - 2*r (2*k+2) -
      2*r (2*k+1) - r (k+3) := by
    have e := congrArg (coeff (2*k+6)) eq8
    rw [map_sub, map_sub, map_add, map_sub, coeff_C_mul, coeff_C_mul, coeff_C_mul,
      coeff_succ_X_mul, coeff_X_pow_mul B 2 (2*k+4), coeff_X_pow_mul B 4 (2*k+2),
      coeff_X_pow_mul B 5 (2*k+1), show 2*k+6 = 2*(k+3) by ring, coeff_expand_mul] at e
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp
    simpa only [rb, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat, mul_add, mul_one,
      sub_eq_zero, show 2*3 = (6:ℕ) by rfl] using e
  have ho (k) : 8 ∣ r (2*k+5) - r (2*k+4) + 4*r (2*k+3) - 2*r (2*k+1) - 2*r (2*k) := by
    have e := congrArg (coeff (2*k+5)) eq8
    rw [map_sub, map_sub, map_add, map_sub, coeff_C_mul, coeff_C_mul, coeff_C_mul,
      coeff_succ_X_mul, coeff_X_pow_mul B 2 (2*k+3), coeff_X_pow_mul B 4 (2*k+1),
      coeff_X_pow_mul B 5 (2*k), coeff_expand_of_not_dvd _ _ _ (by omega)] at e
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp
    simpa only [rb, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat] using e
  have e1 := congrArg (coeff 1) eq8
  have e2 := congrArg (coeff 2) eq8
  have e3 := congrArg (coeff 3) eq8
  have e4 := congrArg (coeff 4) eq8
  norm_num [coeff_X_pow_mul', coeff_expand, coeff_succ_X_mul, coeff_C_mul, rb, h0] at e1 e2 e3 e4
  have h1 : 8 ∣ r 1 - 1 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp
    simpa using e1
  have h2 : 8 ∣ r 2 + 2 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp
    push_cast
    linear_combination e2 + 2 * e1
  have h3 : 8 ∣ r 3 - 2 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp
    push_cast
    have h8 : (8 : ZMod 8) = 0 := by decide
    linear_combination e3 + e2 - 2 * e1 - h8
  have h4 : 8 ∣ r 4 - 2 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp
    push_cast
    linear_combination e4 + e3 - 2 * e2 - 8 * e1
  obtain ⟨b, hb, hl⟩ := divide_tail r h0 h1 h2 h3 h4 he ho
  refine ⟨b, hl, fun n => ?_⟩
  rw [graft R _ hr hr0]
  have e : (Matrix.of fun i j : Fin n => -coeff (i.val+j.val+3) R) =
      (-2 : ℤ) • (Matrix.of fun i j : Fin n => b (i.val+j.val)) := by
    ext i j
    simp only [of_apply, Matrix.smul_apply, smul_eq_mul, neg_mul]
    exact congrArg Neg.neg (hb _)
  rw [e, Matrix.det_smul, Fintype.card_fin]

/- Moment calculations in the polynomial variable xx. -/
private def L (b : ℕ → ℤ) : PZ →ₗ[ℤ] ZMod 4 :=
  Polynomial.lsum (fun k => LinearMap.toSpanSingleton ℤ (ZMod 4) (b k : ZMod 4))
private def red : ZMod 4 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 4) _
private def M (b : ℕ → ℤ) : PZ →ₗ[ℤ] ZMod 2 :=
  red.toAddMonoidHom.toIntLinearMap.comp (L b)
private def s : PZ := xx+1
private def z : PZ := xx*s
private def T : PZ := z^4
private def F : PZ →+* PZ := Polynomial.eval₂RingHom Polynomial.C (xx^2)

private theorem Lpow (b : ℕ → ℤ) (k : ℕ) : L b (xx^k) = b k := by
  rw [L, Polynomial.lsum_apply, Polynomial.sum_def, Polynomial.support_X_pow]
  simp [Polynomial.coeff_X_pow, LinearMap.toSpanSingleton_apply]

private theorem Mred (b : ℕ → ℤ) (p : PZ) : M b p = red (L b p) := rfl

private theorem dbl {b : ℕ → ℤ} {p u : PZ} (h : M b p = M b u) :
    2 * L b p = 2 * L b u := by
  have e : ∀ a c : ZMod 4, red a = red c → 2*a = 2*c := by decide
  exact e _ _ h

private theorem dbl0 {b : ℕ → ℤ} {p : PZ} (h : M b p = 0) :
    2 * L b p = 0 := by
  simpa using dbl (b := b) (p := p) (u := 0) (by simpa using h)

private theorem mul2L (b : ℕ → ℤ) (p : PZ) : L b (2*p) = 2*L b p := by
  rw [two_mul, map_add, two_mul]
private theorem mul4L (b : ℕ → ℤ) (p : PZ) : L b (4*p) = 0 := by
  rw [show 4*p = 2*(2*p) by ring, mul2L, mul2L]
  exact (show ∀ x : ZMod 4, 2*(2*x) = 0 by decide) _
private theorem mul2M (b : ℕ → ℤ) (p : PZ) : M b (2*p) = 0 := by
  rw [two_mul, map_add]
  exact (show ∀ x : ZMod 2, x+x = 0 by decide) _

private theorem FX : F xx = xx^2 := by simp [F]
private theorem square_lift (p : PZ) : ∃ u : PZ, p^2 = F p + 2*u := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb =>
    obtain ⟨r, hr⟩ := ha
    obtain ⟨s, hs⟩ := hb
    refine ⟨r+s+a*b, ?_⟩
    rw [map_add]
    linear_combination hr + hs
  | monomial n a =>
    have ha : 2 ∣ a^2-a := by
      rw [sq, ← mul_sub_one]
      exact Int.even_mul_pred_self a |>.two_dvd
    obtain ⟨c, hc⟩ := ha
    refine ⟨Polynomial.C c * (xx^2)^n, ?_⟩
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, FX,
      show F (Polynomial.C a) = Polynomial.C a by simp [F]]
    have e := congrArg (Polynomial.C : ℤ →+* PZ) hc
    simp only [map_sub, map_pow, map_mul, map_ofNat] at e
    rw [mul_pow, pow_right_comm]
    linear_combination (xx^2)^n * e

private theorem sqM (b : ℕ → ℤ) (a p : PZ) : M b (a * p^2) = M b (a * F p) := by
  obtain ⟨u, hu⟩ := square_lift p
  rw [hu, mul_add, mul_left_comm a 2, map_add, mul2M, add_zero]

private theorem Lbase {b : ℕ → ℤ} (h : Law b) : L b 1 = 1 ∧ L b xx = 1 := by
  exact ⟨by simpa using (Lpow b 0).trans h.b0, by simpa using (Lpow b 1).trans h.b1⟩

private theorem c0z (k : ℕ) : (z^k).coeff 0 = if k = 0 then 1 else 0 := by
  cases k with
  | zero => simp
  | succ k => simp [pow_succ, z]

private def J (b : ℕ → ℤ) (p : PZ) := L b ((xx-1)*F p)
private theorem Jpow (b : ℕ → ℤ) (k : ℕ) :
    J b (xx^k) = (b (2*k+1) : ZMod 4) - b (2*k) := by
  rw [J, map_pow, FX, ← pow_mul, sub_mul, one_mul, ← pow_succ', map_sub, Lpow, Lpow]

private theorem flatF {b : ℕ → ℤ} (h : Law b) (p : PZ) :
    L b ((xx^2-xx)*F p) = 2*(p.coeff 0 : ZMod 4) := by
  induction p using Polynomial.induction_on' with
  | add a c ha hc =>
    rw [map_add, mul_add, map_add, ha, hc, Polynomial.coeff_add, Int.cast_add, mul_add]
  | monomial n a =>
    have e : L b ((xx^2-xx)*F (xx^n)) = 2*((xx^n).coeff 0 : ZMod 4) := by
      rw [map_pow, FX, ← pow_mul, show (xx^2-xx)*xx^(2*n) = xx^(2*n+2)-xx^(2*n+1) by ring,
        map_sub, Lpow, Lpow]
      cases n with
      | zero =>
        simp only [Nat.mul_zero, zero_add, h.b2, h.b1, pow_zero, Polynomial.coeff_one_zero, Int.cast_one]
        decide
      | succ n =>
        rw [show 2*(n+1) = 2*n+2 by omega]
        simp [h.flat n, Polynomial.coeff_X_pow]
    rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.smul_eq_C_mul, map_zsmul,
      mul_smul_comm, map_zsmul, e, Polynomial.coeff_smul, zsmul_eq_mul, zsmul_eq_mul,
      Int.cast_mul, Int.cast_id]
    ring

private theorem jumpF {b : ℕ → ℤ} (h : Law b) (p : PZ) :
    J b (xx^4*p) = L b (xx^3*p) + 2*L b (xx*p) := by
  induction p using Polynomial.induction_on' with
  | add a c ha hc =>
    unfold J at *
    simp only [mul_add, map_add, ha, hc]
    ring
  | monomial n a =>
    have e : J b (xx^4*xx^n) = L b (xx^3*xx^n) + 2*L b (xx*xx^n) := by
      rw [← pow_add, Jpow, ← pow_add, ← pow_succ', Lpow, Lpow, show 2*(4+n) = 2*n+8 by omega,
        show 3+n = n+3 by omega]
      exact h.jump n
    unfold J at *
    rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.smul_eq_C_mul]
    simp only [mul_smul_comm, map_zsmul, e]
    simp only [zsmul_eq_mul]
    ring

private theorem JM {b : ℕ → ℤ} (h : Law b) (p : PZ) :
    red (J b (xx*p)) = M b p - (p.coeff 0 : ZMod 2) := by
  induction p using Polynomial.induction_on' with
  | add a c ha hc =>
    unfold J at *
    simp only [mul_add, map_add, ha, hc, Polynomial.coeff_add, Int.cast_add]
    ring
  | monomial n a =>
    have e : red (J b (xx*xx^n)) = M b (xx^n) - ((xx^n).coeff 0 : ZMod 2) := by
      rw [Mred, Lpow, Polynomial.coeff_X_pow]
      match n with
      | 0 | 1 | 2 =>
        rw [← pow_succ', Jpow]
        norm_num only [Nat.reduceMul, Nat.reduceAdd, h.b0, h.b1, h.b2, h.b3, h.b4, h.b5, h.b6, h.b7]
        decide
      | n+3 =>
        rw [if_neg (by omega), Int.cast_zero, sub_zero,
          show xx*xx^(n+3) = xx^4*xx^n by ring, jumpF h, ← pow_add, add_comm 3, Lpow, map_add,
          map_mul, show red 2 = 0 by decide, zero_mul, add_zero]
    unfold J at *
    rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.smul_eq_C_mul]
    simp only [mul_smul_comm, map_zsmul, e, Polynomial.coeff_smul]
    simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_id]
    ring

private theorem zF {b : ℕ → ℤ} (h : Law b) (p : PZ) :
    L b (z*F p) = 2*(p.coeff 0 : ZMod 4) + 2*L b (xx*F p) := by
  rw [show z*F p = (xx^2-xx)*F p + 2*(xx*F p) by unfold z s; ring, map_add, flatF h, mul2L]

private theorem z2F {b : ℕ → ℤ} (h : Law b) (p : PZ) :
    L b (z^2*F p) = -J b (xx*p) := by
  have a := flatF h (xx*p)
  rw [map_mul F, FX, Polynomial.coeff_X_mul_zero,
      Int.cast_zero, mul_zero] at a
  rw [J, map_mul F, FX, show z^2*F p = (xx^2-xx)*(xx^2*F p) -
    (xx-1)*(xx^2*F p) + 4*(xx^3*F p) by unfold z s; ring, map_add, map_sub, a, mul4L,
    zero_sub, add_zero]

private theorem z3F {b : ℕ → ℤ} (h : Law b) (p : PZ) :
    L b (z^3*F p) = 0 := by
  have a := flatF h (xx*p)
  have c := flatF h (xx^2*p)
  simp [FX] at a c
  rw [show z^3*F p = (xx^2-xx)*((xx^2)^2*F p) - (xx^2-xx)*(xx^2*F p) +
    4*((xx^5+xx^4)*F p) by unfold z s; ring, map_add, map_sub, a, c, mul4L, sub_zero, add_zero]

private theorem mA {b : ℕ → ℤ} (h : Law b) (k : ℕ) :
    M b (z^k) = if k = 0 then 1 else 0 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases (show k = 0 ∨ (∃ i, k = 2*i+1) ∨ ∃ i, k = 2*i+2 by
      by_cases hk : 2 ∣ k
      · by_cases hz : k = 0
        · exact Or.inl hz
        exact Or.inr (Or.inr ⟨k/2-1, by omega⟩)
      exact Or.inr (Or.inl ⟨k/2, by omega⟩)) with rfl | ⟨i,rfl⟩ | ⟨i,rfl⟩
    · simp [Mred, (Lbase h).1]
    · rw [pow_succ', pow_mul', sqM, Mred, zF h, map_add, map_mul, map_mul,
        show red 2 = 0 by decide, zero_mul, zero_mul, add_zero, if_neg (by omega)]
    · rw [add_comm, pow_add, pow_mul' z 2 i, sqM, Mred, z2F h, map_neg, JM h, ih i (by omega),
        c0z, if_neg (show 2+2*i ≠ 0 by omega)]
      split_ifs <;> simp

private theorem mBO {b : ℕ → ℤ} (h : Law b) (k : ℕ) : M b (xx*z^(2*k+1)) = 0 := by
  rw [pow_succ', pow_mul', ← mul_assoc, sqM, Mred,
    show xx*z*F (z^k) = (xx-1)*F (xx*z^k) + 2*(xx^2*F (z^k)) by
      rw [map_mul, FX]; unfold z s; ring, map_add, mul2L, ← J, map_add, map_mul,
    show red 2 = 0 by decide, zero_mul, add_zero, JM h, mA h, c0z]
  split_ifs <;> simp

private theorem mBE {b : ℕ → ℤ} (h : Law b) (k : ℕ) :
    M b (xx*z^(2*k+2)) = M b (xx*z^k) := by
  rw [add_comm (2*k) 2, pow_add, pow_mul' z 2 k, ← mul_assoc, sqM, Mred,
    show xx*z^2*F (z^k) = (xx-1)*F (xx*(xx*z^k)) + 2*((xx^4+xx^3)*F (z^k)) +
      (xx^2-xx)*F (xx*z^k) by simp only [map_mul, FX]; unfold z s; ring,
    map_add (L b), map_add (L b), mul2L, flatF h, ← J, map_add red, map_add red, map_mul red, map_mul red,
    show red 2 = 0 by decide, zero_mul, zero_mul, add_zero, add_zero, JM h,
    Polynomial.coeff_X_mul_zero, Int.cast_zero, sub_zero]

/- The next bit of the even moments.  In this section T = (t²+t)⁴. -/
private theorem mB4 {b : ℕ → ℤ} (h : Law b) (i : ℕ) :
    M b (xx*z^(4*i)) = if i = 0 then 1 else 0 := by
  cases i with
  | zero => simp [Mred, (Lbase h).2]
  | succ i =>
    rw [show 4*(i+1) = 2*(2*i+1)+2 by omega, mBE h, mBO h, if_neg (by omega)]

private theorem mB2 {b : ℕ → ℤ} (h : Law b) (i : ℕ) :
    M b (xx*z^(4*i+2)) = M b (xx*z^(2*i)) := by
  rw [show 4*i = 2*(2*i) by omega, mBE h]

private theorem lift4 (b : ℕ → ℤ) (a : PZ) (i : ℕ) :
    L b (a*z^(4*i)) = L b (a*F (z^(2*i))) := by
  obtain ⟨r, hr⟩ := square_lift (z^i)
  rw [show z^(4*i) = ((z^i)^2)^2 by ring, show z^(2*i) = (z^i)^2 by ring,
    map_pow F, hr, show a*(F (z^i)+2*r)^2 = a*(F (z^i))^2 + 4*(a*r*(F (z^i)+r)) by ring,
    map_add, mul4L, add_zero]

private theorem Aodd {b : ℕ → ℤ} (h : Law b) (i : ℕ) : L b (z^(2*i+1)) = 0 := by
  rcases (show (∃ k, i = 2*k) ∨ ∃ k, i = 2*k+1 by
    by_cases hi : 2 ∣ i
    · exact Or.inl hi
    · exact Or.inr ⟨i/2, by omega⟩) with ⟨k,rfl⟩ | ⟨k,rfl⟩
  · rw [show 2*(2*k) = 4*k by omega, pow_succ', lift4, zF h, c0z, ← lift4]
    cases k with
    | zero => simp only [Nat.mul_zero, pow_zero, mul_one, if_true, Int.cast_one, (Lbase h).2]
              decide
    | succ k =>
      rw [if_neg (by omega), Int.cast_zero, mul_zero, zero_add,
        dbl0 ((mB4 h (k+1)).trans (if_neg (by omega)))]
  · rw [show 2*(2*k+1)+1 = 3+4*k by omega, pow_add, lift4, z3F h]

private theorem jumpZ {b : ℕ → ℤ} (h : Law b) (k : ℕ) :
    J b (xx*z^(k+2)) = L b (z^(k+2)) + 2*L b (xx*z^k) := by
  cases k with
  | zero =>
    have a := z2F h 1
    rw [map_one, mul_one, mul_one] at a
    have j1 := Jpow b 1
    rw [pow_one] at j1
    rw [show xx*z^(0+2) = xx^5 + 2*xx^4 + xx^3 by unfold z s; ring]
    have j4 := jumpF h 1
    rw [mul_one, mul_one, mul_one, Lpow, (Lbase h).2, h.b3] at j4
    have j5 := jumpF h xx
    rw [← pow_succ, ← pow_succ, ← sq, Lpow, Lpow, h.b4, h.b2] at j5
    have j3 := Jpow b 3
    norm_num only [Nat.reduceMul, Nat.reduceAdd, h.b7, h.b6, h.b3, h.b2] at j3 j1
    rw [Nat.zero_add, a, j1, pow_zero, mul_one, (Lbase h).2]
    unfold J at *
    rw [map_add F, map_add F, map_mul F 2, map_ofNat, mul_add, mul_add,
      mul_left_comm (xx-1) 2, map_add, map_add, mul2L, j5, j4, j3]
    decide
  | succ k =>
    rw [show xx*z^(k+1+2) = xx^4*(s^3*z^k) by unfold z; ring, jumpF h,
      show xx^3*(s^3*z^k) = z^(k+1+2) by unfold z; ring,
      show xx*(s^3*z^k) = s^2*z^(k+1) by unfold z; ring]
    congr 1
    apply dbl
    rw [show s^2*z^(k+1) = z^(k+2)+xx*z^(k+1)+z^(k+1) by unfold z s; ring,
      map_add, map_add, mA h, mA h, if_neg (by omega), if_neg (by omega), zero_add, add_zero]

private theorem Jodd {b : ℕ → ℤ} (h : Law b) (k : ℕ) : J b (xx*z^(2*k+1)) = 0 := by
  cases k with
  | zero =>
    rw [show xx*z^(2*0+1) = xx^3+xx^2 by unfold z s; ring]
    have a := Jpow b 3
    have c := Jpow b 2
    norm_num only [Nat.reduceMul, Nat.reduceAdd, h.b7, h.b6, h.b5, h.b4] at a c
    unfold J at *
    rw [map_add F, mul_add, map_add, a, c]
    decide
  | succ k =>
    rw [show 2*(k+1)+1 = 2*k+1+2 by omega, jumpZ h,
      show 2*k+1+2 = 2*(k+1)+1 by omega, Aodd h, dbl0 (mBO h k), zero_add]

private theorem A4 {b : ℕ → ℤ} (h : Law b) (i : ℕ) :
    L b (z^(4*i+4)) = 2*L b (xx*z^(2*i)) := by
  have a : L b (z^2*F (z^(2*i+1))) = 0 := by rw [z2F h, Jodd h, neg_zero]
  rw [pow_succ' z (2*i), map_mul F, show F z = z^2-2*xx^3 by
    unfold z s; simp only [map_mul, map_add, map_one, FX]; ring,
    show z^2*((z^2-2*xx^3)*F (z^(2*i))) = z^4*F (z^(2*i)) -
      2*(xx^3*z^2*F (z^(2*i))) by ring,
    map_sub, mul2L, ← lift4, ← lift4, ← pow_add, add_comm 4 (4*i)] at a
  rw [sub_eq_zero.mp a]
  apply dbl
  rw [show xx^3*z^2*z^(4*i) = xx*z^(4*i+3)-z^(4*i+3)+xx*z^(4*i+2) by
    rw [pow_add, pow_add]; unfold z s; ring, map_add, map_sub, mA h, if_neg (by omega),
    show 4*i+3 = 2*(2*i+1)+1 by omega, mBO h, sub_zero, zero_add, mB2 h]

private theorem A2 {b : ℕ → ℤ} (h : Law b) : L b (z^2) = 0 := by
  have a := z2F h 1
  have e := Jpow b 1
  norm_num only [Nat.reduceMul, Nat.reduceAdd, pow_one, h.b3, h.b2] at e
  simpa [e] using a

private theorem A6 {b : ℕ → ℤ} (h : Law b) (i : ℕ) :
    L b (z^(4*i+6)) = 2*L b (xx*z^i) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rw [show 4*i+6 = 2+4*(i+1) by omega, pow_add, lift4, z2F h,
      show 2*(i+1) = 2*i+2 by omega, jumpZ h]
    rcases (show i = 0 ∨ (∃ k, i = 2*k+1) ∨ ∃ k, i = 2*k+2 by
      by_cases hi : 2 ∣ i
      · by_cases hz : i = 0
        · exact Or.inl hz
        exact Or.inr (Or.inr ⟨i/2-1, by omega⟩)
      · exact Or.inr (Or.inl ⟨i/2, by omega⟩)) with rfl | ⟨k,rfl⟩ | ⟨k,rfl⟩
    · rw [Nat.mul_zero, Nat.zero_add, A2 h, zero_add]
      exact (show ∀ x : ZMod 4, -(2*x) = 2*x by decide) _
    · rw [show 2*(2*k+1) = 4*k+2 by omega, A4 h, dbl (mB2 h k), dbl0 (mBO h k)]
      exact (show ∀ x : ZMod 4, -(2*x+2*x) = 0 by decide) _
    · rw [show 2*(2*k+2) = 4*(k+1) by omega, show 4*(k+1)+2 = 4*k+6 by omega,
        ih k (by omega), dbl0 ((mB4 h (k+1)).trans (if_neg (by omega))), add_zero, dbl (mBE h k)]
      exact (show ∀ x : ZMod 4, -(2*x) = 2*x by decide) _

/- The three lifted entries of the length-four gap. -/
private theorem Jfour {b : ℕ → ℤ} (h : Law b) (i : ℕ) :
    J b (z^(4*i)) = 0 := by
  cases i with
  | zero =>
    have u := Jpow b 0
    simpa [h.b0, h.b1] using u
  | succ i =>
    have v : L b (s*z^(4*i+3)) = L b (z^(4*i+4)) := by
      let p := z^(2*i)
      rw [show s*z^(4*i+3) = s*z^3*z^(4*i) by ring, lift4, add_comm (4*i) 4, pow_add, lift4]
      change L b (s*z^3*F p) = L b (z^4*F p)
      rw [show s*z^3*F p = z^4*F p + z^3*F p - z^3*F (xx*p) by
        rw [map_mul F, FX]; unfold z s; ring, map_sub, map_add, z3F h, z3F h, add_zero, sub_zero]
    rw [show z^(4*(i+1)) = xx^4*(s^4*z^(4*i)) by unfold z; ring, jumpF h,
      show xx^3*(s^4*z^(4*i)) = s*z^(4*i+3) by unfold z; ring, v, A4 h,
      show xx*(s^4*z^(4*i)) = s^3*z^(4*i+1) by unfold z; ring]
    have u : M b (s^3*z^(4*i+1)) = M b (xx*z^(2*i)) := by
      rw [show s^3*z^(4*i+1) = xx*z^(4*i+2) + 2*z^(4*i+2) + xx*z^(4*i+1) + z^(4*i+1) by
        rw [pow_add, pow_add]; unfold z s; ring, map_add, map_add, map_add, mul2M,
        mA h, if_neg (by omega), mB2 h, show 4*i+1 = 2*(2*i)+1 by omega, mBO h,
        add_zero, add_zero, add_zero]
    rw [dbl u]
    exact (show ∀ x : ZMod 4, 2*x+2*x = 0 by decide) _

private theorem AtwoFour {b : ℕ → ℤ} (h : Law b) (i : ℕ) : L b (z^2*T^(2*i)) = 0 := by
  cases i with
  | zero => simpa using A2 h
  | succ i =>
    rw [T, ← pow_mul, ← pow_add, show 2+4*(2*(i+1)) = 4*(2*i+1)+6 by omega, A6 h, dbl0 (mBO h i)]

private theorem liftP {b : ℕ → ℤ} (h : Law b) (i : ℕ) :
    L b (s^2*T^(2*i)) = (if i = 0 then 2 else 0) ∧
    L b (xx*s^2*T^(2*i)) = (if i = 0 then 2 else 0) ∧ L b (z^2*T^(2*i)) = 0 := by
  have e := AtwoFour h i
  refine ⟨?_, ?_, e⟩
  · rw [T, ← pow_mul, lift4, show 2*(2*i) = 4*i by omega,
      show s^2*F (z^(4*i)) = (xx^2-xx)*F (z^(4*i)) - (xx-1)*F (z^(4*i)) +
        4*(xx*F (z^(4*i))) by unfold s; ring, map_add, map_sub, flatF h, ← J, Jfour h, mul4L,
      sub_zero, add_zero, c0z]
    split_ifs <;> first | omega | decide
  · rw [T, ← pow_mul, lift4, show 2*(2*i) = 4*i by omega] at e ⊢
    rw [show xx*s^2*F (z^(4*i)) = (xx^2-xx)*(xx^2*F (z^(4*i))) -
        z^2*F (z^(4*i)) - (xx^2-xx)*F (z^(4*i)) + 4*((xx^3+xx^2)*F (z^(4*i))) by
          unfold z s; ring,
        map_add, map_sub, map_sub, e, mul4L, ← FX, ← map_mul F, FX, flatF h, flatF h,
        Polynomial.coeff_X_mul_zero, Int.cast_zero, mul_zero, sub_zero, add_zero, c0z]
    split_ifs <;> first | omega | decide

private theorem mP {b : ℕ → ℤ} (h : Law b) (i : ℕ) :
    M b (s^2*T^i) = 0 ∧ M b (xx*s^2*T^i) = 0 ∧ M b (z^2*T^i) = 0 := by
  rw [T, ← pow_mul, show s^2*z^(4*i) = z^(4*i+1)+xx*z^(4*i)+z^(4*i) by
    rw [pow_succ']; unfold z s; ring,
    show xx*s^2*z^(4*i) = xx*z^(4*i+1)+z^(4*i+1) by rw [pow_succ']; unfold z s; ring,
    ← pow_add, map_add, map_add, map_add, mA h, mA h, mA h, mB4 h,
    if_neg (show 4*i+1 ≠ 0 by omega), if_neg (show 2+4*i ≠ 0 by omega),
    show 4*i+1 = 2*(2*i)+1 by omega, mBO h]
  split_ifs <;> first | omega | decide

/- Continuants and linear tests on sums of powers of T. -/
private def S : ℕ → PZ
  | 0 => 0
  | 1 => 1
  | n+2 => T*S (n+1)+S n

private theorem Snext (n : ℕ) : S (n+2) = T*S (n+1)+S n := by rw [S]

private theorem doubling (i : ℕ) :
    S (2*i+1) = S (i+1)^2 + S i^2 ∧
    S (2*i+2) = T*S (i+1)^2 + 2*(S (i+1)*S i) := by
  induction i with
  | zero => simp [S]
  | succ i ih =>
    rw [show 2*(i+1) = 2*i+2 by omega, Snext (2*i+2), Snext (2*i+1), ih.2, ih.1, Snext i]
    constructor <;> ring

private inductive Comb : PZ → Prop where
  | zero : Comb 0
  | power (k : ℕ) : Comb (T^k)
  | add {p q : PZ} : Comb p → Comb q → Comb (p+q)

private theorem Comb.mul {p q : PZ} (hp : Comb p) (hq : Comb q) : Comb (p*q) := by
  induction hp with
  | zero => simpa using Comb.zero
  | power k =>
    induction hq with
    | zero => simpa using Comb.zero
    | power j => rw [← pow_add]; exact Comb.power _
    | add _ _ ih ij => rw [mul_add]; exact Comb.add ih ij
  | add _ _ ih ij => rw [add_mul]; exact Comb.add ih ij

private theorem combS (i : ℕ) : Comb (S i) := by
  induction i using Nat.twoStepInduction with
  | zero => exact Comb.zero
  | one => simpa [S] using Comb.power 0
  | more i hi hj =>
    rw [Snext]
    exact Comb.add (Comb.mul (by simpa using Comb.power 1) hj) hi

private def P (i : ℕ) := s*(S (i+1)+S i)
private def Q (i : ℕ) := z^3*S (i+1)

private theorem transfer {b : ℕ → ℤ} (a c : PZ)
    (ha : ∀ i, M b (a*T^i) = 0)
    (he : ∀ i, L b (a*T^(2*i)) = 2*L b (c*T^i))
    {p : PZ} (hp : Comb p) : L b (a*p^2) = 2*L b (c*p) := by
  have vanish {q : PZ} (hq : Comb q) : M b (a*q) = 0 := by
    induction hq with
    | zero => simp
    | power j => exact ha j
    | add _ _ ih ij => rw [mul_add, map_add, ih, ij, add_zero]
  induction hp with
  | zero => simp
  | power i => rw [← pow_mul', he]
  | @add p q hp hq ih ij =>
    rw [show a*(p+q)^2 = a*p^2+a*q^2 + 2*(a*(p*q)) by ring, map_add, map_add, mul2L,
      dbl0 (vanish (hp.mul hq)), add_zero, ih, ij, mul_add c, map_add, mul_add]

private def U : PZ := xx*z^2

private theorem Cpow {b : ℕ → ℤ} (h : Law b) (i : ℕ) :
    M b (U*T^i) = M b (xx*z^(2*i)) := by
  rw [U, T, mul_assoc, ← pow_mul, ← pow_add, add_comm 2, mB2 h]

private theorem MpowT {b : ℕ → ℤ} (h : Law b) (i : ℕ) :
    M b (T^i) = if i = 0 then 1 else 0 := by
  rw [T, ← pow_mul, mA h]
  simp

private theorem Csq {b : ℕ → ℤ} (h : Law b) {p : PZ} (hp : Comb p) :
    M b (U*p^2) = M b p ∧ M b (U*(T*p^2)) = M b (U*p) := by
  induction hp with
  | zero => simp
  | power i =>
    rw [← pow_mul', ← pow_succ', Cpow h, Cpow h, Cpow h,
      show 2*(2*i) = 4*i by omega, show 2*(2*i+1) = 2*(2*i)+2 by omega, mB4 h,
      mBE h, MpowT h]
    exact ⟨rfl,rfl⟩
  | @add p q _ _ ih ij =>
    rw [show (p+q)^2 = p^2+q^2+2*(p*q) by ring]
    simp only [mul_add, mul_left_comm T 2, mul_left_comm U 2, map_add, mul2M, add_zero,
      ih.1, ih.2, ij.1, ij.2, and_self]

private theorem Ssum {b : ℕ → ℤ} (h : Law b) (i : ℕ) :
    M b (S (i+1)) + M b (S i) = 1 := by
  have hz {p : PZ} (hp : Comb p) : M b (T*p) = 0 := by
    induction hp with
    | zero => simp
    | power k => rw [← pow_succ', MpowT h, if_neg (by omega)]
    | add _ _ ih ij => rw [mul_add, map_add, ih, ij, add_zero]
  induction i with
  | zero => simp [S, Mred, (Lbase h).1]
  | succ i ih => rw [Snext i, map_add, hz (combS _), zero_add, add_comm, ih]

private theorem Cone {b : ℕ → ℤ} (h : Law b) (i : ℕ) :
    M b (U*S (i+1)) = 1 := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rcases (show (∃ k, i = 2*k) ∨ ∃ k, i = 2*k+1 by
      by_cases hi : 2 ∣ i
      · exact Or.inl hi
      · exact Or.inr ⟨i/2, by omega⟩) with ⟨k,rfl⟩ | ⟨k,rfl⟩
    · rw [(doubling k).1, mul_add, map_add, (Csq h (combS _)).1, (Csq h (combS _)).1, Ssum h]
    · rw [(doubling k).2, mul_add, mul_left_comm U 2, map_add, mul2M, add_zero,
        (Csq h (combS _)).2, ih k (by omega)]

private theorem normQ {b : ℕ → ℤ} (h : Law b) (i : ℕ) :
    L b (Q i ^ 2) = 2 := by
  have hz (k : ℕ) : M b (z^6*T^k) = 0 := by
    rw [T, ← pow_mul, ← pow_add, mA h, if_neg (by omega)]
  have he (k : ℕ) : L b (z^6*T^(2*k)) = 2*L b (U*T^k) := by
    rw [T, ← pow_mul, ← pow_add, add_comm 6, A6 h]
    exact (dbl (Cpow h k)).symm
  rw [Q, mul_pow, ← pow_mul, transfer _ U hz he (combS _)]
  exact (show ∀ x : ZMod 4, red x = 1 → 2*x = 2 by decide) _ (Cone h i)

private theorem normP {b : ℕ → ℤ} (h : Law b) (i : ℕ) :
    L b (P i ^ 2) = 2 ∧ L b (xx * P i ^ 2) = 2 ∧ L b (xx^2 * P i ^ 2) = 0 := by
  let p := S (i+1)+S i
  have hp : Comb p := Comb.add (combS _) (combS _)
  have val (k : ℕ) : 2*L b (1*T^k) = if k = 0 then 2 else 0 := by
    rw [one_mul]
    cases k with
    | zero => rw [pow_zero, (Lbase h).1, mul_one, if_pos rfl]
    | succ k => rw [dbl0 ((MpowT h (k+1)).trans (if_neg (by omega))), if_neg (by omega)]
  have u : 2*L b (1*p) = 2 := by
    rw [one_mul]
    apply (show ∀ x : ZMod 4, red x = 1 → 2*x = 2 by decide)
    rw [← Mred, show p = S (i+1)+S i by rfl, map_add, Ssum h]
  change L b ((s*p)^2) = 2 ∧ L b (xx*(s*p)^2) = 2 ∧ L b (xx^2*(s*p)^2) = 0
  rw [mul_pow, ← mul_assoc xx, ← mul_assoc (xx^2), show xx^2*s^2 = z^2 by rw [z, mul_pow]]
  refine ⟨(transfer _ 1 (fun k => (mP h k).1) (fun k => (liftP h k).1.trans (val k).symm) hp).trans u,
    (transfer _ 1 (fun k => (mP h k).2.1) (fun k => (liftP h k).2.1.trans (val k).symm) hp).trans u, ?_⟩
  rw [transfer _ 0 (fun k => (mP h k).2.2) (fun k => by simp [(liftP h k).2.2]) hp,
    zero_mul, map_zero, mul_zero]

/- Locating the first nonzero moment.  First test z^j and t z^j,
then express a pure power through t² = z-t. -/
private theorem za {b : ℕ → ℤ} (h : Law b) {p : PZ} (hp : Comb p) (j : ℕ) :
    M b (z^(j+1)*p) = 0 := by
  induction hp with
  | zero => simp
  | power i => rw [T, ← pow_mul, ← pow_add, mA h, if_neg (by omega)]
  | add _ _ ih ij => rw [mul_add, map_add, ih, ij, add_zero]

private theorem zb {b : ℕ → ℤ} (h : Law b) {p : PZ} (hp : Comb p) (j : ℕ) :
    M b (xx*z^(2*j+1)*p) = 0 := by
  induction hp with
  | zero => simp
  | power i =>
    rw [T, ← pow_mul, mul_assoc, ← pow_add, show 2*j+1+4*i = 2*(j+2*i)+1 by omega, mBO h]
  | add _ _ ih ij => rw [mul_add, map_add, ih, ij, add_zero]

private theorem zs {b : ℕ → ℤ} (h : Law b) {p : PZ} (hp : Comb p) : M b (s*p) = 0 := by
  induction hp with
  | zero => simp
  | power i =>
    rw [s, add_mul, one_mul, map_add, MpowT h, T, ← pow_mul, mB4 h]
    split_ifs <;> decide
  | add _ _ ih ij => rw [mul_add, map_add, ih, ij, add_zero]

private theorem initP {b : ℕ → ℤ} (h : Law b) (i j : ℕ) (hj : j < 4) :
    M b (z^j*P i) = (if 2*j = 8*i+4 then 1 else 0) ∧
    M b (xx*z^j*P i) = (if 2*j+1 = 8*i+4 then 1 else 0) := by
  let p := S (i+1)+S i
  have hp := Comb.add (combS (i+1)) (combS i)
  change M b (z^j*(s*p)) = _ ∧ M b (xx*z^j*(s*p)) = _
  refine ⟨?_, ?_⟩
  · interval_cases j
    · rw [pow_zero, one_mul, zs h hp, if_neg (by omega)]
    · rw [show z^1*(s*p) = xx*z^1*p+z^1*p by unfold s; ring, map_add,
        zb h hp 0, za h hp 0, zero_add, if_neg (by omega)]
    · rw [show z^2*(s*p) = U*p+z^2*p by unfold U s; ring, map_add, za h hp 1, add_zero]
      unfold p
      rw [mul_add, map_add, Cone h]
      cases i with
      | zero => simp [S]
      | succ i => rw [Cone h, if_neg (by omega)]; decide
    · rw [show z^3*(s*p) = xx*z^3*p+z^3*p by unfold s; ring, map_add,
        zb h hp 1, za h hp 2, zero_add, if_neg (by omega)]
  · rw [show xx*z^j*(s*p) = z^(j+1)*p by rw [pow_succ']; unfold z; ring,
      za h hp, if_neg (by omega)]

private theorem initQ {b : ℕ → ℤ} (h : Law b) (i j : ℕ) (hj : j < 4) :
    M b (z^j*Q i) = (if 2*j = 8*i+7 then 1 else 0) ∧
    M b (xx*z^j*Q i) = (if 2*j+1 = 8*i+7 then 1 else 0) := by
  rw [Q, ← mul_assoc, ← pow_add, ← mul_assoc, mul_assoc xx, ← pow_add, za h (combS _) (j+2),
    if_neg (by omega)]
  refine ⟨rfl, ?_⟩
  interval_cases j
  · rw [zb h (combS _) 1, if_neg (by omega)]
  · rw [show xx*z^(1+3)*S (i+1) = xx*(T*S (i+1)) by rw [T, mul_assoc]]
    have hp : Comb (T*S (i+1)) := Comb.mul (by simpa using Comb.power 1) (combS _)
    have e := zs h hp
    rw [s, add_mul, one_mul, map_add, show T*S (i+1) = z^(3+1)*S (i+1) by rfl,
      za h (combS _) 3, add_zero] at e
    rw [if_neg (by omega)]
    exact e
  · rw [zb h (combS _) 2, if_neg (by omega)]
  · have e := Cone h (i+1)
    rw [Snext i, mul_add, map_add] at e
    rw [show xx*z^(3+3)*S (i+1) = U*(T*S (i+1)) by unfold U T; ring]
    cases i with
    | zero =>
      rw [show S 0 = 0 by rfl, mul_zero, map_zero, add_zero] at e
      rw [e, if_pos (by omega)]
    | succ i =>
      rw [Cone h i] at e
      rw [if_neg (by omega)]
      exact add_right_cancel (e.trans (zero_add _).symm)

private def First (b : ℕ → ℤ) (p : PZ) (d : ℕ) :=
  ∀ k, k ≤ d → M b (xx^k*p) = if k = d then 1 else 0

private theorem firstFromZ {b : ℕ → ℤ} (V : ℕ → PZ) (r : ℕ) (hr : r < 8)
    (vrec : ∀ i, V (i+2) = T*V (i+1)+V i)
    (low : ∀ i j, j < 4 →
      (2*j ≤ 8*i+r → M b (z^j*V i) = (if 2*j = 8*i+r then 1 else 0)) ∧
      (2*j+1 ≤ 8*i+r → M b (xx*z^j*V i) = (if 2*j+1 = 8*i+r then 1 else 0))) (i : ℕ) :
    First b (V i) (8*i+r) := by
  have basic (a : PZ) (e : ℕ)
      (hb : ∀ i j, j < 4 → 2*j+e ≤ 8*i+r → M b (a*z^j*V i) = if 2*j+e = 8*i+r then 1 else 0)
      (j i : ℕ) (hj : 2*j+e ≤ 8*i+r) :
      M b (a*z^j*V i) = if 2*j+e = 8*i+r then 1 else 0 := by
    induction j using Nat.strong_induction_on generalizing i with
    | h j ih =>
      by_cases hsmall : j < 4
      · exact hb i j hsmall hj
      obtain ⟨m,rfl⟩ : ∃ m, j = m+4 := ⟨j-4, by omega⟩
      cases i with
      | zero => omega
      | succ i =>
        have eu : a*z^(m+4)*V (i+1) = a*z^m*V (i+2) - a*z^m*V i := by
          rw [vrec i, T]; ring
        rw [eu, map_sub, ih m (by omega) (i+2) (by omega), ih m (by omega) i (by omega),
          if_neg (show 2*m+e ≠ 8*(i+2)+r by omega), zero_sub]
        split_ifs <;> first | omega | decide
  have full (k j : ℕ) (hk : k+2*j ≤ 8*i+r) :
      M b (xx^k*z^j*V i) = if k+2*j = 8*i+r then 1 else 0 := by
    induction k using Nat.twoStepInduction generalizing j with
    | zero =>
      rw [pow_zero, zero_add]
      exact basic 1 0 (fun i j hj he => by simpa using (low i j hj).1 he) j i (by omega)
    | one =>
      rw [pow_one, add_comm 1]
      exact basic xx 1 (fun i j hj => (low i j hj).2) j i (by omega)
    | more k ih ij =>
      have ep : xx^(k+2)*z^j*V i = xx^k*z^(j+1)*V i - xx^(k+1)*z^j*V i := by
        rw [pow_succ' z]; unfold z s; ring
      rw [ep, map_sub, ih (j+1) (by omega), ij j (by omega),
        if_neg (show k+1+2*j ≠ 8*i+r by omega), sub_zero, show k+2*(j+1) = k+2+2*j by omega]
  intro k hk
  simpa using full k 0 (by omega)

private theorem firstP {b : ℕ → ℤ} (h : Law b) (i : ℕ) : First b (P i) (8*i+4) := by
  apply firstFromZ P 4 (by decide) _ (fun i j hj =>
    ⟨fun _ => (initP h i j hj).1, fun _ => (initP h i j hj).2⟩)
  intro k
  unfold P
  rw [Snext (k+1), Snext k]
  ring

private theorem firstQ {b : ℕ → ℤ} (h : Law b) (i : ℕ) : First b (Q i) (8*i+7) := by
  apply firstFromZ Q 7 (by decide) _ (fun i j hj =>
    ⟨fun _ => (initQ h i j hj).1, fun _ => (initQ h i j hj).2⟩)
  intro k
  unfold Q
  rw [Snext (k+1)]
  ring

/- The two one-dimensional blocks between the gaps. -/
private def Rv (i : ℕ) := (S (i+1)+S i)+U*S i
private def Wv (i : ℕ) := (S (i+1)+S i)+U*S (i+1)

private theorem mSmall {b : ℕ → ℤ} (h : Law b) {p q : PZ} (hp : Comb p) (hq : Comb q)
    (j : ℕ) (hj : j < 4) :
    M b (z^j*(p+U*q)) = (if j = 0 then M b (p+U*q) else 0) ∧
    M b (xx*z^j*(p+U*q)) =
      (if j = 0 then M b (p+U*q) else if j = 2 then M b (U*p) else 0) := by
  have e : M b (xx*z^4*q) = 0 := by
    have u := zs h (Comb.mul (by simpa using Comb.power 1) hq)
    rw [s, add_mul, one_mul, map_add, T, za h hq 3, add_zero, ← mul_assoc] at u
    exact u
  have f : M b (xx*z^j*(p+U*q)) = M b (xx*z^j*p)-M b (xx*z^(j+2)*q) := by
    rw [show xx*z^j*(p+U*q) = xx*z^j*p + z^(j+3)*q - xx*z^(j+2)*q by
      rw [pow_add, pow_add]; unfold U z s; ring, map_sub, map_add, za h hq (j+2), add_zero]
  have g : M b (z^j*(p+U*q)) = M b (z^j*p)+M b (xx*z^(j+2)*q) := by
    rw [show z^j*(p+U*q) = z^j*p + xx*z^(j+2)*q by unfold U; ring, map_add]
  rw [f]
  interval_cases j
  · have u := zs h hp
    rw [s, add_mul, one_mul, map_add] at u
    rw [show 0+2 = 2 by rfl, pow_zero, one_mul, mul_one, if_pos rfl, if_pos rfl, map_add, ← U]
    exact ⟨rfl, (show ∀ a c d : ZMod 2, a+c = 0 → a-d = c+d by decide) _ _ _ u⟩
  · rw [g, za h hp 0, zb h hq 1, zb h hp 0]
    simp
  · rw [g, za h hp 1, e, ← U, sub_zero]
    simp
  · rw [g, za h hp 2, zb h hq 2, zb h hp 1]
    simp

private theorem Csum {b : ℕ → ℤ} (h : Law b) (i : ℕ) :
    M b (U*(S (i+1)+S i)) = if i = 0 then 1 else 0 := by
  rw [mul_add, map_add, Cone h]
  cases i with
  | zero => simp [S]
  | succ i => rw [Cone h, if_neg (by omega)]; decide

private theorem firstR {b : ℕ → ℤ} (h : Law b) (i : ℕ) : First b (Rv i) (8*i+0) := by
  refine firstFromZ Rv 0 (by decide) ?_ ?_ i
  · intro k
    unfold Rv
    rw [Snext (k+1), Snext k]
    ring
  intro k j hj
  have e : M b (Rv k) = if k = 0 then 1 else 0 := by
    rw [Rv, map_add, map_add, Ssum h]
    cases k with
    | zero => simp [S]
    | succ k => rw [Cone h, if_neg (by omega)]; decide
  obtain ⟨a,c⟩ := mSmall h (Comb.add (combS (k+1)) (combS k)) (combS k) j hj
  rw [← Rv, e] at a
  rw [← Rv, e, Csum h] at c
  rw [a,c]
  constructor <;> intro <;> split_ifs <;> first | omega | rfl

private theorem firstW {b : ℕ → ℤ} (h : Law b) (i : ℕ) : First b (Wv i) (8*i+5) := by
  refine firstFromZ Wv 5 (by decide) ?_ ?_ i
  · intro k
    unfold Wv
    rw [Snext (k+1), Snext k]
    ring
  intro k j hj
  have e : M b (Wv k) = 0 := by
    rw [Wv, map_add, map_add, Ssum h, Cone h]
    decide
  obtain ⟨a,c⟩ := mSmall h (Comb.add (combS (k+1)) (combS k)) (combS (k+1)) j hj
  rw [← Wv, e] at a
  rw [← Wv, e, Csum h] at c
  rw [a,c]
  constructor <;> intro <;> split_ifs <;> first | omega | rfl

private def Mon (p : PZ) (d : ℕ) := p.Monic ∧ p.natDegree = d

private theorem monAdd {p r : PZ} {d : ℕ} (hp : Mon p d) (hr : r.natDegree < d) :
    Mon (p+r) d := by
  rw [← hp.2] at hr ⊢
  exact ⟨hp.1.add_of_left (Polynomial.degree_lt_degree hr),
    Polynomial.natDegree_add_eq_left_of_natDegree_lt hr⟩

private theorem monMul {p r : PZ} {d e : ℕ} (hp : Mon p d) (hr : Mon r e) :
    Mon (p*r) (d+e) :=
  ⟨hp.1.mul hr.1, by rw [Polynomial.natDegree_mul hp.1.ne_zero hr.1.ne_zero, hp.2, hr.2]⟩

private theorem monPow {p : PZ} {n : ℕ} (hp : Mon p n) (k : ℕ) : Mon (p^k) (n*k) :=
  ⟨hp.1.pow _, by rw [Polynomial.natDegree_pow, hp.2, mul_comm]⟩

private theorem monX (k : ℕ) : Mon (xx^k) k :=
  ⟨Polynomial.monic_X_pow _, Polynomial.natDegree_X_pow _⟩
private theorem monOne : Mon xx 1 := ⟨Polynomial.monic_X, Polynomial.natDegree_X⟩
private theorem mons : Mon s 1 := monAdd monOne (by simp)
private theorem monz : Mon z 2 := monMul monOne mons
private theorem monU : Mon U 5 := monMul monOne (monPow monz 2)
private theorem monT : Mon T 8 := monPow monz 4

private theorem monS (i : ℕ) : Mon (S (i+1)) (8*i) := by
  induction i using Nat.twoStepInduction with
  | zero => simp [Mon, S]
  | one => simpa [S] using monT
  | more i hi hj =>
    rw [Snext (i+1), show 8*(i+2) = 8+8*(i+1) by omega]
    exact monAdd (monMul monT hj) (by rw [hi.2]; omega)

private theorem monSum (i : ℕ) : Mon (S (i+1)+S i) (8*i) := by
  cases i with
  | zero => simp [Mon, S]
  | succ i => exact monAdd (monS _) (by rw [(monS i).2]; omega)

private theorem monP (i : ℕ) : Mon (P i) (8*i+1) := by
  rw [add_comm]
  exact monMul mons (monSum i)

private theorem monQ (i : ℕ) : Mon (Q i) (8*i+6) := by
  rw [add_comm]
  exact monMul (monPow monz 3) (monS i)

private theorem monR (i : ℕ) : Mon (Rv i) (8*i+0) := by
  cases i with
  | zero => simp [Mon, Rv, S]
  | succ i => exact monAdd (monSum _) (by rw [(monMul monU (monS i)).2]; omega)

private theorem monW (i : ℕ) : Mon (Wv i) (8*i+5) := by
  rw [Wv, add_comm (_+_), add_comm (8*i)]
  exact monAdd (monMul monU (monS i)) (by rw [(monSum i).2]; omega)

/- Integral Gram matrices.  The change of basis is monic even before reduction. -/
private def Z (b : ℕ → ℤ) : PZ →ₗ[ℤ] ℤ :=
  Polynomial.lsum (fun k => LinearMap.toSpanSingleton ℤ ℤ (b k))

private theorem Zpow (b : ℕ → ℤ) (k : ℕ) : Z b (xx^k) = b k := by
  rw [Z, Polynomial.lsum_apply, Polynomial.sum_def, Polynomial.support_X_pow]
  simp [Polynomial.coeff_X_pow, LinearMap.toSpanSingleton_apply]

private theorem castZ (b : ℕ → ℤ) (p : PZ) : (Z b p : ZMod 4) = L b p := by
  induction p using Polynomial.induction_on' with
  | add a c ha hc => rw [map_add, map_add, Int.cast_add, ha, hc]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.smul_eq_C_mul,
      map_zsmul, map_zsmul, Zpow, Lpow, zsmul_eq_mul, zsmul_eq_mul, Int.cast_mul, Int.cast_id]

private theorem castM (b : ℕ → ℤ) (p : PZ) : (Z b p : ZMod 2) = M b p := by
  rw [Mred, ← castZ, map_intCast]

private def K (b : ℕ → ℤ) (n : ℕ) := Matrix.of fun i j : Fin n => b (i.val + j.val)
private theorem expL (b : ℕ → ℤ) (a p : PZ) {n : ℕ} (ha : a.natDegree < n) :
    (∑ k : Fin n, (a.coeff k.val : ZMod 4) * L b (xx^k.val*p)) = L b (a*p) := by
  rw [Fin.sum_univ_eq_sum_range (fun k => (a.coeff k : ZMod 4) * L b (xx^k*p))]
  conv_rhs => rw [a.as_sum_range_C_mul_X_pow' ha, sum_mul, map_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_assoc, ← Polynomial.smul_eq_C_mul, map_zsmul, zsmul_eq_mul]

private theorem squareFirst {b : ℕ → ℤ} {p : PZ} {n d : ℕ} (hp : Mon p n) (hf : First b p d)
    (j : ℕ) (hj : n+j ≤ d) : M b (xx^j*p^2) = if n+j = d then 1 else 0 := by
  rw [Mred, show xx^j*p^2 = p*(xx^j*p) by ring,
    ← expL b p _ (show p.natDegree < n+1 by rw [hp.2]; omega), map_sum,
    sum_eq_single (Fin.last n)]
  · have hc : p.coeff n = 1 := by rw [← hp.2]; exact hp.1
    rw [map_mul red, Fin.val_last, hc, Int.cast_one, map_one, one_mul, ← mul_assoc,
      ← pow_add, ← Mred, hf _ hj]
  · intro k _ hk
    have he : k.val < n := Fin.lt_last_iff_ne_last.mpr hk
    rw [map_mul red, ← mul_assoc (xx^k.val), ← pow_add, ← Mred, hf _ (by omega),
      if_neg (by omega), mul_zero]
  · simp

private theorem expZ (b : ℕ → ℤ) (a p : PZ) {n : ℕ} (ha : a.natDegree < n) :
    (∑ k : Fin n, a.coeff k.val * Z b (xx^k.val*p)) = Z b (a*p) := by
  rw [Fin.sum_univ_eq_sum_range (fun k => a.coeff k * Z b (xx^k*p))]
  conv_rhs => rw [a.as_sum_range_C_mul_X_pow' ha, sum_mul, map_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_assoc, ← Polynomial.smul_eq_C_mul, map_zsmul, zsmul_eq_mul, Int.cast_id]

private def Gram (b : ℕ → ℤ) {n : ℕ} (a : Fin n → PZ) :=
  Matrix.of fun i j => Z b (a i * a j)

private theorem gramDet (b : ℕ → ℤ) {n : ℕ} (a : Fin n → PZ) (ha : ∀ i, Mon (a i) i.val) :
    (Gram b a).det = (K b n).det := by
  let A := Matrix.of fun i j : Fin n => (a i).coeff j.val
  let B := K b n
  have da : A.det = 1 := by
    rw [det_of_isLowerTriangular A (by
      intro i j hij
      have hij' : i.val < j.val := hij
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [(ha i).2]; exact hij'))]
    refine prod_eq_one fun i _ => ?_
    change (a i).coeff i.val = 1
    rw [← (ha i).2]
    exact (ha i).1
  have deg (i : Fin n) : (a i).natDegree < n := by rw [(ha i).2]; exact i.isLt
  have ba (i j : Fin n) : (B * Aᵀ) i j = Z b (xx^i.val * a j) := by
    rw [Matrix.mul_apply, mul_comm (xx^i.val), ← expZ b _ _ (deg j)]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_comm, mul_comm (xx^k.val), ← pow_add, Zpow]
    rfl
  have eq : Gram b a = A * (B * Aᵀ) := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [ba]
    exact (expZ b _ _ (deg i)).symm
  rw [eq, det_mul, det_mul, det_transpose, da, mul_one, one_mul]

private def tiling (p : PZ) (n r : ℕ) : Fin n ⊕ Fin r → PZ :=
  Sum.elim (fun i => xx^i.val) (fun i => xx^i.val*p)

private def chunk (b : ℕ → ℤ) (p : PZ) (n r : ℕ) : Matrix (Fin n ⊕ Fin r) (Fin n ⊕ Fin r) ℤ :=
  Matrix.of fun i j => Z b (tiling p n r i * tiling p n r j)

private theorem chunkDet {p : PZ} {n : ℕ} (hp : Mon p n) (b : ℕ → ℤ) (r : ℕ) :
    (chunk b p n r).det = (K b (n+r)).det := by
  let e : Fin n ⊕ Fin r ≃ Fin (n+r) := finSumFinEquiv
  let a := tiling p n r ∘ e.symm
  have ha (i : Fin (n+r)) : Mon (a i) i.val := by
    obtain ⟨j,rfl⟩ := e.surjective i
    rw [show a (e j) = tiling p n r j by simp [a]]
    cases j with
    | inl j => exact monX j.val
    | inr j =>
      change Mon (xx^j.val*p) (n+j.val)
      rw [add_comm]
      exact monMul (monX j.val) hp
  have eq : chunk b p n r = (Gram b a).submatrix e e := by
    ext i j
    simp [chunk, Gram, a]
  rw [eq, det_submatrix_equiv_self, gramDet b a ha]

private theorem cross (b : ℕ → ℤ) (p : PZ) {n r : ℕ} (i : Fin n) (j : Fin r) :
    chunk b p n r (.inl i) (.inr j) = Z b (xx^(i.val+j.val)*p) ∧
    chunk b p n r (.inr j) (.inl i) = Z b (xx^(i.val+j.val)*p) := by
  simp only [chunk, of_apply, tiling, Sum.elim_inl, Sum.elim_inr, pow_add]
  constructor <;> congr 1 <;> ring

private theorem corner (b : ℕ → ℤ) (p : PZ) (n : ℕ) {r : ℕ} (i j : Fin r) :
    chunk b p n r (.inr i) (.inr j) = Z b (xx^(i.val+j.val)*p^2) := by
  simp only [chunk, of_apply, tiling, Sum.elim_inr, pow_add]
  congr 1
  ring

/- Divide selected rows before reducing the determinant to characteristic two. -/
private def V2 (a : ℤ) (e : ℕ) := ∃ u : ℤ, a = 2^e*u ∧ (u : ZMod 2) = 1

private def UnitK (b : ℕ → ℤ) (n : ℕ) := ((K b n).det : ZMod 2) = 1
private def rowBit (w : ℤ) (a : ZMod 4) : ZMod 2 :=
  if w = 2 then (if a = 2 then 1 else 0) else red a

private theorem rowSpec (a w : ℤ) (hw : w = 1 ∨ w = 2) (he : w = 2 → (a : ZMod 2) = 0) :
    w * (a / w) = a ∧ ((a / w : ℤ) : ZMod 2) = rowBit w (a : ZMod 4) := by
  rcases hw with rfl | rfl
  · simp [rowBit]
  have e := he rfl
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at e
  norm_num at e
  obtain ⟨c,rfl⟩ := e
  rw [Int.mul_ediv_cancel_left _ (by decide : (2:ℤ) ≠ 0), rowBit, if_pos rfl, Int.cast_mul, Int.cast_ofNat]
  refine ⟨rfl, ?_⟩
  simpa only [map_intCast] using
    (show ∀ x : ZMod 4, red x = if 2*x = 2 then 1 else 0 by decide) (c : ZMod 4)

private def tailBits (b : ℕ → ℤ) (p : PZ) {r : ℕ} (w : Fin r → ℤ) :
    Matrix (Fin r) (Fin r) (ZMod 2) :=
  Matrix.of fun i j => rowBit (w i) (L b (xx^(i.val+j.val)*p^2))

private theorem step {b : ℕ → ℤ} {p : PZ} {n d : ℕ} (hp : Mon p n) (hf : First b p d)
    (hn : UnitK b n) {r : ℕ} (hr : n+r ≤ d+1)
    (w : Fin r → ℤ) (hw : ∀ i, w i = 1 ∨ w i = 2)
    (he : ∀ i, w i = 2 → n+i.val+r ≤ d)
    (ht : (tailBits b p w).det = 1) :
    ∃ u : ℤ, (K b (n+r)).det = (∏ i, w i)*u ∧ (u : ZMod 2) = 1 := by
  let v : Fin n ⊕ Fin r → ℤ := Sum.elim (fun _ => 1) w
  let A := chunk b p n r
  let B := Matrix.of fun i j => A i j / v i
  have hv (i) : v i = 1 ∨ v i = 2 := by
    cases i with
    | inl i => exact Or.inl rfl
    | inr i => exact hw i
  have ev (i j) (hi : v i = 2) : (A i j : ZMod 2) = 0 := by
    cases i with
    | inl i => exact False.elim ((by decide : (1:ℤ) ≠ 2) hi)
    | inr i =>
      have hbound := he i hi
      cases j with
      | inl j =>
        unfold A
        rw [(cross b p j i).2, castM, hf _ (by omega), if_neg (by omega)]
      | inr j =>
        unfold A
        rw [corner, castM, squareFirst hp hf _ (by omega), if_neg (by omega)]
  have eqA : A = Matrix.of (fun i j => v i * B i j) := by
    ext i j
    exact (rowSpec (A i j) (v i) (hv i) (ev i j)).1.symm
  refine ⟨B.det, ?_, ?_⟩
  · rw [← chunkDet hp, ← show A = chunk b p n r by rfl, eqA, det_mul_column, Fintype.prod_sum_type]
    simp [v]
  let π := Int.castRingHom (ZMod 2)
  let C := Matrix.of fun (i : Fin r) (j : Fin n) => (B (.inr i) (.inl j) : ZMod 2)
  have eqB : π.mapMatrix B = Matrix.fromBlocks (π.mapMatrix (K b n)) 0 C (tailBits b p w) := by
    ext (i|i) (j|j)
    · change ((Z b (xx^i.val*xx^j.val) / 1 : ℤ) : ZMod 2) = (b (i.val+j.val) : ZMod 2)
      rw [Int.ediv_one, ← pow_add, Zpow]
    · change ((chunk b p n r (.inl i) (.inr j) / 1 : ℤ) : ZMod 2) = 0
      rw [Int.ediv_one, (cross b p i j).1, castM, hf _ (by omega), if_neg (by omega)]
    · rfl
    · change ((A (.inr i) (.inr j) / v (.inr i) : ℤ) : ZMod 2) = _
      rw [(rowSpec _ _ (hv _) (ev _ _)).2]
      unfold A
      rw [corner, castZ]
      rfl
  change π B.det = 1
  rw [RingHom.map_det, eqB, det_fromBlocks_zero₁₂, ← RingHom.map_det, ht, mul_one]
  exact hn

private theorem whole {b : ℕ → ℤ} {p : PZ} {n d r : ℕ} (hp : Mon p n) (hf : First b p d)
    (hn : UnitK b n) (hr : n+r = d+1) : UnitK b (n+r) := by
  let w := fun _ : Fin r => (1 : ℤ)
  let A := tailBits b p w
  have e (i j : Fin r) (hij : i.val+j.val+1 ≤ r) :
      A i j = if i.val+j.val+1 = r then 1 else 0 := by
    change rowBit 1 (L b (xx^(i.val+j.val)*p^2)) = _
    rw [rowBit, if_neg (by decide), ← Mred, squareFirst hp hf _ (by omega)]
    split_ifs <;> first | omega | rfl
  let rev : Equiv.Perm (Fin r) := Fin.revPerm
  have hrev (i : Fin r) : (rev i).val = r-1-i.val := by
    change i.rev.val = _
    rw [Fin.val_rev]
    omega
  have tr : (A.submatrix id rev).det = 1 := by
    rw [det_of_isLowerTriangular _ (by
      intro i j hij
      have hlt : i.val < j.val := hij
      rw [submatrix_apply, id_eq, e i (rev j) (by rw [hrev]; omega), hrev, if_neg (by omega)])]
    refine prod_eq_one fun i _ => ?_
    rw [submatrix_apply, id_eq, e i (rev i) (by rw [hrev]; omega), hrev, if_pos (by omega)]
  rw [det_permute'] at tr
  have ht : A.det = 1 := by
    apply (show ∀ x : ZMod 2, x ≠ 0 → x = 1 by decide)
    intro hz
    rw [hz, mul_zero] at tr
    exact zero_ne_one tr
  obtain ⟨u,hu,h₂⟩ := step hp hf hn hr.le w (fun _ => Or.inl rfl)
    (fun _ h => False.elim ((by decide : (1 : ℤ) ≠ 2) h)) ht
  unfold UnitK
  rw [hu]
  simp [w,h₂]

/- The three proper truncations of a four-dimensional block and
the only proper truncation of a two-dimensional block. -/
private theorem singleGap {b : ℕ → ℤ} {p : PZ} {n d : ℕ} (hp : Mon p n) (hf : First b p d)
    (hn : UnitK b n) (hd : n+1 ≤ d) (h2 : L b (p^2) = 2) :
    V2 (K b (n+1)).det 1 := by
  let w := fun _ : Fin 1 => (2 : ℤ)
  have ht : (tailBits b p w).det = 1 := by
    rw [det_fin_one]
    change rowBit 2 (L b (xx^(0+0)*p^2)) = 1
    rw [Nat.zero_add, pow_zero, one_mul, h2]
    decide
  obtain ⟨u,hu,hv⟩ := step hp hf hn (by omega : n+1 ≤ d+1) w (fun _ => Or.inr rfl)
    (fun i _ => by omega) ht
  exact ⟨u, by simpa [w] using hu, hv⟩

private theorem twoGap {b : ℕ → ℤ} {p : PZ} {n : ℕ} (hp : Mon p n) (hf : First b p (n+3))
    (hn : UnitK b n) (h2 : L b (p^2) = 2) (h3 : L b (xx*p^2) = 2)
    (h4 : L b (xx^2*p^2) = 0) : V2 (K b (n+2)).det 2 := by
  let w := fun _ : Fin 2 => (2 : ℤ)
  have ht : (tailBits b p w).det = 1 := by
    rw [det_fin_two]
    change rowBit 2 (L b (xx^0*p^2)) * rowBit 2 (L b (xx^2*p^2)) -
      rowBit 2 (L b (xx^1*p^2)) * rowBit 2 (L b (xx^1*p^2)) = 1
    rw [pow_zero, one_mul, pow_one, h2, h3, h4]
    decide
  obtain ⟨u,hu,hv⟩ := step hp hf hn (by omega : n+2 ≤ n+3+1) w (fun _ => Or.inr rfl)
    (fun i _ => by omega) ht
  exact ⟨u, by simpa [w] using hu, hv⟩

private theorem threeGap {b : ℕ → ℤ} {p : PZ} {n : ℕ} (hp : Mon p n) (hf : First b p (n+3))
    (hn : UnitK b n) (h2 : L b (p^2) = 2) (h3 : L b (xx*p^2) = 2)
    (h4 : L b (xx^2*p^2) = 0) : V2 (K b (n+3)).det 1 := by
  let w (i : Fin 3) := if i.val = 0 then (2:ℤ) else 1
  have ht : (tailBits b p w).det = 1 := by
    have e := squareFirst hp hf 3 (by omega)
    rw [if_pos rfl, Mred] at e
    rw [det_fin_three]
    have a : tailBits b p w 0 0 = 1 := by
      change rowBit 2 (L b (xx^0*p^2)) = 1
      rw [pow_zero, one_mul, h2]
      decide
    have c : tailBits b p w 1 0 = 0 := by
      change rowBit 1 (L b (xx^1*p^2)) = 0
      rw [pow_one, h3]
      decide
    have f : rowBit 1 (L b (xx^2*p^2)) = 0 := by rw [h4]; decide
    have g : tailBits b p w 1 1 = 0 := f
    have k : tailBits b p w 2 0 = 0 := f
    have l : tailBits b p w 2 1 = 1 := e
    have m : tailBits b p w 1 2 = 1 := e
    simp only [a,c,g,k,l,m, zero_mul, mul_zero, mul_one, sub_zero, add_zero]
    decide
  obtain ⟨u,hu,hv⟩ := step hp hf hn (by omega : n+3 ≤ n+3+1) w
    (fun i => by unfold w; split_ifs <;> simp) (fun i hi => by unfold w at hi; split_ifs at hi <;> omega) ht
  exact ⟨u, by simpa [w, Fin.prod_univ_succ] using hu, hv⟩

private theorem units {b : ℕ → ℤ} (h : Law b) (i : ℕ) :
    UnitK b (8*i) ∧ UnitK b (8*i+1) ∧ UnitK b (8*i+5) ∧ UnitK b (8*i+6) := by
  have run (j : ℕ) (u : UnitK b (8*j)) :
      UnitK b (8*j+1) ∧ UnitK b (8*j+5) ∧ UnitK b (8*j+6) := by
    have a := whole (monR j) (firstR h j) u (r := 1) (by omega)
    have c := whole (monP j) (firstP h j) a (r := 4) (by omega)
    exact ⟨a,c,whole (monW j) (firstW h j) c (r := 1) (by omega)⟩
  have u : UnitK b (8*i) := by
    induction i with
    | zero => simp [UnitK, K]
    | succ j ih =>
      rw [show 8*(j+1) = 8*j+6+2 by omega]
      exact whole (monQ j) (firstQ h j) (run j ih).2.2 (by omega)
  exact ⟨u,run i u⟩

private theorem unitV {b : ℕ → ℤ} {n : ℕ} (h : UnitK b n) : V2 (K b n).det 0 :=
  ⟨_, by rw [pow_zero, one_mul], h⟩

/-- The excess is indexed by the original dimension, before removing two rows. -/
def excess (n : ℕ) : ℕ :=
  if n % 8 = 5 then 2 else if n % 8 = 1 ∨ n % 8 = 4 ∨ n % 8 = 6 then 1 else 0

private theorem valK {b : ℕ → ℤ} (h : Law b) (m : ℕ) : V2 (K b m).det (excess (m+2)) := by
  let i := m/8
  obtain ⟨u0,u1,u5,u6⟩ := units h i
  obtain ⟨p0,p1,p2⟩ := normP h i
  have e2 := singleGap (monP i) (firstP h i) u1 (by omega) p0
  have e3 := twoGap (monP i) (firstP h i) u1 p0 p1 p2
  have e4 := threeGap (monP i) (firstP h i) u1 p0 p1 p2
  have e7 := singleGap (monQ i) (firstQ h i) u6 (by omega) (normQ h i)
  rcases (show m = 8*i ∨ m = 8*i+1 ∨ m = 8*i+2 ∨ m = 8*i+3 ∨
    m = 8*i+4 ∨ m = 8*i+5 ∨ m = 8*i+6 ∨ m = 8*i+7 by unfold i; omega)
    with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
  · rw [show excess (m+2) = 0 by unfold excess; split_ifs <;> omega, h0]; exact unitV u0
  · rw [show excess (m+2) = 0 by unfold excess; split_ifs <;> omega, h1]; exact unitV u1
  · rw [show excess (m+2) = 1 by unfold excess; split_ifs <;> omega, h2]; exact e2
  · rw [show excess (m+2) = 2 by unfold excess; split_ifs <;> omega, h3]; exact e3
  · rw [show excess (m+2) = 1 by unfold excess; split_ifs <;> omega, h4]; exact e4
  · rw [show excess (m+2) = 0 by unfold excess; split_ifs <;> omega, h5]; exact unitV u5
  · rw [show excess (m+2) = 0 by unfold excess; split_ifs <;> omega, h6]; exact unitV u6
  · rw [show excess (m+2) = 1 by unfold excess; split_ifs <;> omega, h7]; exact e7

private theorem valPow (m : ℕ) : padicValInt 2 ((2 : ℤ)^m) = m := by
  rw [padicValInt, Int.natAbs_pow, show (2:ℤ).natAbs = 2 by decide, padicValNat.prime_pow]

private theorem valV {a : ℤ} {e : ℕ} (hv : V2 a e) : a ≠ 0 ∧ padicValInt 2 a = e := by
  obtain ⟨u,rfl,hu⟩ := hv
  have h : ¬ ((2 : ℕ) : ℤ) ∣ u := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hu]
    decide
  have ne : u ≠ 0 := fun he => h (by rw [he]; exact dvd_zero _)
  have h2 : (2:ℤ)^e ≠ 0 := by positivity
  exact ⟨mul_ne_zero h2 ne, by rw [padicValInt.mul h2 ne, valPow, padicValInt.eq_zero_of_not_dvd h, add_zero]⟩

/-- Han's Conjecture 2.10 for all polynomial lifts and all dimensions at least two. -/
theorem han_E1 (ρ : Polynomial ℤ) (hc : ρ.coeff 0 = 1)
    (hρ : ρ.map (Int.castRingHom (ZMod 8)) =
      1 - Polynomial.X + Polynomial.C 4 * Polynomial.X^2 -
        Polynomial.C 2 * Polynomial.X^4 - Polynomial.C 2 * Polynomial.X^5)
    (n : ℕ) (hn : 2 ≤ n) :
    H (PowerSeries.X * G ρ) n ≠ 0 ∧
      padicValInt 2 (H (PowerSeries.X * G ρ) n) = n-2 + excess n := by
  obtain ⟨b,hb,hh⟩ := normalize hc hρ
  obtain ⟨m,rfl⟩ : ∃ m, n = m+2 := ⟨n-2, by omega⟩
  obtain ⟨hne,hv⟩ := valV (valK hb m)
  rw [hh]
  change -((-2 : ℤ)^m * (K b m).det) ≠ 0 ∧ padicValInt 2 (-((-2 : ℤ)^m * (K b m).det)) = _
  have he : (-2 : ℤ)^m ≠ 0 := by positivity
  have v : padicValInt 2 ((-2 : ℤ)^m) = m := by
    rw [padicValInt, Int.natAbs_pow, show (-2:ℤ).natAbs = 2 by decide, padicValNat.prime_pow]
  refine ⟨neg_ne_zero.mpr (mul_ne_zero he hne), ?_⟩
  rw [show ∀ a : ℤ, padicValInt 2 (-a) = padicValInt 2 a by intro a; simp [padicValInt],
    padicValInt.mul he hne, v, hv, Nat.add_sub_cancel]

#print axioms han_E1
end HanE1
