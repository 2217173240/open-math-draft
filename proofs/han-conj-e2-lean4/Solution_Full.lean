import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.PiTopology
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic

/-!
# Han, Conjecture 2.11, slope two for the shifted binary Mahler product

The public results are `mahler_convergence` and `han_E2`. The proof proceeds through
a reciprocal Toeplitz congruence, an identity for polynomial moments modulo four,
and monic polynomials adapted to consecutive leading determinants. The symbol
`xx` denotes the moment variable t, distinct from the series variable X.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace HanE2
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

/- Coefficients of the reciprocal, starting at degree three. -/
private structure Law (b : ℕ → ℤ) : Prop where
  zero : (b 0 : ZMod 4) = 1
  one : (b 1 : ZMod 4) = 3
  even (k : ℕ) : (b (2*k+2) : ZMod 4) - b (2*k+1) + b (2*k) = 0
  odd (k : ℕ) : (b (2*k+3) : ZMod 4) - b (2*k+2) + b (2*k+1) = b k

private theorem divide_tail (r : ℕ → ℤ) (h0 : r 0 = 1)
    (h1 : 16 ∣ r 1 + 3)
    (he : ∀ k, 16 ∣ r (2*k+2) + 3*r (2*k+1) + 9*r (2*k) - r (k+1))
    (ho : ∀ k, 16 ∣ r (2*k+3) + 3*r (2*k+2) + 9*r (2*k+1)) :
    ∃ b : ℕ → ℤ, (∀ k, r (k+3) = 4*b k) ∧ Law b := by
  have h2 := he 0
  have h3 := ho 0
  have h4 := he 1
  norm_num at h2 h3 h4
  have hd (n : ℕ) : 4 ∣ r (n+3) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases h : n < 2
      · interval_cases n <;> norm_num <;> omega
      have a := ih (n-1) (by omega)
      have b := ih (n-2) (by omega)
      by_cases hn : 2 ∣ n
      · obtain ⟨k, rfl⟩ := hn
        have c := ho k
        rw [show 2*k-1+3 = 2*k+2 by omega] at a
        rw [show 2*k-2+3 = 2*k+1 by omega] at b
        omega
      · obtain ⟨k, hk⟩ : ∃ k, n = 2*k+1 := ⟨n/2, by omega⟩
        have c := he (k+1)
        have d := ih (k-1) (by omega)
        rw [show n-1+3 = 2*(k+1)+1 by omega] at a
        rw [show n-2+3 = 2*(k+1) by omega] at b
        rw [show k-1+3 = k+1+1 by omega] at d
        rw [show n+3 = 2*(k+1)+2 by omega]
        omega
  choose b hb using hd
  refine ⟨b, hb, ?_⟩
  have a := hb 0
  have c := hb 1
  norm_num at a c
  constructor
  · change (b 0 : ZMod 4) = ((1 : ℤ) : ZMod 4)
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
    norm_num
    omega
  · change (b 1 : ZMod 4) = ((3 : ℤ) : ZMod 4)
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
    norm_num
    omega
  · intro k
    have e := ho (k+1)
    rw [show 2*(k+1) = 2*k+2 by ring] at e
    change 16 ∣ r (2*k+2+3) + 3*r (2*k+1+3) + 9*r (2*k+3) at e
    rw [hb, hb, hb] at e
    rw [← Int.cast_sub, ← Int.cast_add, ZMod.intCast_zmod_eq_zero_iff_dvd]
    norm_num
    omega
  · intro k
    have e := he (k+2)
    rw [show 2*(k+2) = 2*k+4 by ring] at e
    change 16 ∣ r (2*k+3+3) + 3*r (2*k+2+3) + 9*r (2*k+1+3) - r (k+3) at e
    rw [hb, hb, hb, hb] at e
    rw [← Int.cast_sub, ← Int.cast_add, ZMod.intCast_eq_intCast_iff_dvd_sub]
    norm_num
    omega

/-- The reciprocal relation modulo 16 gives the normalized moments modulo 4.
There is no degree restriction when mapping the polynomial to the residue ring. -/
private theorem normalize {ρ : Polynomial ℤ} (hc : ρ.coeff 0 = 1)
    (hρ : ρ.map (Int.castRingHom (ZMod 16)) =
      1 + Polynomial.C 3 * Polynomial.X + Polynomial.C 9 * Polynomial.X^2) :
    ∃ b : ℕ → ℤ, Law b ∧ ∀ n, H (X * G ρ) (n+2) =
      -((-4 : ℤ)^n * (Matrix.of fun i j : Fin n => b (i.val+j.val)).det) := by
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
  let B := PowerSeries.map (Int.castRingHom (ZMod 16)) R
  have eq16 : B + C 3 * (X * B) + C 9 * (X^2 * B) = expand 2 (by decide) B := by
    have e := congrArg (PowerSeries.map (Int.castRingHom (ZMod 16))) eq
    rw [map_mul, ← Polynomial.polynomial_map_coe, hρ, map_expand] at e
    simpa only [Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_C, Polynomial.coe_mul,
      Polynomial.coe_X, Polynomial.coe_pow, add_mul, one_mul, mul_assoc] using e
  let r (i : ℕ) := coeff i R
  have h0 : r 0 = 1 := by simpa only [r, coeff_zero_eq_constantCoeff]
  have rb (i) : coeff i B = (r i : ZMod 16) := rfl
  have h1 : 16 ∣ r 1 + 3 := by
    have e := congrArg (coeff 1) eq16
    rw [map_add, map_add, coeff_C_mul, coeff_C_mul, coeff_succ_X_mul,
      coeff_X_pow_mul', if_neg (by decide), coeff_expand_of_not_dvd _ _ _ (by decide),
      rb, rb, h0] at e
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 16).mp
    simpa using e
  have he (k) : 16 ∣ r (2*k+2) + 3*r (2*k+1) + 9*r (2*k) - r (k+1) := by
    have e := congrArg (coeff (2*k+2)) eq16
    rw [map_add, map_add, coeff_C_mul, coeff_C_mul, coeff_succ_X_mul, coeff_X_pow_mul,
      show 2*k+2 = 2*(k+1) by ring, coeff_expand_mul] at e
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 16).mp
    simpa only [rb, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat, mul_add, mul_one,
      sub_eq_zero] using e
  have ho (k) : 16 ∣ r (2*k+3) + 3*r (2*k+2) + 9*r (2*k+1) := by
    have e := congrArg (coeff (2*k+3)) eq16
    rw [map_add, map_add, coeff_C_mul, coeff_C_mul, coeff_succ_X_mul, coeff_X_pow_mul B 2 (2*k+1),
      coeff_expand_of_not_dvd _ _ _ (by omega)] at e
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 16).mp
    simpa only [rb, Int.cast_add, Int.cast_mul, Int.cast_ofNat] using e
  obtain ⟨b, hb, hl⟩ := divide_tail r h0 h1 he ho
  refine ⟨b, hl, fun n => ?_⟩
  rw [graft R _ hr hr0]
  have e : (Matrix.of fun i j : Fin n => -coeff (i.val+j.val+3) R) =
      (-4 : ℤ) • (Matrix.of fun i j : Fin n => b (i.val+j.val)) := by
    ext i j
    simp only [of_apply, Matrix.smul_apply, smul_eq_mul, neg_mul]
    exact congrArg Neg.neg (hb _)
  rw [e, Matrix.det_smul, Fintype.card_fin]

/- Moment calculations in the polynomial variable xx. -/
local notation "PZ" => Polynomial ℤ
local notation "xx" => (Polynomial.X : PZ)
private def L (b : ℕ → ℤ) : PZ →ₗ[ℤ] ZMod 4 :=
  Polynomial.lsum (fun k => LinearMap.toSpanSingleton ℤ (ZMod 4) (b k : ZMod 4))
private def red : ZMod 4 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 4) _
private def M (b : ℕ → ℤ) : PZ →ₗ[ℤ] ZMod 2 :=
  red.toAddMonoidHom.toIntLinearMap.comp (L b)
private def q : PZ := xx^2 - xx + 1
private def T : PZ := xx^2 * q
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
/-- Multiplying by q selects the odd powers of t and halves their indices. -/
private theorem discr {b : ℕ → ℤ} (h : Law b) (p : PZ) :
    L b (q * F p) = 0 ∧ L b (q * xx * F p) = L b p := by
  induction p using Polynomial.induction_on' with
  | add a c ha hc =>
    simp only [map_add, mul_add, ha.1, ha.2, hc.1, hc.2, add_zero, and_self]
  | monomial n a =>
    have e : L b (q * F (xx^n)) = 0 := by
      rw [map_pow, FX, ← pow_mul, show q * xx^(2*n) =
        xx^(2*n+2) - xx^(2*n+1) + xx^(2*n) by unfold q; ring]
      simpa only [map_add, map_sub, Lpow] using h.even n
    have o : L b (q * xx * F (xx^n)) = L b (xx^n) := by
      rw [map_pow, FX, ← pow_mul, show q * xx * xx^(2*n) =
        xx^(2*n+3) - xx^(2*n+2) + xx^(2*n+1) by unfold q; ring]
      simpa only [map_add, map_sub, Lpow] using h.odd n
    rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.smul_eq_C_mul]
    simp only [map_zsmul, mul_smul_comm, e, o, smul_zero, and_self]

private theorem evenF {b : ℕ → ℤ} (h : Law b) (k : ℕ) (p : PZ) :
    L b (q * xx^(2*k) * F p) = 0 := by
  simpa only [map_mul, map_pow, FX, ← pow_mul, ← mul_assoc] using (discr h (xx^k*p)).1

private theorem oddF {b : ℕ → ℤ} (h : Law b) (k : ℕ) (p : PZ) :
    L b (q * xx^(2*k+1) * F p) = L b (xx^k * p) := by
  have e := (discr h (xx^k*p)).2
  rw [map_mul F, map_pow F, FX, ← pow_mul] at e
  rw [← e]
  congr 1
  ring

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

private theorem evenM {b : ℕ → ℤ} (h : Law b) (k : ℕ) (p : PZ) :
    M b (q * xx^(2*k) * p^2) = 0 := by
  rw [sqM, Mred, evenF h, map_zero]
private theorem oddM {b : ℕ → ℤ} (h : Law b) (k : ℕ) (p : PZ) :
    M b (q * xx^(2*k+1) * p^2) = M b (xx^k * p) := by
  rw [sqM, Mred, oddF h, Mred]

private theorem Mbase {b : ℕ → ℤ} (h : Law b) :
    M b 1 = 1 ∧ M b xx = 1 ∧ M b (xx^2) = 0 ∧ M b (xx^3) = 0 ∧
    M b (xx^4) = 0 ∧ L b (xx^4) = 2 := by
  have e := h.even 0
  have o := h.odd 0
  have d := h.even 1
  norm_num only [Nat.reduceMul, Nat.reduceAdd, h.zero, h.one] at e o d
  have he : ∀ x y z : ZMod 4, x - 3 + 1 = 0 → y - x + 3 = 1 → z - y + x = 0 →
      x = 2 ∧ y = 0 ∧ z = 2 := by decide
  obtain ⟨u,v,w⟩ := he _ _ _ e o d
  have l0 : L b 1 = 1 := by simpa using (Lpow b 0).trans h.zero
  have l1 : L b xx = 3 := by simpa using (Lpow b 1).trans h.one
  simp only [Mred, l0, l1, Lpow, u, v, w]
  decide

private theorem mOdd (b : ℕ → ℤ) (k : ℕ) (p : PZ) :
    M b (xx^k * T * p^2) = M b (q * xx^(k+2) * p^2) := by
  congr 1
  unfold T
  ring

private theorem mEven (b : ℕ → ℤ) (k : ℕ) (p : PZ) :
    M b (xx^k * T^2 * p^2) =
      M b (q * xx^(k+6) * p^2) - M b (q * xx^(k+5) * p^2) + M b (q * xx^(k+4) * p^2) := by
  rw [← map_sub, ← map_add]
  congr 1
  unfold T q
  ring

private theorem vanish {b : ℕ → ℤ} (h : Law b) (k : ℕ) :
    M b (xx^2*T^k) = 0 ∧ M b (xx^3*T^k) = 0 ∧ M b (xx^4*T^k) = 0 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hz : k = 0
    · simp only [hz, pow_zero, mul_one]
      exact ⟨(Mbase h).2.2.1, (Mbase h).2.2.2.1, (Mbase h).2.2.2.2.1⟩
    rcases (show (∃ i, k = 2*i+1) ∨ ∃ i, k = 2*i+2 by
      by_cases hk : 2 ∣ k
      · exact Or.inr ⟨k/2-1, by omega⟩
      · exact Or.inl ⟨k/2, by omega⟩) with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · obtain ⟨a,_,_⟩ := ih i (by omega)
      rw [show T^(2*i+1) = T*(T^i)^2 by rw [pow_succ', pow_mul', sq]]
      simp only [← mul_assoc, mOdd b, evenM h 2, oddM h 2, evenM h 3, a, and_self]
    · obtain ⟨_,c,d⟩ := ih i (by omega)
      rw [show T^(2*i+2) = T^2*(T^i)^2 by rw [add_comm, pow_add, pow_mul']]
      simp only [← mul_assoc, mEven b, evenM h 3, evenM h 4, evenM h 5, oddM h 3, oddM h 4,
        c, d, sub_zero, add_zero, and_self]

private theorem M0T {b : ℕ → ℤ} (h : Law b) (k : ℕ) : M b (T * T^k) = 0 := by
  rw [show T * T^k = xx^4*T^k - xx^3*T^k + xx^2*T^k by unfold T q; ring]
  obtain ⟨a,c,d⟩ := vanish h k
  rw [map_add, map_sub, a, c, d, sub_zero, add_zero]

private theorem M5 {b : ℕ → ℤ} (h : Law b) (k : ℕ) :
    M b (xx^5*T^k) = M b (xx*T^(k+1)) ∧ M b (xx^6*T^k) = M b (xx^5*T^k) ∧
    M b (xx^8*T^k) = M b (xx^6*T^k) := by
  obtain ⟨_,c,d⟩ := vanish h k
  obtain ⟨a',c',d'⟩ := vanish h (k+1)
  have ee (j) : M b (xx^j*T^(k+1)) =
      M b (xx^(j+4)*T^k) - M b (xx^(j+3)*T^k) + M b (xx^(j+2)*T^k) := by
    rw [← map_sub, ← map_add, pow_succ']
    congr 1
    unfold T q
    ring
  have e1 := ee 1
  have e2 := ee 2
  have e3 := ee 3
  have e4 := ee 4
  norm_num only [Nat.reduceAdd, pow_one] at e1 e2 e3 e4
  rw [c, d, sub_zero, add_zero] at e1
  rw [a', d, add_zero] at e2
  have h6 := sub_eq_zero.mp e2.symm
  rw [c', h6, sub_add_cancel] at e3
  rw [d', ← e3, sub_zero] at e4
  exact ⟨e1.symm, h6, (show ∀ x y : ZMod 2, 0 = x+y → x=y by decide) _ _ e4⟩

private theorem Codd {b : ℕ → ℤ} (h : Law b) (i : ℕ) :
    M b (xx*T^(2*i+1)) = M b (xx*T^i) := by
  rw [show xx*T^(2*i+1) = q*xx^(2*1+1)*(T^i)^2 by
    rw [pow_succ', pow_mul']; unfold T; ring, oddM h, pow_one]

private theorem Ceven {b : ℕ → ℤ} (h : Law b) (i : ℕ) :
    M b (xx*T^(2*i+2)) = 0 := by
  obtain ⟨a,c,_⟩ := vanish h i
  rw [show xx*T^(2*i+2) = xx^1*T^2*(T^i)^2 by rw [add_comm, pow_add, pow_mul']; ring,
      mEven b 1]
  simp only [evenM h 3, oddM h 2, oddM h 3, c, a, sub_zero, add_zero]

/- Keeping the error in the squaring substitution to first order. -/
private def W : PZ := -xx^7 + 2*xx^6 - xx^5
private theorem liftT (k : ℕ) :
    ∃ u : PZ, (T^k)^2 = F (T^k) + 2*(W * ((k : PZ) * F (T^(k-1)))) + 4*u := by
  have ht : T^2 = F T + 2*W := by
    unfold T q W
    simp only [map_mul, map_sub, map_add, map_one, map_pow, FX]
    ring
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨u,hu⟩ := ih
    refine ⟨u*(F T + 2*W) + W^2 * ((k : PZ) * F (T^(k-1))), ?_⟩
    have e : (k : PZ) * F (T^(k-1)) * F T = (k : PZ) * F (T^k) := by
      cases k with
      | zero => simp
      | succ k => simp [pow_succ, mul_assoc]
    rw [pow_succ T k, mul_pow, hu, ht, map_mul F, Nat.cast_succ, Nat.add_sub_cancel]
    linear_combination 2*W * e

/-- The correction W in T² = F(T) + 2W has zero contribution in both branches. -/
private theorem vanishW {b : ℕ → ℤ} (h : Law b) (i : ℕ) :
    M b (xx^4*T*W*F (T^i)) = 0 ∧ M b (xx^4*T^2*W*F (T^i)) = 0 := by
  obtain ⟨_,h6,h8⟩ := M5 h i
  have e (n : ℕ) : M b (q*xx^(2*n)*F (T^i)) = 0 := by
    rw [Mred, evenF h, map_zero]
  have o (n : ℕ) : M b (q*xx^(2*n+1)*F (T^i)) = M b (xx^n*T^i) := by
    rw [Mred, oddF h, Mred]
  constructor
  · rw [show xx^4*T*W*F (T^i) = -(q*xx^13*F (T^i)) + 2*(q*xx^12*F (T^i)) -
        q*xx^11*F (T^i) by unfold T W; ring, map_sub, map_add, map_neg, mul2M, add_zero]
    rw [o 6, o 5, h6]
    exact (show ∀ x : ZMod 2, -x-x = 0 by decide) _
  · rw [show xx^4*T^2*W*F (T^i) = -(q*xx^17*F (T^i)) + 3*(q*xx^16*F (T^i)) -
        4*(q*xx^15*F (T^i)) + 3*(q*xx^14*F (T^i)) - q*xx^13*F (T^i) by
          unfold T W q; ring]
    have three (a : PZ) : M b (3*a) = M b a := by
      rw [show 3*a = 2*a+a by ring, map_add, mul2M, zero_add]
    have four (a : PZ) : M b (4*a) = 0 := by rw [show 4*a = 2*(2*a) by ring, mul2M]
    simp only [map_sub, map_add, map_neg, three, four, o 8, e 8, e 7, o 6, h8, sub_zero, add_zero]
    exact (show ∀ x : ZMod 2, -x-x = 0 by decide) _

private theorem liftEval {b : ℕ → ℤ} (i : ℕ) (a : PZ)
    (ha : M b (a*W*F (T^(i-1))) = 0) :
    L b (a*(T^i)^2) = L b (a*F (T^i)) := by
  obtain ⟨u,hu⟩ := liftT i
  rw [hu, show a * (F (T^i) + 2*(W * ((i : PZ)*F (T^(i-1)))) + 4*u) =
      a*F (T^i) + 2*((i : PZ)*(a*W*F (T^(i-1)))) + 4*(a*u) by ring,
      map_add, map_add, mul4L, add_zero, mul2L]
  rw [dbl0 (by rw [← nsmul_eq_mul, map_nsmul, ha, smul_zero]), add_zero]

/-- The lifting identity. The left side is even, so the right side only uses
the parity of the moment of t times the next power of T. -/
private theorem fourth {b : ℕ → ℤ} (h : Law b) (k : ℕ) :
    L b (xx^4*T^k) = 2 * L b (xx*T^(k+1)) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hz : k = 0
    · have e : L b xx = 3 := by simpa using (Lpow b 1).trans h.one
      rw [hz, pow_zero, mul_one, (Mbase h).2.2.2.2.2, dbl (Codd h 0), pow_zero, mul_one, e]
      decide
    rcases (show (∃ i, k = 2*i+1) ∨ ∃ i, k = 2*i+2 by
      by_cases hk : 2 ∣ k
      · exact Or.inr ⟨k/2-1, by omega⟩
      · exact Or.inl ⟨k/2, by omega⟩) with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · rw [dbl0 (Ceven h i), show xx^4*T^(2*i+1) = xx^4*T*(T^i)^2 by
        rw [pow_succ' T, pow_mul']; ring, liftEval i _ (vanishW h (i-1)).1,
        show xx^4*T = q*xx^(2*3) by unfold T; ring, evenF h]
    · rw [show 2*i+2+1 = 2*(i+1)+1 by omega, dbl (Codd h (i+1))]
      rw [show xx^4*T^(2*i+2) = xx^4*T^2*(T^i)^2 by rw [add_comm, pow_add, pow_mul']; ring,
        liftEval i _ (vanishW h (i-1)).2,
        show xx^4*T^2*F (T^i) = q*xx^10*F (T^i) - q*xx^9*F (T^i) + q*xx^8*F (T^i) by
          unfold T q; ring, map_add, map_sub, evenF h 5, oddF h 4, evenF h 4,
        zero_sub, add_zero, ih i (by omega)]
      exact (show ∀ x : ZMod 4, -(2*x) = 2*x by decide) _

/- The monic continuants S (i+1) have degree 4i. -/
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

private theorem onS (A : PZ → Prop) (az : A 0)
    (aa : ∀ p r, A p → A r → A (p+r)) (ap : ∀ k : ℕ, A (T^k)) (i : ℕ) : A (S i) := by
  suffices ∀ k : ℕ, A (T^k*S i) by simpa using this 0
  induction i using Nat.twoStepInduction with
  | zero => intro k; simpa [S] using az
  | one => simpa [S] using ap
  | more i hi hj =>
    intro k
    rw [S, mul_add, ← mul_assoc, ← pow_succ]
    exact aa _ _ (hj (k+1)) (hi k)

private theorem onSS (A : PZ → Prop) (az : A 0)
    (aa : ∀ p r, A p → A r → A (p+r)) (ap : ∀ k : ℕ, A (T^k))
    (i j : ℕ) : A (S i*S j) := by
  apply onS (fun p => A (p*S j)) (by simpa using az)
    (fun p r ha hb => by simpa only [add_mul] using aa _ _ ha hb) _ i
  intro k
  apply onS (fun p => A (T^k*p)) (by simpa using az)
    (fun p r ha hb => by simpa only [mul_add] using aa _ _ ha hb) _ j
  intro l
  simpa only [pow_add] using ap (k+l)

private theorem Szero {b : ℕ → ℤ} (h : Law b) (i : ℕ) :
    M b (T*S i) = 0 ∧ M b (xx^2*S i) = 0 ∧ M b (xx^3*S i) = 0 := by
  refine onS (fun p => M b (T*p) = 0 ∧ M b (xx^2*p) = 0 ∧ M b (xx^3*p) = 0)
    (by simp) ?_ (fun k => ⟨M0T h k, (vanish h k).1, (vanish h k).2.1⟩) i
  rintro p r ⟨a,c,d⟩ ⟨e,f,g⟩
  simp only [mul_add, map_add, a,c,d,e,f,g, zero_add, and_self]

private theorem Ssum {b : ℕ → ℤ} (h : Law b) (i : ℕ) :
    M b (S (i+1)) + M b (S i) = 1 := by
  induction i with
  | zero => simp [S, (Mbase h).1]
  | succ i ih =>
    rw [Snext i, map_add, (Szero h (i+1)).1, zero_add, add_comm, ih]

private theorem Ssq {b : ℕ → ℤ} (h : Law b) (i : ℕ) :
    M b (xx*S i^2) = M b (S i) := by
  refine onS (fun p => M b (xx*p^2) = M b p) (by simp) ?_ ?_ i
  · intro a c ha hc
    rw [show xx*(a+c)^2 = xx*a^2 + xx*c^2 + 2*(xx*a*c) by ring,
      map_add, map_add, map_add, mul2M, add_zero, ha,hc]
  intro k
  cases k with
  | zero => simp [Mbase h]
  | succ k =>
    rw [← pow_mul', show 2*(k+1) = 2*k+2 by ring, Ceven h, pow_succ' T, M0T h]

private theorem mulTSq {b : ℕ → ℤ} (h : Law b) (p : PZ) :
    M b (xx*T*p^2) = M b (xx*p) := by
  rw [show xx*T = q*xx^(2*1+1) by unfold T; ring, oddM h, pow_one]

private theorem Sone {b : ℕ → ℤ} (h : Law b) (i : ℕ) :
    M b (xx*S (i+1)) = 1 := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rcases (show (∃ k, i = 2*k) ∨ ∃ k, i = 2*k+1 by
      by_cases hi : 2 ∣ i
      · exact Or.inl hi
      · exact Or.inr ⟨i/2, by omega⟩) with ⟨k,rfl⟩ | ⟨k,rfl⟩
    · rw [(doubling k).1, mul_add, map_add, Ssq h, Ssq h, Ssum h]
    · rw [(doubling k).2, mul_add, ← mul_assoc, mul_left_comm xx 2, map_add, mul2M, add_zero,
        mulTSq h, ih k (by omega)]

/-- The norm of the gap polynomial is precisely 2 modulo 4. -/
private theorem normS {b : ℕ → ℤ} (h : Law b) (i : ℕ) :
    L b ((xx^2*S (i+1))^2) = 2 := by
  have he : L b (xx^4 * (S (i+1)*S (i+1))) =
      2 * L b (xx*T*(S (i+1)*S (i+1))) := by
    refine onSS (fun p => L b (xx^4*p) = 2*L b (xx*T*p)) (by simp) ?_ ?_ _ _
    · intro p r hp hr
      rw [mul_add, mul_add, map_add, map_add, hp, hr, mul_add]
    · intro k
      simpa only [pow_succ' T k, ← mul_assoc] using fourth h k
  rw [← sq, dbl (mulTSq h _)] at he
  rw [show (xx^2*S (i+1))^2 = xx^4*S (i+1)^2 by ring, he]
  exact (show ∀ a : ZMod 4, red a = 1 → 2*a = 2 by decide) _ (Sone h i)

private def Rv (i : ℕ) := S (i+1)+(1+xx)*S i
private def Sv (i : ℕ) := (1+xx)*S (i+1)+S i
private def Uv (i : ℕ) := xx^2*S (i+1)
private def Vv (i : ℕ) := xx^3*S (i+1)

private theorem initial {b : ℕ → ℤ} (h : Law b) (i : ℕ) :
    M b (Rv i) = (if i = 0 then 1 else 0) ∧ M b (Sv i) = 0 ∧
    M b (Uv i) = 0 ∧ M b (Vv i) = 0 := by
  refine ⟨?_,?_, (Szero h (i+1)).2.1, (Szero h (i+1)).2.2⟩
  · cases i with
    | zero => simp [Rv, S, (Mbase h).1]
    | succ i =>
      rw [Rv, add_mul, one_mul, map_add, map_add, ← add_assoc, Ssum h, Sone h, if_neg (by omega)]
      decide
  · rw [Sv, add_mul, one_mul, map_add, map_add, Sone h, add_right_comm, Ssum h]
    decide

private def First (b : ℕ → ℤ) (p : PZ) (d k : ℕ) :=
  k ≤ d → M b (xx^k*p) = if k = d then 1 else 0

private theorem before {b : ℕ → ℤ} {p : PZ} {d k : ℕ} (h : First b p d k) (hk : k < d) :
    M b (xx^k*p) = 0 := by rw [h hk.le, if_neg hk.ne]

/-- The first nonzero moments in a block of four occur in order 0, 1, 3, 2
relative to the start of the block. Use induction on the test exponent k. -/
private theorem lead {b : ℕ → ℤ} (h : Law b) (k i : ℕ) :
    First b (Rv i) (4*i) k ∧ First b (Sv i) (4*i+1) k ∧
    First b (Uv i) (4*i+3) k ∧ First b (Vv i) (4*i+2) k := by
  induction k generalizing i with
  | zero =>
    obtain ⟨a,c,d,e⟩ := initial h i
    simp [First, a,c,d,e]
  | succ k ih =>
    obtain ⟨a,c,d,e⟩ := ih i
    refine ⟨?_,?_,?_,?_⟩
    · intro hk
      cases i with
      | zero => omega
      | succ i =>
        have f : xx^(k+1)*Rv (i+1) = xx^k*Sv (i+1) - xx^k*Rv (i+1) +
            xx^k*Uv i + 2*(xx^k*xx*S (i+1)) := by unfold Rv Sv Uv; ring
        rw [f, map_add, map_add, map_sub, mul2M, before c (by omega), before a (by omega),
          (ih i).2.2.1 (by omega), sub_zero, zero_add, add_zero]
        split_ifs <;> first | rfl | omega
    · intro hk
      have f : xx^(k+1)*Sv i = xx^k*Sv i - xx^k*Rv i + xx^k*Uv i +
          2*(xx^k*xx*S i) := by unfold Rv Sv Uv; ring
      rw [f, map_add, map_add, map_sub, mul2M, before c (by omega), a (by omega),
        before d (by omega), zero_sub, add_zero, add_zero]
      split_ifs <;> first | omega | decide
    · intro hk
      rw [show xx^(k+1)*Uv i = xx^k*Vv i by unfold Uv Vv; ring, e (by omega)]
      split_ifs <;> first | rfl | omega
    · intro hk
      have f : xx^(k+1)*Vv i = xx^k*Rv (i+1) - xx^k*Sv i + xx^k*Vv i -
          xx^k*Uv i := by
        unfold Rv Sv Uv Vv
        rw [Snext i]
        unfold T q
        ring
      rw [f, map_sub, map_add, map_sub, before (ih (i+1)).1 (by omega), c (by omega),
        before e (by omega), before d (by omega), zero_sub, add_zero, sub_zero]
      split_ifs <;> first | omega | decide

private def Mon (p : PZ) (d : ℕ) := p.Monic ∧ p.natDegree = d

private theorem monAdd {p r : PZ} {d : ℕ} (hp : Mon p d) (hr : r.natDegree < d) :
    Mon (p+r) d := by
  rw [← hp.2] at hr ⊢
  exact ⟨hp.1.add_of_left (Polynomial.degree_lt_degree hr),
    Polynomial.natDegree_add_eq_left_of_natDegree_lt hr⟩

private theorem monMul {p r : PZ} {d e : ℕ} (hp : Mon p d) (hr : Mon r e) :
    Mon (p*r) (d+e) :=
  ⟨hp.1.mul hr.1, by rw [Polynomial.natDegree_mul hp.1.ne_zero hr.1.ne_zero, hp.2, hr.2]⟩

private theorem monT : Mon T 4 := by
  have h1 : Mon (xx^2) 2 := ⟨Polynomial.monic_X_pow _, Polynomial.natDegree_X_pow 2⟩
  have h2 : Mon q 2 := by
    rw [q, sub_eq_add_neg]
    exact monAdd (monAdd h1 (by simp)) (by simp)
  exact monMul h1 h2

private theorem monS (i : ℕ) : Mon (S (i+1)) (4*i) := by
  induction i using Nat.twoStepInduction with
  | zero => simp [Mon, S]
  | one => simpa [S] using monT
  | more i hi hj =>
    rw [Snext (i+1), show 4*(i+2) = 4+4*(i+1) by omega]
    exact monAdd (monMul monT hj) (by rw [hi.2]; omega)

private theorem mons (i : ℕ) : Mon (Rv i) (4*i) ∧ Mon (Sv i) (4*i+1) ∧ Mon (Uv i) (4*i+2) := by
  have he : Mon (1+xx) 1 := by
    rw [add_comm]
    exact monAdd ⟨Polynomial.monic_X, Polynomial.natDegree_X⟩ (by simp)
  have le : (S i).natDegree ≤ 4*i := by
    cases i with
    | zero => simp [S]
    | succ i => rw [(monS i).2]; omega
  refine ⟨?_,?_,?_⟩
  · cases i with
    | zero => simp [Mon, Rv, S]
    | succ i =>
      exact monAdd (monS (i+1)) (by rw [(monMul he (monS i)).2]; omega)
  · rw [add_comm (4*i)]
    exact monAdd (monMul he (monS i)) (by omega)
  · rw [add_comm (4*i)]
    exact monMul ⟨Polynomial.monic_X_pow 2, Polynomial.natDegree_X_pow 2⟩ (monS i)

/- A finite change of monic basis and two determinant expansions. -/
private def K (b : ℕ → ℤ) (n : ℕ) := Matrix.of fun i j : Fin n => b (i.val + j.val)
private def D (b : ℕ → ℤ) (n : ℕ) := ((K b n).det : ZMod 4)

private theorem expL (b : ℕ → ℤ) (a p : PZ) {n : ℕ} (ha : a.natDegree < n) :
    (∑ k : Fin n, (a.coeff k.val : ZMod 4) * L b (xx^k.val*p)) = L b (a*p) := by
  rw [Fin.sum_univ_eq_sum_range (fun k => (a.coeff k : ZMod 4) * L b (xx^k*p))]
  conv_rhs => rw [a.as_sum_range_C_mul_X_pow' ha, sum_mul, map_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_assoc, ← Polynomial.smul_eq_C_mul, map_zsmul, zsmul_eq_mul]

private def Gram (b : ℕ → ℤ) {n : ℕ} (a : Fin n → PZ) :=
  Matrix.of fun i j => L b (a i * a j)

private theorem gramDet (b : ℕ → ℤ) {n : ℕ} (a : Fin n → PZ) (ha : ∀ i, Mon (a i) i.val) :
    (Gram b a).det = D b n := by
  let A := Matrix.of fun i j : Fin n => ((a i).coeff j.val : ZMod 4)
  let B := (Int.castRingHom (ZMod 4)).mapMatrix (K b n)
  have da : A.det = 1 := by
    rw [det_of_isLowerTriangular A (by
      intro i j hij
      have hij' : i.val < j.val := hij
      simp only [A, of_apply, Polynomial.coeff_eq_zero_of_natDegree_lt
        (show (a i).natDegree < j.val by rw [(ha i).2]; exact hij'), Int.cast_zero])]
    refine prod_eq_one fun i _ => ?_
    change ((a i).coeff i.val : ZMod 4) = 1
    have he : (a i).coeff i.val = 1 := by rw [← (ha i).2]; exact (ha i).1
    rw [he, Int.cast_one]
  have deg (i : Fin n) : (a i).natDegree < n := by rw [(ha i).2]; exact i.isLt
  have ba (i j : Fin n) : (B * Aᵀ) i j = L b (xx^i.val * a j) := by
    rw [Matrix.mul_apply, mul_comm (xx^i.val), ← expL b _ _ (deg j)]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_comm, mul_comm (xx^k.val), ← pow_add, Lpow]
    rfl
  have eq : Gram b a = A * (B * Aᵀ) := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [ba]
    exact (expL b _ _ (deg i)).symm
  rw [eq, det_mul, det_mul, det_transpose, da, mul_one, one_mul]
  exact ((Int.castRingHom (ZMod 4)).map_det (K b n)).symm

private def put (p : PZ) (d n : ℕ) (i : Fin n) := if i.val = d then p else xx^i.val
private theorem putMon {p : PZ} {d : ℕ} (hp : Mon p d) (n : ℕ) (i : Fin n) :
    Mon (put p d n i) i.val := by
  unfold put
  split_ifs with e
  · rw [e]; exact hp
  exact ⟨Polynomial.monic_X_pow _, Polynomial.natDegree_X_pow _⟩

private theorem lowerDet {n : ℕ} (b : ℕ → ℤ) {N : ℕ} (p : PZ)
    (u v : Fin n → Fin N) (hu : ∀ i, (u i).val = i.val) (hv : ∀ i, (v i).val = i.val) :
    ((Gram b (put p n N)).submatrix u v).det = D b n := by
  rw [← gramDet b (fun i : Fin n => xx^i.val)
    (fun i => ⟨Polynomial.monic_X_pow _, Polynomial.natDegree_X_pow _⟩)]
  congr 1
  ext i j
  simp only [submatrix_apply, Gram, of_apply, put, hu, hv, if_neg i.isLt.ne, if_neg j.isLt.ne]

/-- Off-diagonal terms using both the last row and the last column vanish
modulo four because both supply even factors. -/
private theorem lastDet {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) (ZMod 4))
    (hr : ∀ j, j ≠ Fin.last n → red (A (Fin.last n) j) = 0)
    (hc : ∀ i, i ≠ Fin.last n → red (A i (Fin.last n)) = 0) :
    A.det = A (Fin.last n) (Fin.last n) * (A.submatrix Fin.castSucc Fin.castSucc).det := by
  rw [det_succ_row A (Fin.last n), sum_eq_single (Fin.last n)]
  · rw [Fin.succAbove_last, ← two_mul, pow_mul, neg_sq, one_pow, one_pow, one_mul]
  · intro j _ hj
    have e : red (A.submatrix (Fin.last n).succAbove j.succAbove).det = 0 := by
      cases n with
      | zero => exact (hj (by ext; simp)).elim
      | succ n =>
        rw [RingHom.map_det]
        apply det_eq_zero_of_column_eq_zero (Fin.last n)
        intro i
        change red (A ((Fin.last (n+1)).succAbove i) (j.succAbove (Fin.last n))) = 0
        rw [Fin.succAbove_last, Fin.succAbove_ne_last_last hj]
        exact hc _ (Fin.castSucc_ne_last _)
    have hz : ∀ a c : ZMod 4, red a = 0 → red c = 0 → a*c = 0 := by decide
    rw [mul_assoc, hz _ _ (hr _ hj) e, mul_zero]
  · simp

private theorem stepDet {b : ℕ → ℤ} {p : PZ} {n : ℕ} (hp : Mon p n)
    (hv : ∀ k, k < n → M b (xx^k*p) = 0) :
    D b (n+1) = L b (p^2) * D b n := by
  rw [← gramDet b _ (putMon hp (n+1))]
  let A := Gram b (put p n (n+1))
  have hc (j : Fin (n+1)) (hj : j ≠ Fin.last n) : red (A j (Fin.last n)) = 0 := by
    have hlt : j.val < n := Fin.lt_last_iff_ne_last.mpr hj
    simpa only [A, Gram, of_apply, put, Fin.val_last, ↓reduceIte, if_neg hlt.ne, Mred]
      using hv _ hlt
  have hr (j : Fin (n+1)) (hj : j ≠ Fin.last n) : red (A (Fin.last n) j) = 0 := by
    have he : A (Fin.last n) j = A j (Fin.last n) := congrArg (L b) (mul_comm _ _)
    rw [he, hc j hj]
  rw [lastDet A hr hc]
  unfold A
  rw [lowerDet (n := n) b p Fin.castSucc Fin.castSucc (fun _ => rfl) (fun _ => rfl)]
  simp [Gram, put, sq]

private theorem stepUnit {b : ℕ → ℤ} {p : PZ} {n : ℕ} (hp : Mon p n)
    (hf : ∀ k, First b p n k) : red (D b (n+1)) = red (D b n) := by
  rw [stepDet hp (fun k hk => before (hf k) hk), map_mul]
  suffices red (L b (p^2)) = 1 by rw [this, one_mul]
  rw [sq, ← expL b p p (show p.natDegree < n+1 by rw [hp.2]; omega), map_sum,
    sum_eq_single (Fin.last n)]
  · have he : p.coeff n = 1 := by rw [← hp.2]; exact hp.1
    rw [map_mul, Fin.val_last, he, Int.cast_one, map_one, one_mul]
    exact hf n le_rfl |>.trans (if_pos rfl)
  · intro k _ hk
    have hlt : k.val < n := Fin.lt_last_iff_ne_last.mpr hk
    rw [map_mul, ← Mred, before (hf _) hlt, mul_zero]
  · simp

private theorem pairDet {n : ℕ} (A : Matrix (Fin (n+2)) (Fin (n+2)) (ZMod 4))
    (hr : ∀ j, red (A (Fin.last n).castSucc j) = if j = Fin.last (n+1) then 1 else 0)
    (hc : ∀ i, red (A i (Fin.last n).castSucc) = if i = Fin.last (n+1) then 1 else 0) :
    red A.det = red (A.submatrix (fun i : Fin n => i.castSucc.castSucc)
      (fun i : Fin n => i.castSucc.castSucc)).det := by
  have sign : (-1 : ZMod 2) = 1 := by decide
  rw [det_succ_row A (Fin.last n).castSucc, map_sum, sum_eq_single (Fin.last (n+1))]
  · rw [map_mul, map_mul, hr, if_pos rfl, map_pow, map_neg, map_one, sign, one_pow,
      one_mul, one_mul, Fin.succAbove_last, det_succ_column _ (Fin.last n), map_sum,
      sum_eq_single (Fin.last n)]
    · rw [map_mul, map_mul, map_pow, map_neg, map_one, sign, one_pow, one_mul, submatrix_apply,
        Fin.succAbove_ne_last_last (Fin.castSucc_ne_last _), hc, if_pos rfl, one_mul,
        Fin.succAbove_last, submatrix_submatrix]
      congr 2
      ext i j
      simp only [submatrix_apply, Function.comp_apply,
        Fin.succAbove_castSucc_of_lt _ _ (Fin.castSucc_lt_last _)]
    · intro i _ hi
      rw [map_mul, map_mul, submatrix_apply, hc,
        if_neg (Fin.succAbove_ne_last (Fin.castSucc_ne_last _) hi), mul_zero, zero_mul]
    · simp
  · intro j _ hj
    rw [map_mul, map_mul, hr, if_neg hj, mul_zero, zero_mul]
  · simp

private theorem stepPair {b : ℕ → ℤ} {p : PZ} {n : ℕ} (hp : Mon p n)
    (hf : ∀ k, First b p (n+1) k) (hg : L b (p^2) = 2) :
    red (D b (n+2)) = red (D b n) := by
  rw [← gramDet b _ (putMon hp (n+2))]
  let A := Gram b (put p n (n+2))
  have hc (i : Fin (n+2)) : red (A i (Fin.last n).castSucc) =
      if i = Fin.last (n+1) then 1 else 0 := by
    simp only [A, Gram, of_apply, put, Fin.val_castSucc, Fin.val_last, ↓reduceIte]
    by_cases hi : i.val = n
    · have hj : i ≠ Fin.last (n+1) := by intro e; rw [e, Fin.val_last] at hi; omega
      rw [if_pos hi, ← sq, hg, if_neg hj]
      decide
    rw [if_neg hi, ← Mred, hf _ (by omega)]
    simp only [Fin.ext_iff, Fin.val_last]
  have hr (i : Fin (n+2)) : red (A (Fin.last n).castSucc i) =
      if i = Fin.last (n+1) then 1 else 0 := by
    have he : A (Fin.last n).castSucc i = A i (Fin.last n).castSucc := congrArg (L b) (mul_comm _ _)
    rw [he, hc]
  rw [pairDet A hr hc]
  exact congrArg red (lowerDet b p (fun i : Fin n => i.castSucc.castSucc)
    (fun i => i.castSucc.castSucc) (fun _ => rfl) (fun _ => rfl))

/-- Each block has three odd determinants and a fourth congruent to 2 modulo 4. -/
private theorem blocks {b : ℕ → ℤ} (h : Law b) (i : ℕ) :
    red (D b (4*i)) = 1 ∧ red (D b (4*i+1)) = 1 ∧
    red (D b (4*i+2)) = 1 ∧ D b (4*i+3) = 2 := by
  have pass (j : ℕ) (e : red (D b (4*j)) = 1) :
      red (D b (4*j+1)) = 1 ∧ red (D b (4*j+2)) = 1 := by
    have a := (stepUnit (mons j).1 (fun k => (lead h k j).1)).trans e
    exact ⟨a, (stepUnit (mons j).2.1 (fun k => (lead h k j).2.1)).trans a⟩
  have full : red (D b (4*i)) = 1 := by
    induction i with
    | zero => simp [D, K]
    | succ j ih =>
      rw [show 4*(j+1) = 4*j+2+2 by omega]
      exact (stepPair (mons j).2.2 (fun k => (lead h k j).2.2.1) (normS h j)).trans
        (pass j ih).2
  obtain ⟨a,c⟩ := pass i full
  refine ⟨full, a, c, ?_⟩
  rw [stepDet (mons i).2.2 (fun k hk => before (lead h k i).2.2.1 (by omega)),
      show L b (Uv i ^ 2) = 2 from normS h i]
  exact (show ∀ x : ZMod 4, red x = 1 → 2*x = 2 by decide) _ c

private theorem odd_val {z : ℤ} (hz : red (z : ZMod 4) = 1) :
    z ≠ 0 ∧ padicValInt 2 z = 0 := by
  rw [map_intCast] at hz
  have h : ¬ ((2 : ℕ) : ℤ) ∣ z := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hz]
    decide
  exact ⟨fun he => h (by rw [he]; exact dvd_zero _), padicValInt.eq_zero_of_not_dvd h⟩

private theorem gap_val {z : ℤ} (hz : (z : ZMod 4) = 2) :
    z ≠ 0 ∧ padicValInt 2 z = 1 := by
  change (z : ZMod 4) = ((2 : ℤ) : ZMod 4) at hz
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hz
  norm_num at hz
  have h1 := (padicValInt_dvd_iff (p := 2) 1 z).mp (by norm_num; omega)
  have h2 : ¬ (z = 0 ∨ 2 ≤ padicValInt 2 z) := by
    rw [← padicValInt_dvd_iff]
    norm_num
    omega
  omega

private theorem valK {b : ℕ → ℤ} (h : Law b) (m : ℕ) :
    (K b m).det ≠ 0 ∧ padicValInt 2 (K b m).det = if m % 4 = 3 then 1 else 0 := by
  let i := m/4
  obtain ⟨a,c,d,e⟩ := blocks h i
  split_ifs with he
  · rw [show m = 4*i+3 by unfold i; omega]
    exact gap_val e
  apply odd_val
  change red (D b m) = 1
  rcases (show m = 4*i ∨ m = 4*i+1 ∨ m = 4*i+2 by unfold i; omega) with h0 | h1 | h2
  · rw [h0]; exact a
  · rw [h1]; exact c
  · rw [h2]; exact d

private theorem pow_val (m : ℕ) : padicValInt 2 ((-4 : ℤ)^m) = 2*m := by
  have e : padicValNat 2 4 = 2 := padicValNat.prime_pow 2
  rw [padicValInt, Int.natAbs_pow, padicValNat.pow, show (-4 : ℤ).natAbs = 4 by decide, e, mul_comm]

/-- Han's slope-two conjecture for the binary Mahler product, with nonvanishing. -/
theorem han_E2 (ρ : Polynomial ℤ) (hc : ρ.coeff 0 = 1)
    (hρ : ρ.map (Int.castRingHom (ZMod 16)) =
      1 + Polynomial.C 3 * Polynomial.X + Polynomial.C 9 * Polynomial.X^2)
    (n : ℕ) (hn : 2 ≤ n) :
    H (PowerSeries.X * G ρ) n ≠ 0 ∧
      padicValInt 2 (H (PowerSeries.X * G ρ) n) = 2*n-4 + (if n % 4 = 1 then 1 else 0) := by
  obtain ⟨b,hb,hh⟩ := normalize hc hρ
  obtain ⟨m,rfl⟩ : ∃ m, n = m+2 := ⟨n-2, by omega⟩
  obtain ⟨hne,hv⟩ := valK hb m
  rw [hh]
  change -((-4 : ℤ)^m * (K b m).det) ≠ 0 ∧ padicValInt 2 (-((-4 : ℤ)^m * (K b m).det)) = _
  have he : (-4 : ℤ)^m ≠ 0 := by positivity
  refine ⟨neg_ne_zero.mpr (mul_ne_zero he hne), ?_⟩
  rw [show ∀ a : ℤ, padicValInt 2 (-a) = padicValInt 2 a by intro a; simp [padicValInt],
    padicValInt.mul he hne, pow_val, hv]
  split_ifs <;> omega

#print axioms han_E2
end HanE2
