import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.PiTopology
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic

/-!
# Han, Conjecture 2.8, family I

The variables X in a power series and xx in a moment polynomial are distinct.
The product converges in the coefficientwise topology. After taking two
differences in the Hankel form, the remaining integer determinant is evaluated
modulo 16 in a monic basis built from the continuants Q.

The public statements are mahler_convergence, shift_identity and han_D1.
All proofs use the kernel, including the finite residue-ring calculations.
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace HanD1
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


section Coefficients

private def cond (ρ : Polynomial ℤ) : Prop :=
  ρ.map (Int.castRingHom (ZMod 64)) =
    1 - Polynomial.C 3 * Polynomial.X^2 + Polynomial.C 4 * Polynomial.X^3

private def lag (g : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => g n

private def ell (g : ℕ → ℤ) (i : ℕ) := (g (i+1) - lag g i) / 4
private def aa (g : ℕ → ℤ) (i : ℕ) := ell g (i+2)
private def bb (g : ℕ → ℤ) (i : ℕ) := aa g (i+2) - aa g i

private structure Seq (g : ℕ → ℤ) : Prop where
  zero : g 0 = 1
  one : g 1 = 0
  ev (k : ℕ) : 64 ∣ g (2*k+2) - g (k+1) + 3*g k
  od (k : ℕ) : 64 ∣ g (2*k+1) - 4*lag g k

private theorem seqG {ρ : Polynomial ℤ} (hc : ρ.coeff 0 = 1) (h1 : ρ.coeff 1 = 0) (hρ : cond ρ) :
    Seq (fun i => coeff i (G ρ)) := by
  obtain ⟨hg0, hg⟩ := mahler_eq hc
  let B := PowerSeries.map (Int.castRingHom (ZMod 64)) (G ρ)
  let W := expand 2 (by decide) B
  have eq64 : B = W - C 3 * (X^2 * W) + C 4 * (X^3 * W) := by
    have e := congrArg (PowerSeries.map (Int.castRingHom (ZMod 64))) hg
    unfold cond at hρ
    rw [map_mul, ← Polynomial.polynomial_map_coe, hρ, map_expand] at e
    simpa only [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_C,
      Polynomial.coe_mul, Polynomial.coe_X, Polynomial.coe_pow, add_mul, sub_mul, one_mul,
      mul_assoc] using e
  have go : coeff 1 (G ρ) = 0 := by
    have e := congrArg (coeff 1) hg
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i (ρ : PowerSeries ℤ) * coeff j (expand 2 (by decide) (G ρ)))] at e
    simpa [Finset.sum_range_succ, Polynomial.coeff_coe, h1,
      coeff_expand_of_not_dvd _ _ _ (show ¬2 ∣ 1 by decide)] using e
  refine ⟨by simpa only [coeff_zero_eq_constantCoeff] using hg0, go, ?_, ?_⟩
  · intro k
    have e := congrArg (coeff (2*k+2)) eq64
    have hz : coeff (2*k+2) (X^3 * W) = 0 := by
      rw [coeff_X_pow_mul']
      split_ifs
      · exact coeff_expand_of_not_dvd _ _ _ (by omega)
      · rfl
    rw [map_add, map_sub, coeff_C_mul, coeff_C_mul, hz, coeff_X_pow_mul, mul_zero, add_zero,
        show 2*k+2 = 2*(k+1) by ring] at e
    unfold W at e
    rw [coeff_expand_mul, coeff_expand_mul] at e
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 64).mp
    simp only [Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_ofNat]
    change coeff (2*k+2) B - coeff (k+1) B + 3*coeff k B = 0
    rw [show 2*k+2 = 2*(k+1) by ring, e]
    ring
  · rintro (_ | k)
    · simp [lag, go]
    have e := congrArg (coeff (2*k+3)) eq64
    rw [map_add, map_sub, coeff_C_mul, coeff_C_mul, coeff_X_pow_mul W 2 (2*k+1),
      coeff_X_pow_mul] at e
    unfold W at e
    rw [coeff_expand_mul, coeff_expand_of_not_dvd _ _ _ (by omega),
        coeff_expand_of_not_dvd _ _ _ (by omega), mul_zero, sub_zero, zero_add] at e
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 64).mp
    rw [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, sub_eq_zero, lag,
      show 2*(k+1)+1 = 2*k+3 by ring]
    exact e

variable {g : ℕ → ℤ}
private theorem Seq.base (h : Seq g) (i : ℕ) : 4 ∣ g (i+1) - lag g i := by
  have H (k : ℕ) : 4 ∣ g (2*k) - 1 := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      cases k with
      | zero => simp [h.zero]
      | succ k =>
        have e := h.ev k
        have a := h.od (k/2)
        have b := h.od ((k+1)/2)
        have c := ih (k/2) (by omega)
        have d := ih ((k+1)/2) (by omega)
        rw [show 2*(k+1)=2*k+2 by ring]
        rcases Nat.even_or_odd k with ⟨s,hs⟩|⟨s,hs⟩
        · rw [show 2*(k/2)=k by omega] at a c
          omega
        · rw [show 2*(k/2)+1=k by omega] at a
          rw [show 2*((k+1)/2)=k+1 by omega] at d
          omega
  cases i with
  | zero => simp [lag,h.one]
  | succ i =>
    rw [lag]
    rcases Nat.even_or_odd i with ⟨s,hs⟩|⟨s,hs⟩
    · rw [show i = 2*s by omega, show 2*s+1+1=2*(s+1) by ring]
      have := H s
      have := H (s+1)
      omega
    · rw [show i=2*s+1 by omega, show 2*s+1+1+1=2*(s+1)+1 by ring]
      have := h.od s
      have := h.od (s+1)
      omega

private theorem Seq.ell_eq (h : Seq g) (i : ℕ) : 4*ell g i = g (i+1) - lag g i := by
  unfold ell
  have := h.base i
  omega

private theorem Seq.alt (h : Seq g) (i : ℕ) : 4 ∣ g i - lag g i - (-1)^i := by
  induction i with
  | zero => simp [lag,h.zero]
  | succ i ih =>
    rw [pow_succ, lag]
    have := h.base i
    omega

private theorem Seq.ellE (h : Seq g) (i : ℕ) :
    4 ∣ ell g (2*i) - ((0:ℤ)^i - (-1)^i) := by
  cases i with
  | zero => simp [ell,lag,h.one]
  | succ i =>
    rw [zero_pow (by omega), pow_succ (-1:ℤ)]
    have a := h.od (i+1)
    have b := h.od i
    have c := h.ell_eq (2*(i+1))
    rw [lag] at a
    rw [show 2*(i+1)=2*i+1+1 by omega] at c ⊢
    rw [lag] at c
    rw [show 2*(i+1)=2*i+1+1 by omega] at a
    have := h.alt i
    omega

private theorem Seq.ellO (h : Seq g) (i : ℕ) :
    16 ∣ ell g (2*i+1) - (ell g i - (g i - lag g i)) := by
  have a := h.ev i
  have b := h.ell_eq (2*i+1)
  have c := h.ell_eq i
  rw [lag] at b
  cases i with
  | zero => simp [lag] at *; omega
  | succ i =>
    have d := h.ev i
    simp only [lag, show 2*(i+1)=2*i+2 by omega] at a b c ⊢
    obtain ⟨r,hr⟩ := a
    obtain ⟨s,hs⟩ := d
    refine ⟨r-s, ?_⟩
    apply mul_left_cancel₀ (show (4:ℤ) ≠ 0 by decide)
    linear_combination b - c + hr - hs

private theorem Seq.aeven (h : Seq g) (i : ℕ) :
    16 ∣ aa g (2*i) - (g i - lag g i) := by
  have a := h.od (i+1)
  have b := h.od i
  have c := h.ell_eq (2*i+2)
  rw [show 2*(i+1) = 2*i+2 by omega, lag] at a
  rw [lag] at c
  unfold aa
  omega

private theorem Seq.beven (h : Seq g) (i : ℕ) :
    16 ∣ bb g (2*i) - (g (i+1) - 2*g i + lag g i) := by
  unfold bb
  rw [show 2*i+2=2*(i+1) by omega]
  have a := h.aeven (i+1)
  rw [lag] at a
  have := h.aeven i
  omega

private theorem Seq.bodd (h : Seq g) (i : ℕ) :
    4 ∣ bb g (2*i+1) - (ell g (i+2) - ell g (i+1) + 2*(-1)^i) := by
  have a := h.ellO (i+2)
  have b := h.ellO (i+1)
  have c := h.alt (i+2)
  have d := h.alt (i+1)
  rw [pow_add, show (-1:ℤ)^2=1 by norm_num,mul_one] at c
  rw [pow_succ] at d
  unfold bb aa
  rw [show 2*i+1+2+2=2*(i+2)+1 by omega, show 2*i+1+2=2*(i+1)+1 by omega]
  omega

end Coefficients

/- The two decimations of L and their consequences for T = xx² − xx. -/
section Moments

local notation "PZ" => Polynomial ℤ
local notation "xx" => (Polynomial.X : PZ)
local notation "R" => ZMod 16

private def mom {S : Type} [CommRing S] (b : ℕ → ℤ) : PZ →ₗ[ℤ] S :=
  Polynomial.lsum (fun k => LinearMap.toSpanSingleton ℤ S (b k : S))

private theorem mpow {S : Type} [CommRing S] (b : ℕ → ℤ) (k : ℕ) :
    (mom b (xx^k) : S) = b k := by
  rw [mom, Polynomial.lsum_apply, Polynomial.sum_def, Polynomial.support_X_pow]
  simp [Polynomial.coeff_X_pow, LinearMap.toSpanSingleton_apply]

private def F : PZ →+* PZ := Polynomial.eval₂RingHom Polynomial.C (xx^2)
private def E (z : ZMod 4) : PZ →+* ZMod 4 := Polynomial.eval₂RingHom (Int.castRingHom _) z
private def T : PZ := xx^2-xx
private def L (g : ℕ → ℤ) : PZ →ₗ[ℤ] ZMod 4 := mom (ell g)
private def red : ZMod 4 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 4) _
private def M (g : ℕ → ℤ) : PZ →ₗ[ℤ] ZMod 2 := red.toAddMonoidHom.toIntLinearMap.comp (L g)

private theorem FX : F xx = xx^2 := by simp [F]
private theorem EX (z) : E z xx = z := by simp [E]
private theorem ET : E 0 T = 0 ∧ E (-1) T = 2 := by
  rw [T, map_sub, map_pow, EX, map_sub, map_pow, EX]
  decide

private theorem Lpow (g : ℕ → ℤ) (k : ℕ) : L g (xx^k) = ell g k := mpow _ _
private theorem Mred (g : ℕ → ℤ) (p : PZ) : M g p = red (L g p) := rfl
private theorem twoL (g : ℕ → ℤ) (p : PZ) : L g (2*p) = 2*L g p := by
  rw [two_mul, map_add, two_mul]

variable {g : ℕ → ℤ}

private theorem splitL (h : Seq g) (p : PZ) :
    L g (F p) = E 0 p - E (-1) p ∧
    L g (xx * F p) = L g p - E (-1) p := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb =>
    simp only [map_add, mul_add, ha.1, ha.2, hb.1, hb.2]
    constructor <;> ring
  | monomial n a =>
    have el : L g (F (xx^n)) = E 0 (xx^n) - E (-1) (xx^n) := by
      rw [map_pow, FX, ← pow_mul, Lpow, map_pow, EX, map_pow, EX]
      have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr (h.ellE n)
      simpa only [Int.cast_sub, Int.cast_pow, Int.cast_zero, Int.cast_neg, Int.cast_one,
        sub_eq_zero] using e
    have ol : L g (xx*F (xx^n)) = L g (xx^n) - E (-1) (xx^n) := by
      rw [map_pow, FX, ← pow_mul, ← pow_succ', Lpow, Lpow, map_pow, EX]
      have a := h.ellO n
      have b := h.alt n
      have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr
        (show 4 ∣ ell g (2*n+1) - (ell g n - (-1)^n) by omega)
      simpa only [Int.cast_sub, Int.cast_pow, Int.cast_neg, Int.cast_one, sub_eq_zero] using e
    rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.smul_eq_C_mul]
    simp only [map_zsmul, mul_smul_comm, el, ol, smul_sub, and_self]

private def A (g : ℕ → ℤ) (k : ℕ) := L g (T^k)
private def B (g : ℕ → ℤ) (k : ℕ) := L g (xx*T^k)

private theorem liftT (k : ℕ) : ∃ p : PZ,
    F (T^k) = T^(2*k) + 2*((k:PZ)*xx*T^(2*k-1)) + 4*p := by
  have e : F T = T^2 + 2*xx*T := by rw [T, map_sub, map_pow, FX]; ring
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨p,hp⟩ := ih
    cases k with
    | zero => exact ⟨0, by simpa [mul_assoc] using e⟩
    | succ k =>
      refine ⟨p*(T^2+2*xx*T) + ((k+1:PZ)*xx^2*T^(2*k+2)), ?_⟩
      rw [pow_succ T (k+1), map_mul, hp, e, Nat.cast_add, Nat.cast_add, Nat.cast_one,
        show 2*(k+1+1)-1 = 2*k+3 by omega, show 2*(k+1)-1 = 2*k+1 by omega]
      simp only [Nat.cast_succ]
      ring

private theorem liftL (g : ℕ → ℤ) (k : ℕ) (p : PZ) :
    L g (p * F (T^k)) = L g (p*T^(2*k)) + 2*k*L g (p*xx*T^(2*k-1)) := by
  obtain ⟨r,hr⟩ := liftT k
  rw [hr, mul_add, mul_add, show p * (2*((k:PZ)*xx*T^(2*k-1))) =
    2 * (k • (p*xx*T^(2*k-1))) by rw [nsmul_eq_mul]; ring,
    show p*(4*r) = 2*(2*(p*r)) by ring, map_add, map_add, twoL, map_nsmul, nsmul_eq_mul,
    twoL, twoL, ← mul_assoc (2 : ZMod 4) 2, show (2:ZMod 4)*2=0 by decide, zero_mul, add_zero,
    mul_assoc (2 : ZMod 4)]

private theorem raw (h : Seq g) (k : ℕ) :
    A g (2*k) + 2*k*B g (2*k-1) = 0^k - 2^k ∧
    B g (2*k) - A g (2*k) + 2*k*A g (2*k) = A g k - 0^k ∧
    A g (2*k+1) + 2*k*B g (2*k) = 2*2^k - A g k ∧
    2*B g (2*k+1) = 2*B g k := by
  have e := (splitL h (T^k)).1
  have o := (splitL h (T^k)).2
  rw [map_pow (E 0), ET.1, map_pow (E (-1)), ET.2] at e
  rw [map_pow (E (-1)), ET.2] at o
  have e2 := (splitL h (xx*T^k)).1
  have o2 := (splitL h (xx*T^k)).2
  rw [map_mul F, FX, map_mul (E 0), EX, map_pow (E 0), ET.1, map_mul (E (-1)), EX, map_pow (E (-1)), ET.2] at e2
  rw [map_mul F, FX, map_mul (E (-1)), EX, map_pow (E (-1)), ET.2] at o2
  have x : L g (T*F (T^k)) = 2*2^k - L g (T^k) := by
    rw [T, sub_mul, map_sub]
    unfold T at o e2
    rw [e2,o]; ring
  have y : L g (xx*T*F (T^k)) = L g (xx*T^k) := by
    rw [show xx*T*F (T^k) = xx*(xx^2*F (T^k))-xx^2*F (T^k) by unfold T; ring,
      map_sub, o2, e2]; ring
  have z : L g ((xx-1)*F (T^k)) = L g (T^k) - 0^k := by
    rw [sub_mul, one_mul, map_sub, o, e]; ring
  rw [liftL, sub_mul, one_mul, map_sub, show (xx-1)*xx = T by unfold T; ring] at z
  rw [liftL, ← pow_succ', mul_comm T xx, mul_assoc xx T] at x
  rw [liftL, mul_assoc xx T, ← pow_succ'] at y
  have a := liftL g k 1
  rw [one_mul, one_mul, one_mul, e] at a
  refine ⟨a.symm, ?_, ?_, ?_⟩
  · unfold A B
    cases k with
    | zero => simpa using z
    | succ k =>
      rw [← pow_succ', Nat.sub_add_cancel (by omega)] at z
      exact z
  · unfold A B
    cases k with
    | zero => simpa using x
    | succ k =>
      rw [← pow_succ' T, Nat.sub_add_cancel (by omega)] at x
      exact x
  · unfold B
    rw [← y, mul_add, ← mul_assoc 2, ← mul_assoc 2, show (2:ZMod 4)*2=0 by decide,
      zero_mul, zero_mul, add_zero]

private theorem parityAB (h : Seq g) (k : ℕ) :
    2*A g k = 0 ∧ 2*B g (2*k) = 2*0^k := by
  have ha (n) : 2*A g n = 0 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases Nat.even_or_odd n with ⟨k,e⟩|⟨k,e⟩
      · rw [show n=2*k by omega, eq_sub_of_add_eq (raw h k).1]
        cases k with
        | zero => simp
        | succ k =>
          rw [zero_pow (by omega), pow_succ]
          ring_nf
          simp [show (4:ZMod 4)=0 by decide]
      · rw [show n=2*k+1 by omega, eq_sub_of_add_eq (raw h k).2.2.1, mul_sub, mul_sub,
          ih k (by omega)]
        ring_nf
        simp [show (4:ZMod 4)=0 by decide]
  refine ⟨ha k, ?_⟩
  have r := congrArg (fun z : ZMod 4 => 2*z) (raw h k).2.1
  simp only [mul_add, mul_sub, ha, sub_zero, zero_sub, ← mul_assoc,
    show (2:ZMod 4)*2=0 by decide,zero_mul,add_zero] at r
  rw [r]
  exact (show ∀ z : ZMod 4, -(2*z)=2*z by decide) _

private theorem evenA (h : Seq g) (k : ℕ) : A g (2*k) = 0 := by
  rw [eq_sub_of_add_eq (raw h k).1]
  cases k with
  | zero => simp
  | succ k =>
    rw [show 2*(k+1)-1=2*k+1 by omega, mul_right_comm 2, (raw h k).2.2.2]
    cases k with
    | zero =>
      have e : B g 0 = -1 := by
        have hz : L g 1 = 0 := by simpa using (splitL h 1).1
        simpa [B,hz] using (splitL h 1).2
      rw [e]; decide
    | succ k =>
      rw [zero_pow (by omega), pow_succ, pow_succ, mul_assoc,
        show (2:ZMod 4)*2=0 by decide, mul_zero, sub_zero, zero_sub, neg_eq_zero]
      rcases Nat.even_or_odd k with ⟨i,hi⟩|⟨i,hi⟩
      · rw [show k+1+1=2*(i+1) by omega, Nat.cast_mul, Nat.cast_ofNat, ← mul_assoc,
          mul_right_comm 2 (B g (k+1)) 2, show (2:ZMod 4)*2=0 by decide, zero_mul, zero_mul]
      · rw [show k+1=2*(i+1) by omega, (parityAB h _).2, zero_pow (by omega), mul_zero,zero_mul]

private theorem evenB (h : Seq g) (k : ℕ) : B g (2*k) = A g k - 0^k := by
  simpa [evenA h] using (raw h k).2.1

private theorem oddA (h : Seq g) (k : ℕ) : A g (2*k+1) = A g k + 2*0^k := by
  rw [eq_sub_of_add_eq (raw h k).2.2.1, mul_right_comm 2 (k:ZMod 4), (parityAB h k).2]
  have e := (parityAB h k).1
  cases k with
  | zero => simp [A, show L g 1 = 0 by simpa using (splitL h 1).1]
  | succ k =>
    rw [zero_pow (by omega), pow_succ, mul_left_comm 2, show (2:ZMod 4)*2=0 by decide]
    simp
    exact (show ∀ z : ZMod 4, 2*z=0 → -z=z by decide) _ e

private theorem AB (h : Seq g) (k : ℕ) : 2*B g k = A g k + 2*0^k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases Nat.even_or_odd k with ⟨i,hi⟩|⟨i,hi⟩
    · rw [show k=2*i by omega, (parityAB h i).2, evenA h, zero_add]
      cases i <;> simp
    · rw [show k=2*i+1 by omega, (raw h i).2.2.2, oddA h, ih i (by omega)]
      simp

private def J (g : ℕ → ℤ) : PZ →ₗ[ℤ] ZMod 2 := (M g).comp (LinearMap.mulLeft ℤ (xx*T))
private theorem Jpow (g : ℕ → ℤ) (k) : J g (T^k) = red (B g (k+1)) := by
  change red (L g (xx*T*T^k)) = _
  rw [mul_assoc, ← pow_succ']; rfl
private theorem redEq (x y : ZMod 4) : red x = red y ↔ 2*x=2*y := by
  revert x y; decide
private theorem redZ (x : ZMod 4) : red x = 0 ↔ 2*x=0 := by revert x; decide

private theorem Jone (h : Seq g) : J g 1 = 1 := by
  rw [← pow_zero T,Jpow, show (1:ZMod 2) = red 1 by simp, redEq, (raw h 0).2.2.2,
      AB h, show A g 0 = 0 from evenA h 0]
  decide

private theorem Jodd (h : Seq g) (k : ℕ) : J g (T^(2*k+1)) = 0 := by
  rw [Jpow,redZ, show 2*k+1+1=2*(k+1) by omega, (parityAB h _).2]
  simp

private theorem Jpair (h : Seq g) (k : ℕ) : J g (T^(2*k+2)) = J g (T^k) := by
  rw [Jpow,Jpow,redEq, show 2*k+2=2*(k+1) by omega, (raw h _).2.2.2]

end Moments

/- Continuants in T and their orthogonality in characteristic two. -/
section Continuants

local notation "PZ" => Polynomial ℤ
local notation "xx" => (Polynomial.X : PZ)
local notation "R" => ZMod 16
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

private def Q (k : ℕ) := S (k+1)

private def Span (n : ℕ) (p : PZ) : Prop :=
  ∀ U : PZ → Prop, U 0 → (∀ a b, U a → U b → U (a+b)) →
    (∀ k : ℕ, k%2=n%2 → U (T^k)) → U p

private theorem Span.mul {n m : ℕ} {p q : PZ} (a : Span n p) (b : Span m q) :
    Span (n+m) (p*q) := by
  intro U hz ha hp
  apply a (fun t => U (t*q)) (by simpa using hz)
    (fun t u ht hu => by simpa only [add_mul] using ha _ _ ht hu)
  intro i hi
  apply b (fun t => U (T^i*t)) (by simpa using hz)
    (fun t u ht hu => by simpa only [mul_add] using ha _ _ ht hu)
  intro j hj
  rw [← pow_add]
  exact hp _ (by omega)

private theorem spanQ (i : ℕ) : Span i (Q i) := by
  intro U hz ha hp
  suffices ∀ n k : ℕ, (n+k)%2=i%2 → U (T^k*Q n) by simpa using this i 0 (by omega)
  intro n
  induction n using Nat.twoStepInduction with
  | zero =>
    intro k hk
    simpa [Q,S] using hp k (by omega)
  | one =>
    intro k hk
    simpa [Q,S, pow_succ] using hp (k+1) (by omega)
  | more n hi hj =>
    intro k hk
    rw [Q, Snext (n+1), mul_add, ← mul_assoc, ← pow_succ]
    exact ha _ _ (hj (k+1) (by omega)) (hi k (by omega))

private theorem spanS (i : ℕ) : Span (i+1) (S i) := by
  cases i with
  | zero => intro U h _ _; exact h
  | succ i =>
    intro U z a p
    exact spanQ i U z a (fun k hk => p k (by omega))

private theorem QE (i : ℕ) : E 0 (Q i) = if i%2=0 then 1 else 0 := by
  induction i using Nat.twoStepInduction with
  | zero => simp [Q,S]
  | one => simp [Q,S,ET.1]
  | more i ih _ =>
    rw [Q,Snext (i+1), map_add,map_mul, ET.1,zero_mul,zero_add, ← Q,ih]
    simp

variable {g : ℕ → ℤ}

private theorem sqJ (h : Seq g) (i : ℕ) : J g (T^2*Q i^2) = J g (Q i) := by
  refine spanQ i (fun p => J g (T^2*p^2) = J g p) (by simp) ?_ ?_
  · intro a b ha hb
    rw [show T^2*(a+b)^2=T^2*a^2+T^2*b^2+(T^2*a*b+T^2*a*b) by ring,
      map_add,map_add,map_add,map_add, ha,hb,show ∀ z : ZMod 2, z+z=0 by decide,add_zero]
  · intro k _
    rw [←pow_mul, ←pow_add, show 2+k*2=2*k+2 by omega,Jpair h]

private theorem JQ (h : Seq g) (i : ℕ) : J g (Q i) = if i=0 then 1 else 0 := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rcases Nat.even_or_odd i with ⟨k,hk⟩|⟨k,hk⟩
    · cases k with
      | zero => subst i; simp [Q,S,Jone h]
      | succ k =>
        have hx : J g (T*S (2*k+2)) = J g (Q k) := by
          rw [(doubling k).2, mul_add, ← mul_assoc, ← sq, mul_left_comm T 2, two_mul,
            map_add,map_add,show ∀ z : ZMod 2, z+z=0 by decide,add_zero]
          exact sqJ h k
        rw [show i=2*k+2 by omega, Q, Snext (2*k+1), map_add, hx, ← Q, ih k (by omega),
          ih (2*k) (by omega),if_neg (by omega : 2*k+2≠0)]
        split_ifs <;> first | omega | decide
    · rw [if_neg (by omega : i≠0)]
      refine spanQ i (fun p => J g p=0) (map_zero _) ?_ ?_
      · intro a b ha hb; rw [map_add,ha,hb,zero_add]
      · intro j hj; rw [show j=2*(j/2)+1 by omega, Jodd h]

private theorem orthoAux (h : Seq g) (i j : ℕ) (hij : i ≤ j) :
    J g (Q i*Q j) = if i=j then 1 else 0 := by
  induction i using Nat.twoStepInduction generalizing j with
  | zero =>
    rw [show Q 0=1 by rfl,one_mul,JQ h]
    split_ifs <;> first | rfl | omega
  | one =>
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
    rw [show Q 1=T by simp [Q,S], show T*Q (j+1)=Q (j+2)-Q j by
      rw [Q,Q,Q,Snext (j+1),add_sub_cancel_right], map_sub,JQ h,JQ h,if_neg (by omega : j+2≠0)]
    split_ifs <;> first | omega | decide
  | more i hi hj =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
    rw [show Q (i+2)*Q (k+1)=Q (i+1)*Q (k+2)-Q (i+1)*Q k+Q i*Q (k+1) by
      unfold Q; rw [Snext (i+1),Snext (k+1)];ring, map_add,map_sub,
      hj _ (by omega), hj _ (by omega), hi _ (by omega)]
    split_ifs <;> first | omega | decide

private theorem ortho (h : Seq g) (i j : ℕ) : J g (Q i*Q j) = if i=j then 1 else 0 := by
  rcases le_total i j with e|e
  · exact orthoAux h i j e
  · rw [mul_comm,orthoAux h j i e]
    split_ifs <;> first | rfl | omega

private theorem adjQ (h : Seq g) (i j : ℕ) (hij : i<j) :
    J g (T*(Q i*Q j)) = if i+1=j then 1 else 0 := by
  cases i with
  | zero =>
    rw [show Q 0=1 by rfl,one_mul, show T*Q j=Q 1*Q j by simp [Q,S],ortho h]
  | succ i =>
    rw [← mul_assoc,show T*Q (i+1) = Q (i+2) - Q i by
       unfold Q;rw [Snext (i+1),add_sub_cancel_right],sub_mul,map_sub, ortho h, ortho h,
       if_neg (by omega : i≠j),sub_zero]

private theorem monQ (i : ℕ) : (Q i).Monic ∧ (Q i).natDegree = 2*i := by
  have ht : T.Monic ∧ T.natDegree = 2 := by
    have e : (xx).natDegree < (xx^2).natDegree := by simp
    exact ⟨(Polynomial.monic_X_pow _).sub_of_left (Polynomial.degree_lt_degree e),
      by rw [T,Polynomial.natDegree_sub_eq_left_of_natDegree_lt e, Polynomial.natDegree_X_pow]⟩
  induction i using Nat.twoStepInduction with
  | zero => simp [Q,S]
  | one => simpa [Q,S] using ht
  | more i hi hj =>
    have d : (T*Q (i+1)).natDegree = 2*(i+2) := by
      rw [Polynomial.natDegree_mul ht.1.ne_zero hj.1.ne_zero, ht.2,hj.2];omega
    have l : (Q i).natDegree < (T*Q (i+1)).natDegree := by rw [hi.2,d];omega
    rw [show Q (i+2)=T*Q (i+1)+Q i from Snext (i+1)]
    exact ⟨(ht.1.mul hj.1).add_of_left (Polynomial.degree_lt_degree l),
      by rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt l,d]⟩

end Continuants

/- The congruences for the entries of the normalized bilinear form. -/
section Entries

local notation "PZ" => Polynomial ℤ
local notation "xx" => (Polynomial.X : PZ)
local notation "R" => ZMod 16

private def r : R →+* ZMod 4 := ZMod.castHom (by decide : 4 ∣ 16) _
private def s : R →+* ZMod 2 := red.comp r
private theorem sr (x : R) : s x = red (r x) := rfl

private def up : ZMod 4 →+ R where
  toFun x := 4*(x.val:R)
  map_zero' := by decide
  map_add' := by decide

private theorem upcast (i : ℤ) : up (i:ZMod 4) = 4*(i:R) := by
  rw [← (show i • (1:ZMod 4) = (i:ZMod 4) from zsmul_one i), map_zsmul, zsmul_eq_mul, show up 1=4 by decide,
    mul_comm]

private def lB (g : ℕ → ℤ) : PZ →ₗ[ℤ] R := mom (bb g)
private def lA (g : ℕ → ℤ) : PZ →ₗ[ℤ] R := mom (aa g)
private def m (g : ℕ → ℤ) : PZ →ₗ[ℤ] R := (lB g).comp F.toAddMonoidHom.toIntLinearMap
private def d (g : ℕ → ℤ) : PZ →ₗ[ℤ] R :=
  (lB g).comp ((LinearMap.mulLeft ℤ xx).comp F.toAddMonoidHom.toIntLinearMap)
private theorem mp (g : ℕ → ℤ) (k : ℕ) : m g (xx^k) = bb g (2*k) := by
  change lB g (F (xx^k)) = _
  rw [map_pow, FX, ← pow_mul];exact mpow _ _
private theorem dp (g : ℕ → ℤ) (k : ℕ) : d g (xx^k) = bb g (2*k+1) := by
  change lB g (xx*F (xx^k)) = _
  rw [map_pow, FX, ← pow_mul, ← pow_succ'];exact mpow _ _

variable {g : ℕ → ℤ}

private theorem basic (h : Seq g) (p : PZ) :
    r (m g p) = 2*E (-1) p ∧
    r (d g p) = L g (T*p) + 2*E (-1) p ∧
    m g (T*p) = up (L g (T*p) - 2*L g (xx*p) - E (-1) p) ∧
    r (lA g (F p)) = E (-1) p := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb =>
    simp only [map_add, mul_add, ha.1,hb.1,ha.2.1,hb.2.1,ha.2.2.1,hb.2.2.1,
      ha.2.2.2,hb.2.2.2,map_sub]
    refine ⟨trivial,by ring,by ring,trivial⟩
  | monomial k a =>
    have x : T*xx^k = xx^(k+2) - xx^(k+1) := by unfold T;ring
    have e : r (m g (xx^k)) = 2 * E (-1) (xx^k) := by
      rw [mp,map_intCast,map_pow,EX]
      have b := h.beven k
      have c := h.ell_eq k
      have u := h.alt k
      have t := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr
        (show 4 ∣ bb g (2*k)-2*(-1)^k by omega)
      simpa only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat,Int.cast_pow, Int.cast_neg,
        Int.cast_one, sub_eq_zero] using t
    have f : r (d g (xx^k)) = L g (T*xx^k) + 2*E (-1) (xx^k) := by
      rw [dp,map_intCast,x,map_sub,Lpow,Lpow,map_pow,EX]
      have t := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr (h.bodd k)
      simpa only [Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_pow,
        Int.cast_neg,Int.cast_one,sub_eq_zero] using t
    have u : m g (T*xx^k) = up (L g (T*xx^k)-2*L g (xx*xx^k)-E (-1) (xx^k)) := by
      rw [x, map_sub,mp,mp,map_sub (L g),Lpow,Lpow,← pow_succ',Lpow,map_pow,EX]
      have b := h.beven (k+2)
      have c := h.beven (k+1)
      have v := h.ell_eq (k+2)
      have w := h.ell_eq (k+1)
      have q := h.alt (k+1)
      rw [pow_succ] at q
      simp only [lag] at b c v w q
      rw [show k+1+1=k+2 by omega] at c w
      let z := ell g (k+2) - ell g (k+1) - 2*ell g (k+1) - (-1)^k
      have t : 16 ∣ bb g (2*(k+2))-bb g (2*(k+1))-4*z := by
        unfold z
        omega
      rw [show (ell g (k+2):ZMod 4)-ell g (k+1)-2*ell g (k+1)-(-1)^k = (z:ZMod 4)
        by simp [z], upcast]
      simpa only [Int.cast_sub,Int.cast_mul,Int.cast_ofNat,sub_eq_zero] using
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 16).mpr t
    have v : r (lA g (F (xx^k))) = E (-1) (xx^k) := by
      rw [map_pow,FX,← pow_mul,lA,mpow,map_intCast,map_pow,EX]
      have b := h.aeven k
      have c := h.alt k
      simpa only [Int.cast_sub,Int.cast_pow,Int.cast_neg,Int.cast_one,sub_eq_zero] using
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr (show 4 ∣ aa g (2*k)-(-1)^k by omega)
    rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.smul_eq_C_mul]
    simp only [map_zsmul, mul_smul_comm, e,f,u,v, ← smul_sub, ← smul_add, and_true]

private theorem evalQ (i : ℕ) : red (E (-1) (Q i)) = if i%2=0 then 1 else 0 := by
  have w : red (E (-1) (Q i)) = red (E 0 (Q i)) := by
    refine spanQ i (fun p => red (E (-1) p)=red (E 0 p)) (by simp) ?_ ?_
    · intro a b ha hb; rw [map_add,map_add,map_add,map_add,ha,hb]
    · intro k _
      rw [map_pow,map_pow,ET.2, map_pow,map_pow,ET.1, show red 2=0 by decide, map_zero]
  rw [w,QE];split_ifs <;> simp

private theorem basicT (h : Seq g) (k : ℕ) :
    m g (T^(k+1)) = up (A g (k+1) - 2*B g k - 2^k) := by
  rw [pow_succ', (basic h _).2.2.1, map_pow (E (-1)),ET.2,←pow_succ']
  rfl

private theorem tprodM (h : Seq g) {i : ℕ} {p : PZ} (hp : Span i p) : 2*m g (T^2*p) = 0 := by
  refine hp (fun a => 2*m g (T^2*a)=0) (by simp) ?_ ?_
  · intro a b ha hb; rw [mul_add,map_add,mul_add,ha,hb,zero_add]
  · intro k _
    rw [←pow_add,show 2+k=k+1+1 by omega, basicT h, two_mul, ← map_add, ← two_mul,
      mul_sub,mul_sub,(parityAB h _).1,←mul_assoc,pow_succ 2 k,mul_left_comm 2 (2^k),
      show (2:ZMod 4)*2=0 by decide, zero_mul,mul_zero,sub_zero,sub_zero,map_zero]

private theorem t4M (h : Seq g) (k : ℕ) : m g (T^(4*k+2)) = 0 := by
  rw [basicT h, show 4*k+2 = 2*(2*k+1) by ring, evenA h, show 4*k=2*(2*k) by ring,
    (raw h _).2.2.2, (parityAB h _).2]
  cases k with
  | zero => decide
  | succ k =>
    rw [zero_pow (by omega), mul_zero, sub_zero, show 2*(2*(k+1))+1=4*k+3+1+1 by omega,
       pow_succ 2 (4*k+3+1),pow_succ 2 (4*k+3),mul_assoc,
       show (2:ZMod 4)*2=0 by decide, mul_zero, sub_zero, map_zero]

private theorem oddDiag (h : Seq g) (i : ℕ) (hi : i%2=1) : m g (Q i * Q i) = 0 := by
  have cross {p q : PZ} (a : Span i p) (b : Span i q) : 2*m g (p*q) = 0 := by
    apply a (fun t => 2*m g (t*q)=0) (by simp)
      (fun t u ht hu => by rw [add_mul,map_add,mul_add,ht,hu,add_zero])
    intro k hk
    apply b (fun t => 2*m g (T^k*t)=0) (by simp)
      (fun t u ht hu => by rw [mul_add,map_add,mul_add,ht,hu,add_zero])
    intro l hl
    rw [←pow_add, show k+l=2+(k+l-2) by omega, pow_add]
    exact tprodM h (i:=k+l-2) (fun U _ _ e => e _ rfl)
  suffices Span i (Q i) ∧ m g (Q i*Q i)=0 from this.2
  refine spanQ i (fun p => Span i p ∧ m g (p*p)=0)
    ⟨fun U z _ _ => z, by simp⟩ ?_ ?_
  · rintro p q ⟨a,ha⟩ ⟨b,hb⟩
    refine ⟨fun U z u e => u _ _ (a U z u e) (b U z u e), ?_⟩
    rw [show (p+q)*(p+q)=p*p+q*q+(p*q+p*q) by ring,map_add,map_add,map_add,ha,hb,
      zero_add,zero_add,←two_mul,cross a b]
  · intro k hk
    refine ⟨fun U _ _ e => e k hk,?_⟩
    rw [←pow_add,show k+k=4*(k/2)+2 by omega,t4M h]

private def twice : ZMod 2 →+ ZMod 4 where
  toFun x := 2*(x.val:ZMod 4)
  map_zero' := by decide
  map_add' := by decide

private theorem twiceRed (z : ZMod 4) : twice (red z) = 2*z := by revert z; decide

private theorem dT (h : Seq g) {i : ℕ} {p : PZ} (hp : Span i p) :
    r (d g p) = twice (J g p) + 2*E (-1) p := by
  rw [(basic h p).2.1]
  congr 1
  refine hp (fun a => L g (T*a)=twice (J g a)) (by simp) ?_ ?_
  · intro a b ha hb; rw [mul_add,map_add,map_add (J g),map_add,ha,hb]
  · intro k _
    rw [←pow_succ',Jpow, twiceRed, AB h, zero_pow (by omega),mul_zero,add_zero];rfl

private theorem dOdd (h : Seq g) {i : ℕ} {p : PZ} (hp : Span i p) (hi : i%2=1) :
    r (d g (xx*p)) = twice (J g (T*p)) := by
  refine hp (fun a => r (d g (xx*a))=twice (J g (T*a))) (by simp) ?_ ?_
  · intro a b ha hb
    simp only [mul_add,map_add,ha,hb]
  · intro k hk
    rw [show k=2*(k/2)+1 by omega]
    generalize k/2=n
    rw [(basic h _).2.1, mul_left_comm T, ← pow_succ', map_mul (E (-1)),EX,
      map_pow (E (-1)),ET.2,Jpair h n,Jpow, twiceRed, AB h, zero_pow (by omega),mul_zero,add_zero,
      show 2*n+1+1 = 2*(n+1) by omega]
    change B g (2*(n+1)) + _ = _
    rw [evenB h,zero_pow (by omega),sub_zero,pow_succ 2 (2*n),mul_left_comm 2 (-1:ZMod 4),
      mul_left_comm 2 ((2:ZMod 4)^(2*n)),show (2:ZMod 4)*2=0 by decide,mul_zero,mul_zero,add_zero]

private theorem dmod (h : Seq g) {i : ℕ} {p : PZ} (hp : Span i p) :
    s (d g p) = 0 := by
  rw [sr, dT h hp,map_add,map_mul,show red 2=0 by decide,zero_mul,
    show ∀ z, red (twice z) = 0 by decide,zero_add]

private theorem dY (h : Seq g) (p : PZ) : s (d g (xx*p)) = J g p := by
  rw [sr, (basic h _).2.1,map_add,map_mul red,show red 2=0 by decide, zero_mul,add_zero,
    mul_left_comm T, ← mul_assoc]
  rfl

private theorem dY2 (h : Seq g) {i : ℕ} {p : PZ} (hp : Span i p) :
    s (d g (xx^2*p)) = J g p := by
  have ht : Span 1 T := fun U _ _ e => by simpa using e 1 rfl
  rw [show xx^2=T+xx by unfold T;ring,add_mul,map_add,map_add,dmod h (ht.mul hp),zero_add,dY h]

private def v (i k : ℕ) := xx^k * F (Q i)
private def form (g : ℕ → ℤ) (p q : PZ) : R :=
  lB g (p*q) - 4*(lA g p * lA g (xx*q) + lA g (xx*p) * lA g q)
private def ent (g : ℕ → ℤ) (i k j l : ℕ) := form g (v i k) (v j l)

private theorem ent_symm (g : ℕ → ℤ) (i k j l : ℕ) : ent g i k j l = ent g j l i k := by
  unfold ent form; rw [mul_comm (v i k)]; ring

private theorem er (g : ℕ → ℤ) (i k j l : ℕ) :
    r (ent g i k j l) = r (lB g (xx^(k+l)*F (Q i*Q j))) := by
  unfold ent form v
  rw [map_sub,map_mul r,map_ofNat,show (4:ZMod 4)=0 by decide,zero_mul,sub_zero,map_mul F,
    pow_add, mul_mul_mul_comm (xx^k)]
private theorem em (g : ℕ → ℤ) (i k j l a : ℕ) (he : k+l=2*a) :
    r (ent g i k j l) = r (m g (xx^a*(Q i*Q j))) := by
  rw [er,he,pow_mul,←FX,←map_pow,← map_mul F]
  rfl
private theorem ed (g : ℕ → ℤ) (i k j l a : ℕ) (he : k+l=2*a+1) :
    r (ent g i k j l) = r (d g (xx^a*(Q i*Q j))) := by
  rw [er,he,pow_succ',pow_mul,←FX,←map_pow,mul_assoc,←map_mul F]
  rfl

private def pat (k : ℕ) : ZMod 2 := if k=3 ∨ k=5 then 1 else 0

private theorem parity (h : Seq g) (i k j l : ℕ) (e : k+l ≤ 6) :
    s (ent g i k j l) = if i=j then pat (k+l) else 0 := by
  have hp := (spanQ i).mul (spanQ j)
  rcases Nat.even_or_odd (k+l) with ⟨a,ha⟩|⟨a,ha⟩
  · rw [sr,em g _ _ _ _ a (by omega), (basic h _).1, map_mul, show red 2=0 by decide, zero_mul]
    unfold pat;split_ifs <;> first | omega | rfl
  · rw [sr,ed g _ _ _ _ a (by omega), ←sr]
    have : a ≤ 2 := by omega
    interval_cases a
    · rw [pow_zero,one_mul,dmod h hp]
      unfold pat;split_ifs <;> first | omega | rfl
    · rw [pow_one,dY h,ortho h,show pat (k+l)=1 by unfold pat;rw [if_pos (by omega)]]
    · rw [dY2 h hp,ortho h, show pat (k+l)=1 by unfold pat;rw [if_pos (by omega)]]

private theorem evenEntry (h : Seq g) (i k j l : ℕ) (he : (k+l)%2=0) :
    r (ent g i k j l) = if i%2=0 ∧ j%2=0 then 2 else 0 := by
  rw [em g _ _ _ _ ((k+l)/2) (by omega), (basic h _).1, ← twiceRed, map_mul (E (-1)),
    map_mul (E (-1)), map_pow (E (-1)), EX, map_mul red, map_mul red, map_pow red,evalQ,evalQ,
    map_neg, map_one, show (-1:ZMod 2)=1 by decide, one_pow,one_mul]
  split_ifs <;> first | omega | decide

private theorem oddEntry (h : Seq g) (i j : ℕ) :
    r (ent g i 1 j 0) = twice (if i=j then 1 else 0) +
       twice ((if i%2=0 then 1 else 0)*(if j%2=0 then 1 else 0)) := by
  rw [ed g i 1 j 0 0 rfl,pow_zero,one_mul,dT h ((spanQ i).mul (spanQ j)),ortho h,← twiceRed,
    map_mul (E (-1)),map_mul red,evalQ,evalQ]

private theorem thirdEntry (h : Seq g) (i j : ℕ) (hi : i%2=0) (hj : j%2=1) (hlt : i<j) :
    r (ent g i 3 j 0) = if i+1=j then 2 else 0 := by
  rw [ed g i 3 j 0 1 rfl,pow_one, dOdd h ((spanQ i).mul (spanQ j)) (by omega),adjQ h i j hlt]
  split_ifs <;> decide

private theorem diagOdd (h : Seq g) (j : ℕ) (hj : j%2=1) : ent g j 0 j 0 = 0 := by
  have ez : s (lA g (F (Q j))) = 0 := by
    rw [sr,(basic h _).2.2.2,evalQ,if_neg (by omega)]
  unfold ent form v
  rw [pow_zero, one_mul, ←map_mul F, show lB g (F (Q j*Q j)) = 0 from oddDiag h j hj,
    show ∀ a b : R, s a=0 → 4*(a*b+b*a)=0 by decide, sub_zero]
  exact ez

end Entries

/- Two differences, extraction of powers of four and the initial Schur complement. -/
section Normalization

local notation "PZ" => Polynomial ℤ
local notation "xx" => (Polynomial.X : PZ)
local notation "R" => ZMod 16
private def Mon (p : PZ) (d : ℕ) := p.Monic ∧ p.natDegree = d
private def zmom (b : ℕ → ℤ) : PZ →ₗ[ℤ] ℤ := mom b
private def K (b : ℕ → ℤ) (n : ℕ) := Matrix.of fun i j : Fin n => b (i.val + j.val)
private def detK (b : ℕ → ℤ) (n : ℕ) := (K b n).det

private theorem expL (b : ℕ → ℤ) (a p : PZ) {n : ℕ} (ha : a.natDegree < n) :
    (∑ k : Fin n, (a.coeff k.val : ℤ) * zmom b (xx^k.val*p)) = zmom b (a*p) := by
  rw [Fin.sum_univ_eq_sum_range (fun k => (a.coeff k : ℤ) * zmom b (xx^k*p))]
  conv_rhs => rw [a.as_sum_range_C_mul_X_pow' ha, sum_mul, map_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_assoc, ← Polynomial.smul_eq_C_mul, map_zsmul, zsmul_eq_mul,Int.cast_id]

private def Gram (b : ℕ → ℤ) {n : ℕ} (a : Fin n → PZ) :=
  Matrix.of fun i j => zmom b (a i * a j)

private theorem gramDet (b : ℕ → ℤ) {n : ℕ} (a : Fin n → PZ) (ha : ∀ i, Mon (a i) i.val) :
    (Gram b a).det = detK b n := by
  let A := Matrix.of fun i j : Fin n => ((a i).coeff j.val : ℤ)
  let B := K b n
  have da : A.det = 1 := by
    rw [det_of_isLowerTriangular A (by
      intro i j hij
      have hij' : i.val < j.val := hij
      simp only [A, of_apply, Polynomial.coeff_eq_zero_of_natDegree_lt
        (show (a i).natDegree < j.val by rw [(ha i).2]; exact hij')])]
    refine prod_eq_one fun i _ => ?_
    change ((a i).coeff i.val : ℤ) = 1
    have he : (a i).coeff i.val = 1 := by rw [← (ha i).2]; exact (ha i).1
    rw [he]
  have deg (i : Fin n) : (a i).natDegree < n := by rw [(ha i).2]; exact i.isLt
  have ba (i j : Fin n) : (B * Aᵀ) i j = zmom b (xx^i.val * a j) := by
    rw [Matrix.mul_apply, mul_comm (xx^i.val), ← expL b _ _ (deg j)]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_comm, mul_comm (xx^k.val), ← pow_add, zmom,mpow,Int.cast_id]
    rfl
  have eq : Gram b a = A * (B * Aᵀ) := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [ba]
    exact (expL b _ _ (deg i)).symm
  rw [eq, det_mul, det_mul, det_transpose, da, mul_one, one_mul]
  rfl


private def basis (i : ℕ) := v (i/4) (i%4)
private def W : PZ := xx^2-1
private def full (k : ℕ) := if k<2 then xx^k else W*basis (k-2)

private theorem monBasis (i : ℕ) : Mon (basis i) i := by
  have e : F (Q (i/4)) = (Q (i/4)).comp (xx^2) := rfl
  have h := (monQ (i/4)).1.comp (Polynomial.monic_X_pow 2) (by simp)
  unfold basis v
  rw [e]
  refine ⟨(Polynomial.monic_X_pow _).mul h,?_⟩
  rw [Polynomial.natDegree_mul (Polynomial.monic_X_pow _).ne_zero h.ne_zero,
    Polynomial.natDegree_X_pow, Polynomial.natDegree_comp, Polynomial.natDegree_X_pow,
    (monQ _).2]
  omega

private theorem monFull (i : ℕ) : Mon (full i) i := by
  unfold full
  split_ifs with hi
  · exact ⟨Polynomial.monic_X_pow _, Polynomial.natDegree_X_pow _⟩
  have lw : (1:PZ).natDegree < (xx^2).natDegree := by simp
  have w : W.Monic := (Polynomial.monic_X_pow _).sub_of_left (Polynomial.degree_lt_degree lw)
  have h := monBasis (i-2)
  refine ⟨w.mul h.1, ?_⟩
  rw [Polynomial.natDegree_mul w.ne_zero h.1.ne_zero,h.2,W,
     Polynomial.natDegree_sub_eq_left_of_natDegree_lt lw, Polynomial.natDegree_X_pow]
  omega

private def sh (g : ℕ → ℤ) (i : ℕ) := g (i+1)
private theorem zpow (b : ℕ → ℤ) (k : ℕ) : zmom b (xx^k) = b k := by rw [zmom,mpow,Int.cast_id]

private theorem castMom (b : ℕ → ℤ) (p : PZ) : (zmom b p : R) = mom b p := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add,Int.cast_add,ha,hb,map_add]
  | monomial k a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.smul_eq_C_mul,
      map_zsmul,map_zsmul,zsmul_eq_mul,zsmul_eq_mul,Int.cast_id,Int.cast_mul,zpow,mpow]

variable {g : ℕ → ℤ}
private theorem diff (h : Seq g) (p : PZ) :
    zmom (sh g) (W*p) = 4*zmom (aa g) p ∧ zmom (aa g) (W*p) = zmom (bb g) p := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb => simp only [mul_add,map_add,ha.1,hb.1,ha.2,hb.2,and_self]
  | monomial k a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.smul_eq_C_mul, mul_smul_comm]
    have e : zmom (sh g) (W*xx^k) = 4*zmom (aa g) (xx^k) := by
      rw [show W*xx^k=xx^(k+2)-xx^k by unfold W;ring,map_sub,zpow,zpow,zpow,aa,
        h.ell_eq,lag];rfl
    have f : zmom (aa g) (W*xx^k) = zmom (bb g) (xx^k) := by
      rw [show W*xx^k=xx^(k+2)-xx^k by unfold W;ring,map_sub,zpow,zpow,zpow];rfl
    simp only [map_zsmul,e,f,mul_smul_comm,and_self]

private def pre (g : ℕ → ℤ) (n : ℕ) : Matrix (Fin 2 ⊕ Fin n) (Fin 2 ⊕ Fin n) ℤ :=
  let top := K (sh g) 2
  let cross := Matrix.of fun i : Fin n => fun j : Fin 2 =>
    zmom (aa g) (xx^j.val * basis i.val)
  let bot := Gram (bb g) (fun i : Fin n => basis i.val)
  fromBlocks top crossᵀ ((4:ℤ) • cross) bot

private theorem divide (h : Seq g) (n : ℕ) :
    detK (sh g) (2+n) = 4^n * (pre g n).det := by
  let a := fun i : Fin (2+n) => full i.val
  let P := Gram (sh g) a
  let e : Fin 2 ⊕ Fin n ≃ Fin (2+n) := finSumFinEquiv
  let z : Fin 2 ⊕ Fin n → ℤ := Sum.elim (fun _ => 1) (fun _ => 4)
  have l (i : Fin 2) : a (e (.inl i)) = xx^i.val := by simp [a,e,full]; omega
  have u (i : Fin n) : a (e (.inr i)) = W*basis i.val := by
    simp [a,e,full]; omega
  have w : P.submatrix e e = Matrix.of fun i j => z j * pre g n i j := by
    ext (i|i) (j|j)
    · simp only [P,Gram,submatrix_apply,of_apply,l,←pow_add,zpow,z, Sum.elim_inl,
        one_mul,pre,fromBlocks_apply₁₁,K]
    · simp only [P,Gram,submatrix_apply,of_apply,l,u,z,Sum.elim_inr,pre,
        fromBlocks_apply₁₂,transpose_apply]
      rw [mul_left_comm, (diff h _).1]
    · simp only [P,Gram,submatrix_apply,of_apply,l,u,z,Sum.elim_inl,one_mul,pre,
        fromBlocks_apply₂₁,Matrix.smul_apply,smul_eq_mul]
      rw [mul_comm (W*_ ),mul_left_comm, (diff h _).1]
    · simp only [P,Gram,submatrix_apply,of_apply,u,z,Sum.elim_inr,pre,fromBlocks_apply₂₂]
      rw [mul_assoc W,mul_left_comm (basis i.val), (diff h _).1, (diff h _).2]
  rw [← gramDet (sh g) a (fun i => monFull _), ← det_submatrix_equiv_self e, w, det_mul_row]
  simp [Fintype.prod_sum_type,z]

private def normal (g : ℕ → ℤ) (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => form g (basis i.val) (basis j.val)

private def top2 : Matrix (Fin 2) (Fin 2) R := !![0,-3;-3,4]
private def inv2 : Matrix (Fin 2) (Fin 2) R := !![12,5;5,0]
private theorem topRight : top2*inv2=1 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

private theorem reduce (h : Seq g) (n : ℕ) : ((pre g n).det:R) = 7*(normal g n).det := by
  let U := Matrix.of fun i : Fin n => fun j : Fin 2 => lA g (xx^j.val*basis i.val)
  let V := Matrix.of fun i j : Fin n => lB g (basis i.val*basis j.val)
  have t : (Int.castRingHom R).mapMatrix (K (sh g) 2) = top2 := by
    have g2 : (g 2 : R) = -3 := by
      have a := h.ev 0
      simp only [h.zero,h.one,zero_add,mul_zero] at a
      have b := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 16).mpr (show 16 ∣ g 2+3 by omega)
      simpa using eq_neg_of_add_eq_zero_left (show (g 2:R)+3=0 by simpa using b)
    have g3 : (g 3 : R) = 4 := by
      have a := h.od 1
      rw [lag,h.zero] at a
      norm_num at a
      have b := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 16).mpr (show 16 ∣ g 3-4 by omega)
      simpa [sub_eq_zero] using b
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sh,K,top2,h.one,g2,g3]
  have w : (Int.castRingHom R).mapMatrix (pre g n) =
      fromBlocks top2 Uᵀ ((4:R) • U) V := by
    ext (i|i) (j|j)
    · exact congrFun (congrFun t i) j
    · change (zmom (aa g) _ : R) = _
      rw [castMom];rfl
    · change ((4*zmom (aa g) (xx^j.val * basis i.val):ℤ):R) = _
      rw [Int.cast_mul,Int.cast_ofNat,castMom];rfl
    · change (zmom (bb g) _ : R) = _
      rw [castMom];rfl
  have : Invertible top2 := ⟨inv2, by ext i j; fin_cases i <;> fin_cases j <;> decide, topRight⟩
  have d2 : top2.det = 7 := by rw [det_fin_two]; decide
  change (Int.castRingHom R) _ = _
  rw [RingHom.map_det,w,det_fromBlocks₁₁, invOf_eq_right_inv topRight, d2]
  have e : V - ((4:R) • U) * inv2 * Uᵀ = normal g n := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply,
      smul_eq_mul, transpose_apply, U, V, normal, of_apply, form, inv2,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, Fin.val_one, pow_zero,pow_one,one_mul]
    ring_nf
    simp [show (48:R)=0 by decide,show (20:R)=4 by decide]
  rw [e]

end Normalization

/- The previous complete blocks and the quadratic correction modulo sixteen. -/
section Elimination

local notation "PZ" => Polynomial ℤ
local notation "xx" => (Polynomial.X : PZ)
local notation "R" => ZMod 16

private abbrev Idx (j : ℕ) := Fin j × Fin 4

private def old (g : ℕ → ℤ) (j : ℕ) : Matrix (Idx j) (Idx j) R :=
  Matrix.of fun a b => ent g a.1.val a.2.val b.1.val b.2.val

private def crossCol (g : ℕ → ℤ) (j k : ℕ) (a : Idx j) := ent g a.1.val a.2.val j k

private def sch (g : ℕ → ℤ) (j k l : ℕ) : R :=
  ent g j k j l - crossCol g j k ⬝ᵥ ((old g j)⁻¹ *ᵥ crossCol g j l)

private def corner (g : ℕ → ℤ) (j a : ℕ) : Matrix (Fin a) (Fin a) R :=
  Matrix.of fun k l => sch g j k.val l.val

private theorem baseIndex {j : ℕ} (i : Idx j) :
    basis (finProdFinEquiv i).val = v i.1.val i.2.val := by
  change basis (i.2.val+4*i.1.val) = _
  rw [basis,show (i.2.val+4*i.1.val)/4=i.1.val by omega,
    show (i.2.val+4*i.1.val)%4=i.2.val by omega]

private theorem oldDet (g : ℕ → ℤ) (j : ℕ) : (old g j).det = (normal g (j*4)).det := by
  rw [←det_submatrix_equiv_self finProdFinEquiv]
  congr 1
  ext a b
  simp only [normal,old,submatrix_apply,of_apply,baseIndex,ent]

private theorem schDet (g : ℕ → ℤ) (j a : ℕ) (ha : a≤4) (hu : IsUnit (old g j).det) :
    (normal g (j*4+a)).det = (old g j).det * (corner g j a).det := by
  let e : Idx j ⊕ Fin a ≃ Fin (j*4+a) :=
    (Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans finSumFinEquiv
  let C := Matrix.of fun i : Idx j => fun k : Fin a => crossCol g j k.val i
  let D := Matrix.of fun k l : Fin a => ent g j k.val j l.val
  have left (i : Idx j) : basis (e (.inl i)).val = v i.1.val i.2.val := baseIndex i
  have right (k : Fin a) : basis (e (.inr k)).val = v j k.val := by
    change basis (j*4+k.val) = _
    rw [basis,show (j*4+k.val)/4=j by omega,show (j*4+k.val)%4=k.val by omega]
  have eq : (normal g (j*4+a)).submatrix e e = fromBlocks (old g j) C Cᵀ D := by
    ext (i|i) (k|k) <;>
      simp only [normal, submatrix_apply, of_apply, left,right,fromBlocks_apply₁₁,
        fromBlocks_apply₂₁,fromBlocks_apply₁₂,fromBlocks_apply₂₂,transpose_apply,C,D,old,crossCol]
    · rfl
    · rfl
    · exact ent_symm _ _ _ _ _
    · rfl
  let inst := invertibleOfIsUnitDet (old g j) hu
  rw [←det_submatrix_equiv_self e,eq,det_fromBlocks₁₁,invOf_eq_nonsing_inv,Matrix.mul_assoc]
  suffices D-Cᵀ*((old g j)⁻¹*C) = corner g j a by rw [this]
  ext i k
  rw [Matrix.sub_apply,Matrix.mul_apply]
  simp only [Matrix.mul_apply]
  rfl

private theorem symOld (g : ℕ → ℤ) (j : ℕ) : (old g j)ᵀ = old g j := by
  ext a b;exact ent_symm _ _ _ _ _

private theorem schSymm (g : ℕ → ℤ) (j k l : ℕ) : sch g j k l = sch g j l k := by
  rw [sch,sch,ent_symm g j k j l,dotProduct_mulVec,←mulVec_transpose,
      Matrix.transpose_nonsing_inv, symOld,dotProduct_comm]

private theorem pprod {x y : R} (hx : s x=0) (hy : s y=0) : r (x*y)=0 := by
  exact (show ∀ a b : R, s a=0 → s b=0 → r (a*b)=0 by decide) x y hx hy

private theorem replaceParity {x y z : R} (he : s x = s y) (hz : s z=0) : r (x*z)=r (y*z) := by
  have e := pprod (x:=x-y) (by rw [map_sub,he,sub_self]) hz
  rwa [sub_mul,map_sub,sub_eq_zero] at e

private theorem evenVec {ι : Type} [Fintype ι] (A : Matrix ι ι R) {x : ι → R} (hx : ∀ i, s (x i)=0)
    (k : ι) : s ((A *ᵥ x) k)=0 := by
  simp [mulVec,dotProduct,hx]

private theorem fourVec {ι : Type} [Fintype ι] (A : Matrix ι ι R) {x : ι → R} (hx : ∀ i, r (x i)=0)
    (k : ι) : r ((A *ᵥ x) k)=0 := by
  simp [mulVec,dotProduct,hx]

private theorem liftQuadratic {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι R)
    (ha : Aᵀ = A) (hu : IsUnit A.det) (c w : ι → R)
    (hw : ∀ i, s (w i)=0) (hc : ∀ i, r (c i)=r ((A *ᵥ w) i)) :
    c ⬝ᵥ (A⁻¹ *ᵥ c) = w ⬝ᵥ (A *ᵥ w) := by
  let u := c-A *ᵥ w
  have h (i : ι) : r (u i)=0 := by simp [u,hc i]
  have h0 : u ⬝ᵥ (A⁻¹ *ᵥ u) = 0 := by
    apply sum_eq_zero
    intro i _
    exact (show ∀ a b : R, r a=0 → r b=0 → a*b=0 by decide) _ _ (h i) (fourVec _ h i)
  have h1 : 2*(u ⬝ᵥ w) = 0 := by
    rw [dotProduct,mul_sum]
    apply sum_eq_zero
    intro i _
    exact (show ∀ a b : R, r a=0 → s b=0 → 2*(a*b)=0 by decide) _ _ (h i) (hw i)
  have eq : c = u+A *ᵥ w := (sub_add_cancel _ _).symm
  have sym : (A *ᵥ w) ⬝ᵥ (A⁻¹ *ᵥ u) = u ⬝ᵥ w := by
    rw [← ha, mulVec_transpose, ←dotProduct_mulVec, ha, mulVec_mulVec,
      Matrix.mul_nonsing_inv A hu,one_mulVec, dotProduct_comm]
  rw [eq,mulVec_add,mulVec_mulVec,Matrix.nonsing_inv_mul A hu,one_mulVec,add_dotProduct,
    dotProduct_add,dotProduct_add,h0,sym,dotProduct_comm (A *ᵥ w),zero_add,
    ←add_assoc,←two_mul,h1,zero_add]

variable {g : ℕ → ℤ}
private theorem colEven (h : Seq g) (j k : ℕ) (hk : k<4) (i : Idx j) :
    s (crossCol g j k i) = 0 := by
  rw [crossCol,parity h _ _ _ _ (by omega),if_neg i.1.isLt.ne]

private theorem schR (h : Seq g) (j k l : ℕ) (hk : k<4) (hl : l<4) :
    r (sch g j k l) = r (ent g j k j l) := by
  rw [sch,map_sub,dotProduct,map_sum,sum_eq_zero, sub_zero]
  intro i _
  exact pprod (colEven h j k hk i) (evenVec _ (colEven h j l hl) i)

private theorem schS (h : Seq g) (j k l : ℕ) (hk : k<4) (hl : l<4) :
    s (sch g j k l) = pat (k+l) := by
  rw [sr,schR h j k l hk hl,←sr,parity h _ _ _ _ (by omega),if_pos rfl]

private def witness (g : ℕ → ℤ) (j : ℕ) (i : Idx j) :=
  if i.2.val=0 then crossCol g j 0 (i.1,3) else 0

private theorem witnessEven (h : Seq g) (j : ℕ) (i : Idx j) : s (witness g j i) = 0 := by
  unfold witness
  split_ifs
  · exact colEven h j 0 (by omega) _
  · exact map_zero _

private theorem witnessAction (h : Seq g) (j : ℕ) (hj : j%2=1) (i : Idx j) :
    r (crossCol g j 0 i) = r ((old g j *ᵥ witness g j) i) := by
  rw [mulVec,dotProduct,Fintype.sum_prod_type,map_sum,sum_eq_single i.1]
  · rw [map_sum,sum_eq_single (0:Fin 4)]
    · have e : s (old g j i (i.1,0)) = s (if i.2.val=3 then 1 else 0) := by
        change s (ent g _ _ _ 0) = _
        rw [parity h _ _ _ _ (by omega),if_pos rfl]
        unfold pat
        split_ifs <;> first | omega | simp
      rw [replaceParity e (witnessEven h _ _)]
      rcases i with ⟨a,k⟩
      fin_cases k
      · change r (ent g a.val 0 j 0) = r (0*_)
        rw [evenEntry h _ _ _ _ (by omega),if_neg (by omega),zero_mul,map_zero]
      · change r (ent g a.val 1 j 0) = r (0*_)
        rw [oddEntry h,if_neg a.isLt.ne, if_neg (by omega : ¬j%2=0),mul_zero,zero_mul,
          map_zero,map_zero,zero_add]
      · change r (ent g a.val 2 j 0) = r (0*_)
        rw [evenEntry h _ _ _ _ (by omega),if_neg (by omega),zero_mul,map_zero]
      · change r (crossCol g j 0 (a,3)) = r (1*crossCol g j 0 (a,3))
        rw [one_mul]
    · intro b _ hb
      have hz : b.val ≠ 0 := by omega
      simp [witness,hz]
    · simp
  · intro a _ ha
    rw [map_sum]
    apply sum_eq_zero
    intro b _
    have hn : i.1.val≠a.val := fun e => ha (Fin.ext e.symm)
    apply pprod _ (witnessEven h _ _)
    exact (parity h i.1.val i.2.val a.val b.val (by omega)).trans (if_neg hn)
  · simp

private theorem killFour {x y : R} (hx : r x=0) (hy : r y=0) : x*y=0 := by
  exact (show ∀ a b : R, r a=0 → r b=0 → a*b=0 by decide) x y hx hy
private theorem midKill {x y z : R} (hx : s x=0) (hy : r y=0) (hz : s z=0) : x*(y*z)=0 := by
  rw [mul_left_comm]; exact killFour hy (pprod hx hz)
private theorem eight {x y : R} (hx : r x=2) (hy : r y=2) : x*(y*x)=8 :=
  (show ∀ a b : R, r a=2 → r b=2 → a*(b*a)=8 by decide) _ _ hx hy

private theorem witnessEval (h : Seq g) (j : ℕ) (hj : j%2=1) :
    witness g j ⬝ᵥ (old g j *ᵥ witness g j) = 8 := by
  let a : Fin j := ⟨j-1,by omega⟩
  let q : Idx j := (a,0)
  have ha : a.val+1=j := by simp [a]; omega
  have he : a.val%2=0 := by omega
  have van (i k : Idx j) (hi : i ≠ q) :
      witness g j i*(old g j i k*witness g j k)=0 := by
    by_cases ei : i.2.val=0
    · by_cases ek : k.2.val=0
      · have en : i.1.val+1 ≠ j := by
          intro hh
          exact hi (Prod.ext (Fin.ext (by change i.1.val=a.val;omega)) (Fin.ext ei))
        have e : r (old g j i k) = if i.1.val%2=0 ∧ k.1.val%2=0 then 2 else 0 :=
          evenEntry h _ _ _ _ (by omega)
        by_cases h0 : i.1.val%2=0 ∧ k.1.val%2=0
        · have hw : r (witness g j i)=0 := by
            rw [witness,if_pos ei]
            exact (thirdEntry h i.1.val j h0.1 hj i.1.isLt).trans (if_neg en)
          exact killFour hw (pprod ((parity h i.1.val i.2.val k.1.val k.2.val (by omega)).trans
            (by simp [ei,ek,pat])) (witnessEven h _ _))
        · exact midKill (witnessEven h _ _) (e.trans (if_neg h0)) (witnessEven h _ _)
      · simp [witness,ek]
    · simp [witness,ei]
  rw [dotProduct,sum_eq_single q]
  · rw [mulVec,dotProduct,mul_sum,sum_eq_single q]
    · apply eight
      · exact (thirdEntry h a.val j he hj a.isLt).trans (if_pos ha)
      · exact (evenEntry h a.val 0 a.val 0 (by decide)).trans (if_pos ⟨he,he⟩)
    · intro i _ hi
      rw [show old g j q i = old g j i q from ent_symm _ _ _ _ _,
        mul_comm (old g j i q),←mul_assoc,mul_comm (witness g j q),mul_assoc,
        mul_comm (witness g j q),van i q hi]
    · simp
  · intro i _ hi
    rw [mulVec,dotProduct,mul_sum]
    exact sum_eq_zero (fun k _ => van i k hi)
  · simp

private theorem hardPivot (h : Seq g) (j : ℕ) (hu : IsUnit (old g j).det) (hj : j%2=1) :
    sch g j 0 0 = 8 := by
  rw [sch,diagOdd h j hj, liftQuadratic _ (symOld g j) hu _ _ (witnessEven h j)
    (witnessAction h j hj),witnessEval h j hj]
  decide

end Elimination

/- The leading corners and the valuation of the original integer determinant. -/
section Conclusion

local notation "PZ" => Polynomial ℤ
local notation "xx" => (Polynomial.X : PZ)
local notation "R" => ZMod 16

private theorem unitOdd {x : R} (h : s x=1) : IsUnit x := by
  have e := (show ∀ a : R, s a=1 → a*a^3=1 by decide) x h
  exact ⟨⟨x,x^3,e,(mul_comm _ _).trans e⟩,rfl⟩

variable {g : ℕ → ℤ}
private theorem fourDet (h : Seq g) (j : ℕ) : s (corner g j 4).det = 1 := by
  rw [RingHom.map_det]
  have e : s.mapMatrix (corner g j 4) = Matrix.of (fun i k : Fin 4 => pat (i.val+k.val)) := by
    ext i k
    exact schS h j _ _ i.isLt k.isLt
  rw [e,det_succ_row_zero,Fin.sum_univ_four]
  simp only [det_fin_three]
  decide

private theorem allUnit (h : Seq g) (j : ℕ) : s (old g j).det = 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [oldDet,Nat.succ_mul,schDet _ _ _ le_rfl (unitOdd ih),map_mul,ih,fourDet h,one_mul]

private theorem diagR (h : Seq g) (j k l : ℕ) (hk : k<4) (hl : l<4) (he : (k+l)%2=0) :
    r (sch g j k l) = if j%2=0 then 2 else 0 := by
  rw [schR h j k l hk hl,evenEntry h _ _ _ _ he]
  simp only [and_self]

private theorem pairR (h : Seq g) (j : ℕ) : r (sch g j 0 1) = if j%2=0 then 0 else 2 := by
  rw [schSymm,schR h j 1 0 (by decide) (by decide),oddEntry h]
  split_ifs <;> first | omega | decide

private theorem oneDet (h : Seq g) (j : ℕ) :
    if j%2=0 then r (corner g j 1).det=2 else (corner g j 1).det=8 := by
  rw [det_fin_one]
  split_ifs with e
  · exact (diagR h j 0 0 (by decide) (by decide) (by decide)).trans (if_pos e)
  · exact hardPivot h j (unitOdd (allUnit h j)) (by omega)

private theorem twoDet (h : Seq g) (j : ℕ) : 2*(corner g j 2).det=8 := by
  rw [det_fin_two]
  change 2*(sch g j 0 0 * sch g j 1 1 - sch g j 0 1 * sch g j 1 0)=8
  rw [schSymm g j 1 0, mul_sub]
  have a := diagR h j 0 0 (by decide) (by decide) (by decide)
  have b := diagR h j 1 1 (by decide) (by decide) (by decide)
  have c := pairR h j
  have e : ∀ x y : R, r x=2 → r y=2 → 2*(x*y)=8 := by decide
  split_ifs at a b c
  · rw [e _ _ a b,killFour c c,mul_zero,sub_zero]
  · rw [killFour a b,e _ _ c c];decide

private theorem threeDet (h : Seq g) (j : ℕ) :
    if j%2=0 then r (corner g j 3).det=2 else (corner g j 3).det=8 := by
  rw [det_fin_three]
  let a := sch g j 0 0
  let b := sch g j 0 1
  let c := sch g j 0 2
  let d₀ := sch g j 1 1
  let e := sch g j 1 2
  let f := sch g j 2 2
  have hb : r b = if j%2=0 then 0 else 2 := pairR h j
  have hc : r c = if j%2=0 then 2 else 0 := diagR h j 0 2 (by decide) (by decide) (by decide)
  have hd : r d₀ = if j%2=0 then 2 else 0 := diagR h j 1 1 (by decide) (by decide) (by decide)
  have hf : r f = if j%2=0 then 2 else 0 := diagR h j 2 2 (by decide) (by decide) (by decide)
  have he : s e = 1 := schS h j 1 2 (by decide) (by decide)
  have t : (corner g j 3) 1 0 = b := schSymm g j 1 0
  have u : (corner g j 3) 2 0 = c := schSymm g j 2 0
  have w : (corner g j 3) 2 1 = e := schSymm g j 2 1
  rw [t,u,w]
  let z := a*d₀*f-a*e*e-b*b*f+b*e*c+c*b*e-c*d₀*c
  change if j%2=0 then r z=2 else z=8
  split_ifs at hb hc hd hf ⊢ with hj
  · have ha : r a=2 := (diagR h j 0 0 (by decide) (by decide) (by decide)).trans (if_pos hj)
    simp only [z,map_sub,map_add,map_mul,ha,hb,hc,hd,hf]
    rw [sr] at he
    generalize r e = x at *
    exact (show ∀ x : ZMod 4, red x=1 →
      2*2*2-2*x*x-0*0*2+0*x*2+2*0*x-2*2*2=2 by decide) x he
  · have ha : a=8 := hardPivot h j (unitOdd (allUnit h j)) (by omega)
    have bec : b*e*c+c*b*e = 0 := by
      rw [show b*e*c+c*b*e=2*(b*c)*e by ring]
      rw [(show ∀ x y : R, r x=2 → r y=0 → 2*(x*y)=0 by decide) b c hb hc, zero_mul]
    have eb : s b=0 := by rw [sr,hb];decide
    have hbf := killFour (pprod eb eb) hf
    unfold z
    rw [add_assoc, bec,ha,mul_assoc (8:R) d₀,killFour hd hf,killFour hc hd,
       hbf,(show ∀ x : R, s x=1 → 8*x*x=8 by decide) e he]
    simp
    decide

/-- Period-eight correction, indexed by the original Hankel order. -/
def excess (n : ℕ) : ℕ :=
  match n%8 with
  | 0 => 2
  | 1 => 3
  | 2 => 0
  | 3 => 1
  | 4 => 2
  | 5 => 1
  | 6 => 0
  | _ => 3

private def scale (e : ℕ) := (2:R)^(3-e)
private theorem oddScale (x : R) : s x=1 → x*8=8 := by revert x;decide
private theorem twiceScale (x : R) : r x=2 → 4*x=8 := by revert x;decide

private theorem scaledNorm (h : Seq g) (j a : ℕ) (ha : a<4) :
    scale (excess (2+(j*4+a))) * (normal g (j*4+a)).det = 8 := by
  have hu := allUnit h j
  have mult (e z : R) (he : e*z=8) : e*((old g j).det*z)=8 := by
    rw [mul_left_comm,he,oddScale _ hu]
  have hx : (j*4)%8 = if j%2=0 then 0 else 4 := by split_ifs <;> omega
  interval_cases a
  · rw [Nat.add_zero,←oldDet]
    have eq : excess (2+j*4)=0 := by
      unfold excess
      rcases (show (2+j*4)%8=2 ∨ (2+j*4)%8=6 by omega) with a|a <;> rw [a] <;> rfl
    rw [eq,mul_comm]; exact oddScale _ hu
  · rw [schDet _ _ _ (by decide) (unitOdd hu)]
    apply mult
    have z := oneDet h j
    split_ifs at z with hj
    · rw [excess,show (2+(j*4+1))%8=3 by omega]
      exact twiceScale _ z
    · rw [excess,show (2+(j*4+1))%8=7 by omega,z]
      decide
  · rw [schDet _ _ _ (by decide) (unitOdd hu)]
    apply mult
    have eq : excess (2+(j*4+2))=2 := by
      unfold excess
      rcases (show (2+(j*4+2))%8=4 ∨ (2+(j*4+2))%8=0 by omega) with a|a <;> rw [a] <;> rfl
    rw [eq];exact twoDet h j
  · rw [schDet _ _ _ (by decide) (unitOdd hu)]
    apply mult
    have z := threeDet h j
    split_ifs at z with hj
    · rw [excess,show (2+(j*4+3))%8=5 by omega]
      exact twiceScale _ z
    · rw [excess,show (2+(j*4+3))%8=1 by omega,z]
      decide

private theorem scaledVal (z : ℤ) (e : ℕ) (he : e ≤ 3) (hz : scale e * (z:R) = 8) :
    z ≠ 0 ∧ padicValInt 2 z = e := by
  have hz : (((2:ℤ)^(3-e)*z:ℤ):R) = ((8:ℤ):R) := by
    simpa only [scale,Int.cast_mul,Int.cast_pow,Int.cast_ofNat] using hz
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hz
  have a := padicValInt_dvd_iff (p:=2) e z
  have b := padicValInt_dvd_iff (p:=2) (e+1) z
  interval_cases e <;> norm_num at hz a b <;> omega

private theorem detVal (h : Seq g) (n : ℕ) : detK (sh g) (2+n) ≠ 0 ∧
    padicValInt 2 (detK (sh g) (2+n)) = 2*n + excess (2+n) := by
  have norm : scale (excess (2+n)) * (normal g n).det = 8 := by
    obtain ⟨j,a,h₀,h₁⟩ : ∃ j a, n=j*4+a ∧ a<4 := ⟨n/4,n%4,by omega,by omega⟩
    rw [h₀];exact scaledNorm h j a h₁
  have e : scale (excess (2+n))*((pre g n).det:R) = 8 := by
    rw [reduce h,mul_left_comm,norm]
    decide
  have le : excess (2+n)≤3 := by unfold excess;split <;> decide
  have ⟨hne,hv⟩ := scaledVal _ _ le e
  have hp : (4:ℤ)^n ≠ 0 := by positivity
  rw [divide h]
  refine ⟨mul_ne_zero hp hne,?_⟩
  rw [padicValInt.mul hp hne,hv]
  congr 1
  have ep : padicValNat 2 4 = 2 := padicValNat.prime_pow 2
  rw [padicValInt,Int.natAbs_pow,padicValNat.pow,show (4:ℤ).natAbs=4 by decide,ep,mul_comm]

/-- The shifted series obtained by deleting the constant coefficient of the product. -/
def f (ρ : Polynomial ℤ) : PowerSeries ℤ := PowerSeries.mk fun i => coeff (i+1) (G ρ)

/-- Identification of the shift with the series in Part D. -/
theorem shift_identity {ρ : Polynomial ℤ} (hc : ρ.coeff 0 = 1) :
    X * f ρ = G ρ - 1 := by
  ext i
  cases i with
  | zero => simp [coeff_zero_eq_constantCoeff,(mahler_eq hc).1]
  | succ i => simp [coeff_succ_X_mul,f]

#print axioms shift_identity

/-- Han's Conjecture 2.8, including the uniqueness of the zero. -/
theorem han_D1 (ρ : Polynomial ℤ) (hc : ρ.coeff 0 = 1) (h1 : ρ.coeff 1 = 0)
    (hρ : ρ.map (Int.castRingHom (ZMod 64)) =
      1 - Polynomial.C 3 * Polynomial.X^2 + Polynomial.C 4 * Polynomial.X^3) :
    (∀ n : ℕ, 2 ≤ n → H (f ρ) n ≠ 0 ∧
      padicValInt 2 (H (f ρ) n) = 2*n - 4 + excess n) ∧
    (∀ n : ℕ, H (f ρ) n = 0 ↔ n=1) := by
  let g := fun i => coeff i (G ρ)
  have h : Seq g := seqG hc h1 hρ
  have e (n) : H (f ρ) n = detK (sh g) n := by simp [H,f,detK,K,sh,g]
  have result (n : ℕ) (hn : 2≤n) : H (f ρ) n ≠ 0 ∧
      padicValInt 2 (H (f ρ) n) = 2*n - 4 + excess n := by
    obtain ⟨m,rfl⟩ : ∃ m, n=2+m := ⟨n-2,by omega⟩
    rw [e,show 2*(2+m)-4=2*m by omega]
    exact detVal h m
  refine ⟨result,?_⟩
  rintro (_|_|n)
  · simp [H]
  · rw [e,detK,det_fin_one]
    exact iff_of_true h.one rfl
  · exact iff_of_false (result _ (by omega)).1 (by omega)

#print axioms han_D1

end Conclusion

end HanD1
