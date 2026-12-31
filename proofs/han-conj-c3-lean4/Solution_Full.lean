import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.PiTopology
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Topology.Instances.Int
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open Filter PowerSeries PowerSeries.WithPiTopology Matrix
open scoped Topology PowerSeries.WithPiTopology BigOperators
set_option maxHeartbeats 800000
noncomputable section
namespace HanC3

/-!
# Han, Conjecture 2.7 (after a graft)

The first section constructs the product, proves its functional equation,
and reduces the allowed polynomials to two coefficient congruences.
The binary determinant argument uses the trace of a matrix times its
adjugate. Integer block equations then give the correction modulo eight.
Finite enumeration is confined to elementary arithmetic on scalar residues.
-/

/-- The factors of the unbounded Mahler product. -/
def factor (ρ : Polynomial ℤ) (k : ℕ) : PowerSeries ℤ :=
  expand (2 ^ k) (by positivity) (ρ : PowerSeries ℤ)

/-- The Mahler product in the coefficientwise topology. -/
def G (ρ : Polynomial ℤ) : PowerSeries ℤ := ∏' k : ℕ, factor ρ k

/-- Remove the constant coefficient and shift down by one. -/
def f (ρ : Polynomial ℤ) : PowerSeries ℤ :=
  PowerSeries.mk fun k => coeff (k + 1) (G ρ)

/-- Hankel determinant with zero-based indices. -/
def H (F : PowerSeries ℤ) (n : ℕ) : ℤ :=
  (Matrix.of fun i j : Fin n => coeff (i.val + j.val) F).det

/-- The excess at residues 0, 1, 2, 3 is 1, 0, 2, 0 respectively. -/
def E (n : ℕ) : ℕ := if n % 4 = 0 then 1 else if n % 4 = 2 then 2 else 0

private theorem tends (ρ : Polynomial ℤ) (h0 : ρ.coeff 0 = 1) :
    Multipliable (factor ρ) := by
  have hh : 1 ≤ ((ρ : PowerSeries ℤ) - 1).order :=
    one_le_order_iff_constCoeff_eq_zero.mpr (by simp [h0])
  let b := fun k : ℕ => expand (2 ^ k) (by positivity) ((ρ : PowerSeries ℤ) - 1)
  have ht : Tendsto (fun k => (b k).order) atTop (𝓝 ⊤) := by
    refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun n =>
      eventually_atTop.mpr ⟨n, fun m hm => ?_⟩
    dsimp [b]
    rw [order_expand, nsmul_eq_mul]
    apply lt_of_lt_of_le (b := ((2 ^ m : ℕ) : ℕ∞))
    · exact_mod_cast hm.trans_lt Nat.lt_two_pow_self
    · exact le_mul_of_one_le_right' hh
  simpa [b, factor] using! multipliable_one_add_of_tendsto_order_atTop_nhds_top ℤ ht

/-- Convergence in the coefficientwise topology. -/
theorem product_converges (ρ : Polynomial ℤ) (h0 : ρ.coeff 0 = 1) :
    HasProd (factor ρ) (G ρ) := (tends ρ h0).hasProd

private theorem initial (ρ : Polynomial ℤ) (h0 : ρ.coeff 0 = 1) :
    coeff 0 (G ρ) = 1 := by
  rw [coeff_zero_eq_constantCoeff, G, (tends ρ h0).map_tprod _ (continuous_constantCoeff ℤ)]
  simp [factor, h0]

/-- This identity characterizes the shift used for the Hankel determinants. -/
theorem shifted (ρ : Polynomial ℤ) (h0 : ρ.coeff 0 = 1) : X * f ρ = G ρ - 1 := by
  ext k
  cases k with
  | zero => simp only [coeff_zero_X_mul, map_sub, initial ρ h0, coeff_zero_one, sub_self]
  | succ k => simp [coeff_succ_X_mul, f]

private theorem functional (ρ : Polynomial ℤ) (h0 : ρ.coeff 0 = 1) :
    G ρ = (ρ : PowerSeries ℤ) * expand 2 (by decide) (G ρ) := by
  let e := expand (R := ℤ) 2 (by decide)
  have he : Continuous e := by
    apply continuous_iff_continuousAt.mpr
    intro a
    rw [ContinuousAt, tendsto_iff_coeff_tendsto]
    intro d
    simp only [e, coeff_expand]
    by_cases h : 2 ∣ d
    · simp only [if_pos h]
      exact (continuous_coeff ℤ _).continuousAt
    · simp only [if_neg h]
      exact tendsto_const_nhds
  have hs : (fun k => factor ρ (k + 1)) = fun k => e (factor ρ k) := by
    funext k
    simp only [factor, e, pow_succ']
    exact PowerSeries.expand_mul 2 (by decide) (2^k) (by positivity) _
  have hf : Multipliable (fun k => factor ρ (k + 1)) := by
    rw [hs]
    exact (tends ρ h0).map e he
  change (∏' k, factor ρ k) = _ * e (∏' k, factor ρ k)
  rw [(tends ρ h0).map_tprod e he, tprod_eq_zero_mul' hf, hs]
  simp [factor]

/-- Congruence in the polynomial ring. -/
def Allowed (ρ : Polynomial ℤ) : Prop :=
  (64 : Polynomial ℤ) ∣ ρ - (1 - 4 * Polynomial.X - 4 * Polynomial.X ^ 2)

/-- Equivalence with the coefficientwise formulation, including degrees past the support. -/
theorem allowed_iff (ρ : Polynomial ℤ) : Allowed ρ ↔
    ∀ i, ρ.coeff i ≡ (1 - 4 * Polynomial.X - 4 * Polynomial.X ^ 2 : Polynomial ℤ).coeff i
      [ZMOD 64] := by
  unfold Allowed
  rw [show (64 : Polynomial ℤ) = Polynomial.C (64 : ℤ) by simp,
    Polynomial.C_dvd_iff_dvd_coeff]
  apply forall_congr'
  intro i
  rw [Polynomial.coeff_sub, Int.modEq_comm, Int.modEq_iff_dvd]

private structure Rec (g : ℕ → ℤ) : Prop where
  init : g 0 = 1
  odd (k : ℕ) : 64 ∣ g (2 * k + 1) + 4 * g k
  even (k : ℕ) : 64 ∣ g (2 * k + 2) - g (k + 1) + 4 * g k

private theorem recG (ρ : Polynomial ℤ) (h0 : ρ.coeff 0 = 1) (hρ : Allowed ρ) :
    Rec (fun k => coeff k (G ρ)) := by
  obtain ⟨P,hP⟩ := hρ
  let A := expand 2 (by decide) (G ρ)
  let W := (P : PowerSeries ℤ) * A
  have eq : G ρ = A - C 4 * (X * A) - C 4 * (X * (X * A)) + C 64 * W := by
    have hr : (ρ : PowerSeries ℤ) - (1 - 4 * X - 4 * X ^ 2) = 64 * (P : PowerSeries ℤ) := by
      have hh := congrArg (Polynomial.coeToPowerSeries.ringHom (R := ℤ)) hP
      simp only [map_sub, map_mul, map_pow, map_ofNat, map_one,
        Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X] at hh
      exact hh
    rw [functional ρ h0, sub_eq_iff_eq_add.mp hr]
    change (_ : PowerSeries ℤ) * A = _
    simp only [map_ofNat, W]
    ring
  have ho (k : ℕ) : coeff (2*k+1) A = 0 :=
    coeff_expand_of_not_dvd _ _ _ (by omega)
  have he (k : ℕ) : coeff (2*k) A = coeff k (G ρ) := coeff_expand_mul _ _ _ _
  refine ⟨initial ρ h0, fun k => ⟨coeff (2*k+1) W, ?_⟩, fun k => ⟨coeff (2*k+2) W, ?_⟩⟩
  · conv_lhs => lhs; rw [eq]
    have hx : coeff (2*k) (X*A) = 0 := by
      cases k with
      | zero => exact coeff_zero_X_mul _
      | succ k => rw [show 2*(k+1) = 2*k+1+1 by omega, coeff_succ_X_mul, ho]
    rw [map_add, map_sub, map_sub, coeff_C_mul, coeff_C_mul, coeff_C_mul, ho,
      coeff_succ_X_mul, coeff_succ_X_mul, hx, he]
    ring
  · conv_lhs => lhs; lhs; rw [eq]
    have he' : coeff (2*k+2) A = coeff (k+1) (G ρ) := by
      rw [show 2*k+2 = 2*(k+1) by omega, he]
    rw [map_add, map_sub, map_sub, coeff_C_mul, coeff_C_mul, coeff_C_mul, he',
      show 2*k+2 = 2*k+1+1 by omega, coeff_succ_X_mul, coeff_succ_X_mul, ho,
      coeff_succ_X_mul, he]
    ring

/- The adjusted integer moments. The original constant moment differs by -4. -/
private def a (g : ℕ → ℤ) (k : ℕ) : ℤ := (g (k+1) + (if k = 0 then 4 else 0)) / 8

private def t (g : ℕ → ℤ) (k : ℕ) : ZMod 2 := a g (2*k+1)

private structure Binary (u : ℕ → ZMod 2) : Prop where
  zero : u 0 = 1
  odd (k : ℕ) : u (2*k+1) = u k
  even (k : ℕ) : u (2*k+2) = 0

variable {g : ℕ → ℤ}

private theorem Rec.first (h : Rec g) : 64 ∣ g 1 + 4 := by
  simpa [h.init] using h.odd 0

private theorem Rec.eight (h : Rec g) (n : ℕ) (hn : 2 ≤ n) : 8 ∣ g n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have h1 := h.first
    have h0 := h.init
    rcases Nat.even_or_odd n with ⟨l,he⟩ | ⟨l,ho⟩
    · cases l with
      | zero => omega
      | succ k =>
        rw [show n = 2*k+2 by omega]
        have hw := h.even k
        by_cases z : k = 0
        · subst k; norm_num at hw ⊢
          obtain ⟨u,hu⟩ := hw
          obtain ⟨v,hv⟩ := h1
          omega
        have h2 := ih (k+1) (by omega) (by omega)
        by_cases w : k = 1
        · subst k; omega
        have h3 := ih k (by omega) (by omega)
        omega
    · rw [show n = 2*l+1 by omega]
      have hw := h.odd l
      by_cases w : l = 1
      · subst l; omega
      have h3 := ih l (by omega) (by omega)
      omega

private theorem Rec.four (h : Rec g) (n : ℕ) (hn : 1 ≤ n) : 4 ∣ g n := by
  by_cases h1 : n = 1
  · subst n; have := h.first; omega
  have := h.eight n (by omega)
  omega

private theorem Rec.normalize (h : Rec g) (i : ℕ) :
    g (i+1) = 8 * a g i - (if i = 0 then 4 else 0) := by
  unfold a
  split
  · subst i; obtain ⟨u,hu⟩ := h.first; norm_num; omega
  · have := h.eight (i+1) (by omega); omega

private theorem Rec.binary (h : Rec g) : Binary (t g) := by
  constructor
  · change (a g 1 : ZMod 2) = ↑(1 : ℤ)
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
    have h0 := h.init
    have h1 := h.first
    have h2 := h.even 0
    have hv := h.normalize 1
    norm_num at h2 hv ⊢
    omega
  · intro k
    unfold t
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
    obtain ⟨y,hh⟩ := h.even (2*k+1)
    obtain ⟨x,hl⟩ := h.four (2*k+1) (by omega)
    have hb := h.normalize (2*k+1)
    have ht := h.normalize (2*(2*k+1)+1)
    simp only [Nat.succ_ne_zero, if_false] at hb ht
    norm_num
    rw [show 2*(2*k+1)+2 = 2*(2*k+1)+1+1 by omega, ht, hb, hl] at hh
    exact ⟨x-4*y, by omega⟩
  · intro k
    unfold t
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    obtain ⟨y,hh⟩ := h.even (2*k+2)
    obtain ⟨z,ho⟩ := h.odd (k+1)
    rw [show 2*(k+1)+1 = 2*k+2+1 by omega] at ho
    obtain ⟨x,hl⟩ := h.four (k+1) (by omega)
    obtain ⟨w,hb⟩ := h.eight (2*k+2) (by omega)
    have ht := h.normalize (2*(2*k+2)+1)
    simp only [Nat.succ_ne_zero, if_false] at ht
    norm_num
    rw [show 2*(2*k+2)+2 = 2*(2*k+2)+1+1 by omega, ht, hb] at hh
    rw [hl] at ho
    exact ⟨4*y+4*z-x-2*w, by omega⟩

private theorem Rec.same (h : Rec g) (k : ℕ) : 2 ∣ a g (2*k) := by
  have ht := h.normalize (2*k)
  have hh := h.odd k
  by_cases hk : k = 0
  · subst k; obtain ⟨u,hu⟩ := hh; norm_num [h.init] at ht hu ⊢; omega
  · have := h.four k (by omega)
    rw [if_neg (by omega)] at ht
    omega

private theorem Rec.off (h : Rec g) (k : ℕ) (hk : 2 ≤ k) : 4 ∣ a g (2*k) := by
  have ht := h.normalize (2*k)
  rw [if_neg (by omega)] at ht
  have hh := h.odd k
  have := h.eight k hk
  omega

private theorem Rec.diag (h : Rec g) (k : ℕ) :
    (a g (2*(2*k+1)) : ZMod 8) = if k = 0 then 2 else 0 := by
  have ht := h.normalize (2*(2*k+1))
  rw [if_neg (by omega)] at ht
  have hh := h.odd (2*k+1)
  split
  · subst k
    have := h.first
    rw [show (2 : ZMod 8) = ↑(2 : ℤ) by norm_num, ZMod.intCast_eq_intCast_iff_dvd_sub]
    norm_num at ht hh ⊢
    omega
  · have hl := h.four k (by omega)
    have ho := h.odd k
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    norm_num
    omega

/- Two elementary tools for the Hankel matrices. -/
private theorem diagonalSum {I R : Type} [DecidableEq I] [AddCommMonoid R]
    (b : I → I → R) (hb : ∀ i j, i ≠ j → b i j + b j i = 0) (s : Finset I) :
    (∑ i ∈ s, ∑ j ∈ s, b i j) = ∑ i ∈ s, b i i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi, Finset.sum_add_distrib, ih]
    have h : (∑ j ∈ s, b i j) + ∑ j ∈ s, b j i = 0 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun j hj => hb i j (by rintro rfl; contradiction)
    rw [← add_assoc, add_assoc (b i i), h, add_zero]

private def hank {R : Type} (u : ℕ → R) (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => u (i.val + j.val)

private theorem hank_symm {R : Type} (u : ℕ → R) (n : ℕ) :
    (hank u n).IsSymm := by
  ext i j
  simp only [transpose_apply, hank, of_apply, Nat.add_comm]

private def ev {n p : ℕ} (h : 2*p ≤ n+1) (i : Fin p) : Fin n :=
  ⟨2*i.val, by omega⟩

private def od {n q : ℕ} (h : 2*q ≤ n) (i : Fin q) : Fin n :=
  ⟨2*i.val+1, by omega⟩

private def splitFin {n p q : ℕ} (he : 2*p ≤ n+1) (ho : 2*q ≤ n) (hs : p+q = n) :
    Fin p ⊕ Fin q ≃ Fin n :=
  Equiv.ofBijective (Sum.elim (ev he) (od ho)) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by simp [hs]⟩
    rintro (i|i) (j|j) hij <;> simp only [Sum.elim_inl, Sum.elim_inr, ev, od,
      Fin.mk.injEq] at hij
    · exact congrArg Sum.inl (Fin.ext (by omega))
    · omega
    · omega
    · exact congrArg Sum.inr (Fin.ext (by omega)))

private theorem paritySum {n m : ℕ} (hn : n = 2*m) (v : Fin n → ℤ) :
    (∑ i, v i) = (∑ i : Fin m, v (ev (by omega) i)) + ∑ i : Fin m, v (od (by omega) i) := by
  let e := splitFin (n := n) (p := m) (q := m) (by omega) (by omega) (by omega)
  rw [← e.sum_comp v, Fintype.sum_sum_type]
  rfl

/- The only nonzero diagonal entry of the binary Hankel matrix is the first.
   Pairing symmetric terms in the trace leaves one adjugate entry. -/
private theorem corner {u : ℕ → ZMod 2} (hu : Binary u) (m : ℕ) [NeZero m] :
    (hank u m).adjugate 0 0 = (m : ZMod 2) * (hank u m).det := by
  let K := hank u m
  have hK := hank_symm u m
  let b := fun i j : Fin m => K i j * K.adjugate j i
  have hb : ∀ i j, i ≠ j → b i j + b j i = 0 := by
    intro i j _
    dsimp only [b, K]
    rw [hK.apply i j, hK.adjugate.apply i j]
    exact (show ∀ x : ZMod 2, x + x = 0 by decide) _
  have hd (i : Fin m) : b i i = if i = 0 then K.adjugate 0 0 else 0 := by
    by_cases hi : i = 0
    · subst i; simp [b, K, hank, hu.zero]
    · rw [if_neg hi]
      have h : K i i = 0 := by
        have hi0 : i.val ≠ 0 := fun hh => hi (Fin.ext hh)
        change u (i.val+i.val) = 0
        rw [show i.val+i.val = 2*(i.val-1)+2 by omega, hu.even]
      simp [b, h]
  have htr (i : Fin m) : (∑ j, b i j) = K.det :=
    (det_eq_sum_mul_adjugate_row K i).symm
  have hh := diagonalSum b hb Finset.univ
  simp only [htr, hd, Fintype.sum_ite_eq', Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hh
  exact hh.symm

private theorem tail_det {R : Type} [CommRing R] (u : ℕ → R) (m : ℕ) :
    (hank u (m+1)).adjugate 0 0 = (hank (fun k => u (k+2)) m).det := by
  rw [adjugate_fin_succ_eq_det_submatrix]
  simp only [Fin.val_zero, Nat.zero_add, pow_zero, one_mul, Fin.succAbove_zero]
  congr 1
  ext i j
  change u (i.val+1+(j.val+1)) = u (i.val+j.val+2)
  congr 1
  omega

private theorem cross (v : ℕ → ZMod 2) (m : ℕ)
    (hz : ∀ k, v (2*k+2) = 0)
    (hc : (hank (fun k => v (2*k+1)) m).det = 1) :
    (hank v (2*m)).det = 1 := by
  let e := splitFin (n := 2*m) (p := m) (q := m) (by omega) (by omega) (by omega)
  let B := hank (fun k => v (2*k+1)) m
  let A := hank (fun k => v (2*k)) m
  let N := (hank v (2*m)).submatrix e e
  let s := Equiv.sumComm (Fin m) (Fin m)
  have hn : N.submatrix id s = Matrix.fromBlocks B A 0 B := by
    ext (i|i) (j|j)
    · change v (2*i.val + (2*j.val+1)) = v (2*(i.val+j.val)+1)
      congr 1; omega
    · change v (2*i.val + 2*j.val) = v (2*(i.val+j.val))
      congr 1; omega
    · change v (2*i.val+1 + (2*j.val+1)) = 0
      rw [show 2*i.val+1+(2*j.val+1) = 2*(i.val+j.val)+2 by omega, hz]
    · change v (2*i.val+1 + 2*j.val) = v (2*(i.val+j.val)+1)
      congr 1; omega
  have hh := congrArg Matrix.det hn
  rw [det_permute', det_fromBlocks_zero₂₁, show B.det = 1 from hc, one_mul] at hh
  have h₁ : N.det ≠ 0 := by
    intro h
    rw [h, mul_zero] at hh
    exact zero_ne_one hh
  have h₂ : N.det = 1 := (show ∀ x : ZMod 2, x ≠ 0 → x = 1 by decide) _ h₁
  simpa only [N, det_submatrix_equiv_self] using h₂

private theorem shifted_det {u : ℕ → ZMod 2} (hu : Binary u) {p q n : ℕ}
    (he : 2*p ≤ n+1) (ho : 2*q ≤ n) (hs : p+q=n)
    (hp : (hank u p).det = 1) (hq : (hank (fun k => u (k+1)) q).det = 1) :
    (hank (fun k => u (k+1)) n).det = 1 := by
  let e := splitFin he ho hs
  let v := fun k => u (k+1)
  have hn : (hank v n).submatrix e e =
      Matrix.fromBlocks (hank u p) 0 0 (hank v q) := by
    ext (i|i) (j|j)
    · change u (2*i.val+2*j.val+1) = u (i.val+j.val)
      rw [show 2*i.val+2*j.val+1 = 2*(i.val+j.val)+1 by omega, hu.odd]
    · change u (2*i.val+(2*j.val+1)+1) = 0
      rw [show 2*i.val+(2*j.val+1)+1 = 2*(i.val+j.val)+2 by omega, hu.even]
    · change u (2*i.val+1+2*j.val+1) = 0
      rw [show 2*i.val+1+2*j.val+1 = 2*(i.val+j.val)+2 by omega, hu.even]
    · change u (2*i.val+1+(2*j.val+1)+1) = u (i.val+j.val+1)
      rw [show 2*i.val+1+(2*j.val+1)+1 = 2*(i.val+j.val+1)+1 by omega, hu.odd]
  change (hank v n).det = 1
  rw [← det_submatrix_equiv_self e, hn, det_fromBlocks_zero₂₁, hp, show (hank v q).det = 1 from hq,
    one_mul]

/- Both shifts are needed. The first splits into two cross blocks at even
   order. At odd order, the trace formula reduces it to its trailing minor.
   The second shift always splits into diagonal blocks. -/
private theorem binary_det {u : ℕ → ZMod 2} (hu : Binary u) (n : ℕ) :
    (hank u n).det = 1 ∧ (hank (fun k => u (k+1)) n).det = 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n; exact ⟨det_fin_zero, det_fin_zero⟩
    have hk : (hank u n).det = 1 := by
      rcases Nat.even_or_odd n with ⟨m,hm⟩ | ⟨m,hm⟩
      · rw [show n = 2*m by omega]
        apply cross u m hu.even
        simp only [hu.odd]
        exact (ih m (by omega)).1
      · rw [show n = 2*m+1 by omega]
        have htr := corner hu (2*m+1)
        have hcast : ((2*m+1 : ℕ) : ZMod 2) = 1 := by
          push_cast
          rw [show (2 : ZMod 2) = 0 by decide, zero_mul, zero_add]
        rw [hcast, one_mul, tail_det] at htr
        rw [← htr]
        apply cross (fun k => u (k+2)) m
        · intro k
          rw [show 2*k+2+2 = 2*(k+1)+2 by omega, hu.even]
        · have hfun : (fun k => u (2*k+1+2)) = fun k => u (k+1) := by
            funext k
            rw [show 2*k+1+2 = 2*(k+1)+1 by omega, hu.odd]
          rw [hfun]
          exact (ih m (by omega)).2
    refine ⟨hk, shifted_det hu (p := n - n/2) (q := n/2) (by omega) (by omega) (by omega)
      ?_ (ih (n/2) (by omega)).2⟩
    by_cases hp : n - n/2 = n
    · rw [hp]; exact hk
    exact (ih _ (by omega)).1

/- Integer determinant reduction, retaining the single exceptional corner. -/
private def D (g : ℕ → ℤ) (n : ℕ) [NeZero n] : ℤ :=
  2 * (hank (a g) n).det - (hank (a g) n).adjugate 0 0

private theorem scaled (h : Rec g) (m : ℕ) :
    (hank (fun k => g (k+1)) (m+1)).det = 2^(3*(m+1)-1) * D g (m+1) := by
  let M := hank (a g) (m+1)
  let r := (2 : ℤ) • M 0 + (-1 : ℤ) • Pi.single (0 : Fin (m+1)) (1 : ℤ)
  let b := fun i : Fin (m+1) => if i = 0 then (4 : ℤ) else 8
  have he : hank (fun k => g (k+1)) (m+1) =
      Matrix.of fun i j => b i * M.updateRow 0 r i j := by
    ext i j
    simp only [hank, of_apply, h.normalize (i.val+j.val), b, updateRow_apply, r,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, M]
    by_cases hi : i = 0
    · subst i
      by_cases hj : j = 0
      · subst j; simp; ring
      · have hj0 : j.val ≠ 0 := fun hh => hj (Fin.ext hh)
        simp [hj, hj0]; ring
    · have hi0 : i.val ≠ 0 := fun hh => hi (Fin.ext hh)
      rw [if_neg (by omega), if_neg hi, if_neg hi]
      ring
  have hb : (∏ i, b i) = 2^(3*(m+1)-1) := by
    rw [Fin.prod_univ_succ, show 3*(m+1)-1 = 2+3*m by omega, pow_add, pow_mul]
    simp [b]
  rw [he, det_mul_column, hb]
  congr 1
  dsimp only [r]
  rw [det_updateRow_add, det_updateRow_smul, det_updateRow_smul, updateRow_eq_self,
    ← adjugate_apply]
  change _ = 2 * M.det - M.adjugate 0 0
  ring

private theorem hank_cast (v : ℕ → ℤ) (n : ℕ) :
    ((hank v n).det : ZMod 2) = (hank (fun k => (v k : ZMod 2)) n).det := by
  exact (Int.castRingHom (ZMod 2)).map_det (hank v n)

private theorem Rec.even_det (h : Rec g) (m : ℕ) :
    ((hank (a g) (2*m)).det : ZMod 2) = 1 := by
  rw [hank_cast]
  apply cross
  · intro k
    rw [show 2*k+2 = 2*(k+1) by omega, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact h.same (k+1)
  · exact (binary_det h.binary m).1

private theorem Rec.odd_det (h : Rec g) (m : ℕ) :
    (D g (2*m+1) : ZMod 2) = 1 := by
  have ht : ((hank (fun k => a g (k+2)) (2*m)).det : ZMod 2) = 1 := by
    rw [hank_cast]
    apply cross
    · intro k
      rw [show 2*k+2+2 = 2*(k+2) by omega, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact h.same (k+2)
    · have hw : (fun k => (a g (2*k+1+2) : ZMod 2)) = fun k => t g (k+1) := by
        funext k
        rw [show 2*k+1+2 = 2*(k+1)+1 by omega]
        rfl
      rw [hw]
      exact (binary_det h.binary m).2
  rw [D, tail_det, Int.cast_sub, Int.cast_mul, ht]
  norm_num
  rw [show (2 : ZMod 2) = 0 by decide, zero_mul]
  decide

/- The first column of the adjugate, split by parity. -/
private def qcol (g : ℕ → ℤ) {n : ℕ} [NeZero n] (i : Fin n) : ℤ :=
  (hank (a g) n).adjugate i 0

private def y (g : ℕ → ℤ) {n m : ℕ} [NeZero n] (hn : n = 2*m) (i : Fin m) : ℤ :=
  qcol g (ev (n := n) (by omega) i)

private def z (g : ℕ → ℤ) {n m : ℕ} [NeZero n] (hn : n = 2*m) (i : Fin m) : ℤ :=
  qcol g (od (n := n) (by omega) i)

private theorem rowq (g : ℕ → ℤ) {n : ℕ} [NeZero n] (i : Fin n) :
    (∑ j : Fin n, a g (i.val+j.val) * qcol g j) =
    if i = 0 then (hank (a g) n).det else 0 := by
  let M := hank (a g) n
  change (M * M.adjugate) i 0 = _
  rw [mul_adjugate, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, mul_ite, mul_one, mul_zero]

private theorem rows (g : ℕ → ℤ) {n m : ℕ} [NeZero n] [NeZero m] (hn : n = 2*m)
    (i : Fin m) :
    ((∑ j : Fin m, a g (2*(i.val+j.val)) * y g hn j) +
     (∑ j : Fin m, a g (2*(i.val+j.val)+1) * z g hn j) =
      if i = 0 then (hank (a g) n).det else 0) ∧
    ((∑ j : Fin m, a g (2*(i.val+j.val)+1) * y g hn j) +
     (∑ j : Fin m, a g (2*(i.val+j.val+1)) * z g hn j) = 0) := by
  have he : 2*m ≤ n+1 := by omega
  have ho : 2*m ≤ n := hn.ge
  have heq : ev he i = (0 : Fin n) ↔ i = 0 := by
    rw [Fin.ext_iff, Fin.ext_iff]
    simp [ev]
  have hne : od ho i ≠ (0 : Fin n) := by
    intro hj
    have hv := congrArg Fin.val hj
    change 2*i.val+1 = 0 at hv
    omega
  have h₁ := rowq g (ev he i)
  have h₂ := rowq g (od ho i)
  rw [paritySum hn, if_congr heq rfl rfl] at h₁
  rw [paritySum hn, if_neg hne] at h₂
  constructor
  · refine Eq.trans ?_ h₁
    congr 1
    · apply Finset.sum_congr rfl
      intro j _
      rw [Nat.mul_add]
      rfl
    · apply Finset.sum_congr rfl
      intro j _
      rw [Nat.mul_add, Nat.add_assoc]
      rfl
  · refine Eq.trans ?_ h₂
    congr 1
    · apply Finset.sum_congr rfl
      intro j _
      rw [show 2*(i.val+j.val)+1 = 2*i.val+1+2*j.val by omega]
      rfl
    · apply Finset.sum_congr rfl
      intro j _
      rw [show 2*(i.val+j.val+1) = 2*i.val+1+(2*j.val+1) by omega]
      rfl

private theorem parity_column (h : Rec g) {n m : ℕ} [NeZero n] [NeZero m] (hn : n = 2*m) :
    (∀ i, 2 ∣ y g hn i) ∧ (z g hn 0 : ZMod 2) = (m : ZMod 2) := by
  let K := hank (t g) m
  let Y := fun i => (y g hn i : ZMod 2)
  let Z := fun i => (z g hn i : ZMod 2)
  have hK : K.det = 1 := (binary_det h.binary m).1
  have hd : ((hank (a g) n).det : ZMod 2) = 1 := by rw [hn]; exact h.even_det m
  have hzero (k : ℕ) : (a g (2*k) : ZMod 2) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (h.same k)
  have hy : K *ᵥ Y = 0 := by
    funext i
    have hr := congrArg (fun w : ℤ => (w : ZMod 2)) (rows g hn i).2
    simp only [Int.cast_add, Int.cast_sum, Int.cast_mul, hzero, zero_mul,
      Finset.sum_const_zero, add_zero, Int.cast_zero] at hr
    exact hr
  have hz : K *ᵥ Z = Pi.single 0 1 := by
    funext i
    have hr := congrArg (fun w : ℤ => (w : ZMod 2)) (rows g hn i).1
    simp only [Int.cast_add, Int.cast_sum, Int.cast_mul, hzero, zero_mul,
      Finset.sum_const_zero, zero_add, Int.cast_ite, hd, Int.cast_zero] at hr
    rw [Pi.single_apply]
    exact hr
  have ey := congrArg (fun w => K.adjugate *ᵥ w) hy
  have ez := congrArg (fun w => K.adjugate *ᵥ w) hz
  simp only [mulVec_mulVec, adjugate_mul, hK, one_smul, one_mulVec, mulVec_zero,
    mulVec_single_one] at ey ez
  refine ⟨fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (congrFun ey i), ?_⟩
  change Z 0 = _
  rw [ez]
  change K.adjugate 0 0 = _
  rw [corner h.binary, hK, mul_one]

private def form (b : ℕ → ℤ) {m : ℕ} (w : Fin m → ℤ) : ℤ :=
  ∑ i : Fin m, ∑ j : Fin m, w i * (b (i.val+j.val) * w j)

/- Testing the two block equations against y and z cancels both mixed sums. -/
private theorem form_identity (g : ℕ → ℤ) {n m : ℕ} [NeZero n] [NeZero m]
    (hn : n = 2*m) :
    (hank (a g) n).adjugate 0 0 * (hank (a g) n).det =
      form (fun k => a g (2*k)) (y g hn) - form (fun k => a g (2*(k+1))) (z g hn) := by
  let F := fun i j : Fin m => y g hn i * (a g (2*(i.val+j.val)+1) * z g hn j)
  let T := ∑ i, ∑ j, F i j
  have he : form (fun k => a g (2*k)) (y g hn) + T =
      y g hn 0 * (hank (a g) n).det := by
    unfold form T F
    rw [← Finset.sum_add_distrib]
    simp_rw [← Finset.mul_sum, ← mul_add, (rows g hn _).1, mul_ite, mul_zero]
    exact Fintype.sum_ite_eq' 0 _
  have ho : T + form (fun k => a g (2*(k+1))) (z g hn) = 0 := by
    unfold form T
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro i _
    have hs : (∑ j, F j i) =
        ∑ j : Fin m, z g hn i * (a g (2*(i.val+j.val)+1) * y g hn j) := by
      apply Finset.sum_congr rfl
      intro j _
      unfold F
      rw [Nat.add_comm j.val i.val]
      ring
    rw [hs, ← Finset.mul_sum, ← Finset.mul_sum, ← mul_add, (rows g hn i).2, mul_zero]
  have hfirst : y g hn 0 = (hank (a g) n).adjugate 0 0 := by
    unfold y qcol
    rw [show ev (n := n) (by omega) (0 : Fin m) = 0 from Fin.ext (by simp [ev])]
  rw [hfirst] at he
  rw [← he, eq_neg_of_add_eq_zero_left ho, sub_eq_add_neg]

private theorem even_form (h : Rec g) {m : ℕ} (w : Fin m → ℤ) (hw : ∀ i, 2 ∣ w i) :
    (form (fun k => a g (2*k)) w : ZMod 8) = 0 := by
  unfold form
  rw [Int.cast_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [Int.cast_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  obtain ⟨x,hx⟩ := hw i
  obtain ⟨y',hy⟩ := hw j
  obtain ⟨b,hb⟩ := h.same (i.val+j.val)
  dsimp only
  rw [hx, hy, hb]
  exact ⟨x*b*y', by norm_num; ring⟩

private theorem odd_form (h : Rec g) {m : ℕ} [NeZero m] (w : Fin m → ℤ) :
    (form (fun k => a g (2*(k+1))) w : ZMod 8) = 2*(w 0 : ZMod 8)^2 := by
  let b := fun i j : Fin m =>
    ((w i * (a g (2*(i.val+j.val+1)) * w j) : ℤ) : ZMod 8)
  have hb : ∀ i j, i ≠ j → b i j + b j i = 0 := by
    intro i j hij
    unfold b
    rw [← Int.cast_add, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.add_comm j.val i.val]
    obtain ⟨s,hs⟩ := h.off (i.val+j.val+1) (by omega)
    rw [hs]
    exact ⟨w i*s*w j, by norm_num; ring⟩
  have hd (i : Fin m) : b i i = if i = 0 then 2*(w 0 : ZMod 8)^2 else 0 := by
    unfold b
    rw [Int.cast_mul, Int.cast_mul, show i.val+i.val = 2*i.val by omega, h.diag]
    by_cases hi : i = 0
    · subst i; simp; ring
    · have hi0 : i.val ≠ 0 := fun hh => hi (Fin.ext hh)
      simp [hi, hi0]
  unfold form
  simp only [Int.cast_sum]
  change (∑ i, ∑ j, b i j) = _
  rw [diagonalSum b hb]
  simp only [hd, Fintype.sum_ite_eq']

private theorem correction (h : Rec g) {n m : ℕ} [NeZero n] [NeZero m]
    (hn : n = 2*m) :
    ((D g n : ZMod 8) * ((hank (a g) n).det : ZMod 8)) =
      2*((hank (a g) n).det : ZMod 8)^2 + 2*(z g hn 0 : ZMod 8)^2 := by
  have hv := congrArg (fun x : ℤ => (x : ZMod 8)) (form_identity g hn)
  simp only [Int.cast_mul, Int.cast_sub, even_form h _ (parity_column h hn).1, odd_form h] at hv
  rw [D, Int.cast_sub, Int.cast_mul, sub_mul, hv]
  norm_num
  ring

private def mod2 : ZMod 8 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2)
private def mod4 : ZMod 8 →+* ZMod 4 := ZMod.castHom (by decide : 4 ∣ 8) (ZMod 4)

private theorem residue (u d v : ZMod 8) (hd : mod2 d = 1)
    (h : u * d = 2*d^2 + 2*v^2) :
    (mod2 v = 0 → mod2 u = 0 ∧ mod4 u ≠ 0) ∧
    (mod2 v = 1 → mod4 u = 0 ∧ u ≠ 0) := by
  have hd2 : d^2 = 1 := (show ∀ x : ZMod 8, mod2 x = 1 → x^2 = 1 by decide) d hd
  have hu : u = (2 + 2*v^2) * d := by
    rw [hd2, mul_one] at h
    rw [← h, mul_assoc, ← sq, hd2, mul_one]
  rw [hu]
  exact (show ∀ x y : ZMod 8, mod2 x = 1 →
    (mod2 y = 0 → mod2 ((2 + 2*y^2)*x) = 0 ∧ mod4 ((2 + 2*y^2)*x) ≠ 0) ∧
    (mod2 y = 1 → mod4 ((2 + 2*y^2)*x) = 0 ∧ (2 + 2*y^2)*x ≠ 0) by decide) d v hd

private theorem exact_excess (h : Rec g) (n : ℕ) [NeZero n] :
    (2 : ℤ)^E n ∣ D g n ∧ ¬ (2 : ℤ)^(E n + 1) ∣ D g n := by
  have hn0 := NeZero.ne n
  rcases Nat.even_or_odd n with ⟨m,hm⟩ | ⟨m,hm⟩
  · have hn : n = 2*m := by omega
    have : NeZero m := ⟨by omega⟩
    have hd : ((hank (a g) n).det : ZMod 2) = 1 := by rw [hn]; exact h.even_det m
    have hv := residue _ _ _ (by rw [map_intCast]; exact hd) (correction h hn)
    simp only [map_intCast, (parity_column h hn).2] at hv
    by_cases he : m % 2 = 0
    · have hem : (m : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff m 2).mpr (by omega)
      have hx := hv.1 hem
      rw [show E n = 1 by unfold E; split_ifs <;> omega]
      simp only [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd] at hx
      norm_num at hx ⊢
      exact hx
    · have hom : (m : ZMod 2) = 1 := by
        apply (show ∀ x : ZMod 2, x ≠ 0 → x = 1 by decide)
        rw [ne_eq, ZMod.natCast_eq_zero_iff]
        omega
      have hx := hv.2 hom
      rw [show E n = 2 by unfold E; split_ifs <;> omega]
      simp only [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd] at hx
      norm_num at hx ⊢
      exact hx
  · have hd : (D g n : ZMod 2) = 1 := by
      subst n
      exact h.odd_det m
    have he : E n = 0 := by unfold E; split_ifs <;> omega
    have hx : (D g n : ZMod 2) ≠ 0 := by rw [hd]; exact one_ne_zero
    rw [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd] at hx
    norm_num [he] at hx ⊢
    exact hx

private theorem apply_val (b e : ℕ) (d : ℤ)
    (hd : (2 : ℤ)^e ∣ d ∧ ¬ (2 : ℤ)^(e+1) ∣ d) :
    2^b*d ≠ 0 ∧ padicValInt 2 (2^b*d) = b + e := by
  have h0 : d ≠ 0 := fun h => hd.2 (h.symm ▸ dvd_zero _)
  have hne : 2^b*d ≠ 0 := mul_ne_zero (by positivity) h0
  have lo : (2 : ℤ)^(b+e) ∣ 2^b*d := by
    rw [pow_add]
    exact mul_dvd_mul_left _ hd.1
  have hi : ¬ (2 : ℤ)^(b+e+1) ∣ 2^b*d := by
    rw [Nat.add_assoc, pow_add, mul_dvd_mul_iff_left (by positivity : (2:ℤ)^b ≠ 0)]
    exact hd.2
  have hval (k : ℕ) : (2 : ℤ)^k ∣ 2^b*d ↔ k ≤ padicValInt 2 (2^b*d) := by
    simpa only [Nat.cast_ofNat, hne, false_or] using padicValInt_dvd_iff (p := 2) k (2^b*d)
  rw [hval] at lo hi
  exact ⟨hne, by omega⟩

/-- Han's Conjecture 2.7 (C3). The polynomial has arbitrary finite degree. -/
theorem han_C3 (ρ : Polynomial ℤ) (h0 : ρ.coeff 0 = 1) (hρ : Allowed ρ)
    (n : ℕ) (hn : 1 ≤ n) :
    H (f ρ) n ≠ 0 ∧ padicValInt 2 (H (f ρ) n) = 3*n - 1 + E n := by
  cases n with
  | zero => omega
  | succ m =>
    let g := fun k => coeff k (G ρ)
    have hg : Rec g := recG ρ h0 hρ
    have hH : H (f ρ) (m+1) = (hank (fun k => g (k+1)) (m+1)).det := by
      simp [H, f, hank, g]
    rw [hH, scaled hg]
    exact apply_val _ _ _ (exact_excess hg (m+1))

#print axioms product_converges
#print axioms shifted
#print axioms allowed_iff
#print axioms han_C3

end HanC3
