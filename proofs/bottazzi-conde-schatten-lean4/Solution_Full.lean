import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Tactic

/-!
# Schatten admissibility of the power-mean symmetric modulus

All matrices are complex. Matrix powers with real exponents are Mathlib's
continuous functional calculus. The proof uses an exact nonorthonormal
eigenbasis for each Gram matrix and scalar Jensen for the trace bound.
The first part certifies the fixed trace violation. The rest classifies
all Schatten exponents when n ≥ 3 and p ≥ 1 is different from 2.
-/

noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder

namespace SymmetricModulus

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

variable {n : ℕ}

/-- The arithmetic average of the two p-th powers, before taking the root.
    `CFC.abs X` is by definition `CFC.sqrt (star X * X)`. -/
def average (p : ℝ) (X : Mat n) : Mat n :=
  (1 / 2 : ℝ) • (CFC.abs X ^ p + CFC.abs (star X) ^ p)

/-- Power-mean symmetric modulus, as in Bottazzi–Conde. -/
def modulus (p : ℝ) (X : Mat n) : Mat n := average p X ^ (1 / p : ℝ)

/-- Schatten 1-norm, the real trace of the positive matrix |X|. -/
def traceNorm (X : Mat n) : ℝ := (CFC.abs X).trace.re

def F (p : ℝ) (X : Mat n) : ℝ := traceNorm (modulus p X)

def TraceAdmissible (n : ℕ) (p : ℝ) : Prop :=
  ∀ X Y : Mat n, F p (X + Y) ≤ F p X + F p Y

private lemma average_nonneg (p : ℝ) (X : Mat n) : 0 ≤ average p X := by
  unfold average
  exact ((CFC.rpow_nonneg.posSemidef.add CFC.rpow_nonneg.posSemidef).smul
    (by norm_num : (0 : ℝ) ≤ 1 / 2)).nonneg

private lemma F_eq (p : ℝ) (X : Mat n) :
    F p X = (average p X ^ (1 / p : ℝ)).trace.re := by
  unfold F traceNorm modulus
  rw [CFC.abs_of_nonneg _ CFC.rpow_nonneg]

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

private def D (d : ι → ℝ) : Matrix ι ι ℂ := diagonal (fun j ↦ (d j : ℂ))

/-- The functional calculus respects even a non-normalized eigenbasis.
    Conjugate the eigenvector equation by the spectral unitary on the left.
    Every nonzero coefficient must connect two equal eigenvalues. -/
private lemma rpow_columns {A : Matrix ι ι ℂ} {V : Matrix ι κ ℂ} (hA : 0 ≤ A) (d : κ → ℝ)
    (hV : A * V = V * D d) (r : ℝ) :
    A ^ r * V = V * D (fun j ↦ d j ^ r) := by
  let h := hA.posSemidef.isHermitian
  let U : Matrix ι ι ℂ := h.eigenvectorUnitary
  let e := h.eigenvalues
  have hu : star U * U = 1 := h.eigenvectorUnitary.property.1
  have hu' : U * star U = 1 := h.eigenvectorUnitary.property.2
  have ha : A = U * D e * star U := h.spectral_theorem
  have hp : A ^ r = U * D (fun i ↦ e i ^ r) * star U := by
    rw [CFC.rpow_eq_cfc_real hA, h.cfc_eq]
    rfl
  have hcomm : D e * (star U * V) = star U * V * D d := by
    have hm := congrArg (star U * ·) hV
    rw [ha, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hu, one_mul, ← Matrix.mul_assoc] at hm
    simpa only [Matrix.mul_assoc] using hm
  have hc : D (fun i ↦ e i ^ r) * (star U * V) =
      star U * V * D (fun j ↦ d j ^ r) := by
    ext i j
    have hij := congrArg (fun B : Matrix ι κ ℂ ↦ B i j) hcomm
    simp only [D, diagonal_mul, mul_diagonal] at hij ⊢
    by_cases hz : (star U * V) i j = 0
    · rw [hz, mul_zero, zero_mul]
    · have he : e i = d j := Complex.ofReal_injective
        (mul_right_cancel₀ hz (hij.trans (mul_comm _ _)))
      rw [he, mul_comm]
  rw [hp, Matrix.mul_assoc, Matrix.mul_assoc, hc, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, hu', Matrix.one_mul]

private lemma rpow_basis {A V W : Matrix ι ι ℂ} (hA : 0 ≤ A) (d : ι → ℝ)
    (hV : A * V = V * D d) (hi : V * W = 1) (r : ℝ) :
    A ^ r = V * D (fun j ↦ d j ^ r) * W := by
  rw [← rpow_columns hA d hV r, mul_assoc, hi, mul_one]

private lemma rpow_D {d : Fin n → ℝ} (h : 0 ≤ D d) (r : ℝ) :
    D d ^ r = D (fun i ↦ d i ^ r) := by
  simpa using rpow_basis (V := 1) (W := 1) h d (by simp) (by simp) r

private lemma rpow_scale {A : Mat n} (hA : 0 ≤ A) {c : ℝ} (hc : 0 ≤ c) (r : ℝ) :
    (c • A) ^ r = c ^ r • (A ^ r) := by
  let h := hA.posSemidef.isHermitian
  let U : Mat n := h.eigenvectorUnitary
  let e := h.eigenvalues
  have hu : star U * U = 1 := h.eigenvectorUnitary.property.1
  have hu' : U * star U = 1 := h.eigenvectorUnitary.property.2
  have ha : A = U * D e * star U := h.spectral_theorem
  have hv : A * U = U * D e := by rw [ha, mul_assoc, hu, mul_one]
  have s (v : Fin n → ℝ) (a : ℝ) : D (fun i ↦ a * v i) = a • D v := by
    ext i j
    simp [D, diagonal_apply, Complex.real_smul]
  have hcA : 0 ≤ c • A := (hA.posSemidef.smul hc).nonneg
  have hcv : (c • A) * U = U * D (fun i ↦ c * e i) := by
    rw [s, smul_mul_assoc, hv, mul_smul_comm]
  rw [rpow_basis hcA _ hcv hu', rpow_basis hA _ hv hu']
  have he (i : Fin n) : 0 ≤ e i := hA.posSemidef.eigenvalues_nonneg i
  simp_rw [Real.mul_rpow hc (he _)]
  rw [s, mul_smul_comm, smul_mul_assoc]

private lemma average_scale {p c : ℝ} (hc : 0 ≤ c) (X : Mat n) :
    average p (c • X) = c ^ p • average p X := by
  unfold average
  rw [star_smul, star_trivial, CFC.abs_smul, CFC.abs_smul, Real.norm_of_nonneg hc,
    rpow_scale (CFC.abs_nonneg _) hc, rpow_scale (CFC.abs_nonneg _) hc,
    ← smul_add, smul_comm]

private lemma modulus_scale {p c : ℝ} (hp : 0 < p) (hc : 0 ≤ c) (X : Mat n) :
    modulus p (c • X) = c • modulus p X := by
  unfold modulus
  rw [average_scale hc, rpow_scale (average_nonneg p X) (Real.rpow_nonneg hc p),
      ← Real.rpow_mul hc, mul_one_div_cancel hp.ne', Real.rpow_one]

private lemma F_scale {p c : ℝ} (hp : 0 < p) (hc : 0 ≤ c) (X : Mat n) :
    F p (c • X) = c * F p X := by
  unfold F traceNorm
  rw [modulus_scale hp hc, CFC.abs_smul, Real.norm_of_nonneg hc,
    trace_smul, Complex.real_smul, Complex.re_ofReal_mul]

private lemma diagonal_entry (U : Matrix ι ι ℂ) (e : ι → ℝ) (i : ι) :
    ((U * D e * star U) i i).re = ∑ j, Complex.normSq (U i j) * e j := by
  rw [Matrix.mul_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [D, Matrix.mul_diagonal, Matrix.star_eq_conjTranspose, conjTranspose_apply,
    mul_right_comm, Complex.star_def, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma diag_rpow_le {A : Mat n} (hA : 0 ≤ A) {r : ℝ} (hr : 0 ≤ r)
    (hr' : r ≤ 1) (i : Fin n) : ((A ^ r) i i).re ≤ (A i i).re ^ r := by
  let h := hA.posSemidef.isHermitian
  let U : Mat n := h.eigenvectorUnitary
  let e := h.eigenvalues
  have hu' : U * star U = 1 := h.eigenvectorUnitary.property.2
  have ha : A = U * D e * star U := h.spectral_theorem
  have hp : A ^ r = U * D (fun j ↦ e j ^ r) * star U := by
    rw [CFC.rpow_eq_cfc_real hA, h.cfc_eq]
    rfl
  have hw : ∑ j, Complex.normSq (U i j) = 1 := by
    have hd : D (fun _ : Fin n ↦ 1) = 1 := by simp [D]
    simpa only [hd, mul_one, hu', one_apply_eq, Complex.one_re] using
      (diagonal_entry U (fun _ ↦ 1) i).symm
  rw [hp, ha, diagonal_entry, diagonal_entry]
  exact (Real.concaveOn_rpow hr hr').le_map_sum (w := fun j ↦ Complex.normSq (U i j))
    (p := e) (fun j _ ↦ Complex.normSq_nonneg _) hw
    (fun j _ ↦ hA.posSemidef.eigenvalues_nonneg j)

private lemma trace_rpow_le {A : Mat n} (hA : 0 ≤ A) {r : ℝ} (hr : 0 ≤ r)
    (hr' : r ≤ 1) : (A ^ r).trace.re ≤ ∑ i, (A i i).re ^ r := by
  rw [Matrix.trace, Complex.re_sum]
  exact Finset.sum_le_sum fun i _ ↦ diag_rpow_le hA hr hr' i

/-- A real matrix viewed as a complex one. The two endpoints in the
    counterexample are `X 0 (15/4) 1024` and `X 0 (-15/4) 1024`. -/
def X (x z L : ℝ) : Mat 3 := !![(x : ℂ), 1, 0; 0, 0, L; 1, z, 0]

private def R (u v : ℝ) : Mat 3 := !![(u : ℂ), -v, 0; v, u, 0; 0, 0, 1]
private def S (u v : ℝ) : Mat 3 := !![(u : ℂ), -v, 0; 0, 0, 1; v, u, 0]
private def Ri (u v : ℝ) : Mat 3 :=
  !![(u : ℂ)/17, v/17, 0; -v/17, u/17, 0; 0, 0, 1]
private def Si (u v : ℝ) : Mat 3 :=
  !![(u : ℂ)/17, 0, v/17; -v/17, 0, u/17; 0, 1, 0]

private def arrow (a b h : ℝ) : Mat 3 :=
  !![(a : ℂ), b, b; b, h, 0; b, 0, h]

private lemma gram_power (X : Mat n) {p : ℝ} (hp : 0 ≤ p) :
    CFC.abs X ^ p = (star X * X) ^ (p / 2) := by
  rw [CFC.abs, CFC.sqrt_eq_rpow, CFC.rpow_rpow_of_exponent_nonneg _
    _ _ (by norm_num) hp (star_mul_self_nonneg _), one_div_mul_eq_div]

private lemma average_gram (X : Mat n) {p : ℝ} (hp : 0 ≤ p) :
    average p X = (1 / 2 : ℝ) • ((star X * X) ^ (p / 2) + (X * star X) ^ (p / 2)) := by
  rw [average, gram_power _ hp, gram_power _ hp, star_star]

private lemma average_center {p : ℝ} (hp : 0 ≤ p) (L : ℝ) :
    average p (X 0 0 L) =
      D ![1, ((L ^ 2) ^ (p / 2) + 1) / 2, ((L ^ 2) ^ (p / 2) + 1) / 2] := by
  have hR : star (X 0 0 L) * X 0 0 L = D ![1, 1, L ^ 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [X, star_eq_conjTranspose, mul_apply, Fin.sum_univ_succ, D, diagonal_apply, sq]
  have hS : X 0 0 L * star (X 0 0 L) = D ![1, L ^ 2, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [X, star_eq_conjTranspose, mul_apply, Fin.sum_univ_succ, D, diagonal_apply, sq]
  have hr := star_mul_self_nonneg (X 0 0 L)
  have hs := mul_star_self_nonneg (X 0 0 L)
  rw [hR] at hr
  rw [hS] at hs
  rw [average_gram _ hp, hR, hS, rpow_D hr, rpow_D hs]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [D, diagonal_apply, Complex.real_smul] <;> ring

private def config (x z u v : ℝ) : Prop :=
  (x = 0 ∧ z = 15 / 4 ∧ u = 1 ∧ v = 4) ∨
  (x = 0 ∧ z = -15 / 4 ∧ u = 1 ∧ v = -4) ∨
  (x = 15 / 4 ∧ z = 0 ∧ u = 4 ∧ v = 1) ∨
  (x = -15 / 4 ∧ z = 0 ∧ u = 4 ∧ v = -1)

private lemma bases {x z u v : ℝ} (hc : config x z u v) (L : ℝ) :
    (star (X x z L) * X x z L) * R u v = R u v * D ![16, 1/16, L ^ 2] ∧
    (X x z L * star (X x z L)) * S u v = S u v * D ![16, 1/16, L ^ 2] ∧
    R u v * Ri u v = 1 ∧ S u v * Si u v = 1 := by
  rcases hc with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply] <;>
      norm_num [X, R, S, Ri, Si, D, star_eq_conjTranspose, map_ofNat, Fin.sum_univ_succ,
        diagonal_apply, Matrix.one_apply, sq]

private def small (p : ℝ) := ((16 : ℝ) ^ (p/2) + 16 * (1/16 : ℝ) ^ (p/2)) / 17
private def large (p : ℝ) := (16 * (16 : ℝ) ^ (p/2) + (1/16 : ℝ) ^ (p/2)) / 17
private def cross (p : ℝ) := 2 * ((16 : ℝ) ^ (p/2) - (1/16 : ℝ) ^ (p/2)) / 17
private def halfPower (p L : ℝ) := (L ^ 2) ^ (p/2) / 2

private lemma two_blocks (u v a b c : ℝ) :
    (1 / 2 : ℝ) • (R u v * D ![a,b,c] * Ri u v + S u v * D ![a,b,c] * Si u v) =
      arrow ((u^2*a + v^2*b)/17) (u*v*(a-b)/34) (c/2+(v^2*a+u^2*b)/34) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply] <;>
    norm_num [R, S, Ri, Si, D, arrow, Fin.sum_univ_succ,
      diagonal_apply, Complex.real_smul] <;> ring

private lemma avg_config {x z u v p : ℝ} (hc : config x z u v) (hp : 0 ≤ p) (L : ℝ) :
    average p (X x z L) =
      arrow ((u^2*16^(p/2) + v^2*(1/16)^(p/2))/17)
        (u*v*(16^(p/2)-(1/16)^(p/2))/34)
        (halfPower p L+(v^2*16^(p/2)+u^2*(1/16)^(p/2))/34) := by
  obtain ⟨hr, hs, hr', hs'⟩ := bases hc L
  rw [average_gram _ hp, rpow_basis (star_mul_self_nonneg (X x z L)) _ hr hr',
    rpow_basis (mul_star_self_nonneg (X x z L)) _ hs hs']
  have hd : (fun j ↦ (![16, 1/16, L ^ 2] j : ℝ) ^ (p / 2)) =
      ![(16 : ℝ)^(p/2), (1/16 : ℝ)^(p/2), (L^2)^(p/2)] := by
    funext j
    fin_cases j <;> rfl
  rw [hd, two_blocks]
  rfl

private lemma avg_low {p z : ℝ} (hp : 0 ≤ p) (hz : z = 15/4 ∨ z = -15/4) (L : ℝ) :
    ∃ b, average p (X 0 z L) = arrow (small p) b (halfPower p L + large p / 2) := by
  rcases hz with rfl | rfl
  · refine ⟨cross p, ?_⟩
    rw [avg_config (u := 1) (v := 4) (by simp [config]) hp]
    unfold small large cross
    congr 1 <;> ring
  · refine ⟨-cross p, ?_⟩
    rw [avg_config (u := 1) (v := -4) (by simp [config]) hp]
    unfold small large cross
    congr 1 <;> ring

private lemma sum_X (x z L : ℝ) :
    X x z L + X (-x) (-z) L = (2 : ℝ) • X 0 0 L := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [X, Complex.real_smul]
  ring

private lemma center_trace {p : ℝ} (hp : 0 ≤ p) (L r : ℝ) :
    (average p (X 0 0 L) ^ r).trace.re = 1 + 2 * (halfPower p L + 1/2) ^ r := by
  have ha := average_nonneg p (X 0 0 L)
  rw [average_center hp] at ha ⊢
  rw [rpow_D ha, D, Matrix.trace_diagonal, Complex.re_sum]
  norm_num [Fin.sum_univ_succ, halfPower]
  ring_nf

private lemma low_trace {p z r : ℝ} (hp : 0 ≤ p) (hz : z = 15/4 ∨ z = -15/4)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (L : ℝ) :
    (average p (X 0 z L) ^ r).trace.re ≤
      small p ^ r + 2 * (halfPower p L + large p / 2) ^ r := by
  apply (trace_rpow_le (average_nonneg p (X 0 z L)) hr hr').trans
  obtain ⟨b, hb⟩ := avg_low hp hz L
  rw [hb]
  norm_num [Fin.sum_univ_succ, arrow]
  exact le_of_eq (by ring)

/-! ## The exact certificate at p = 3/2 -/

private lemma three_fourths {x : ℝ} (hx : 0 ≤ x) :
    (x ^ 4) ^ ((3/2 : ℝ) / 2) = x ^ 3 := by
  rw [← Real.rpow_natCast_mul hx, show (↑(4 : ℕ) : ℝ) * (3/2/2) = ↑(3 : ℕ) by norm_num,
    Real.rpow_natCast]

private lemma constants :
    small (3/2) = 10/17 ∧ large (3/2) = 1025/136 ∧ cross (3/2) = 63/68 ∧
    halfPower (3/2) 1024 = 16384 := by
  have h₁ : (16 : ℝ) ^ (3/2/2 : ℝ) = 8 := by
    convert three_fourths (x := 2) (by norm_num) using 1 <;> norm_num
  have h₂ : (1/16 : ℝ) ^ (3/2/2 : ℝ) = 1/8 := by
    convert three_fourths (x := 1/2) (by norm_num) using 1 <;> norm_num
  have h₃ : ((1024 : ℝ) ^ 2) ^ (3/2/2 : ℝ) = 32768 := by
    convert three_fourths (x := 32) (by norm_num) using 1 <;> norm_num
  unfold small large cross halfPower
  rw [h₁, h₂, h₃]
  norm_num

private lemma small_bound : (10/17 : ℝ) ^ (2/3 : ℝ) < 3/4 := by
  apply (pow_lt_pow_iff_left₀ (by positivity) (by norm_num) (by decide : (3 : ℕ) ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 10/17)]
  norm_num

private lemma third_pow {t : ℝ} (ht : 0 ≤ t) :
    (t ^ (1/3 : ℝ)) ^ 3 = t ∧ (t ^ (1/3 : ℝ)) ^ 2 = t ^ (2/3 : ℝ) := by
  rw [← Real.rpow_mul_natCast ht, ← Real.rpow_mul_natCast ht]
  norm_num

/-- An algebraic bound on the slope of t^(2/3) above 25^3. -/
private lemma slope {H K : ℝ} (hh : 25 ^ 3 ≤ H) (hk : H ≤ K) :
    75 * (K ^ (2/3 : ℝ) - H ^ (2/3 : ℝ)) ≤ 2 * (K - H) := by
  let u := K ^ (1/3 : ℝ)
  let v := H ^ (1/3 : ℝ)
  have hH : 0 ≤ H := by linarith
  have hK : 0 ≤ K := hH.trans hk
  have huv : v ≤ u := Real.rpow_le_rpow hH hk (by norm_num)
  obtain ⟨hu3, hu2⟩ := third_pow hK
  obtain ⟨hv3, hv2⟩ := third_pow hH
  have hv : 25 ≤ v := by
    apply (pow_le_pow_iff_left₀ (by norm_num) (Real.rpow_nonneg hH _) (by decide : (3 : ℕ) ≠ 0)).mp
    exact hh.trans_eq hv3.symm
  have hu : 25 ≤ u := hv.trans huv
  have h : 75 * (u + v) ≤ 2 * (u^2 + u*v + v^2) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv),
      sq_nonneg (u - 25), sq_nonneg (v - 25)]
  have hl : 75 * (u^2 - v^2) ≤ 2 * (u^3 - v^3) := by
    linarith only [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr huv)]
  unfold u v at hl
  rwa [hu3, hu2, hv3, hv2] at hl

private lemma numeric_gap :
    (10/17 : ℝ) ^ (2/3 : ℝ) + 2 * (16384 + 1025/136 / 2 : ℝ) ^ (2/3 : ℝ) + 193/2550 <
      1 + 2 * (16384 + 1/2 : ℝ) ^ (2/3 : ℝ) := by
  have h := slope (H := 16384 + 1/2) (K := 16384 + 1025/136 / 2)
    (by norm_num) (by norm_num)
  linarith only [h, small_bound]

/-- Both endpoints lie strictly below the midpoint, with a certified margin
    greater than 3/40. -/
theorem endpoint_gap (z : ℝ) (hz : z = 15/4 ∨ z = -15/4) :
    F (3/2) (X 0 z 1024) + 193/2550 < F (3/2) (X 0 0 1024) := by
  have h := low_trace (p := 3/2) (r := 2/3) (by norm_num) hz (by norm_num) (by norm_num) 1024
  obtain ⟨ha, hd, _, hw⟩ := constants
  rw [ha, hd, hw] at h
  rw [F_eq, F_eq, show (1 : ℝ) / (3/2) = 2/3 by norm_num, center_trace (by norm_num), hw]
  exact lt_of_le_of_lt (add_le_add_left h _) numeric_gap

/-- The sum is twice the midpoint. Its excess over the sum of endpoint
    trace norms is strictly greater than 3/20. -/
theorem exact_violation :
    F (3/2) (X 0 (15/4) 1024) + F (3/2) (X 0 (-15/4) 1024) + 3/20 <
    F (3/2) (X 0 (15/4) 1024 + X 0 (-15/4) 1024) := by
  have h := sum_X 0 (15/4) 1024
  rw [neg_zero, ← neg_div] at h
  rw [h, F_scale (by norm_num) (by norm_num)]
  linarith only [endpoint_gap (15/4) (.inl rfl), endpoint_gap (-15/4) (.inr rfl)]

theorem trace_not_admissible : ¬ TraceAdmissible 3 (3/2) := by
  intro h
  linarith only [exact_violation, h (X 0 (15/4) 1024) (X 0 (-15/4) 1024)]

/-- Negative answer to the universal question in Eriksson §6 Q1 and
    Bottazzi–Conde 4.18(c). This makes no assertion in dimension two. -/
theorem not_universally_admissible :
    ¬ ∀ n : ℕ, 2 ≤ n → ∀ p : ℝ, 1 < p → p < 2 → TraceAdmissible n p := by
  intro h
  exact trace_not_admissible (h 3 (by decide) (3/2) (by norm_num) (by norm_num))

#print axioms endpoint_gap
#print axioms exact_violation
#print axioms trace_not_admissible
#print axioms not_universally_admissible

/-! ## Compression to a corner -/

private lemma rpow_intertwine {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ} {V : Matrix ι κ ℂ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hv : A * V = V * B) (r : ℝ) :
    A ^ r * V = V * B ^ r := by
  let h := hB.posSemidef.isHermitian
  let U : Matrix κ κ ℂ := h.eigenvectorUnitary
  let e := h.eigenvalues
  have hu : star U * U = 1 := h.eigenvectorUnitary.property.1
  have hu' : U * star U = 1 := h.eigenvectorUnitary.property.2
  have hb : B = U * D e * star U := h.spectral_theorem
  have hbu : B * U = U * D e := by rw [hb, mul_assoc, hu, mul_one]
  have hAV : A * (V * U) = (V * U) * D e := by
    rw [← Matrix.mul_assoc, hv, Matrix.mul_assoc, hbu, Matrix.mul_assoc]
  rw [rpow_basis hB e hbu hu']
  have h' := congrArg (· * star U) (rpow_columns hA e hAV r)
  simpa only [Matrix.mul_assoc, hu', Matrix.mul_one] using h'

private def pad (J : Matrix ι κ ℂ) (A : Matrix κ κ ℂ) := J * A * Jᴴ

omit [DecidableEq ι] in
private lemma pad_mul {J : Matrix ι κ ℂ} (hJ : Jᴴ * J = 1) (A B : Matrix κ κ ℂ) :
    pad J A * pad J B = pad J (A * B) := by
  unfold pad
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Jᴴ, ← Matrix.mul_assoc Jᴴ,
    hJ, Matrix.one_mul]
  simp only [Matrix.mul_assoc]

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
private lemma pad_star (J : Matrix ι κ ℂ) (A : Matrix κ κ ℂ) :
    star (pad J A) = pad J (star A) := by
  simp only [pad, star_eq_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose,
    Matrix.mul_assoc]

private lemma pad_rpow {J : Matrix ι κ ℂ} (hJ : Jᴴ * J = 1) {A : Matrix κ κ ℂ}
    (hA : 0 ≤ A) {r : ℝ} (hr : 0 < r) : pad J A ^ r = pad J (A ^ r) := by
  have hn : 0 ≤ pad J A := (hA.posSemidef.mul_mul_conjTranspose_same _).nonneg
  have hi : pad J A * J = J * A := by
    rw [pad, Matrix.mul_assoc, hJ, Matrix.mul_one]
  have hq : pad J A * (1 - J * Jᴴ) = (1 - J * Jᴴ) * 0 := by
    rw [mul_sub, mul_one, ← Matrix.mul_assoc, hi, mul_zero]
    exact sub_self _
  have hz := rpow_intertwine hn (le_refl 0) hq r
  have hzero : (0 : Matrix ι ι ℂ) ^ r = 0 := CFC.zero_rpow hr.ne'
  rw [mul_sub, mul_one, ← Matrix.mul_assoc, rpow_intertwine hn hA hi r, hzero, mul_zero,
    sub_eq_zero] at hz
  exact hz

omit [DecidableEq ι] in
private lemma pad_trace {J : Matrix ι κ ℂ} (hJ : Jᴴ * J = 1) (A : Matrix κ κ ℂ) :
    (pad J A).trace = A.trace := by rw [pad, trace_mul_cycle, hJ, one_mul]

private lemma exists_isometry {m n : ℕ} (h : m ≤ n) :
    ∃ J : Matrix (Fin n) (Fin m) ℂ, Jᴴ * J = 1 := by
  refine ⟨(1 : Mat n).submatrix id (Fin.castLE h), ?_⟩
  rw [conjTranspose_submatrix, conjTranspose_one,
    ← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, one_mul,
    submatrix_one _ (Fin.castLE_injective _)]

/-- Finite outer Schatten norm and its composite with the symmetric modulus. -/
def schatten (q : ℝ) (Y : Mat n) : ℝ := (CFC.abs Y ^ q).trace.re ^ (1 / q : ℝ)
def G (p q : ℝ) (X : Mat n) := schatten q (modulus p X)

def Admissible (n : ℕ) (p q : ℝ) : Prop :=
  ∀ X Y : Mat n, G p q (X + Y) ≤ G p q X + G p q Y

private lemma G_eq {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (X : Mat n) :
    G p q X = (average p X ^ (q / p)).trace.re ^ (1 / q : ℝ) := by
  unfold G schatten modulus
  rw [CFC.abs_of_nonneg _ CFC.rpow_nonneg, CFC.rpow_rpow_of_exponent_nonneg _ _ _
    (by positivity) hq.le (average_nonneg p X), one_div_mul_eq_div]

private lemma G_scale {p q c : ℝ} (hp : 0 < p) (hq : 0 < q) (hc : 0 ≤ c) (X : Mat n) :
    G p q (c • X) = c * G p q X := by
  have ht : 0 ≤ (CFC.abs (modulus p X) ^ q).trace.re :=
    (Complex.nonneg_iff.mp CFC.rpow_nonneg.posSemidef.trace_nonneg).1
  unfold G schatten
  rw [modulus_scale hp hc, CFC.abs_smul, Real.norm_of_nonneg hc,
    rpow_scale (CFC.abs_nonneg _) hc, trace_smul, Complex.real_smul, Complex.re_ofReal_mul,
    Real.mul_rpow (Real.rpow_nonneg hc _) ht, ← Real.rpow_mul hc,
    mul_one_div_cancel hq.ne', Real.rpow_one]

private lemma pad_average {m : ℕ} {J : Matrix (Fin n) (Fin m) ℂ} (hJ : Jᴴ * J = 1)
    {p : ℝ} (hp : 0 < p) (X : Mat m) : average p (pad J X) = pad J (average p X) := by
  rw [average_gram _ hp.le, average_gram _ hp.le, pad_star, pad_mul hJ, pad_mul hJ,
    pad_rpow hJ (star_mul_self_nonneg _) (by positivity),
    pad_rpow hJ (mul_star_self_nonneg _) (by positivity)]
  simp only [pad, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]

private lemma pad_G {m : ℕ} {J : Matrix (Fin n) (Fin m) ℂ} (hJ : Jᴴ * J = 1)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (X : Mat m) :
    G p q (pad J X) = G p q X := by
  rw [G_eq hp hq, G_eq hp hq, pad_average hJ hp,
    pad_rpow hJ (average_nonneg _ _) (by positivity), pad_trace hJ]

private lemma downward {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hn : 3 ≤ n)
    (h : Admissible n p q) : Admissible 3 p q := by
  obtain ⟨J, hJ⟩ := exists_isometry hn
  intro X Y
  have hxy := h (pad J X) (pad J Y)
  have he : pad J X + pad J Y = pad J (X+Y) := by simp only [pad, Matrix.mul_add, Matrix.add_mul]
  rwa [he, pad_G hJ hp hq, pad_G hJ hp hq, pad_G hJ hp hq] at hxy

open scoped Matrix.Norms.L2Operator

/-- The infinite outer exponent uses the Euclidean operator norm. -/
def OperatorAdmissible (n : ℕ) (p : ℝ) : Prop :=
  ∀ X Y : Mat n, ‖modulus p (X + Y)‖ ≤ ‖modulus p X‖ + ‖modulus p Y‖

private lemma pad_norm {J : Matrix (Fin n) (Fin 3) ℂ} (hJ : Jᴴ * J = 1)
    (A : Mat 3) : ‖pad J A‖ = ‖A‖ := by
  have hj : ‖J‖ = 1 := by
    have h := Matrix.l2_opNorm_conjTranspose_mul_self J
    rw [hJ, norm_one] at h
    nlinarith [norm_nonneg J]
  have hj' : ‖Jᴴ‖ = 1 := (Matrix.l2_opNorm_conjTranspose _).trans hj
  apply le_antisymm
  · calc ‖pad J A‖
      _ ≤ ‖J * A‖ * ‖Jᴴ‖ := Matrix.l2_opNorm_mul _ _
      _ = ‖J * A‖ := by rw [hj', mul_one]
      _ ≤ ‖J‖ * ‖A‖ := Matrix.l2_opNorm_mul _ _
      _ = ‖A‖ := by rw [hj, one_mul]
  · have hm : Jᴴ * pad J A * J = A := by
      rw [pad, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hJ, Matrix.one_mul,
        Matrix.mul_assoc, hJ, Matrix.mul_one]
    calc ‖A‖
      _ = ‖Jᴴ * pad J A * J‖ := by rw [hm]
      _ ≤ ‖Jᴴ * pad J A‖ * ‖J‖ := Matrix.l2_opNorm_mul _ _
      _ = ‖Jᴴ * pad J A‖ := by rw [hj, mul_one]
      _ ≤ ‖Jᴴ‖ * ‖pad J A‖ := Matrix.l2_opNorm_mul _ _
      _ = ‖pad J A‖ := by rw [hj', one_mul]

private lemma op_downward {p : ℝ} (hp : 0 < p) (hn : 3 ≤ n)
    (h : OperatorAdmissible n p) : OperatorAdmissible 3 p := by
  obtain ⟨J, hJ⟩ := exists_isometry hn
  have hpad (A : Mat 3) : ‖modulus p (pad J A)‖ = ‖modulus p A‖ := by
    unfold modulus
    rw [pad_average hJ hp, pad_rpow hJ (average_nonneg _ _) (by positivity), pad_norm hJ]
  intro X Y
  have hxy := h (pad J X) (pad J Y)
  have he : pad J X + pad J Y = pad J (X+Y) := by simp only [pad, Matrix.mul_add, Matrix.add_mul]
  rwa [he, hpad, hpad, hpad] at hxy

/-! ## Diagonal comparison for exponents above one -/

private lemma arrow_majorant {δ : ℝ} (hδ : 0 < δ) (a b h : ℝ) :
    arrow a b h ≤ D ![a + 2*b^2/δ, h+δ, h+δ] := by
  let V : Mat 3 := !![(b : ℂ), -δ, 0; b, 0, -δ; 0, 0, 0]
  have hd : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
  have he : D ![a + 2*b^2/δ, h+δ, h+δ] - arrow a b h = (1/δ : ℝ) • (Vᴴ * V) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp only [Matrix.smul_apply, Matrix.mul_apply] <;>
      norm_num [arrow, D, V, diagonal_apply, Fin.sum_univ_succ, Complex.real_smul] <;>
      field_simp
    all_goals ring
  rw [Matrix.le_iff, he]
  exact (posSemidef_conjTranspose_mul_self _).smul (by positivity)

private lemma row_sum {U : Matrix ι ι ℂ} (hu : U * star U = 1) (i : ι) :
    ∑ j, Complex.normSq (U i j) = 1 := by
  have hd : D (fun _ : ι ↦ 1) = 1 := by simp [D]
  simpa only [hd, mul_one, hu, one_apply_eq, Complex.one_re] using
    (diagonal_entry U (fun _ ↦ 1) i).symm

private lemma trace_bound {A : Mat n} (hA : 0 ≤ A) {d : Fin n → ℝ} (hm : A ≤ D d)
    (hd : ∀ j, 0 ≤ d j) {r : ℝ} (hr : 1 ≤ r) :
    (A ^ r).trace.re ≤ ∑ j, d j ^ r := by
  let h := hA.posSemidef.isHermitian
  let U : Mat n := h.eigenvectorUnitary
  let e := h.eigenvalues
  have hu : star U * U = 1 := h.eigenvectorUnitary.property.1
  have hu' : U * star U = 1 := h.eigenvectorUnitary.property.2
  have hu₁ : star U * star (star U) = 1 := by rwa [star_star]
  have ha : star U * A * U = D e := by
    have ht := h.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at ht
    exact ht
  have hp : A ^ r = U * D (fun i ↦ e i ^ r) * star U := by
    rw [CFC.rpow_eq_cfc_real hA, h.cfc_eq]
    rfl
  have hi (i : Fin n) : e i ^ r ≤ ((star U * D (fun j ↦ d j ^ r) * U) i i).re := by
    have hpos := (Matrix.le_iff.mp hm).conjTranspose_mul_mul_same U
    rw [← Matrix.star_eq_conjTranspose, mul_sub, sub_mul, ha] at hpos
    have hl := (Complex.nonneg_iff.mp (hpos.diag_nonneg (i := i))).1
    have hdii : D e i i = (e i : ℂ) := diagonal_apply_eq _ _
    rw [Matrix.sub_apply, Complex.sub_re, hdii, Complex.ofReal_re,
      sub_nonneg] at hl
    have hle := Real.rpow_le_rpow (show 0 ≤ e i from hA.posSemidef.eigenvalues_nonneg i)
      hl (by linarith : 0 ≤ r)
    apply hle.trans
    have hh (z : Fin n → ℝ) :
        ((star U * D z * U) i i).re = ∑ j, Complex.normSq (star U i j) * z j := by
      simpa only [star_star] using diagonal_entry (star U) z i
    rw [hh, hh]
    exact (convexOn_rpow hr).map_sum_le (w := fun j ↦ Complex.normSq (star U i j))
      (p := d) (fun _ _ ↦ Complex.normSq_nonneg _) (row_sum hu₁ i) (fun j _ ↦ hd j)
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hi i)
  rw [← Complex.re_sum] at hs
  change (∑ i, e i ^ r) ≤ (star U * D (fun j ↦ d j ^ r) * U).trace.re at hs
  rw [trace_mul_cycle, hu', one_mul, D, trace_diagonal, Complex.re_sum] at hs
  rw [hp, trace_mul_cycle, hu, one_mul, D, trace_diagonal, Complex.re_sum]
  simpa only [Complex.ofReal_re] using hs

private lemma norm_bound {A : Mat n} (hA : 0 ≤ A) {d : Fin n → ℝ} (hm : A ≤ D d)
    {t : ℝ} (ht : 0 ≤ t) (hd : ∀ j, 0 ≤ d j ∧ d j ≤ t) : ‖A‖ ≤ t := by
  apply (CStarAlgebra.norm_le_norm_of_nonneg_of_le hA hm).trans
  rw [D, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg ht]
  intro j
  rw [Complex.norm_real, Real.norm_of_nonneg (hd j).1]
  exact (hd j).2

/-! ## The scalar separation -/

private lemma small_pos (p : ℝ) : 0 < small p := by unfold small; positivity
private lemma large_pos (p : ℝ) : 0 < large p := by unfold large; positivity

private lemma small_lt_one {p : ℝ} (hp : 0 < p) (hp' : p < 2) : small p < 1 := by
  have hj := (Real.strictConcaveOn_rpow (by linarith : 0 < p/2) (by linarith)).2
    (show (16 : ℝ) ∈ Set.Ici 0 by norm_num) (show (1/16 : ℝ) ∈ Set.Ici 0 by norm_num)
    (by norm_num) (show (0 : ℝ) < 1/17 by norm_num)
    (show (0 : ℝ) < 16/17 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at hj
  rw [show (1/17 : ℝ) * 16 + 16/17 * (1/16) = 1 by norm_num, Real.one_rpow] at hj
  unfold small
  linarith only [hj]

private lemma choose_power {s : ℝ} (hs : 0 < s) (C : ℝ) :
    ∃ w : ℝ, 0 < w ∧ C < w ^ s := by
  obtain ⟨y, hy⟩ := exists_gt (max C 0)
  have hy0 : 0 < y := lt_of_le_of_lt (le_max_right _ _) hy
  refine ⟨y ^ s⁻¹, Real.rpow_pos_of_pos hy0 _, ?_⟩
  rw [Real.rpow_inv_rpow hy0.le hs.ne']
  exact lt_of_le_of_lt (le_max_left _ _) hy

private lemma realize {p w : ℝ} (hp : 0 < p) (hw : 0 < w) :
    ∃ L, halfPower p L = w := by
  refine ⟨(2*w) ^ p⁻¹, ?_⟩
  have ht : 0 ≤ (2*w) ^ p⁻¹ := by positivity
  rw [halfPower, ← Real.rpow_natCast_mul ht, show (↑(2 : ℕ) : ℝ) * (p/2) = p by
    push_cast; ring, Real.rpow_inv_rpow (by positivity) hp.ne']
  ring

private lemma low_gap {r a d b : ℝ} (hr : 0 < r) (hr' : r < 1) (ha : 0 ≤ a)
    (ha' : a < b) (hd : 0 ≤ d) :
    ∃ w : ℝ, 0 < w ∧ a ^ r + 2 * (w + d/2) ^ r < b ^ r + 2 * w ^ r := by
  have he : 0 < b ^ r - a ^ r := sub_pos.mpr (Real.rpow_lt_rpow ha ha' hr)
  obtain ⟨w, hw, hbig⟩ := choose_power (by linarith : 0 < 1-r) (d / (b ^ r - a ^ r))
  refine ⟨w, hw, ?_⟩
  have hdw : w ^ (r-1) * d < b ^ r - a ^ r := by
    rw [show r - 1 = -(1-r) by ring, Real.rpow_neg hw.le, inv_mul_eq_div,
      div_lt_iff₀ (by positivity), mul_comm]
    exact (div_lt_iff₀ he).mp hbig
  have hpow {x : ℝ} (hx : 0 < x) : x ^ r = x ^ (r-1) * x := by
    rw [← Real.rpow_add_one hx.ne', sub_add_cancel]
  have hinc : (w+d/2) ^ r ≤ w ^ r + w ^ (r-1) * (d/2) := by
    rw [hpow (by positivity : 0 < w+d/2), hpow hw, ← mul_add]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hw
      (by linarith) (by linarith)) (by positivity)
  linarith only [hdw, hinc]

private lemma low_separation {r a d : ℝ} (hr : 0 < r) (hr' : r < 1) (ha : 0 ≤ a)
    (ha' : a < 1) (hd : 0 ≤ d) :
    ∃ w : ℝ, 0 < w ∧ a ^ r + 2 * (w + d/2) ^ r < 1 + 2 * (w + 1/2) ^ r := by
  obtain ⟨w, hw, h⟩ := low_gap hr hr' ha ha' hd
  refine ⟨w, hw, ?_⟩
  rw [Real.one_rpow] at h
  have hmid := Real.rpow_le_rpow hw.le (show w ≤ w + 1/2 by linarith) hr.le
  linarith only [h, hmid]

private lemma high_gap {r C t v : ℝ} (hr : 1 < r) (hC : 0 ≤ C)
    (ht : 0 ≤ t) (ht' : t < v) :
    ∃ w : ℝ, 0 < w ∧ C ^ r + 2 * (w + t) ^ r < 2 * (w + v) ^ r := by
  have hv : 0 < v := lt_of_le_of_lt ht ht'
  obtain ⟨w, hw, hbig⟩ := choose_power (by linarith : 0 < r-1) (C ^ r / (v-t))
  refine ⟨w, hw, ?_⟩
  have hg := (div_lt_iff₀ (by linarith : 0 < v - t)).mp hbig
  have hpow {x : ℝ} (hx : 0 < x) : x ^ r = x ^ (r-1) * x := by
    rw [← Real.rpow_add_one hx.ne', sub_add_cancel]
  have hinc : (w+t) ^ r + w ^ (r-1) * (v - t) ≤ (w+v) ^ r := by
    have h₁ := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (show 0 ≤ w+t by positivity)
        (show w+t ≤ w+v by linarith) (by linarith : 0 ≤ r-1)) (by positivity : 0 ≤ w+t)
    have h₂ := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hw.le (show w ≤ w+v by linarith) (by linarith : 0 ≤ r-1))
      (by linarith : 0 ≤ v-t)
    rw [hpow (by positivity : 0 < w+t), hpow (by positivity : 0 < w+v)]
    linarith only [h₁, h₂]
  linarith only [hg, hinc, Real.rpow_nonneg hC r]

private lemma high_separation {r C t : ℝ} (hr : 1 < r) (hC : 0 ≤ C)
    (ht : 0 ≤ t) (ht' : t < 1/2) :
    ∃ w : ℝ, 0 < w ∧ C ^ r + 2 * (w + t) ^ r < 1 + 2 * (w + 1/2) ^ r := by
  obtain ⟨w, hw, h⟩ := high_gap hr hC ht ht'
  exact ⟨w, hw, by linarith only [h]⟩

private def δ (p : ℝ) := (1 - small p) / 4
private def tShift (p : ℝ) := small p / 2 + δ p
private def cap (p : ℝ) := large p + 2 * cross p ^ 2 / δ p

private lemma shift_data {p : ℝ} (hp : 0 < p) (hp' : p < 2) :
    0 < δ p ∧ 0 ≤ tShift p ∧ tShift p < 1/2 ∧ 0 < cap p := by
  have h := small_lt_one hp hp'
  have hd : 0 < δ p := by unfold δ; linarith
  have hs := small_pos p
  have hl := large_pos p
  refine ⟨hd, ?_, ?_, ?_⟩
  · unfold tShift; positivity
  · unfold tShift δ; linarith
  · unfold cap; positivity

private lemma high_majorant {x p : ℝ} (hp : 0 < p) (hp' : p < 2)
    (hx : x = 15/4 ∨ x = -15/4) (L : ℝ) :
    average p (X x 0 L) ≤
      D ![cap p, halfPower p L + tShift p, halfPower p L + tShift p] := by
  have hd := (shift_data hp hp').1
  have h₁ : average p (X x 0 L) = arrow (large p) (cross p) (halfPower p L + small p/2) ∨
      average p (X x 0 L) = arrow (large p) (-cross p) (halfPower p L + small p/2) := by
    rcases hx with rfl | rfl
    · left
      rw [avg_config (u := 4) (v := 1) (by simp [config]) hp.le]
      unfold small large cross
      congr 1 <;> ring
    · right
      rw [avg_config (u := 4) (v := -1) (by simp [config]) hp.le]
      unfold small large cross
      congr 1 <;> ring
  unfold cap tShift
  rw [← add_assoc]
  rcases h₁ with h | h
  · rw [h]
    exact arrow_majorant hd _ _ _
  · rw [h]
    simpa only [neg_sq] using arrow_majorant hd (large p) (-cross p) (halfPower p L + small p/2)

private lemma high_trace {x p r : ℝ} (hp : 0 < p) (hp' : p < 2)
    (hx : x = 15/4 ∨ x = -15/4) (hr : 1 ≤ r) (L : ℝ) :
    (average p (X x 0 L) ^ r).trace.re ≤
      cap p ^ r + 2 * (halfPower p L + tShift p) ^ r := by
  obtain ⟨_, ht, _, hC⟩ := shift_data hp hp'
  have hw : 0 ≤ halfPower p L := by unfold halfPower; positivity
  have hd : ∀ j, (0 : ℝ) ≤ ![cap p, halfPower p L + tShift p, halfPower p L + tShift p] j := by
    intro j
    fin_cases j <;> simp [hC.le, add_nonneg hw ht]
  apply (trace_bound (average_nonneg _ _) (high_majorant hp hp' hx L) hd hr).trans
  norm_num [Fin.sum_univ_succ]
  exact le_of_eq (by ring)

private lemma fails_of_center {p q x z L : ℝ} (hp : 0 < p) (hq : 0 < q)
    (h₁ : (average p (X x z L) ^ (q/p)).trace.re <
      (average p (X 0 0 L) ^ (q/p)).trace.re)
    (h₂ : (average p (X (-x) (-z) L) ^ (q/p)).trace.re <
      (average p (X 0 0 L) ^ (q/p)).trace.re) :
    ¬ Admissible 3 p q := by
  intro h
  have hl (Y : Mat 3) (hy : (average p Y ^ (q/p)).trace.re <
      (average p (X 0 0 L) ^ (q/p)).trace.re) : G p q Y < G p q (X 0 0 L) := by
    rw [G_eq hp hq, G_eq hp hq]
    exact Real.rpow_lt_rpow
      (Complex.nonneg_iff.mp CFC.rpow_nonneg.posSemidef.trace_nonneg).1 hy (by positivity)
  have ht := h (X x z L) (X (-x) (-z) L)
  rw [sum_X, G_scale hp hq (by norm_num)] at ht
  linarith only [ht, hl _ h₁, hl _ h₂]

private lemma fails_low {p q : ℝ} (hp : 0 < p) (hp' : p < 2)
    (hq : 0 < q) (hqp : q < p) : ¬ Admissible 3 p q := by
  have hr : 0 < q/p := by positivity
  have hr' : q/p < 1 := (div_lt_one hp).mpr hqp
  obtain ⟨w, hw, hsep⟩ := low_separation hr hr' (small_pos p).le
    (small_lt_one hp hp') (large_pos p).le
  obtain ⟨L, rfl⟩ := realize hp hw
  have hk (z : ℝ) (hz : z = 15/4 ∨ z = -15/4) :
      (average p (X 0 z L) ^ (q/p)).trace.re < (average p (X 0 0 L) ^ (q/p)).trace.re := by
    rw [center_trace hp.le]
    exact lt_of_le_of_lt (low_trace hp.le hz hr.le hr'.le L) hsep
  apply fails_of_center hp hq (hk (15/4) (.inl rfl))
  rw [neg_zero, ← neg_div]
  exact hk _ (.inr rfl)

private lemma fails_high {p q : ℝ} (hp : 0 < p) (hp' : p < 2)
    (hq : 0 < q) (hpq : p < q) : ¬ Admissible 3 p q := by
  have hr : 1 < q/p := (one_lt_div hp).mpr hpq
  obtain ⟨_, ht, ht', hC⟩ := shift_data hp hp'
  obtain ⟨w, hw, hsep⟩ := high_separation hr hC.le ht ht'
  obtain ⟨L, rfl⟩ := realize hp hw
  have hk (x : ℝ) (hx : x = 15/4 ∨ x = -15/4) :
      (average p (X x 0 L) ^ (q/p)).trace.re < (average p (X 0 0 L) ^ (q/p)).trace.re := by
    rw [center_trace hp.le]
    exact lt_of_le_of_lt (high_trace hp hp' hx hr.le L) hsep
  apply fails_of_center hp hq (hk (15/4) (.inl rfl))
  rw [neg_zero, ← neg_div]
  exact hk _ (.inr rfl)

/-- Every positive finite outer exponent different from p fails, in the
    entire subquadratic range and every dimension at least three. -/
theorem necessary {p q : ℝ} (hn : 3 ≤ n) (hp : 0 < p) (hp' : p < 2) (hq : 0 < q)
    (had : Admissible n p q) : q = p := by
  rcases lt_trichotomy q p with h | h | h
  · exact (fails_low hp hp' hq h (downward hp hq hn had)).elim
  · exact h
  · exact (fails_high hp hp' hq h (downward hp hq hn had)).elim

/-- In particular the trace assertion fails at every intermediate p in
    every dimension at least three. -/
theorem trace_failure {p : ℝ} (hn : 3 ≤ n) (hp : 1 < p) (hp' : p < 2) :
    ¬ TraceAdmissible n p := by
  intro h
  have he (A : Mat n) : G p 1 A = F p A := by
    unfold G schatten F traceNorm
    rw [CFC.rpow_one _ (CFC.abs_nonneg _), div_one, Real.rpow_one]
  have ht : Admissible n p 1 := by
    intro X Y
    simpa only [he] using h X Y
  exact hp.ne (necessary hn (by linarith) hp' zero_lt_one ht)

private lemma op_fails_three {p : ℝ} (hp : 0 < p) (hp' : p < 2) :
    ¬ OperatorAdmissible 3 p := by
  obtain ⟨_, ht, ht', hC⟩ := shift_data hp hp'
  obtain ⟨L, hw⟩ := realize hp hC
  have hmid : cap p + 1/2 ≤ ‖average p (X 0 0 L)‖ := by
    rw [average_center hp.le, D, Matrix.l2_opNorm_diagonal]
    apply le_trans _ (norm_le_pi_norm _ (1 : Fin 3))
    rw [Complex.norm_real, Real.norm_of_nonneg (by simp; positivity)]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [← hw, halfPower]
    exact le_of_eq (by ring)
  have hk (x : ℝ) (hx : x = 15/4 ∨ x = -15/4) :
      ‖modulus p (X x 0 L)‖ < ‖modulus p (X 0 0 L)‖ := by
    have hu := high_majorant hp hp' hx L
    rw [hw] at hu
    have hb : ‖average p (X x 0 L)‖ ≤ cap p + tShift p := by
      apply norm_bound (average_nonneg p _) hu (by positivity)
      intro j
      fin_cases j <;> constructor <;> simp <;> linarith
    unfold modulus
    rw [CFC.norm_rpow _ (by positivity) (average_nonneg _ _),
      CFC.norm_rpow _ (by positivity) (average_nonneg _ _)]
    exact Real.rpow_lt_rpow (norm_nonneg _) (by linarith) (by positivity)
  intro h
  have ht₁ := h (X (15/4) 0 L) (X (-(15/4)) (-0) L)
  rw [sum_X, modulus_scale hp (by norm_num), norm_smul, Real.norm_of_nonneg (by norm_num),
    neg_zero, ← neg_div] at ht₁
  linarith only [ht₁, hk _ (.inl rfl), hk _ (.inr rfl)]

theorem operator_failure {p : ℝ} (hn : 3 ≤ n) (hp : 0 < p) (hp' : p < 2) :
    ¬ OperatorAdmissible n p :=
  fun h ↦ op_fails_three hp hp' (op_downward hp hn h)

#print axioms necessary
#print axioms trace_failure
#print axioms operator_failure


/-! ## The surviving exponent

We prove sufficiency without importing a Schatten triangle inequality.
The trace of |T|^p for Hermitian T is the maximum of sums of the p-th
powers of the absolute diagonal entries in orthonormal coordinates.
The Hermitian dilation then gives convexity of the original p-th moment.
-/

private lemma convex_abs_pow {p : ℝ} (hp : 1 ≤ p) :
    ConvexOn ℝ Set.univ (fun x : ℝ ↦ ‖x‖ ^ p) := by
  refine ⟨convex_univ, ?_⟩
  intro x hx y hy a b ha hb hab
  have hl := convexOn_univ_norm.2 hx hy ha hb hab
  exact (Real.rpow_le_rpow (norm_nonneg _) hl (by linarith)).trans
    ((convexOn_rpow hp).2 (norm_nonneg x) (norm_nonneg y) ha hb hab)

private def cost (p : ℝ) (A : Matrix ι ι ℂ) := (CFC.abs A ^ p).trace.re

private def diagCost (p : ℝ) (U A : Matrix ι ι ℂ) :=
  ∑ i, ‖((star U * A * U) i i).re‖ ^ p

private lemma cost_spectral {A : Matrix ι ι ℂ} (h : A.IsHermitian) (p : ℝ) :
    cost p A = ∑ i, ‖h.eigenvalues i‖ ^ p := by
  let V : Matrix ι ι ℂ := h.eigenvectorUnitary
  let e := h.eigenvalues
  have hv : star V * V = 1 := h.eigenvectorUnitary.property.1
  have hv' : V * star V = 1 := h.eigenvectorUnitary.property.2
  have ha : CFC.abs A = V * D (fun j ↦ ‖e j‖) * star V := by
    rw [CFC.abs_eq_cfc_norm _ h, h.cfc_eq]
    rfl
  have hm : CFC.abs A * V = V * D (fun j ↦ ‖e j‖) := by rw [ha, mul_assoc, hv, mul_one]
  unfold cost
  rw [rpow_basis (CFC.abs_nonneg A) _ hm hv', trace_mul_cycle, hv, one_mul, D,
    trace_diagonal, Complex.re_sum]
  simp only [Complex.ofReal_re, e]

private lemma cost_eq_diag {A : Matrix ι ι ℂ} (h : A.IsHermitian) (p : ℝ) :
    cost p A = diagCost p h.eigenvectorUnitary A := by
  have he := h.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_star_apply] at he
  rw [cost_spectral h, diagCost, he]
  apply Finset.sum_congr rfl
  intro i _
  rw [diagonal_apply_eq]
  rfl

private lemma diagCost_le {A U : Matrix ι ι ℂ} (h : A.IsHermitian)
    (hu : star U * U = 1) (hu' : U * star U = 1) {p : ℝ} (hp : 1 ≤ p) :
    diagCost p U A ≤ cost p A := by
  let V : Matrix ι ι ℂ := h.eigenvectorUnitary
  let e := h.eigenvalues
  let W := star U * V
  have hv : star V * V = 1 := h.eigenvectorUnitary.property.1
  have hv' : V * star V = 1 := h.eigenvectorUnitary.property.2
  have hw : W * star W = 1 := by
    unfold W
    rw [star_mul, star_star, ← mul_assoc, mul_assoc (star U), hv',
      mul_one, hu]
  have hw' : star W * W = 1 := by
    unfold W
    rw [star_mul, star_star, ← mul_assoc, mul_assoc (star V), hu', mul_one, hv]
  have ha : A = V * D e * star V := h.spectral_theorem
  have hm : star U * A * U = W * D e * star W := by
    unfold W
    rw [ha, star_mul, star_star]
    simp only [mul_assoc]
  have hj (i : ι) :
      ‖((star U * A * U) i i).re‖ ^ p ≤ ((W * D (fun j ↦ ‖e j‖ ^ p) * star W) i i).re := by
    rw [hm, diagonal_entry, diagonal_entry]
    exact (convex_abs_pow hp).map_sum_le (w := fun j ↦ Complex.normSq (W i j))
      (p := e) (fun j _ ↦ Complex.normSq_nonneg _) (row_sum hw i) (fun _ _ ↦ Set.mem_univ _)
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hj i)
  rw [← Complex.re_sum] at hs
  change diagCost p U A ≤ (W * D (fun j ↦ ‖e j‖ ^ p) * star W).trace.re at hs
  rw [trace_mul_cycle, hw', one_mul, D, trace_diagonal, Complex.re_sum] at hs
  rw [cost_spectral h]
  simpa only [Complex.ofReal_re, e] using hs

private lemma cost_convex {p a b : ℝ} (hp : 1 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a+b = 1) {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    cost p (a • A + b • B) ≤ a * cost p A + b * cost p B := by
  have hM : (a • A + b • B).IsHermitian := by
    change star (a • A + b • B) = _
    rw [star_add, star_smul, star_smul, star_trivial a, star_trivial b, hA.isSelfAdjoint.star_eq,
      hB.isSelfAdjoint.star_eq]
  let U : Matrix ι ι ℂ := hM.eigenvectorUnitary
  have hu : star U * U = 1 := hM.eigenvectorUnitary.property.1
  have hu' : U * star U = 1 := hM.eigenvectorUnitary.property.2
  rw [cost_eq_diag hM]
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left (diagCost_le hA hu hu' hp) ha)
    (mul_le_mul_of_nonneg_left (diagCost_le hB hu hu' hp) hb))
  unfold diagCost
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, Matrix.add_apply,
    Matrix.smul_apply, Complex.real_smul, Complex.add_re, Complex.re_ofReal_mul]
  exact (convex_abs_pow hp).2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

private lemma block_powers {A B : Mat n} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hm : 0 ≤ fromBlocks A 0 0 B) (r : ℝ) :
    (fromBlocks A 0 0 B) ^ r = fromBlocks (A ^ r) 0 0 (B ^ r) := by
  let V := fromRows (1 : Mat n) (0 : Mat n)
  let W := fromRows (0 : Mat n) (1 : Mat n)
  have hV : fromBlocks A 0 0 B * V = V * A := by
    simp [V, fromBlocks_mul_fromRows, fromRows_mul]
  have hW : fromBlocks A 0 0 B * W = W * B := by
    simp [W, fromBlocks_mul_fromRows, fromRows_mul]
  have hi : fromCols V W = 1 := by
    ext (i|i) (j|j) <;> simp [V, W, Matrix.one_apply]
  calc (fromBlocks A 0 0 B) ^ r
    _ = (fromBlocks A 0 0 B) ^ r * fromCols V W := by rw [hi, mul_one]
    _ = fromCols (V * A ^ r) (W * B ^ r) := by
      rw [mul_fromCols, rpow_intertwine hm ha hV, rpow_intertwine hm hb hW]
    _ = _ := by ext (i|i) (j|j) <;> simp [V, W, fromRows_mul]

private def dilation (X : Mat n) := fromBlocks 0 X (star X) 0

private lemma dilation_hermitian (X : Mat n) : (dilation X).IsHermitian := by
  simp [Matrix.IsHermitian, dilation, star_eq_conjTranspose, fromBlocks_conjTranspose]

private lemma dilation_cost {p : ℝ} (hp : 0 < p) (X : Mat n) :
    cost p (dilation X) = 2 * (average p X).trace.re := by
  have hsq : star (dilation X) * dilation X = fromBlocks (X * star X) 0 0 (star X * X) := by
    rw [(dilation_hermitian X).isSelfAdjoint.star_eq]
    simp [dilation, fromBlocks_multiply]
  have hn := star_mul_self_nonneg (dilation X)
  rw [hsq] at hn
  unfold cost
  rw [CFC.abs, CFC.sqrt_eq_rpow, CFC.rpow_rpow_of_exponent_nonneg _
    _ _ (by norm_num) hp.le (star_mul_self_nonneg _), one_div_mul_eq_div, hsq,
    block_powers (mul_star_self_nonneg _) (star_mul_self_nonneg _) hn, average_gram _ hp.le,
    trace_smul, trace_add, Complex.real_smul, Complex.re_ofReal_mul, Complex.add_re]
  simp only [Matrix.trace, diag_apply, Fintype.sum_sum_type, fromBlocks_apply₁₁,
    fromBlocks_apply₂₂, Complex.add_re]
  ring

private lemma moment_convex {p a b : ℝ} (hp : 1 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a+b = 1) (X Y : Mat n) :
    (average p (a • X + b • Y)).trace.re ≤
      a * (average p X).trace.re + b * (average p Y).trace.re := by
  have h := cost_convex hp ha hb hab (dilation_hermitian X) (dilation_hermitian Y)
  have he : a • dilation X + b • dilation Y = dilation (a • X + b • Y) := by
    simp [dilation, fromBlocks_add, fromBlocks_smul, star_smul]
  have hp₀ := lt_of_lt_of_le zero_lt_one hp
  rw [he, dilation_cost hp₀, dilation_cost hp₀, dilation_cost hp₀] at h
  linarith only [h]

private lemma self_eq {p : ℝ} (hp : 0 < p) (X : Mat n) :
    G p p X = (average p X).trace.re ^ (1 / p : ℝ) := by
  rw [G_eq hp hp, div_self hp.ne', CFC.rpow_one _ (average_nonneg _ _)]

private lemma G_nonneg (p q : ℝ) (X : Mat n) : 0 ≤ G p q X :=
  Real.rpow_nonneg (Complex.nonneg_iff.mp CFC.rpow_nonneg.posSemidef.trace_nonneg).1 _

private lemma self_ball {p : ℝ} (hp : 0 < p) (X : Mat n) :
    G p p X ≤ 1 ↔ (average p X).trace.re ≤ 1 := by
  have hnn := (Complex.nonneg_iff.mp (average_nonneg p X).posSemidef.trace_nonneg).1
  rw [self_eq hp]
  simpa only [Real.one_rpow] using
    (Real.rpow_le_rpow_iff hnn zero_le_one (by positivity : (0 : ℝ) < 1/p))

private lemma self_subadditive_bound {p a b : ℝ} (hp : 1 ≤ p) (ha : 0 < a) (hb : 0 < b)
    {X Y : Mat n} (hx : G p p X ≤ a) (hy : G p p Y ≤ b) : G p p (X+Y) ≤ a+b := by
  have hp₀ := lt_of_lt_of_le zero_lt_one hp
  have hsum : 0 < a+b := by positivity
  have hs : a/(a+b)+b/(a+b) = 1 := by rw [← add_div, div_self hsum.ne']
  have hscale (Z : Mat n) {u : ℝ} (hu : 0 < u) (hz : G p p Z ≤ u) :
      (average p (u⁻¹ • Z)).trace.re ≤ 1 := by
    rw [← self_ball hp₀, G_scale hp₀ hp₀ (by positivity), inv_mul_eq_div]
    exact (div_le_one hu).mpr hz
  have hm := (moment_convex hp (by positivity) (by positivity) hs (a⁻¹ • X) (b⁻¹ • Y)).trans
    (add_le_add (mul_le_mul_of_nonneg_left (hscale X ha hx) (by positivity))
      (mul_le_mul_of_nonneg_left (hscale Y hb hy) (by positivity)))
  have hscale' (u : ℝ) (hu : 0 < u) : u / (a+b) * u⁻¹ = (a+b)⁻¹ := by field_simp
  rw [smul_smul, smul_smul, hscale' _ ha, hscale' _ hb, ← smul_add, mul_one, mul_one, hs,
    ← self_ball hp₀, G_scale hp₀ hp₀ (by positivity), inv_mul_eq_div] at hm
  exact (div_le_one hsum).mp hm

theorem self_admissible {p : ℝ} (hp : 1 ≤ p) : Admissible n p p := by
  intro X Y
  by_contra! h
  let ε := (G p p (X+Y) - (G p p X + G p p Y)) / 4
  have he : 0 < ε := by unfold ε; linarith
  have hx := G_nonneg p p X
  have hy := G_nonneg p p Y
  have hu := self_subadditive_bound (X := X) (Y := Y) hp (a := G p p X + ε) (b := G p p Y + ε)
    (by positivity) (by positivity) (le_add_of_nonneg_right he.le) (le_add_of_nonneg_right he.le)
  unfold ε at hu
  linarith only [h, hu]

/-- The full classification of the finite outer Schatten exponents for
    1 ≤ p < 2. Together with operator_failure this gives Qₙ(p) = {p}. -/
theorem finite_classification {p q : ℝ} (hn : 3 ≤ n) (hp : 1 ≤ p) (hp' : p < 2) (hq : 1 ≤ q) :
    Admissible n p q ↔ q = p := by
  refine ⟨necessary hn (by linarith) hp' (by linarith), ?_⟩
  rintro rfl
  exact self_admissible hp

#print axioms self_admissible
#print axioms finite_classification


/-! ## Superquadratic exponents

The same three-dimensional obstruction also gives a direct proof in the
previously settled range p > 2. Strict Jensen now has the other sign.
An asymmetric convex combination takes the place of the midpoint.
-/

private lemma one_lt_small {p : ℝ} (hp : 2 < p) : 1 < small p := by
  have hj := (strictConvexOn_rpow (by linarith : 1 < p/2)).2
    (show (16 : ℝ) ∈ Set.Ici 0 by norm_num) (show (1/16 : ℝ) ∈ Set.Ici 0 by norm_num)
    (by norm_num) (show (0 : ℝ) < 1/17 by norm_num)
    (show (0 : ℝ) < 16/17 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at hj
  rw [show (1/17 : ℝ) * 16 + 16/17 * (1/16) = 1 by norm_num, Real.one_rpow] at hj
  unfold small
  linarith only [hj]

private lemma arrow_minorant {ε : ℝ} (he : 0 < ε) (a b h : ℝ) :
    D ![a-ε, h-2*b^2/ε, h-2*b^2/ε] ≤ arrow a b h := by
  let V : Mat 3 := !![(ε : ℂ), 2*b, 0; ε, 0, 2*b; 0, 0, 0]
  have hc : (ε : ℂ) ≠ 0 := by exact_mod_cast he.ne'
  have hm : arrow a b h - D ![a-ε, h-2*b^2/ε, h-2*b^2/ε] =
      (1/(2*ε) : ℝ) • (Vᴴ * V) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp only [Matrix.smul_apply, Matrix.mul_apply] <;>
      norm_num [arrow, D, V, map_ofNat, diagonal_apply, Fin.sum_univ_succ, Complex.real_smul] <;>
      field_simp
    all_goals ring
  rw [Matrix.le_iff, hm]
  exact (posSemidef_conjTranspose_mul_self _).smul (by positivity)

private lemma trace_lower {A : Mat n} {d : Fin n → ℝ} (hm : D d ≤ A)
    (hd : ∀ j, 0 ≤ d j) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    ∑ j, d j ^ r ≤ (A ^ r).trace.re := by
  have hn : 0 ≤ D d := by
    rw [Matrix.nonneg_iff_posSemidef, D, posSemidef_diagonal_iff]
    intro j
    simp [Complex.nonneg_iff, hd j]
  have ht := (Matrix.le_iff.mp (CFC.rpow_le_rpow ⟨hr,hr'⟩ hm)).trace_nonneg
  rw [trace_sub, sub_nonneg, rpow_D hn, D, trace_diagonal] at ht
  simpa only [Complex.re_sum, Complex.ofReal_re] using (Complex.le_def.mp ht).1

private lemma trace_diag_lower {A : Mat n} (ha : 0 ≤ A) {r : ℝ} (hr : 1 ≤ r) :
    ∑ i, (A i i).re ^ r ≤ (A ^ r).trace.re := by
  have hh := diagCost_le (U := 1) ha.posSemidef.isHermitian (by simp) (by simp) hr
  unfold diagCost cost at hh
  rw [CFC.abs_of_nonneg _ ha, star_one, one_mul, mul_one] at hh
  apply le_trans _ hh
  apply Finset.sum_le_sum
  intro i _
  rw [Real.norm_of_nonneg (Complex.nonneg_iff.mp (ha.posSemidef.diag_nonneg (i := i))).1]

private lemma norm_diag_lower {A : Mat n} (ha : 0 ≤ A) (i : Fin n) :
    (A i i).re ≤ ‖A‖ := by
  have ht := (CStarAlgebra.norm_le_iff_le_algebraMap A (norm_nonneg A) ha).mp le_rfl
  have hi := (Complex.nonneg_iff.mp ((Matrix.le_iff.mp ht).diag_nonneg (i := i))).1
  rw [Matrix.sub_apply, Complex.sub_re, Algebra.algebraMap_eq_smul_one, Matrix.smul_apply,
    Matrix.one_apply_eq, Complex.real_smul, mul_one, Complex.ofReal_re, sub_nonneg] at hi
  exact hi

private def patternX (x y z L : ℝ) : Mat 3 :=
  !![(x : ℂ), y, 0; 0, 0, L; y, z, 0]

private def powAbs (p x : ℝ) := (x^2)^(p/2)

private lemma pattern_average {x y z p : ℝ} (hxy : x*y = 0) (hyz : y*z = 0)
    (hp : 0 < p) (L : ℝ) :
    average p (patternX x y z L) =
      D ![(x^2+y^2)^(p/2), halfPower p L + (z^2+y^2)^(p/2)/2,
        halfPower p L + (z^2+y^2)^(p/2)/2] := by
  have h₁ : (x : ℂ)*y = 0 := by exact_mod_cast hxy
  have h₂ : (y : ℂ)*z = 0 := by exact_mod_cast hyz
  have h₃ : (y : ℂ)*x = 0 := by rw [mul_comm, h₁]
  have h₄ : (z : ℂ)*y = 0 := by rw [mul_comm, h₂]
  have hg : star (patternX x y z L) * patternX x y z L = D ![x^2+y^2,z^2+y^2,L^2] ∧
      patternX x y z L * star (patternX x y z L) = D ![x^2+y^2,L^2,z^2+y^2] := by
    constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply] <;>
      norm_num [patternX, star_eq_conjTranspose, Fin.sum_univ_succ, D, diagonal_apply, sq,
        h₁, h₂, h₃, h₄] <;> ring
  have hr := star_mul_self_nonneg (patternX x y z L)
  have hs := mul_star_self_nonneg (patternX x y z L)
  rw [hg.1] at hr
  rw [hg.2] at hs
  rw [average_gram _ hp.le, hg.1, hg.2, rpow_D hr, rpow_D hs]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [D, diagonal_apply, Complex.real_smul, halfPower] <;> ring

private lemma pattern_Y {p : ℝ} (hp : 0 < p) (y L : ℝ) :
    average p (patternX 0 y 0 L) =
      D ![powAbs p y, halfPower p L + powAbs p y / 2, halfPower p L + powAbs p y / 2] := by
  rw [pattern_average (zero_mul _) (mul_zero _) hp]
  simp [powAbs]

private lemma pattern_Z {p : ℝ} (hp : 0 < p) (x z L : ℝ) :
    average p (patternX x 0 z L) =
      D ![powAbs p x, halfPower p L + powAbs p z / 2, halfPower p L + powAbs p z / 2] := by
  rw [pattern_average (mul_zero _) (zero_mul _) hp]
  simp [powAbs]

private lemma choose_y {p : ℝ} (hp : 2 < p) :
    ∃ y : ℝ, 1 < y ∧ 1 < powAbs p y ∧ powAbs p y < small p := by
  obtain ⟨v,hv,hv'⟩ := exists_between (one_lt_small hp)
  have hp₀ : 0 < p := by linarith
  have ht : 0 < v := by linarith
  have h : 1 < v ^ p⁻¹ := by
    simpa using Real.rpow_lt_rpow (by norm_num : (0 : ℝ) ≤ 1) hv (inv_pos.mpr hp₀)
  refine ⟨v ^ p⁻¹, h, ?_⟩
  unfold powAbs
  rw [← Real.rpow_natCast_mul (Real.rpow_nonneg ht.le _),
      show (↑(2 : ℕ) : ℝ) * (p/2) = p by push_cast; ring, Real.rpow_inv_rpow ht.le hp₀.ne']
  exact ⟨hv, hv'⟩

private lemma mix {y : ℝ} (hy : 1 < y) (x z L : ℝ) :
    (1/y : ℝ) • patternX 0 y 0 L +
      (1-1/y : ℝ) • patternX (x/(1-1/y)) 0 (z/(1-1/y)) L = X x z L := by
  have hy0 : 0 < y := by linarith
  have ht := sub_pos.mpr ((div_lt_one hy0).mpr hy)
  have hyC : (y : ℂ) ≠ 0 := by exact_mod_cast hy0.ne'
  have htC : (1 - (y : ℂ)⁻¹) ≠ 0 := by
    rw [one_div] at ht
    exact_mod_cast ht.ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [patternX, X, Complex.real_smul, mul_div_cancel₀ _ htC, hyC]
  ring

private lemma powAbs_nonneg (p x : ℝ) : 0 ≤ powAbs p x := by unfold powAbs; positivity

private lemma powAbs_zero {p : ℝ} (hp : 0 < p) : powAbs p 0 = 0 := by
  unfold powAbs
  rw [zero_pow (by decide : (2 : ℕ) ≠ 0), Real.zero_rpow (by positivity)]

private lemma diag_three {A : Mat 3} {a b : ℝ} (ha : 0 ≤ A) (he : A = D ![a,b,b]) (r : ℝ) :
    (A ^ r).trace.re = a^r + 2*b^r := by
  subst A
  rw [rpow_D ha, D, trace_diagonal]
  simp [Fin.sum_univ_succ]
  ring

private lemma bounds_mix {p q y x z L : ℝ} (hp : 0 < p) (hq : 0 < q) (hy : 1 < y)
    (h₁ : powAbs p y ^ (q/p) + 2*(halfPower p L + powAbs p y / 2) ^ (q/p) <
      (average p (X x z L) ^ (q/p)).trace.re)
    (h₂ : powAbs p (x/(1-1/y)) ^ (q/p) +
      2*(halfPower p L + powAbs p (z/(1-1/y))/2) ^ (q/p) <
      (average p (X x z L) ^ (q/p)).trace.re) :
    ¬ Admissible 3 p q := by
  let A := patternX 0 y 0 L
  let B := patternX (x/(1-1/y)) 0 (z/(1-1/y)) L
  have less (Y : Mat 3) (h : (average p Y ^ (q/p)).trace.re <
      (average p (X x z L) ^ (q/p)).trace.re) : G p q Y < G p q (X x z L) := by
    rw [G_eq hp hq, G_eq hp hq]
    exact Real.rpow_lt_rpow (Complex.nonneg_iff.mp
      CFC.rpow_nonneg.posSemidef.trace_nonneg).1 h (by positivity)
  have hA : G p q A < G p q (X x z L) := by
    apply less
    rw [diag_three (average_nonneg _ _) (pattern_Y hp y L)]
    exact h₁
  have hB : G p q B < G p q (X x z L) := by
    apply less
    rw [diag_three (average_nonneg _ _) (pattern_Z hp _ _ L)]
    exact h₂
  have hy0 : 0 < y := by linarith
  have ht := sub_pos.mpr ((div_lt_one hy0).mpr hy)
  intro h
  have hm := h ((1/y : ℝ) • A) ((1-1/y : ℝ) • B)
  have he : (1/y : ℝ) • A + (1-1/y : ℝ) • B = X x z L := mix hy x z L
  rw [he, G_scale hp hq (by positivity), G_scale hp hq ht.le] at hm
  linarith only [hm, mul_lt_mul_of_pos_left hA (by positivity : (0 : ℝ) < 1/y),
    mul_lt_mul_of_pos_left hB ht]

private lemma high_entry {p : ℝ} (hp : 0 < p) (L : ℝ) :
    average p (X (15/4) 0 L) = arrow (large p) (cross p) (halfPower p L + small p/2) := by
  rw [avg_config (u := 4) (v := 1) (by simp [config]) hp.le]
  unfold small large cross
  congr 1 <;> ring

private lemma super_low {p q : ℝ} (hp : 2 < p) (hq : 0 < q) (hqp : q < p) :
    ¬ Admissible 3 p q := by
  have hp₀ : 0 < p := by linarith
  have hr : 0 < q/p := by positivity
  have hr' := (div_lt_one hp₀).mpr hqp
  obtain ⟨y, hy, hv, hva⟩ := choose_y hp
  let ε := (small p - powAbs p y)/2
  have he : 0 < ε := by unfold ε; linarith
  let K := 2 * cross p ^ 2 / ε
  have hk : 0 ≤ K := by unfold K; positivity
  let T := powAbs p (15/4/(1-1/y))
  have ht : 0 ≤ T := powAbs_nonneg _ _
  have hv₀ : 0 ≤ powAbs p y := by linarith
  have hv' : powAbs p y < small p - ε := by unfold ε; linarith
  obtain ⟨w, hw, hg⟩ := low_gap hr hr' hv₀ hv'
    (by positivity : 0 ≤ 2*K + powAbs p y + T)
  obtain ⟨L, hL⟩ := realize hp₀ (by positivity : 0 < w+K)
  have ha : average p (X 0 (15/4) L) =
      arrow (small p) (cross p) (halfPower p L + large p/2) := by
    rw [avg_config (u := 1) (v := 4) (by simp [config]) hp₀.le]
    unfold small large cross
    congr 1 <;> ring
  have hD : D ![small p - ε, w + large p/2, w + large p/2] ≤ average p (X 0 (15/4) L) := by
    rw [ha, hL]
    have hh := arrow_minorant he (small p) (cross p) (w+K+large p/2)
    rw [show w+K+large p/2-2*cross p^2/ε = w+large p/2 by unfold K; ring] at hh
    exact hh
  have hl := large_pos p
  have hd : ∀ i, (0 : ℝ) ≤ ![small p - ε, w + large p/2, w + large p/2] i := by
    intro i
    fin_cases i <;> simp <;> linarith
  have hbound := trace_lower hD hd hr.le hr'.le
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
    Matrix.cons_val_zero, Matrix.cons_val_succ] at hbound
  have hlow : (small p - ε) ^ (q/p) + 2 * w ^ (q/p) ≤
      (average p (X 0 (15/4) L) ^ (q/p)).trace.re := by
    have hh := Real.rpow_le_rpow hw.le (by linarith : w ≤ w + large p/2) hr.le
    linarith only [hbound, hh]
  apply bounds_mix (x := 0) (z := 15/4) (L := L) hp₀ hq hy
  · rw [hL]
    have hh := Real.rpow_le_rpow (by positivity : 0 ≤ w+K+powAbs p y/2)
      (by linarith : w+K+powAbs p y/2 ≤ w+(2*K+powAbs p y+T)/2) hr.le
    linarith only [hg, hh, hlow]
  · rw [hL, zero_div, powAbs_zero hp₀, Real.zero_rpow hr.ne']
    have hh := Real.rpow_le_rpow (by positivity : 0 ≤ w+K+T/2)
      (by linarith : w+K+T/2 ≤ w+(2*K+powAbs p y+T)/2) hr.le
    change 0 + 2 * (w+K+T/2) ^ (q/p) < _
    linarith only [hg, hh, hlow, Real.rpow_nonneg hv₀ (q/p)]

private lemma super_high {p q : ℝ} (hp : 2 < p) (hq : 0 < q) (hpq : p < q) :
    ¬ Admissible 3 p q := by
  have hp₀ : 0 < p := by linarith
  have hr : 1 < q/p := (one_lt_div hp₀).mpr hpq
  have hr₀ : 0 ≤ q/p := by positivity
  obtain ⟨y, hy, hv, hva⟩ := choose_y hp
  let T := powAbs p (15/4/(1-1/y))
  have ht : 0 ≤ T := powAbs_nonneg _ _
  have hv₀ : 0 ≤ powAbs p y := by linarith
  obtain ⟨w, hw, hg⟩ := high_gap hr (by positivity : 0 ≤ powAbs p y + T)
    (by positivity : 0 ≤ powAbs p y/2) (by linarith : powAbs p y/2 < small p/2)
  obtain ⟨L, hL⟩ := realize hp₀ hw
  have hbound := trace_diag_lower (average_nonneg p (X (15/4) 0 L)) hr.le
  have hl := large_pos p
  have hlow : 2*(w+small p/2)^(q/p) ≤ (average p (X (15/4) 0 L) ^ (q/p)).trace.re := by
    apply le_trans _ hbound
    rw [high_entry hp₀, hL]
    norm_num [arrow, Fin.sum_univ_succ]
    linarith only [Real.rpow_nonneg hl.le (q/p)]
  apply bounds_mix (x := 15/4) (z := 0) (L := L) hp₀ hq hy
  · rw [hL]
    have hh := Real.rpow_le_rpow hv₀ (show powAbs p y ≤ powAbs p y + T by linarith) hr₀
    linarith only [hg, hh, hlow]
  · rw [hL, zero_div, powAbs_zero hp₀, zero_div, add_zero]
    have hh := Real.rpow_le_rpow ht (show T ≤ powAbs p y + T by linarith) hr₀
    have h' := Real.rpow_le_rpow hw.le (show w ≤ w + powAbs p y/2 by linarith) hr₀
    change T ^ (q/p) + 2*w^(q/p) < _
    linarith only [hg, hh, hlow, h']

private lemma super_operator {p : ℝ} (hp : 2 < p) : ¬ OperatorAdmissible 3 p := by
  have hp₀ : 0 < p := by linarith
  obtain ⟨y, hy, hv, hva⟩ := choose_y hp
  have hy₀ : 0 < y := by linarith
  have hs := sub_pos.mpr ((div_lt_one hy₀).mpr hy)
  let T := powAbs p (15/4/(1-1/y))
  have ht : 0 ≤ T := powAbs_nonneg _ _
  have hv₀ : 0 ≤ powAbs p y := by linarith
  let w := powAbs p y + T
  have hw : 0 < w := by unfold w; linarith
  obtain ⟨L, hL⟩ := realize hp₀ hw
  let A := patternX 0 y 0 L
  let B := patternX (15/4/(1-1/y)) 0 0 L
  let M := X (15/4) 0 L
  have hmid : w + small p/2 ≤ ‖average p M‖ := by
    apply le_trans _ (norm_diag_lower (average_nonneg p M) 1)
    unfold M
    rw [high_entry hp₀, hL]
    simp [arrow]
  have less (Y : Mat 3) (h : ‖average p Y‖ ≤ w + powAbs p y/2) :
      ‖modulus p Y‖ < ‖modulus p M‖ := by
    unfold modulus
    rw [CFC.norm_rpow _ (by positivity) (average_nonneg _ _),
      CFC.norm_rpow _ (by positivity) (average_nonneg _ _)]
    exact Real.rpow_lt_rpow (norm_nonneg _) (by linarith) (by positivity)
  have hA : ‖modulus p A‖ < ‖modulus p M‖ := by
    apply less
    have he := pattern_Y hp₀ y L
    rw [hL] at he
    apply norm_bound (average_nonneg _ _) he.le (by positivity)
    intro i
    fin_cases i <;> constructor <;> simp [w] <;> linarith
  have hB : ‖modulus p B‖ < ‖modulus p M‖ := by
    apply less
    have he := pattern_Z hp₀ (15/4/(1-1/y)) 0 L
    rw [hL, powAbs_zero hp₀, zero_div, add_zero] at he
    change average p B = D ![T,w,w] at he
    apply norm_bound (average_nonneg _ _) he.le (by positivity)
    intro i
    fin_cases i <;> constructor <;> simp [w] <;> linarith
  intro h
  have hm := h ((1/y : ℝ) • A) ((1-1/y : ℝ) • B)
  have he : (1/y : ℝ) • A + (1-1/y : ℝ) • B = M := by
    simpa only [zero_div] using mix hy (15/4) 0 L
  rw [he, modulus_scale hp₀ (by positivity), modulus_scale hp₀ hs.le,
    norm_smul, norm_smul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hs.le] at hm
  linarith only [hm, mul_lt_mul_of_pos_left hA (by positivity : (0 : ℝ) < 1/y),
    mul_lt_mul_of_pos_left hB hs]

/-- All nonquadratic p, all finite admissible outer exponents. -/
theorem classification {p q : ℝ} (hn : 3 ≤ n) (hp : 1 ≤ p) (hp' : p ≠ 2) (hq : 1 ≤ q) :
    Admissible n p q ↔ q = p := by
  rcases lt_or_gt_of_ne hp' with hlt | hgt
  · exact finite_classification hn hp hlt hq
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hp₀ : 0 < p := by linarith
    have hq₀ : 0 < q := by linarith
    have h₃ := downward hp₀ hq₀ hn h
    rcases lt_trichotomy q p with hl | he | hh
    · exact (super_low hgt hq₀ hl h₃).elim
    · exact he
    · exact (super_high hgt hq₀ hh h₃).elim
  · rintro rfl
    exact self_admissible hp

/-- The case q = ∞ of the nonquadratic classification. -/
theorem classification_infty {p : ℝ} (hn : 3 ≤ n) (hp : 1 ≤ p) (hp' : p ≠ 2) :
    ¬ OperatorAdmissible n p := by
  rcases lt_or_gt_of_ne hp' with hlt | hgt
  · exact operator_failure hn (by linarith) hlt
  · exact fun h ↦ super_operator hgt (op_downward (by linarith) hn h)

#print axioms classification
#print axioms classification_infty


/-- The real-valued trace norm retains the whole trace because |X| is positive. -/
theorem traceNorm_coe (A : Mat n) : (traceNorm A : ℂ) = (CFC.abs A).trace := by
  have hi := (Complex.nonneg_iff.mp (CFC.abs_nonneg A).posSemidef.trace_nonneg).2
  exact Complex.ext rfl hi

/-- The admissible set, including the operator norm at the top element. -/
def Q (n : ℕ) (p : ℝ) : Set (WithTop ℝ) :=
  {e | (∃ q : ℝ, 1 ≤ q ∧ e = (q : WithTop ℝ) ∧ Admissible n p q) ∨
        (e = ⊤ ∧ OperatorAdmissible n p)}

theorem Q_eq_singleton {p : ℝ} (hn : 3 ≤ n) (hp : 1 ≤ p) (hp' : p ≠ 2) :
    Q n p = {(p : WithTop ℝ)} := by
  ext e
  constructor
  · rintro (⟨q, hq, rfl, h⟩ | ⟨_, h⟩)
    · rw [(classification hn hp hp' hq).mp h]
      exact Set.mem_singleton _
    · exact (classification_infty hn hp hp' h).elim
  · intro he
    exact Or.inl ⟨p, hp, Set.mem_singleton_iff.mp he, self_admissible hp⟩

/-- Problem 4.18(a), in fact a degenerate interval. -/
theorem Q_interval {p : ℝ} (hn : 3 ≤ n) (hp : 1 ≤ p) (hp' : p ≠ 2) :
    (Q n p).OrdConnected := by
  rw [Q_eq_singleton hn hp hp']
  exact Set.ordConnected_singleton

/-- Problem 4.18(b), even two distinct ordered members are impossible. -/
theorem no_nondegenerate_Q_three :
    ¬ ∃ p : ℝ, 1 < p ∧ p < 2 ∧ ∃ q ∈ Q 3 p, ∃ r ∈ Q 3 p, q < r := by
  rintro ⟨p, hp, hp', q, hq, r, hr, hlt⟩
  rw [Q_eq_singleton (by decide : 3 ≤ 3) hp.le hp'.ne, Set.mem_singleton_iff] at hq hr
  exact hlt.ne (hq.trans hr.symm)

#print axioms traceNorm_coe
#print axioms Q_eq_singleton
#print axioms Q_interval
#print axioms no_nondegenerate_Q_three

end SymmetricModulus
