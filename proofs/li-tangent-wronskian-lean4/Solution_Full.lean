import Mathlib.Probability.CDF
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# The reduced tangent Wronskian of the normal scale family

Li, arXiv 2611.32270v3, Conjectures 2.15 and F.6. We write n = K - 1.
The proof uses simultaneous recurrences for the two derivative sequences,
then two triangular changes of polynomial rows and ordinary Vandermonde
determinants. There is no division by the argument or a node difference.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Polynomial Matrix Finset
open scoped Matrix
namespace Li

/-- Standard normal density and its cumulative integral. -/
def phi : ℝ → ℝ := gaussianPDFReal 0 1
def Phi (x : ℝ) : ℝ := cdf (gaussianReal 0 1) x

private lemma Phi_integral (x : ℝ) : Phi x = ∫ t in Set.Iic x, phi t := by
  rw [Phi, cdf_eq_real, measureReal_def,
    gaussianReal_apply_eq_integral _ one_ne_zero, ENNReal.toReal_ofReal]
  · rfl
  · exact setIntegral_nonneg measurableSet_Iic (fun t _ ↦ gaussianPDFReal_nonneg _ _ t)

private lemma phi_pos (x : ℝ) : 0 < phi x :=
  gaussianPDFReal_pos _ _ _ one_ne_zero

private lemma Phi_deriv (x : ℝ) : HasDerivAt Phi (phi x) x := by
  have hi : Integrable phi := integrable_gaussianPDFReal _ _
  have hc : Continuous phi := by unfold phi gaussianPDFReal; fun_prop
  have he : Phi = fun y ↦ (∫ t in (0 : ℝ)..y, phi t) + Phi 0 := by
    funext y
    rw [Phi_integral, Phi_integral]
    exact (sub_eq_iff_eq_add.mp
      (intervalIntegral.integral_Iic_sub_Iic (a := 0) (b := y) hi.integrableOn hi.integrableOn))
  rw [he]
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).add_const _

private lemma scaled_Phi (s : ℝ) :
    deriv (fun z ↦ Phi (s * z)) = fun z ↦ s * phi (s * z) := by
  funext z
  have hs : HasDerivAt (fun t ↦ s * t) s z := by
    simpa using (hasDerivAt_id' z).const_mul s
  rw [mul_comm s (phi _)]
  exact ((Phi_deriv (s * z)).comp z hs).deriv

private lemma scaled_phi (s : ℝ) :
    deriv (fun z ↦ phi (s * z)) = fun z ↦ -(s ^ 2) * (z * phi (s * z)) := by
  funext z
  have hs := (hasDerivAt_id' z).const_mul s
  have hh := ((((hs.pow 2).neg).div_const 2).exp).const_mul (Real.sqrt (2 * Real.pi))⁻¹
  simp only [phi, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  refine hh.deriv.trans ?_
  simp only [Pi.neg_apply, Pi.pow_apply]
  ring

private lemma times_id (g : ℝ → ℝ) (hg : ContDiff ℝ ⊤ g) (r : ℕ) :
    iteratedDeriv (r + 1) (fun t ↦ t * g t) =
      fun z ↦ z * iteratedDeriv (r + 1) g z + (r + 1 : ℝ) * iteratedDeriv r g z := by
  have hd (i : ℕ) (z : ℝ) : HasDerivAt (iteratedDeriv i g) (iteratedDeriv (i+1) g z) z := by
    rw [iteratedDeriv_succ]
    exact (hg.differentiable_iteratedDeriv i (by simp) z).hasDerivAt
  induction r with
  | zero =>
    funext z
    simp only [iteratedDeriv_succ, iteratedDeriv_zero, Nat.cast_zero, zero_add]
    refine ((hasDerivAt_id' z).mul (hg.differentiable (by simp) z).hasDerivAt).deriv.trans ?_
    ring
  | succ r ih =>
    rw [iteratedDeriv_succ, ih]
    funext z
    refine (((hasDerivAt_id' z).mul (hd (r+1) z)).add
      ((hd r z).const_mul (r + 1 : ℝ))).deriv.trans ?_
    push_cast
    ring

/- The two entries record the density and its product with the argument. -/
private def jets (z : ℝ) : ℕ → ℝ[X] × ℝ[X]
  | 0 => (1, C z)
  | r+1 =>
    let p := jets z r
    (-(X * p.2), C z * (-(X * p.2)) + C (r + 1 : ℝ) * p.1)

private def A (z : ℝ) (r : ℕ) := (jets z r).1
private def T (z : ℝ) (r : ℕ) := (jets z r).2

private lemma A_succ (z : ℝ) (r : ℕ) : A z (r + 1) = -(X * T z r) := rfl
private lemma T_succ (z : ℝ) (r : ℕ) :
    T z (r + 1) = C z * A z (r + 1) + C (r + 1 : ℝ) * A z r := rfl

private lemma gaussian_jets (s z : ℝ) (r : ℕ) :
    iteratedDeriv r (fun t ↦ phi (s * t)) z = phi (s*z) * (A z r).eval (s^2) ∧
    iteratedDeriv r (fun t ↦ t * phi (s * t)) z = phi (s*z) * (T z r).eval (s^2) := by
  induction r with
  | zero =>
    simp [A, T, jets, mul_comm]
  | succ r ih =>
    have h : iteratedDeriv (r+1) (fun t ↦ phi (s*t)) z =
        phi (s*z) * (A z (r+1)).eval (s^2) := by
      rw [iteratedDeriv_succ', scaled_phi, iteratedDeriv_const_mul_field, ih.2, A_succ]
      simp only [eval_neg, eval_mul, eval_X]
      ring
    refine ⟨h, ?_⟩
    have hg : ContDiff ℝ ⊤ (fun t ↦ phi (s*t)) := by unfold phi gaussianPDFReal; fun_prop
    simp only [times_id _ hg, h, ih.1, T_succ]
    simp only [eval_add, eval_mul, eval_C]
    ring

private lemma jets_degree (z : ℝ) (r : ℕ) :
    (A z r).natDegree ≤ r ∧ (T z r).natDegree ≤ r ∧
    (A z r).coeff r = (-z)^r ∧ (T z r).coeff r = z * (-z)^r := by
  induction r with
  | zero => simp [A, T, jets]
  | succ r ih =>
    have ha : (A z (r+1)).natDegree ≤ r+1 := by
      rw [A_succ, natDegree_neg]
      refine (natDegree_mul_le).trans ?_
      rw [natDegree_X, add_comm]
      exact Nat.add_le_add_right ih.2.1 _
    have ca : (A z (r+1)).coeff (r+1) = (-z)^(r+1) := by
      rw [A_succ, coeff_neg, coeff_X_mul, ih.2.2.2, pow_succ]
      ring
    refine ⟨ha, ?_, ca, ?_⟩
    · rw [T_succ]
      exact natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans ha)
        ((natDegree_C_mul_le _ _).trans (Nat.le_succ_of_le ih.1))
    · rw [T_succ, coeff_add, coeff_C_mul, coeff_C_mul, ca,
        coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le ih.1), mul_zero, add_zero]

private lemma jet_derivatives (z : ℝ) (r : ℕ) :
    2 * X * derivative (A z r) =
      ((r : ℝ[X]) + X * (C z)^2) * A z r - X * C z * T z r ∧
    2 * X * derivative (T z r) =
      ((r : ℝ[X]) - 1) * T z r + (r + 1 : ℝ[X]) * C z * A z r := by
  induction r with
  | zero =>
    simp [A, T, jets]
    ring
  | succ r ih =>
    have ha : 2 * X * derivative (A z (r+1)) =
        ((↑(r+1) : ℝ[X]) + X * (C z)^2) * A z (r+1) - X * C z * T z (r+1) := by
      rw [T_succ, A_succ, map_neg, derivative_mul, derivative_X, map_add, map_natCast,
        map_one, Nat.cast_succ]
      linear_combination -X * ih.2
    refine ⟨ha, ?_⟩
    rw [T_succ, map_add, derivative_mul, derivative_mul, derivative_C, derivative_C]
    rw [map_add, map_natCast, map_one]
    rw [T_succ, A_succ, map_add, map_natCast, map_one] at ha
    rw [Nat.cast_succ] at ha
    rw [A_succ, Nat.cast_succ]
    linear_combination C z * ha + (r + 1 : ℝ[X]) * ih.1

private lemma tangent_poly (z : ℝ) (r : ℕ) :
    T z (r+1) = (1 - X * (C z)^2) * A z r + 2 * X * derivative (A z r) := by
  rw [(jet_derivatives z r).1, T_succ, A_succ, map_add, map_natCast, map_one]
  ring

/- The row label is the zero-based degree. The same ordering is used on the
   two axes, so conjugating by the indexing equivalence has determinant sign +1. -/
private lemma rows_det {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℕ}
    (e : ι ≃ Fin d) (F : ι → ℝ[X] →ₗ[ℝ] ℝ)
    (p : ι → ℝ[X]) (hp : ∀ i, (p i).natDegree ≤ (e i).val) :
    (Matrix.of fun i j ↦ F j (p i)).det =
      (∏ i, (p i).coeff (e i).val) *
        (Matrix.of fun i j ↦ F j (X ^ (e i).val)).det := by
  let M : Matrix ι ι ℝ := Matrix.of fun i j ↦ (p i).coeff (e j).val
  have he (i : ι) : p i = ∑ k : ι, (p i).coeff (e k).val • (X ^ (e k).val : ℝ[X]) := by
    rw [e.sum_comp (fun k ↦ (p i).coeff k.val • (X ^ k.val : ℝ[X]))]
    simp_rw [smul_eq_C_mul]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ C ((p i).coeff k) * X ^ k)]
    exact (p i).as_sum_range_C_mul_X_pow' ((hp i).trans_lt (e i).isLt)
  have hm : (Matrix.of fun i j ↦ F j (p i)) =
      M * (Matrix.of fun i j ↦ F j (X ^ (e i).val)) := by
    ext i j
    rw [Matrix.of_apply, he i, map_sum, Matrix.mul_apply]
    simp only [map_smul, smul_eq_mul, M, Matrix.of_apply]
  have ht : (M.submatrix e.symm e.symm).IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    simp only [M, Matrix.submatrix_apply, Matrix.of_apply, Equiv.apply_symm_apply]
    apply coeff_eq_zero_of_natDegree_lt
    exact (hp _).trans_lt (by simpa using hij)
  rw [hm, Matrix.det_mul]
  congr 1
  rw [← Matrix.det_submatrix_equiv_self e.symm M, Matrix.det_of_isLowerTriangular _ ht]
  exact e.symm.prod_comp (fun i ↦ M i i)

/-- The first summand is the full CDF block, the second the retained tangent block.
The order on the disjoint union is specified by finSumFinEquiv. -/
abbrev Index (n : ℕ) := Fin (n+1) ⊕ Fin n

private def rowNo {n : ℕ} (i : Index n) : ℕ := (finSumFinEquiv i).val

/-- The derivative of order r+1 is taken before the density is divided out. -/
def entry {n : ℕ} (s : Fin (n+1) → ℝ) (z : ℝ) (r : ℕ) : Index n → ℝ
  | .inl i => iteratedDeriv (r+1) (fun t ↦ Phi (s i * t)) z / phi (s i * z)
  | .inr i => iteratedDeriv (r+1) (fun t ↦ t * phi (s i.castSucc * t)) z /
      phi (s i.castSucc * z)

/-- Li's normalized cofactor for K = n+1, omitting order zero and the last tangent. -/
def Q {n : ℕ} (s : Fin (n+1) → ℝ) (z : ℝ) : ℝ :=
  (Matrix.of fun (i j : Index n) ↦ entry s z (finSumFinEquiv i).val j).det

private def forms {n : ℕ} (s : Fin (n+1) → ℝ) (z : ℝ) : Index n → ℝ[X] →ₗ[ℝ] ℝ
  | .inl i => s i • leval (s i ^ 2)
  | .inr i =>
    let x := s i.castSucc ^ 2
    (1 - x * z^2) • leval x + (2 * x) • (leval x).comp derivative

private lemma entry_eq {n : ℕ} (s : Fin (n+1) → ℝ) (z : ℝ) (r : ℕ) (j : Index n) :
    entry s z r j = forms s z j (A z r) := by
  cases j with
  | inl i =>
    simp only [entry, iteratedDeriv_succ', scaled_Phi, iteratedDeriv_const_mul_field,
      (gaussian_jets (s i) z r).1, forms, LinearMap.smul_apply, leval_apply, smul_eq_mul]
    rw [div_eq_iff (phi_pos _).ne']
    ring
  | inr i =>
    rw [entry, (gaussian_jets (s i.castSucc) z (r+1)).2, tangent_poly]
    simp only [forms, LinearMap.smul_apply, leval_apply, smul_eq_mul,
      LinearMap.add_apply, LinearMap.comp_apply, eval_add, eval_mul, eval_sub,
      eval_X, eval_pow, eval_C, eval_one, eval_ofNat]
    rw [div_eq_iff (phi_pos _).ne']
    ring

private lemma sum_rows (n : ℕ) :
    ∑ i : Index n, rowNo i = (2*n+1)*n := by
  unfold rowNo
  rw [finSumFinEquiv.sum_comp (fun k : Fin (n+1+n) ↦ k.val),
    Fin.sum_univ_eq_sum_range (fun i ↦ i), Finset.sum_range_id]
  rw [show n+1+n-1 = n*2 by omega, ← mul_assoc,
    Nat.mul_div_cancel _ (by decide : 0 < 2)]
  ring

private lemma Q_monomials {n : ℕ} (s : Fin (n+1) → ℝ) (z : ℝ) :
    Q s z = (-z)^((2*n+1)*n) *
      (Matrix.of fun i j : Index n ↦ forms s z j (X ^ rowNo i)).det := by
  simp only [Q, entry_eq]
  refine (rows_det finSumFinEquiv (forms s z) (fun i ↦ A z (rowNo i))
    (fun i ↦ (jets_degree z (rowNo i)).1)).trans ?_
  have h (i : Index n) : (A z (rowNo i)).coeff (finSumFinEquiv i).val =
      (-z)^rowNo i := (jets_degree z (rowNo i)).2.2.1
  simp only [h, Finset.prod_pow_eq_pow_sum, sum_rows]
  rfl

/- Use one polynomial vanishing on the entire first block. -/
private def nodal {m : ℕ} (v : Fin m → ℝ) : ℝ[X] :=
  ∏ i, (X - C (v i))

private def slope {m : ℕ} (v : Fin m → ℝ) (i : Fin m) : ℝ :=
  ∏ j ∈ univ.erase i, (v i - v j)

private lemma nodal_at {m : ℕ} (v : Fin m → ℝ) (i : Fin m) :
    eval (v i) (nodal v) = 0 ∧ eval (v i) (derivative (nodal v)) = slope v i := by
  unfold nodal slope
  rw [← mul_prod_erase _ (fun j ↦ X - C (v j)) (mem_univ i)]
  simp [derivative_mul, eval_prod]

private def baseRows {n : ℕ} (v : Fin (n+1) → ℝ) : Index n → ℝ[X]
  | .inl i => X ^ i.val
  | .inr i => nodal v * X ^ i.val

private lemma baseRows_spec {n : ℕ} (v : Fin (n+1) → ℝ) (i : Index n) :
    (baseRows v i).Monic ∧ (baseRows v i).natDegree = rowNo i := by
  cases i with
  | inl i =>
    exact ⟨monic_X_pow _, by simp [baseRows, rowNo]⟩
  | inr i =>
    have hm : (nodal v).Monic := monic_prod_X_sub_C v univ
    refine ⟨hm.mul (monic_X_pow _), ?_⟩
    rw [baseRows, natDegree_mul hm.ne_zero (monic_X_pow i.val).ne_zero]
    simp [nodal, rowNo]

private lemma baseRows_det {n : ℕ} (v : Fin (n+1) → ℝ)
    (F : Index n → ℝ[X] →ₗ[ℝ] ℝ) :
    (Matrix.of fun i j : Index n ↦ F j (baseRows v i)).det =
      (Matrix.of fun i j : Index n ↦ F j (X ^ rowNo i)).det := by
  rw [rows_det finSumFinEquiv F (baseRows v) (fun i ↦ (baseRows_spec v i).2.le)]
  have h (i : Index n) : (baseRows v i).coeff (finSumFinEquiv i).val = 1 := by
    change (baseRows v i).coeff (rowNo i) = 1
    rw [← (baseRows_spec v i).2]
    exact (baseRows_spec v i).1.coeff_natDegree
  simp only [h, prod_const_one, one_mul, rowNo]

private def scaledV {m : ℕ} (v w : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ w j * (vandermonde v)ᵀ i j

private lemma scaledV_det {m : ℕ} (v w : Fin m → ℝ) :
    (scaledV v w).det = (∏ i, w i) * (vandermonde v).det := by
  rw [scaledV, Matrix.det_mul_row, Matrix.det_transpose]

private def front {n : ℕ} (v : Fin (n+1) → ℝ) (i : Fin n) := v i.castSucc

private lemma blocks_det {n : ℕ} (s : Fin (n+1) → ℝ) (z : ℝ) :
    let v := fun i ↦ (s i)^2
    (Matrix.of fun i j : Index n ↦ forms s z j (baseRows v i)).det =
      ((∏ i, s i) * (vandermonde v).det) *
      ((∏ i : Fin n, 2 * front v i * slope v i.castSucc) * (vandermonde (front v)).det) := by
  intro v
  let D := scaledV (front v) (fun i ↦ 2 * front v i * slope v i.castSucc)
  let B : Matrix (Fin (n+1)) (Fin n) ℝ :=
    Matrix.of fun i j ↦ forms s z (.inr j) (X ^ i.val)
  have he : (Matrix.of fun i j : Index n ↦ forms s z j (baseRows v i)) =
      Matrix.fromBlocks (scaledV v s) B 0 D := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        change s j * eval (v j) (X ^ i.val) = s j * v j ^ i.val
        rw [eval_pow, eval_X]
      | inr j => rfl
    | inr i =>
      cases j with
      | inl j =>
        change s j * eval (v j) (nodal v * X ^ i.val) = 0
        rw [eval_mul, (nodal_at v j).1, zero_mul, mul_zero]
      | inr j =>
        change (1 - v j.castSucc * z^2) * eval (v j.castSucc) (nodal v * X ^ i.val) +
            2 * v j.castSucc * eval (v j.castSucc) (derivative (nodal v * X ^ i.val)) =
          2 * v j.castSucc * slope v j.castSucc * v j.castSucc ^ i.val
        simp only [derivative_mul, eval_add, eval_mul, eval_pow, eval_X,
          (nodal_at v j.castSucc).1, (nodal_at v j.castSucc).2]
        ring
  rw [he, Matrix.det_fromBlocks_zero₂₁, scaledV_det]
  unfold D
  rw [scaledV_det]

private lemma Q_blocks {n : ℕ} (s : Fin (n+1) → ℝ) (z : ℝ) :
    let v := fun i ↦ (s i)^2
    Q s z = (-z)^((2*n+1)*n) *
      (((∏ i, s i) * (vandermonde v).det) *
      ((∏ i : Fin n, 2 * front v i * slope v i.castSucc) * (vandermonde (front v)).det)) := by
  intro v
  rw [Q_monomials, ← baseRows_det v, blocks_det]

/- Compute products directly in block order. -/
private lemma V_ite {m : ℕ} (v : Fin m → ℝ) :
    (vandermonde v).det = ∏ i, ∏ j, if i < j then v j - v i else 1 := by
  rw [Matrix.det_vandermonde]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [← prod_filter (fun j ↦ i < j) (fun j ↦ v j - v i)]
  congr 1
  ext j
  simp

private lemma slope_ite {m : ℕ} (v : Fin m → ℝ) (i : Fin m) :
    slope v i = ∏ j, if j ≠ i then v i - v j else 1 := by
  rw [slope, ← Finset.filter_ne', prod_filter]

private lemma V_last {n : ℕ} (v : Fin (n+1) → ℝ) :
    (vandermonde v).det =
      (vandermonde (front v)).det * ∏ i, (v (Fin.last n) - front v i) := by
  rw [V_ite, V_ite, Fin.prod_univ_castSucc]
  have h (j : Fin (n+1)) : ¬ Fin.last n < j := not_lt.mpr j.le_last
  simp only [h, if_false, prod_const_one, mul_one]
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.castSucc_lt_castSucc_iff, Fin.castSucc_lt_last, if_true, front]

private lemma slope_last {n : ℕ} (v : Fin (n+1) → ℝ) (i : Fin n) :
    slope v i.castSucc = slope (front v) i * (front v i - v (Fin.last n)) := by
  rw [slope_ite, slope_ite, Fin.prod_univ_castSucc]
  simp [front, (Fin.castSucc_lt_last i).ne']

private lemma slopes {n : ℕ} (v : Fin n → ℝ) :
    ∏ i, slope v i = (vandermonde (-v)).det * (vandermonde v).det := by
  rw [V_ite, V_ite, Finset.prod_comm (f := fun i j ↦ if i < j then v j - v i else (1 : ℝ)),
    ← prod_mul_distrib]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [slope_ite, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ ↦ ?_
  rcases lt_trichotomy i j with h | h | h
  · simp [h, h.ne', not_lt.mpr h.le, sub_eq_add_neg, add_comm]
  · simp [h]
  · simp [h, h.ne, not_lt.mpr h.le]

private lemma alternating (n : ℕ) : (∏ i : Fin n, (-1 : ℝ)^i.val) = (-1 : ℝ)^(n/2) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih _ =>
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih]
    rw [show (n+2)/2 = n/2 + 1 by omega, pow_succ, pow_succ]
    have h : ((-1 : ℝ)^n)^2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    linear_combination -((-1 : ℝ)^(n/2)) * h

private lemma V_neg {n : ℕ} (v : Fin n → ℝ) :
    (vandermonde (-v)).det = (-1 : ℝ)^(n/2) * (vandermonde v).det := by
  have he : vandermonde (-v) =
      Matrix.of (fun i j : Fin n ↦ (-1 : ℝ)^j.val * vandermonde v i j) := by
    ext i j
    simp only [vandermonde_apply, Pi.neg_apply, Matrix.of_apply, ← mul_pow, neg_one_mul]
  rw [he, Matrix.det_mul_row, alternating]

private def gaps {n : ℕ} (v : Fin (n+1) → ℝ) : ℝ :=
  ∏ i, (v (Fin.last n) - front v i)

private lemma slopes_last {n : ℕ} (v : Fin (n+1) → ℝ) :
    ∏ i : Fin n, slope v i.castSucc =
      ((-1 : ℝ)^(n/2) * (vandermonde (front v)).det ^ 2) * ((-1 : ℝ)^n * gaps v) := by
  simp_rw [slope_last]
  rw [prod_mul_distrib, slopes, V_neg, mul_assoc ((-1 : ℝ)^(n/2)), ← sq]
  congr 1
  have he (i : Fin n) : front v i - v (Fin.last n) = (-1) * (v (Fin.last n) - front v i) := by
    ring
  simp_rw [he]
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  rfl

private lemma z_sign (z : ℝ) (n : ℕ) :
    (-z)^((2*n+1)*n) * (-1 : ℝ)^n = z^((2*n+1)*n) := by
  rw [pow_mul, ← mul_pow, pow_mul]
  congr 1
  rw [pow_succ, pow_succ, pow_mul, pow_mul, neg_sq]
  ring

private lemma four {n : ℕ} (v : Fin n → ℝ) :
    (vandermonde v).det ^ 4 = ∏ i, ∏ j ∈ Ioi i, (v i - v j)^4 := by
  rw [Matrix.det_vandermonde, ← prod_pow]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [← prod_pow]
  refine prod_congr rfl fun j _ ↦ ?_
  ring

private lemma two {n : ℕ} (v : Fin (n+1) → ℝ) :
    gaps v ^ 2 = ∏ i, (front v i - v (Fin.last n))^2 := by
  rw [gaps, ← prod_pow]
  exact prod_congr rfl fun i _ ↦ by ring

/-- The signed constant in Appendix F. The first n scales have two columns each. -/
def coefficient {n : ℕ} (s : Fin (n+1) → ℝ) : ℝ :=
  (-1 : ℝ)^(n/2) * 2^n * s (Fin.last n) *
    (∏ i : Fin n, s i.castSucc ^ 3) *
    (∏ i : Fin n, ∏ j ∈ Ioi i, (s i.castSucc ^ 2 - s j.castSucc ^ 2)^4) *
    (∏ i : Fin n, (s i.castSucc ^ 2 - s (Fin.last n) ^ 2)^2)

private lemma coefficient_eq {n : ℕ} (s : Fin (n+1) → ℝ) :
    let v := fun i ↦ s i ^ 2
    coefficient s = (-1 : ℝ)^(n/2) * 2^n * s (Fin.last n) *
      (∏ i, front s i) ^ 3 * (vandermonde (front v)).det ^ 4 * gaps v ^ 2 := by
  intro v
  rw [coefficient, four, two, ← prod_pow]
  rfl

private lemma scaled_product {n : ℕ} (s : Fin (n+1) → ℝ) :
    let v := fun i ↦ s i ^ 2
    (∏ i : Fin n, 2 * front v i * slope v i.castSucc) =
      (2^n * (∏ i, front s i) ^ 2) *
        (((-1 : ℝ)^(n/2) * (vandermonde (front v)).det ^ 2) * ((-1 : ℝ)^n * gaps v)) := by
  intro v
  rw [prod_mul_distrib, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
    slopes_last, ← prod_pow]
  rfl

/-- The identity extends to all real scales, including collisions and zero, and to K = 1. -/
theorem factorization {n : ℕ} (s : Fin (n+1) → ℝ) (z : ℝ) :
    Q s z = coefficient s * z^((2*n+1)*n) := by
  let v := fun i ↦ s i ^ 2
  have hv : (vandermonde v).det = (vandermonde (front v)).det * gaps v := V_last v
  have hs : (∏ i, s i) = (∏ i, front s i) * s (Fin.last n) := Fin.prod_univ_castSucc s
  rw [Q_blocks, coefficient_eq, scaled_product, hs]
  rw [show (vandermonde (fun i ↦ s i ^ 2)).det = _ from hv, ← z_sign z n]
  unfold v
  ring

theorem coefficient_ne_zero {n : ℕ} {s : Fin (n+1) → ℝ}
    (hpos : ∀ i, 0 < s i) (hord : StrictMono s) : coefficient s ≠ 0 := by
  have hdiff {i j : Fin (n+1)} (h : i < j) : s i ^ 2 - s j ^ 2 ≠ 0 := by
    have hi := hpos i
    have hij := hord h
    exact sub_ne_zero.mpr (by nlinarith)
  have h1 : (∏ i : Fin n, s i.castSucc ^ 3) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (hpos _).ne'
  have h2 : (∏ i : Fin n, ∏ j ∈ Ioi i, (s i.castSucc ^ 2 - s j.castSucc ^ 2)^4) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ ↦ prod_ne_zero_iff.mpr fun j hj ↦
      pow_ne_zero _ (hdiff (Fin.castSucc_lt_castSucc_iff.mpr (mem_Ioi.mp hj)))
  have h3 : (∏ i : Fin n, (s i.castSucc ^ 2 - s (Fin.last n) ^ 2)^2) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (hdiff (Fin.castSucc_lt_last i))
  unfold coefficient
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (pow_ne_zero _ (by norm_num))) (hpos _).ne') h1) h2) h3

/-- The retained columns in their original order, before differentiation. -/
def retained {n : ℕ} (s : Fin (n+1) → ℝ) : Index n → ℝ → ℝ
  | .inl i => fun t ↦ Phi (s i * t)
  | .inr i => fun t ↦ t * phi (s i.castSucc * t)

/-- Ordinary Wronskian of the first derivatives of the retained functions. -/
def W {n : ℕ} (s : Fin (n+1) → ℝ) (z : ℝ) : ℝ :=
  (Matrix.of fun i j : Index n ↦
    iteratedDeriv (finSumFinEquiv i).val (deriv (retained s j)) z).det

private lemma W_relation {n : ℕ} (s : Fin (n+1) → ℝ) (z : ℝ) :
    W s z = (∏ j : Index n, phi (Sum.elim s (front s) j * z)) * Q s z := by
  let d : Index n → ℝ := fun j ↦ phi (Sum.elim s (front s) j * z)
  have h (r : ℕ) (j : Index n) :
      iteratedDeriv r (deriv (retained s j)) z = d j * entry s z r j := by
    rw [← iteratedDeriv_succ']
    cases j with
    | inl i =>
      exact (mul_div_cancel₀ _ (phi_pos (s i * z)).ne').symm
    | inr i =>
      exact (mul_div_cancel₀ _ (phi_pos (s i.castSucc * z)).ne').symm
  simp only [W, h]
  exact Matrix.det_mul_row d (Matrix.of fun i j : Index n ↦ entry s z (finSumFinEquiv i).val j)

/-- Conjectures 2.15 and F.6 in Li, arXiv 2611.32270v3, with K = n+1.
The factorization is global. On the positive ordered cone the origin is
the only real zero and the unnormalized Wronskian is nonzero for z > 0. -/
theorem tangent_wronskian {n : ℕ} (hn : 1 ≤ n) {s : Fin (n+1) → ℝ}
    (hpos : ∀ i, 0 < s i) (hord : StrictMono s) :
    coefficient s ≠ 0 ∧
    (∀ z : ℝ, Q s z = coefficient s * z^((2*(n+1)-1)*((n+1)-1))) ∧
    (∀ z : ℝ, Q s z = 0 ↔ z = 0) ∧
    (∀ z : ℝ, 0 < z → Q s z ≠ 0 ∧ W s z ≠ 0) := by
  have hc := coefficient_ne_zero hpos hord
  have hz (z : ℝ) (h : z ≠ 0) : Q s z ≠ 0 := by
    rw [factorization]
    exact mul_ne_zero hc (pow_ne_zero _ h)
  refine ⟨hc, ?_, ?_, ?_⟩
  · intro z
    rw [show 2*(n+1)-1 = 2*n+1 by omega, Nat.add_sub_cancel]
    exact factorization s z
  · intro z
    refine ⟨fun h ↦ by_contra fun h' ↦ hz z h' h, ?_⟩
    rintro rfl
    rw [factorization, zero_pow (by positivity : (2*n+1)*n ≠ 0), mul_zero]
  · intro z h
    refine ⟨hz z h.ne', ?_⟩
    rw [W_relation]
    exact mul_ne_zero (prod_ne_zero_iff.mpr fun _ _ ↦ (phi_pos _).ne') (hz z h.ne')

theorem order_one (s : Fin 1 → ℝ) (z : ℝ) : Q s z = s 0 := by
  rw [factorization]
  simp [coefficient]

theorem order_two (s : Fin 2 → ℝ) (z : ℝ) :
    Q s z = 2 * s 1 * s 0 ^ 3 * (s 0 ^ 2 - s 1 ^ 2)^2 * z^3 := by
  rw [factorization]
  have h : Ioi (0 : Fin 1) = ∅ := by decide
  norm_num [coefficient, Fin.prod_univ_succ, h]
  exact Or.inl rfl

theorem order_three (s : Fin 3 → ℝ) (z : ℝ) :
    Q s z = -4 * s 2 * (s 0 ^ 3 * s 1 ^ 3) * (s 0 ^ 2 - s 1 ^ 2)^4 *
      ((s 0 ^ 2 - s 2 ^ 2)^2 * (s 1 ^ 2 - s 2 ^ 2)^2) * z^10 := by
  rw [factorization]
  have h0 : Ioi (0 : Fin 2) = {1} := by decide
  have h1 : Ioi (1 : Fin 2) = ∅ := by decide
  norm_num [coefficient, Fin.prod_univ_succ, h0, h1]
  exact Or.inl rfl

#print axioms factorization
#print axioms coefficient_ne_zero
#print axioms tangent_wronskian
#print axioms order_one
#print axioms order_two
#print axioms order_three

end Li
