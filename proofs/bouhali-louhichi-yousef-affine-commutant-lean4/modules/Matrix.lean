import Moments

noncomputable section
namespace Bouhali
open Filter MeasureTheory Mellin Finset
open scoped Topology

abbrev Diags := ℤ → ℤ → ℂ

/-- The index x represents z^(x-1). Unused rows and columns are zero. -/
def matrix (A : Diags) (x y : ℤ) :=
  if 0 < x ∧ 0 < y then A (y-x) x else 0

def upper (A : Diags) (N : ℤ) : Prop :=
  ∀ n > N, ∀ x : ℤ, 1 ≤ x → 1 ≤ x+n → A n x = 0

/-- Actual matrix multiplication. All sums that occur below have finite support. -/
def product (A B : Diags) (x y : ℤ) :=
  ∑' k : ℤ, matrix A x k * matrix B k y

def commutes (A B : Diags) : Prop :=
  ∀ x y : ℤ, 1 ≤ x → 1 ≤ y → product A B x y = product B A x y

def phi (m : ℤ) (b : ℕ → ℂ) (n x : ℤ) : ℂ :=
  if n = m then 1 else if n ≤ 0 then b (-n).toNat * (↑(x+n) / (↑(x+1):ℂ)) else 0

def ident (n _x : ℤ) : ℂ := if n = 0 then 1 else 0

def minus (A B : Diags) (c : ℂ) (n x : ℤ) := A n x - c*B n x

theorem upper_phi {m N : ℤ} (hm : 0 < m) (hn : m ≤ N) (b : ℕ → ℂ) : upper (phi m b) N := by
  intro n h _ _ _
  simp only [phi, if_neg (show n ≠ m by omega), if_neg (show ¬n ≤ 0 by omega)]

private theorem matrix_low (A : Diags) {N : ℤ} (hu : upper A N) {x y : ℤ}
    (h : N < y-x) : matrix A x y = 0 := by
  unfold matrix
  split
  · rename_i hh
    exact hu _ h _ (by omega) (by omega)
  · rfl

private theorem reindex (m q N : ℤ) (hm : 0 < m) (f : ℤ → ℂ)
    (hs : ∀ j : ℤ, j ≠ -m → (j < 0 ∨ N-q < j) → f j = 0) :
    ∑' j : ℤ, f j = f (-m) + ∑ j ∈ range (N-q+1).toNat, f j := by
  let I := (range (N-q+1).toNat).image (fun i : ℕ => (i:ℤ))
  have hn : -m ∉ I := by
    simp only [I,mem_image,mem_range]
    rintro ⟨i,_,hi⟩
    omega
  rw [tsum_eq_sum (s := insert (-m) I),sum_insert hn]
  · unfold I
    rw [sum_image (by exact (show Function.Injective (fun i : ℕ => (i:ℤ)) from
      fun i j ij => by dsimp at ij; omega).injOn)]
  · intro j hj
    have hj₀ : j ≠ -m := fun h => hj (by rw [h]; exact mem_insert_self _ _)
    apply hs j hj₀
    by_contra! h
    apply hj
    exact mem_insert_of_mem (mem_image.mpr ⟨j.toNat,mem_range.mpr (by omega),by omega⟩)

private theorem product_left {m N : ℤ} (hm : 0 < m) {b : ℕ → ℂ} {A : Diags}
    (hu : upper A N) {x q : ℤ} (hx : 1 ≤ x) (hy : 1 ≤ x+q) :
    product (phi m b) A x (x+q) = A (q-m) (x+m) +
    ∑ j ∈ range (N-q+1).toNat, b j *
      (if (j:ℤ) < x then ((↑(x-j):ℂ)/↑(x+1))*A (q+j) (x-j) else 0) := by
  let f := fun j : ℤ => matrix (phi m b) x (x-j) * matrix A (x-j) (x+q)
  have hs : ∀ j : ℤ, j ≠ -m → (j < 0 ∨ N-q < j) → f j = 0 := by
    intro j hj h
    unfold f
    rcases h with h | h
    · have h0 : matrix (phi m b) x (x-j) = 0 := by
        simp only [matrix,phi,if_neg (show x-j-x ≠ m by omega),
          if_neg (show ¬x-j-x ≤ 0 by omega),ite_self]
      rw [h0,zero_mul]
    rw [matrix_low A hu (by omega : N < x+q-(x-j)),mul_zero]
  have hi : product (phi m b) A x (x+q) = ∑' j : ℤ, f j :=
    ((Equiv.subLeft x).tsum_eq (fun k => matrix (phi m b) x k * matrix A k (x+q))).symm
  have h0 : f (-m) = A (q-m) (x+m) := by
    simp only [f,matrix,sub_neg_eq_add,if_pos (show 0<x ∧ 0<x+m by omega),
      if_pos (show 0<x+m ∧ 0<x+q by omega), show x+m-x=m by omega,phi,
      if_true,one_mul,show x+q-(x+m)=q-m by omega]
  rw [hi,reindex m q N hm f hs,h0]
  congr 1
  apply sum_congr rfl
  intro j _
  by_cases hj : (j:ℤ)<x
  · simp only [f,matrix,if_pos (show 0<x ∧ 0<x-↑j by omega),
      if_pos (show 0<x-↑j ∧ 0<x+q by omega),phi,show x-↑j-x = -↑j by omega,
      if_neg (show -(j:ℤ) ≠ m by omega),if_pos (show -(j:ℤ) ≤ 0 by omega),
      neg_neg, Int.toNat_natCast, show x+q-(x-↑j)=q+↑j by omega,if_pos hj,
      show x+ -↑j = x-↑j by omega, mul_assoc]
  · simp only [f,matrix,if_neg (show ¬(0<x ∧ 0<x-↑j) by omega),zero_mul,if_neg hj,mul_zero]

private theorem product_right {m N : ℤ} (hm : 0 < m) {b : ℕ → ℂ} {A : Diags}
    (hu : upper A N) {x q : ℤ} (hx : 1 ≤ x) (hy : 1 ≤ x+q) :
    product A (phi m b) x (x+q) = (if 0 < x+(q-m) then A (q-m) x else 0) +
      ∑ j ∈ range (N-q+1).toNat, b j *
        (((↑(x+q):ℂ)/↑(x+q+j+1))*A (q+j) x) := by
  let f := fun j : ℤ => matrix A x (x+q+j) * matrix (phi m b) (x+q+j) (x+q)
  have hs : ∀ j : ℤ, j ≠ -m → (j < 0 ∨ N-q < j) → f j = 0 := by
    intro j hj h
    unfold f
    rcases h with h | h
    · have h0 : matrix (phi m b) (x+q+j) (x+q) = 0 := by
        simp only [matrix,phi,if_neg (show x+q-(x+q+j) ≠ m by omega),
          if_neg (show ¬x+q-(x+q+j) ≤ 0 by omega),ite_self]
      rw [h0,mul_zero]
    rw [matrix_low A hu (by omega : N < x+q+j-x),zero_mul]
  have hi : product A (phi m b) x (x+q) = ∑' j : ℤ, f j :=
    ((Equiv.addLeft (x+q)).tsum_eq (fun k => matrix A x k * matrix (phi m b) k (x+q))).symm
  have h0 : f (-m) = if 0 < x+(q-m) then A (q-m) x else 0 := by
    by_cases h : 0 < x+(q-m)
    · simp only [f,matrix,if_pos (show 0<x ∧ 0<x+q+ -m by omega),
        if_pos (show 0<x+q+ -m ∧ 0<x+q by omega),phi,
        show x+q-(x+q+ -m)=m by omega,if_true,mul_one,
        show x+q+ -m-x=q-m by omega,if_pos h]
    simp only [f,matrix,if_neg (show ¬(0<x ∧ 0<x+q+ -m) by omega),zero_mul,if_neg h]
  rw [hi,reindex m q N hm f hs,h0]
  congr 1
  apply sum_congr rfl
  intro j _
  simp only [f,matrix,if_pos (show 0<x ∧ 0<x+q+↑j by omega),
    if_pos (show 0<x+q+↑j ∧ 0<x+q by omega),phi,show x+q-(x+q+↑j) = -↑j by omega,
    if_neg (show -(j:ℤ) ≠ m by omega),if_pos (show -(j:ℤ) ≤ 0 by omega),
    neg_neg,Int.toNat_natCast,show x+q+↑j-x=q+↑j by omega,add_neg_cancel_right]
  ring

/-- The entrywise recurrence is equivalent to commutation on all monomials. -/
theorem matrix_iff {m N : ℤ} (hm : 0 < m) (b : ℕ → ℂ) {A : Diags} (hu : upper A N) :
    commutes A (phi m b) ↔ MatrixEquation m N b A := by
  have eq (x q : ℤ) (hx : 1 ≤ x) (hy : 1 ≤ x+q) :
      product A (phi m b) x (x+q) - product (phi m b) A x (x+q) =
        ((if 0 < x+(q-m) then A (q-m) x else 0) - A (q-m) (x+m)) -
          ∑ j ∈ range (N-q+1).toNat, b j * part A q x j := by
    rw [product_left hm hu hx hy,product_right hm hu hx hy]
    simp only [part,mul_sub,sum_sub_distrib]
    ring
  constructor
  · intro h q x hx hy
    apply sub_eq_zero.mp
    rw [← eq x q hx hy,h x _ hx hy,sub_self]
  · intro h x y hx hy
    apply sub_eq_zero.mp
    have e := eq x (y-x) hx (by omega)
    rw [h (y-x) x hx (by omega),sub_self,add_sub_cancel] at e
    exact e

theorem equation_minus {m N : ℤ} {b : ℕ → ℂ} {A B : Diags}
    (ha : MatrixEquation m N b A) (hb : MatrixEquation m N b B) (c : ℂ) :
    MatrixEquation m N b (minus A B c) := by
  intro q x hx hy
  have hs : ∀ j, b j * part (minus A B c) q x j =
      b j * part A q x j - c * (b j * part B q x j) := by
    intro j
    unfold part minus
    split <;> ring
  simp_rw [hs]
  rw [sum_sub_distrib,← mul_sum,← ha q x hx hy,← hb q x hx hy]
  unfold minus
  split <;> ring

theorem upper_minus {N : ℤ} {A B : Diags} (ha : upper A N) (hb : upper B N) (c : ℂ) :
    upper (minus A B c) N := by
  intro n hn x hx h
  simp [minus,ha n hn x hx h,hb n hn x hx h]

theorem phi_eqn {m N : ℤ} (hm : 0 < m) (hn : m ≤ N) (b : ℕ → ℂ) :
    MatrixEquation m N b (phi m b) :=
  (matrix_iff hm b (upper_phi hm hn b)).mp (fun _ _ _ _ => rfl)

theorem ident_eqn {m N : ℤ} (_hm : 0 < m) (b : ℕ → ℂ) : MatrixEquation m N b ident := by
  intro q x hx hy
  have hpart (j : ℕ) : part ident q x j = 0 := by
    unfold part ident
    by_cases h : q+(j:ℤ)=0
    · have he : (j:ℤ)<x := by omega
      rw [if_pos he,if_pos h,show x+q=x-j by omega,show x-↑j+↑j+1=x+1 by omega]
      ring
    simp [h]
  simp only [hpart,mul_zero,sum_const_zero,ident]
  by_cases h : q-m=0
  · rw [if_pos h,if_pos (by omega : 0 < x+(q-m)),sub_self]
  simp [h]

private theorem moment_monomial (n : ℕ) (c : ℂ) :
    IntegrableOn (fun t : ℝ => t^n • c) (Set.Ioo 0 1) ∧
    ∀ k : ℕ, moment (fun t : ℝ => t^n • c) k = (1 / ((k:ℂ)+n+1)) * c := by
  constructor
  · exact ((continuous_id.pow n).smul continuous_const).continuousOn.integrableOn_Icc.mono_set
      Set.Ioo_subset_Icc_self
  intro k
  unfold moment
  simp_rw [← mul_smul,← pow_add,Complex.real_smul]
  rw [integral_mul_const,integral_complex_ofReal,← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one,integral_pow,
    zero_pow (by omega : k+n+1 ≠ 0),one_pow,sub_zero]
  push_cast
  rfl

private theorem radial_const {n x : ℤ} (hx : 0 < x+n) (c : ℂ) :
    ∃ u : ℝ → ℂ, IntegrableOn u (Set.Ioo 0 1) ∧
      ∀ k : ℕ, c = ((k:ℂ)+↑(x+n))*moment u k := by
  let r := (x+n-1).toNat
  obtain ⟨hi,hv⟩ := moment_monomial r c
  refine ⟨_,hi,fun k => ?_⟩
  have hr : ((x+n:ℤ):ℂ) = r+1 := by
    exact_mod_cast (show x+n = (r:ℤ)+1 by unfold r; omega)
  have hn : (k:ℂ)+r+1 ≠ 0 := by exact_mod_cast (show k+r+1 ≠ 0 by omega)
  rw [hv,hr,← add_assoc]
  field_simp

theorem phi_radial {m : ℤ} (hm : 0 < m) (b : ℕ → ℂ) : Radial (phi m b) := by
  intro n x hx
  by_cases h : n = m
  · simp only [phi,if_pos h]
    exact radial_const (by omega) 1
  by_cases hn : n ≤ 0
  · obtain ⟨hi,hv⟩ := moment_monomial x.toNat (b (-n).toNat)
    refine ⟨_,hi,fun k => ?_⟩
    unfold phi
    rw [if_neg h,if_pos hn,hv,show ((x.toNat:ℕ):ℂ) = (x:ℂ) by
      exact_mod_cast (show (x.toNat:ℤ) = x by omega)]
    push_cast
    rw [add_comm (k:ℂ) (x:ℂ)]
    ring
  simp only [phi,if_neg h,if_neg hn]
  exact radial_const (by omega) 0

theorem ident_radial : Radial ident := by
  intro n x hx
  by_cases h : 0 < x+n
  · exact radial_const h (if n=0 then 1 else 0)
  refine ⟨fun _ => 0,integrableOn_zero,fun k => ?_⟩
  simp [ident,show n ≠ 0 by omega,moment]

theorem minus_radial {A B : Diags} (ha : Radial A) (hb : Radial B) (c : ℂ) :
    Radial (minus A B c) := by
  intro n x hx
  obtain ⟨u,hu,hU⟩ := ha n x hx
  obtain ⟨v,hv,hV⟩ := hb n x hx
  have hi : IntegrableOn (fun t => u t - c*v t) (Set.Ioo (0:ℝ) 1) :=
    hu.sub (hv.const_mul c)
  refine ⟨_,hi,fun k => ?_⟩
  have int (w : ℝ → ℂ) (hw : IntegrableOn w (Set.Ioo 0 1)) :
      IntegrableOn (fun t => t^k • w t) (Set.Ioo (0:ℝ) 1) := by
    apply (show Integrable w (volume.restrict (Set.Ioo 0 1)) from hw).bdd_smul 1
      (continuous_id.pow k).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    simpa [norm_pow,Real.norm_eq_abs,abs_of_pos ht.1] using pow_le_one₀ ht.1.le ht.2.le (n := k)
  have hdiff : moment (fun t => u t - c*v t) k = moment u k - c*moment v k := by
    unfold moment
    simp_rw [smul_sub,show ∀ t : ℝ, t^k • (c*v t) = c*(t^k • v t) from
      fun t => by rw [Complex.real_smul,Complex.real_smul];ring]
    rw [integral_sub (int u hu) ((int v hv).const_mul c),integral_const_mul]
  rw [minus,hU,hV,hdiff]
  ring
