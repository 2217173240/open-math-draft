import Mathlib

/-!
# Two valuation laws for base-five Mahler products

This file proves both assertions of Guo-Niu Han's Conjecture 2.21
(arXiv:2612.42464v1). The main theorems are `HanM2.han_M2_three` and
`HanM2.han_M2_seven`. Both the infinite product and its convergence
are handled in the coefficientwise topology. No degree bound is used.

Proof outline
* Verify a length-five substitution on edges. Adjacent edges meet.
* Use continuants to lift power series residuals across one block.
* Deduce triangularity of the transformed Hankel matrix in every size.
* Pass from base-five digits to the series satisfying the lift equation.
* Recover the exact integer valuation by differencing rows and columns.
* Check the two finite tables by kernel reduction and specialize.
-/

namespace HanM2
noncomputable section
open PowerSeries Matrix
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option linter.style.longLine false
set_option linter.style.setOption false

abbrev Four (K : Type) := K × K × K × K

structure Pair (K : Type) where
  a : K
  b : K
  deriving DecidableEq

variable {K : Type} [Field K]

/-- Check the four coefficients of the denominator, the two endpoint
numerators, and the determinant of the five steps. -/
def localLaw (v w : Four K) (s t u r q z : Pair K) : Prop :=
  let l := t.a + u.a
  let m := t.a * u.a - u.b
  let h := l + r.a
  let i := m + r.a*l - r.b
  let j := r.a*m - r.b*t.a
  s.b ≠ 0 ∧ z.a = -1 ∧
  s.b = t.b*u.b*r.b*q.b*z.b ∧
  h + q.a = 1 ∧ i + q.a*h - q.b = 1 ∧
  j + q.a*i - q.b*l = 1 ∧ q.a*j - q.b*m = 1 ∧
  v = (t.b, t.b*(u.a+r.a+q.a), t.b*(u.a*r.a-r.b+q.a*(u.a+r.a)-q.b),
    t.b*(q.a*(u.a*r.a-r.b)-q.b*u.a)) ∧
  w = (-z.b, -z.b*h, -z.b*i, -z.b*j - (1 + s.a))

instance [DecidableEq K] (v w : Four K) (s t u r q z : Pair K) :
    Decidable (localLaw v w s t u r q z) := by
  unfold localLaw
  dsimp only
  infer_instance

structure Edge (K : Type) (N : ℕ) where
  pair : Pair K
  src : ℕ
  dst : ℕ
  d0 : Fin N
  d1 : Fin N
  d2 : Fin N
  d3 : Fin N
  d4 : Fin N

structure Machine (K : Type) (N : ℕ) where
  start : Fin N
  edge : Fin N → Edge K N
  vertex : ℕ → Four K × ℕ

namespace Machine
variable {N : ℕ} (M : Machine K N)

def check (x : Fin N) : Prop :=
  let e := M.edge x
  let t := M.edge e.d0
  let u := M.edge e.d1
  let r := M.edge e.d2
  let q := M.edge e.d3
  let z := M.edge e.d4
  let v := M.vertex e.src
  let w := M.vertex e.dst
  t.src = v.2 ∧ t.dst = u.src ∧ u.dst = r.src ∧ r.dst = q.src ∧
  q.dst = z.src ∧ z.dst = w.2 ∧
  localLaw v.1 w.1 e.pair t.pair u.pair r.pair q.pair z.pair

instance [DecidableEq K] (x : Fin N) : Decidable (M.check x) := by
  unfold check
  dsimp only
  infer_instance

def child (x : Fin N) : ℕ → Fin N
  | 0 => (M.edge x).d0
  | 1 => (M.edge x).d1
  | 2 => (M.edge x).d2
  | 3 => (M.edge x).d3
  | _ => (M.edge x).d4

def state (n : ℕ) : Fin N :=
  if h : n = 0 then M.start else M.child (state (n / 5)) (n % 5)
termination_by n
decreasing_by omega

omit [Field K] in
lemma state_zero : M.state 0 = M.start := by rw [state, dif_pos rfl]

omit [Field K] in
lemma state_digit (h0 : (M.edge M.start).d0 = M.start) (n d : ℕ) (hd : d < 5) :
    M.state (5*n+d) = M.child (M.state n) d := by
  by_cases h : 5*n+d = 0
  · obtain ⟨rfl,rfl⟩ : n = 0 ∧ d = 0 := by omega
    rw [show 5*0+0 = (0:ℕ) by rfl, state_zero]
    exact h0.symm
  rw [state, dif_neg h, show (5*n+d)/5 = n by omega, show (5*n+d)%5 = d by omega]

def atN (n : ℕ) := M.edge (M.state n)
def ab (n : ℕ) := (M.atN n).pair
def num (n : ℕ) := (M.vertex (M.atN n).src).1

lemma linked (h0 : (M.edge M.start).d0 = M.start) (hc : ∀ x, M.check x) (n : ℕ) :
    (M.atN n).dst = (M.atN (n+1)).src := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨k,d,hd,rfl⟩ : ∃ k d, d < 5 ∧ n = 5*k+d := ⟨n/5,n%5,by omega,by omega⟩
    have h := hc (M.state k)
    unfold check at h
    dsimp only at h
    obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,_⟩ := h
    unfold atN
    rw [M.state_digit h0 k d hd]
    by_cases hd4 : d = 4
    · subst d
      rw [show 5*k+4+1 = 5*(k+1)+0 by omega, M.state_digit h0 _ 0 (by decide)]
      have g := (hc (M.state (k+1))).1
      have hh := ih k (by omega)
      unfold atN at hh
      rw [hh] at h₅
      exact h₅.trans g.symm
    rw [Nat.add_assoc, M.state_digit h0 k (d+1) (by omega)]
    have : d ≤ 3 := by omega
    interval_cases d
    · exact h₁
    · exact h₂
    · exact h₃
    · exact h₄

lemma laws (h0 : (M.edge M.start).d0 = M.start) (hc : ∀ x, M.check x) (n : ℕ) :
    localLaw (M.num n) (M.num (n+1)) (M.ab n) (M.ab (5*n)) (M.ab (5*n+1))
      (M.ab (5*n+2)) (M.ab (5*n+3)) (M.ab (5*n+4)) := by
  have h := (hc (M.state n)).2.2.2.2.2.2
  unfold num
  rw [← M.linked h0 hc n]
  unfold ab atN
  rw [show M.state (5*n) = _ from M.state_digit h0 n 0 (by decide),
    M.state_digit h0 n 1 (by decide), M.state_digit h0 n 2 (by decide),
    M.state_digit h0 n 3 (by decide), M.state_digit h0 n 4 (by decide)]
  exact h

end Machine

def Laws (f : ℕ → Pair K) (W : ℕ → Four K) : Prop :=
  ∀ n, localLaw (W n) (W (n+1)) (f n) (f (5*n)) (f (5*n+1))
    (f (5*n+2)) (f (5*n+3)) (f (5*n+4))

end
end HanM2

/-! ## The five-step continuant identity -/

namespace HanM2
noncomputable section
open PowerSeries Matrix
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {K : Type} [Field K]

def sieve : K⟦X⟧ := 1 + X + X^2 + X^3 + X^4
def ev (v : Four K) : K⟦X⟧ :=
  C v.1 + C v.2.1 * X + C v.2.2.1 * X^2 + C v.2.2.2 * X^3
def D (t : Pair K) : K⟦X⟧ := 1 + C t.a * X
def act (t : Pair K) (Y Z : K⟦X⟧) := D t * Z - C t.b * X^2 * Y
def Q2 (t u : Pair K) := D u * D t - C u.b * X^2
def Q3 (t u r : Pair K) := D r * Q2 t u - C r.b * X^2 * D t
def Q4 (t u r q : Pair K) := D q * Q3 t u r - C q.b * X^2 * Q2 t u

lemma polys {s t u r q z : Pair K} {v w : Four K} (hl : localLaw v w s t u r q z) :
    Q4 t u r q = sieve ∧ C t.b * Q3 u r q = ev v ∧
    -C z.b * Q3 t u r - (1 + C s.a)*X^3 = ev w := by
  unfold localLaw at hl
  dsimp only at hl
  obtain ⟨_,_,_,h₁,h₂,h₃,h₄,rfl,rfl⟩ := hl
  replace h₁ := congrArg (C (R := K)) h₁
  replace h₂ := congrArg (C (R := K)) h₂
  replace h₃ := congrArg (C (R := K)) h₃
  replace h₄ := congrArg (C (R := K)) h₄
  simp only [map_add, map_sub, map_mul, map_one] at h₁ h₂ h₃ h₄
  refine ⟨?_,?_,?_⟩
  · unfold Q4 Q3 Q2 D sieve
    linear_combination X*h₁ + X^2*h₂ + X^3*h₃ + X^4*h₄
  · simp only [ev, Q3, Q2, D, map_mul, map_add, map_sub]
    ring
  · simp only [ev, Q3, Q2, D, map_mul, map_add, map_sub, map_neg, map_one]
    ring

lemma cross (t u r q : Pair K) :
    Q3 t u r * Q3 u r q - Q4 t u r q * Q2 u r =
      C u.b * C r.b * C q.b * X^6 := by
  unfold Q4 Q3 Q2
  ring

lemma transfer {s t u r q z : Pair K} {v w : Four K} (hl : localLaw v w s t u r q z)
    (Y Z T : K⟦X⟧) (h : sieve * Z = T + X^2 * ev v * Y) :
    let L := act t Y Z
    let M := act u Z L
    let N := act r L M
    let P := act q M N
    P = T ∧ sieve * act z N P = (1 + C s.a * X^5)*T - C s.b * X^10 * Y + X^2 * ev w * T := by
  obtain ⟨hS,hv,hw⟩ := polys hl
  have hz : z.a = -1 := hl.2.1
  have hb : s.b = t.b*u.b*r.b*q.b*z.b := hl.2.2.1
  let L := act t Y Z
  let M := act u Z L
  let N := act r L M
  let P := act q M N
  have hn : N = Q3 t u r * Z - C t.b * X^2 * Q2 u r * Y := by
    unfold N M L act Q3 Q2
    ring
  have hp : P = Q4 t u r q * Z - C t.b * X^2 * Q3 u r q * Y := by
    unfold P N M L act Q4 Q3 Q2
    ring
  have hp' : P = T := by
    rw [hp, hS, h, ← hv]
    ring
  refine ⟨hp',?_⟩
  change sieve * act z N P = _
  have hN : sieve * N = Q3 t u r * T + C t.b * C u.b * C r.b * C q.b * X^8 * Y := by
    rw [hn]
    rw [← hv] at h
    linear_combination Q3 t u r * h + C t.b * X^2 * Y * (cross t u r q) +
      C t.b * X^2 * Y * Q2 u r * hS
  rw [act, hp', D, hz, hb, ← hw]
  simp only [map_mul, map_neg, map_one]
  have hst : (sieve : K⟦X⟧) * (1-X) = 1-X^5 := by unfold sieve; ring
  linear_combination T * hst - C z.b * X^2 * hN

end
end HanM2

/-! ## Rescaled residuals

The block identities express B at indices 5n and 5n+1 using substitution.
Divisibility propagates backwards through the other four indices.
-/

namespace HanM2
noncomputable section
open PowerSeries Matrix
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {K : Type} [Field K]

def E : K⟦X⟧ →ₐ[K] K⟦X⟧ := expand 5 (by decide)
def B (f : ℕ → Pair K) (F : K⟦X⟧) : ℕ → K⟦X⟧
  | 0 => 1
  | 1 => X^2 * F
  | n+2 => act (f n) (B f F n) (B f F (n+1))

variable {f : ℕ → Pair K} {W : ℕ → Four K} {F : K⟦X⟧}

lemma B_step (n : ℕ) : B f F (n+2) = act (f n) (B f F n) (B f F (n+1)) := rfl

lemma liftBlock (hl : Laws f W) (hf : sieve * F = X^8 * E F + ev (W 0)) (n : ℕ) :
    B f F (5*n) = E (B f F n) ∧
    sieve * B f F (5*n+1) = E (B f F (n+1)) + X^2 * ev (W n) * E (B f F n) := by
  induction n with
  | zero =>
    refine ⟨(map_one E).symm, ?_⟩
    change sieve * (X^2 * F) = E (X^2 * F) + X^2 * ev (W 0) * E 1
    simp only [E, map_mul, map_pow, expand_X, map_one]
    unfold E at hf
    linear_combination X^2 * hf
  | succ n ih =>
    obtain ⟨h1,h2⟩ := ih
    rw [← h1] at h2
    have h := transfer (hl n) _ _ _ h2
    rw [show 5*(n+1) = 5*n+5 by omega]
    refine ⟨h.1, ?_⟩
    rw [B_step n, act, D]
    simp only [map_sub, map_mul, map_add, map_one, map_pow, ← h1]
    simp only [E, expand_X, expand_C, ← pow_mul, show 5*2 = (10:ℕ) by rfl]
    exact h.2

def Good (f : ℕ → Pair K) (F : K⟦X⟧) (m : ℕ) : Prop :=
  X^(2*m) ∣ B f F m ∧ X^(2*m) ∣ B f F (m+1)

lemma back (hl : Laws f W) (n : ℕ) (h : Good f F (n+1)) : Good f F n := by
  obtain ⟨hu,hv⟩ := h
  have hb : IsUnit (C (f n).b : K⟦X⟧) :=
    (isUnit_iff_ne_zero.mpr (hl n).1).map C
  have hsub := dvd_sub (dvd_mul_of_dvd_right hu (D (f n))) hv
  rw [B_step n, act, sub_sub_cancel, mul_assoc, hb.dvd_mul_left,
    show 2*(n+1) = 2+2*n by omega, pow_add, mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)] at hsub
  exact ⟨hsub, (pow_dvd_pow X (by omega : 2*n ≤ 2*(n+1))).trans hu⟩

lemma backMany (hl : Laws f W) {n m : ℕ} (hle : n ≤ m) (h : Good f F m) : Good f F n := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction d with
  | zero => exact h
  | succ d ih => exact ih (back hl (n+d) h)

lemma E_dvd {P : K⟦X⟧} {m : ℕ} (h : X^(2*m) ∣ P) : X^(2*(5*m)) ∣ E P := by
  have g := map_dvd E h
  rw [map_pow, show E (X : K⟦X⟧) = X^5 from expand_X _ _, ← pow_mul,
    show 5*(2*m) = 2*(5*m) by omega] at g
  exact g

lemma good_all (hl : Laws f W) (hf : sieve * F = X^8 * E F + ev (W 0)) (n : ℕ) :
    Good f F n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ 1
    · apply backMany hl hn
      constructor
      · exact dvd_mul_right (X^2) F
      · change X^2 ∣ D (f 0) * (X^2 * F) - C (f 0).b * X^2 * 1
        exact dvd_sub (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
          (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
    let k := (n+4)/5
    have hk := ih k (by unfold k; omega)
    apply backMany hl (show n ≤ 5*k by unfold k; omega)
    obtain ⟨h1,h2⟩ := liftBlock hl hf k
    have hs : IsUnit (sieve : K⟦X⟧) := by
      rw [isUnit_iff_constantCoeff]
      simp [sieve]
    constructor
    · rw [h1]; exact E_dvd hk.1
    · rw [← hs.dvd_mul_left, h2]
      exact dvd_add (E_dvd hk.2) (dvd_mul_of_dvd_right (E_dvd hk.1) _)

lemma lead (hl : Laws f W) (hf : sieve * F = X^8 * E F + ev (W 0)) (n : ℕ) :
    coeff (2*n) (B f F n) ≠ 0 := by
  induction n with
  | zero => simp [B]
  | succ n ih =>
    have h := X_pow_dvd_iff.mp (good_all hl hf (n+2)).1 (2*n+2) (by omega)
    rw [B_step n, act, D, add_mul, one_mul, mul_assoc (C _) X, mul_assoc (C _) (X^2),
      map_sub, map_add, coeff_C_mul, coeff_C_mul, coeff_X_pow_mul,
      show X * B f F (n+1) = X^1 * B f F (n+1) by rw [pow_one],
      coeff_X_pow_mul', if_pos (by omega), X_pow_dvd_iff.mp (good_all hl hf (n+1)).1 (2*n+2-1) (by omega),
      mul_zero, add_zero, sub_eq_zero] at h
    rw [show 2*(n+1) = 2*n+2 by omega, h]
    exact mul_ne_zero (hl n).1 ih

end
end HanM2

/-! ## From residuals to all Hankel determinants -/

namespace HanM2
noncomputable section
open PowerSeries Matrix
set_option autoImplicit false
set_option maxHeartbeats 1000000

def hankel {R : Type} (g : ℕ → R) (N : ℕ) : Matrix (Fin N) (Fin N) R :=
  Matrix.of fun i j => g (i.val+j.val)

variable {K : Type} [Field K] {f : ℕ → Pair K} {W : ℕ → Four K} {F : K⟦X⟧}

def row (f : ℕ → Pair K) (F : K⟦X⟧) (n k : ℕ) := coeff (k+n+2) (B f F (n+1))

lemma row_zero (k : ℕ) : row f F 0 k = coeff k F := by
  unfold row
  exact coeff_X_pow_mul F 2 k

lemma row_step (n k : ℕ) : row f F (n+1) k =
    row f F n (k+1) + (f n).a * row f F n k -
       (f n).b * coeff (k+n+1) (B f F n) := by
  unfold row
  rw [B_step n, act, D, add_mul, one_mul, mul_assoc (C _) X, mul_assoc (C _) (X^2),
    map_sub, map_add, coeff_C_mul, coeff_C_mul,
    show X * B f F (n+1) = X^1 * B f F (n+1) by rw [pow_one],
    coeff_X_pow_mul', coeff_X_pow_mul', if_pos (by omega), if_pos (by omega)]
  rw [show k+(n+1)+2-1 = k+n+2 by omega, show k+(n+1)+2-2 = k+n+1 by omega,
    show k+(n+1)+2 = k+1+n+2 by omega]

lemma kill_rows {N : ℕ} {v : Fin N → K}
    (hv : (hankel (fun k => coeff k F) N) *ᵥ v = 0) (n m : ℕ) (hn : n + m < N) :
    ∑ j : Fin N, row f F n (m+j.val) * v j = 0 := by
  induction n using Nat.strong_induction_on generalizing m with
  | h n ih =>
    cases n with
    | zero =>
      simp only [row_zero]
      exact congrFun hv ⟨m,by omega⟩
    | succ n =>
      have g₁ := ih n (by omega) (m+1) (by omega)
      have g₂ := ih n (by omega) m (by omega)
      have g₃ : ∑ j : Fin N, coeff (m+j.val+n+1) (B f F n) * v j = 0 := by
        cases n with
        | zero => simp [B, coeff_one]
        | succ k => exact ih k (by omega) m (by omega)
      simp only [row_step, sub_mul, add_mul, mul_assoc, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, ← Finset.mul_sum]
      simp only [show ∀ j : Fin N, m+j.val+1 = m+1+j.val from fun j => by omega, g₁, g₂, g₃,
        mul_zero, add_zero, sub_zero]

lemma regular (hl : Laws f W) (hf : sieve * F = X^8 * E F + ev (W 0)) (N : ℕ) :
    (hankel (fun k => coeff k F) N).det ≠ 0 := by
  intro he
  obtain ⟨v,hv,hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr he
  let U : Matrix (Fin N) (Fin N) K := Matrix.of fun i j => row f F i.val j.val
  have hu : U.IsUpperTriangular := by
    intro i j h
    change j.val < i.val at h
    exact X_pow_dvd_iff.mp (good_all hl hf (i.val+1)).1 (j.val+i.val+2) (by omega)
  have hn : U.det ≠ 0 := by
    rw [Matrix.det_of_isUpperTriangular hu]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    change coeff (i.val+i.val+2) (B f F (i.val+1)) ≠ 0
    rw [show i.val+i.val+2 = 2*(i.val+1) by omega]
    exact lead hl hf _
  apply hn
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨v,hv,?_⟩
  funext i
  change (∑ j : Fin N, row f F i.val j.val * v j) = 0
  simpa only [zero_add] using kill_rows (f := f) hker i.val 0 (by omega)

end
end HanM2

/-! ## Second differences of a base-five digit sum -/

namespace HanM2
noncomputable section
open PowerSeries Matrix
set_option autoImplicit false
set_option maxHeartbeats 1200000

def digit (c : Four ℤ) : ℕ → ℤ
  | 1 => c.1
  | 2 => c.2.1
  | 3 => c.2.2.1
  | 4 => c.2.2.2
  | _ => 0

def ds (c : Four ℤ) (n : ℕ) : ℤ :=
  if _h : n = 0 then 0 else ds c (n/5) + digit c (n%5)
termination_by n
decreasing_by omega

lemma ds_zero (c : Four ℤ) : ds c 0 = 0 := by rw [ds, dif_pos rfl]

lemma ds_digit (c : Four ℤ) (n d : ℕ) (hd : d < 5) :
    ds c (5*n+d) = ds c n + digit c d := by
  by_cases h : 5*n+d = 0
  · obtain ⟨rfl,rfl⟩ : n = 0 ∧ d = 0 := by omega
    exact (add_zero (ds c 0)).symm
  rw [ds, dif_neg h, show (5*n+d)/5=n by omega, show (5*n+d)%5=d by omega]

def delta (c : Four ℤ) (n : ℕ) := ds c (n+1) - ds c n
def moment (c : Four ℤ) (n : ℕ) := delta c (n+1) - delta c n

lemma delta_low (c : Four ℤ) (n d : ℕ) (hd : d < 4) :
    delta c (5*n+d) = digit c (d+1) - digit c d := by
  unfold delta
  rw [Nat.add_assoc, ds_digit c n (d+1) (by omega), ds_digit c n d (by omega)]
  ring

lemma delta_high (c : Four ℤ) (n : ℕ) :
    delta c (5*n+4) = delta c n - digit c 4 := by
  unfold delta
  rw [show 5*n+4+1 = 5*(n+1)+0 by omega, ds_digit c _ 0 (by decide), ds_digit c n 4 (by decide)]
  change _ + (0:ℤ) - _ = _
  ring

lemma delta_zero (c : Four ℤ) : delta c 0 = c.1 := by
  simpa [digit] using delta_low c 0 0 (by decide)

lemma delta_gap (c : Four ℤ) (k : ℕ) :
    delta c (k+5) - delta c k =
      if 8 ≤ k+4 then (if 5 ∣ (k+4-8) then moment c ((k+4-8)/5) else 0) else 0 := by
  obtain ⟨n,d,hd,rfl⟩ : ∃ n d, d < 5 ∧ k = 5*n+d := ⟨k/5,k%5,by omega,by omega⟩
  rw [show 5*n+d+5 = 5*(n+1)+d by omega]
  by_cases h : d = 4
  · subst d
    rw [delta_high, delta_high, if_pos (by omega), if_pos (by omega),
      show (5*n+4+4-8)/5=n by omega, moment]
    ring
  rw [delta_low c _ d (by omega), delta_low c _ d (by omega), sub_self]
  split_ifs <;> first | rfl | omega

variable {K : Type} [Field K]

def series (K : Type) [Field K] (c : Four ℤ) : K⟦X⟧ := mk fun n => (moment c n : K)

def init (K : Type) [Field K] (c : Four ℤ) : Four K :=
  (↑(c.2.1-c.1-c.1), ↑(c.2.2.1-c.2.1-c.1), ↑(c.2.2.2-c.2.2.1-c.1), ↑(-c.2.2.2))

lemma functional (c : Four ℤ) :
    sieve * series K c = X^8 * E (series K c) + ev (init K c) := by
  have hx : (sieve : K⟦X⟧) = 1 + X^1 + X^2 + X^3 + X^4 := by rw [pow_one, sieve]
  ext k
  rw [hx]
  simp only [add_mul, one_mul, map_add, coeff_X_pow_mul', ev, coeff_C, coeff_C_mul,
    coeff_X, coeff_X_pow, E, coeff_expand, series, coeff_mk]
  by_cases hk : k < 4
  · have h₀ := delta_zero c
    have h₁ : delta c 1 = c.2.1 - c.1 := delta_low c 0 1 (by decide)
    have h₂ : delta c 2 = c.2.2.1 - c.2.1 := delta_low c 0 2 (by decide)
    have h₃ : delta c 3 = c.2.2.2 - c.2.2.1 := delta_low c 0 3 (by decide)
    have h₄ : delta c 4 = delta c 0 - c.2.2.2 := delta_high c 0
    interval_cases k <;> norm_num [init, moment, h₀,h₁,h₂,h₃,h₄]
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show 4 ≤ k by omega)
  rw [Nat.add_comm 4 m]
  have g := congrArg (fun y : ℤ => (y : K)) (delta_gap c m)
  simp only [Int.cast_ite, Int.cast_zero, Int.cast_sub] at g
  rw [if_pos (show 1 ≤ m+4 by omega), if_pos (show 2 ≤ m+4 by omega),
      if_pos (show 3 ≤ m+4 by omega), if_pos (show 4 ≤ m+4 by omega),
      if_neg (show m+4 ≠ 0 by omega), if_neg (show m+4 ≠ 1 by omega),
      if_neg (show m+4 ≠ 2 by omega), if_neg (show m+4 ≠ 3 by omega)]
  rw [← g, show m+4-1=m+3 by omega, show m+4-2=m+2 by omega, show m+4-3=m+1 by omega,
    show m+4-4=m by omega]
  simp only [moment, Int.cast_sub]
  ring

theorem digit_regular {f : ℕ → Pair K} {W : ℕ → Four K} (hl : Laws f W)
    (c : Four ℤ) (hi : W 0 = init K c) (N : ℕ) :
    (hankel (fun k => (moment c k : K)) N).det ≠ 0 := by
  have hf := functional (K := K) c
  rw [← hi] at hf
  simpa only [series, coeff_mk] using regular hl hf N

end
end HanM2

/-! ## Lifting a determinant over the residue field -/

namespace HanM2
noncomputable section
open Matrix
set_option autoImplicit false
set_option maxHeartbeats 1000000

lemma twist (e : ℤ) (he : e^2 = 1) (g : ℕ → ℤ) (n : ℕ) :
    (hankel (fun k => e^k*g k) n).det = (hankel g n).det := by
  let d := fun i : Fin n => e^i.val
  have hm : hankel (fun k => e^k*g k) n = diagonal d * hankel g n * diagonal d := by
    ext i j
    rw [mul_diagonal, diagonal_mul]
    simp only [hankel, of_apply, d, pow_add]
    ring
  have hd : (diagonal d).det * (diagonal d).det = 1 := by
    rw [det_diagonal, ← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro i _
    unfold d
    rw [← pow_two, ← pow_mul, mul_comm, pow_mul, he, one_pow]
  rw [hm, det_mul, det_mul, mul_right_comm, hd, one_mul]

def diffMat (n : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) ℤ :=
  Matrix.of fun i j => Fin.cases (if 0=j then 1 else 0)
    (fun k => (if k.succ=j then 1 else 0) - (if k.castSucc=j then 1 else 0)) i

lemma diff_det (n : ℕ) : (diffMat n).det = 1 := by
  have ht : (diffMat n).IsLowerTriangular := by
    intro i j h
    change i < j at h
    cases i using Fin.cases with
    | zero => simp [diffMat, ne_of_lt h]
    | succ k =>
      have hk : k.castSucc < j := lt_trans (Fin.castSucc_lt_succ : k.castSucc < k.succ) h
      simp [diffMat, ne_of_lt h, ne_of_lt hk]
  rw [det_of_isLowerTriangular _ ht]
  apply Finset.prod_eq_one
  intro i _
  cases i using Fin.cases with
  | zero => simp [diffMat]
  | succ k => simp [diffMat, ne_of_lt (Fin.castSucc_lt_succ : k.castSucc < k.succ)]

variable {n : ℕ}
lemma diff_l0 (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) (j : Fin (n+1)) :
    (diffMat n * A) 0 j = A 0 j := by
  simp [mul_apply, diffMat, ite_mul]

lemma diff_l (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) (i : Fin n) (j : Fin (n+1)) :
    (diffMat n * A) i.succ j = A i.succ j - A i.castSucc j := by
  simp [mul_apply, diffMat, sub_mul, ite_mul, Finset.sum_sub_distrib]

lemma diff_r0 (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) (i : Fin (n+1)) :
    (A * (diffMat n)ᵀ) i 0 = A i 0 := by
  simp [mul_apply, diffMat, mul_ite]

lemma diff_r (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) (i : Fin (n+1)) (j : Fin n) :
    (A * (diffMat n)ᵀ) i j.succ = A i j.succ - A i j.castSucc := by
  simp [mul_apply, diffMat, mul_sub, mul_ite, Finset.sum_sub_distrib]

def diff (r : ℕ → ℤ) (m : ℕ) := r (m+1) - r m
def scaled (p : ℕ) (r : ℕ → ℤ) (n : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) ℤ :=
  Matrix.of fun i j => Fin.cases
    (Fin.cases (1 + p*r 0) (fun l => p * diff r l.val) j)
    (fun k => Fin.cases (diff r k.val) (fun l => diff (diff r) (k.val+l.val)) j) i

theorem extract (p : ℕ) (r : ℕ → ℤ) (n : ℕ) :
    (hankel (fun k => 1+p*r k) (n+1)).det = (p:ℤ)^n * (scaled p r n).det := by
  let d : Fin (n+1) → ℤ := Fin.cases 1 (fun _ => (p:ℤ))
  have hm : diffMat n * hankel (fun k => 1+p*r k) (n+1) * (diffMat n)ᵀ =
      diagonal d * scaled p r n := by
    ext i j
    rw [diagonal_mul]
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp only [diff_r0, diff_r, diff_l0, diff_l, scaled, diff, d, hankel, of_apply,
        Fin.cases_zero, Fin.cases_succ, Fin.val_zero, Fin.val_succ, Fin.val_castSucc,
        Nat.zero_add, Nat.add_zero, Nat.succ_add, Nat.add_succ] <;> ring
  have hd : (diagonal d).det = (p:ℤ)^n := by
    rw [det_diagonal, Fin.prod_univ_succ]
    simp [d]
  have h := congrArg Matrix.det hm
  rw [det_mul, det_mul, det_transpose, diff_det, one_mul, mul_one, det_mul, hd] at h
  exact h

lemma scaled_mod (p : ℕ) (r : ℕ → ℤ) (n : ℕ) :
    ((scaled p r n).det : ZMod p) = (hankel (fun k => (diff (diff r) k : ZMod p)) n).det := by
  rw [Int.cast_det, det_succ_row_zero, Fin.sum_univ_succ]
  have hz : ∀ i : Fin n, (((scaled p r n) 0 i.succ : ℤ) : ZMod p) = 0 := by
    intro i
    simp [scaled]
  have ho : (((scaled p r n) 0 0 : ℤ) : ZMod p) = 1 := by simp [scaled]
  simp only [Matrix.map_apply, hz, ho, Fin.succAbove_zero, Fin.val_zero, pow_zero, one_mul,
    mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  congr 1

lemma valuation {p : ℕ} [hp : Fact p.Prime] {a : ℤ} (ha : (a : ZMod p) ≠ 0) (n : ℕ) :
    padicValInt p ((p:ℤ)^n * a) = n ∧ (p:ℤ)^n * a ≠ 0 := by
  have hnd : ¬(p:ℤ) ∣ a := mt (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mpr ha
  have hne : a ≠ 0 := by intro h; apply hnd; rw [h]; exact dvd_zero _
  have hp0 := Int.natCast_ne_zero.mpr hp.out.ne_zero
  induction n with
  | zero => simpa using And.intro (padicValInt.eq_zero_of_not_dvd hnd) hne
  | succ n ih =>
    rw [pow_succ, mul_right_comm, padicValInt_mul_eq_succ _ ih.2, ih.1]
    exact ⟨rfl,mul_ne_zero ih.2 hp0⟩

theorem lift_det {p : ℕ} [Fact p.Prime] (g : ℕ → ℤ) (e : ℤ) (he : e^2 = 1) (c : Four ℤ)
    (hg : ∀ n, ((e^n*g n : ℤ) : ZMod (p^2)) = ↑(1+(p:ℤ)*ds c n : ℤ))
    (hr : ∀ n, (hankel (fun k => (moment c k : ZMod p)) n).det ≠ 0)
    (N : ℕ) (hN : 1 ≤ N) :
    padicValInt p (hankel g N).det = N-1 ∧ (hankel g N).det ≠ 0 := by
  have hdiv (n : ℕ) : (p:ℤ)^2 ∣ (e^n*g n - (1+p*ds c n)) := by
    rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hg n, sub_self]
  choose k hk using hdiv
  let r := fun n => ds c n + (p:ℤ)*k n
  have hgr : (fun n => e^n*g n) = (fun n => 1 + (p:ℤ)*r n) := by
    funext n
    unfold r
    linear_combination hk n
  have hm : (fun n => (diff (diff r) n : ZMod p)) = (fun n => (moment c n : ZMod p)) := by
    funext n
    simp [r, diff, moment, delta]
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show N ≠ 0 by omega)
  rw [← twist e he g, hgr, extract, Nat.succ_sub_one]
  apply valuation
  rw [scaled_mod, hm]
  exact hr n

end
end HanM2

/-! ## The infinite product and arbitrary polynomial lifts -/

namespace HanM2
noncomputable section
open PowerSeries Filter
open scoped PowerSeries.WithPiTopology Topology
set_option autoImplicit false
set_option maxHeartbeats 1200000

def factor (ρ : Polynomial ℤ) (k : ℕ) : ℤ⟦X⟧ :=
  expand (5^k) (by positivity) (ρ : ℤ⟦X⟧)

/-- The infinite product in the coefficientwise topology. -/
def G (ρ : Polynomial ℤ) : ℤ⟦X⟧ := ∏' k, factor ρ k

def g (ρ : Polynomial ℤ) (n : ℕ) := coeff n (G ρ)

theorem mult_G (ρ : Polynomial ℤ) (hρ : ρ.coeff 0 = 1) : Multipliable (factor ρ) := by
  have hc : 1 ≤ ((ρ : ℤ⟦X⟧)-1).order := by
    rw [one_le_order_iff_constCoeff_eq_zero]
    simp [hρ]
  have h : Multipliable (fun k : ℕ =>
      1 + expand (5^k) (by positivity) ((ρ : ℤ⟦X⟧)-1)) := by
    apply WithPiTopology.multipliable_one_add_of_tendsto_order_atTop_nhds_top
    refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun n => eventually_atTop.mpr ⟨n,?_⟩
    intro m hm
    rw [order_expand, nsmul_eq_mul]
    have hmn : n < 5^m := hm.trans_lt (Nat.lt_pow_self (by decide))
    exact lt_of_lt_of_le (by exact_mod_cast hmn : (n : ℕ∞) < ↑(5^m : ℕ))
      (le_mul_of_one_le_right' hc)
  simp only [map_sub, map_one, add_comm (1 : ℤ⟦X⟧), sub_add_cancel] at h
  exact h

lemma expand_cont : Continuous (expand 5 (by decide) : ℤ⟦X⟧ →ₐ[ℤ] ℤ⟦X⟧) := by
  rw [continuous_iff_continuousAt]
  intro F
  rw [ContinuousAt, WithPiTopology.tendsto_iff_coeff_tendsto]
  intro d
  simp only [coeff_expand]
  by_cases h : 5 ∣ d
  · simp only [if_pos h]
    exact (WithPiTopology.continuous_coeff ℤ (d/5)).tendsto F
  · simp only [if_neg h]
    exact tendsto_const_nhds

lemma G_eq (ρ : Polynomial ℤ) (hρ : ρ.coeff 0 = 1) :
    G ρ = (ρ : ℤ⟦X⟧) * expand 5 (by decide) (G ρ) := by
  have h := mult_G ρ hρ
  have hs : (fun k => factor ρ (k+1)) = expand 5 (by decide) ∘ factor ρ := by
    funext k
    simp only [factor, Function.comp_apply, pow_succ']
    exact PowerSeries.expand_mul 5 (by decide) (5^k) (by positivity) _
  have hs' : Multipliable (fun k => factor ρ (k+1)) := hs.symm ▸ h.map _ expand_cont
  unfold G
  rw [h.map_tprod _ expand_cont, tprod_eq_zero_mul' (f := factor ρ) hs']
  have hz : factor ρ 0 = (ρ : ℤ⟦X⟧) := by simp [factor]
  rw [hz]
  congr 1
  exact congrArg (fun f : ℕ → ℤ⟦X⟧ => ∏' i, f i) hs

lemma g_zero (ρ : Polynomial ℤ) (hρ : ρ.coeff 0 = 1) : g ρ 0 = 1 := by
  rw [g, coeff_zero_eq_constantCoeff, G,
    (mult_G ρ hρ).map_tprod _ (WithPiTopology.continuous_constantCoeff ℤ)]
  simp [factor, hρ]

def weight (p : ℕ) (e : ℤ) (c : Four ℤ) (d : ℕ) := e^d * (1+(p:ℤ)*digit c d)

def model (p : ℕ) (e : ℤ) (c : Four ℤ) : Polynomial ℤ :=
  ∑ d ∈ Finset.range 5, Polynomial.C (weight p e c d) * Polynomial.X^d

lemma single_digit {R : Type} [CommRing R] (F : R⟦X⟧) (a : R) (m d j : ℕ)
    (hd : d < 5) (hj : j < 5) :
    coeff (5*m+d) (C a * X^j * expand 5 (by decide) F) =
      if j = d then a * coeff m F else 0 := by
  rw [mul_assoc, coeff_C_mul]
  by_cases he : j = d
  · subst j
    rw [if_pos rfl, coeff_X_pow_mul, coeff_expand_mul]
  rw [if_neg he, coeff_X_pow_mul', coeff_expand]
  split_ifs <;> first | exact mul_zero _ | omega

lemma g_digit (ρ : Polynomial ℤ) (hρ : ρ.coeff 0 = 1) (p : ℕ) (e : ℤ) (c : Four ℤ)
    (hc : ρ.map (Int.castRingHom (ZMod (p^2))) =
      (model p e c).map (Int.castRingHom (ZMod (p^2)))) (m d : ℕ) (hd : d < 5) :
    (g ρ (5*m+d) : ZMod (p^2)) = ↑(weight p e c d) * ↑(g ρ m) := by
  let φ := Int.castRingHom (ZMod (p^2))
  change φ (coeff (5*m+d) (G ρ)) = φ (weight p e c d) * φ (coeff m (G ρ))
  rw [← coeff_map, ← coeff_map]
  conv_lhs => rw [G_eq ρ hρ, map_mul, ← Polynomial.polynomial_map_coe, hc, map_expand]
  have hm : (((model p e c).map φ : Polynomial (ZMod (p^2))) : (ZMod (p^2))⟦X⟧) =
      ∑ j ∈ Finset.range 5, C (φ (weight p e c j)) * X^j := by
    rw [← Polynomial.coeToPowerSeries.ringHom_apply]
    simp only [model, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X, map_sum, map_mul, map_pow,
      Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X]
  rw [hm, Finset.sum_mul, map_sum, Finset.sum_eq_single d]
  · rw [single_digit _ _ m d d hd hd, if_pos rfl]
  · intro j hj hne
    rw [single_digit _ _ m d j hd (Finset.mem_range.mp hj), if_neg hne]
  · intro h
    exact (h (Finset.mem_range.mpr hd)).elim

theorem digit_lift (ρ : Polynomial ℤ) (hρ : ρ.coeff 0 = 1) (p : ℕ) (e : ℤ) (he : e^2 = 1)
    (c : Four ℤ) (hc : ρ.map (Int.castRingHom (ZMod (p^2))) =
      (model p e c).map (Int.castRingHom (ZMod (p^2)))) (k : ℕ) :
    ((e^k * g ρ k : ℤ) : ZMod (p^2)) = ↑(1 + (p:ℤ)*ds c k : ℤ) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k = 0
    · rw [hk, ds_zero, g_zero ρ hρ, pow_zero, one_mul, mul_zero, add_zero]
    obtain ⟨m,d,hd,rfl⟩ : ∃ m d, d < 5 ∧ k = 5*m+d := ⟨k/5,k%5,by omega,by omega⟩
    have hm := ih m (by omega)
    have hs : e^(5*m+d) * (weight p e c d * g ρ m) =
        (1+(p:ℤ)*digit c d) * (e^m*g ρ m) := by
      have h5 : e^5 = e := by rw [show 5=2*2+1 by rfl, pow_succ, pow_mul, he, one_pow, one_mul]
      have hd2 : e^d*e^d = 1 := by rw [← pow_two, ← pow_mul, mul_comm, pow_mul, he, one_pow]
      rw [pow_add, pow_mul, h5, weight]
      linear_combination (e^m * (1+(p:ℤ)*digit c d) * g ρ m) * hd2
    rw [Int.cast_mul, g_digit ρ hρ p e c hc m d hd, ← Int.cast_mul, ← Int.cast_mul, hs,
      Int.cast_mul, hm, ds_digit c m d hd]
    have hp0 : (p : ZMod (p^2))^2 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
    push_cast
    linear_combination (digit c d : ZMod (p^2)) * (ds c m : ZMod (p^2)) * hp0

end
end HanM2

/-! ## Finite certificates

An edge lists the pair (a,b), source, target and five child indices.
A vertex lists the four coefficients in increasing degree and the
image of the vertex under substitution. Every local law, including
the endpoint conditions, is checked for every edge.
-/

namespace HanM2
noncomputable section
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option linter.style.longLine false
private def edges3 : Array (Edge (ZMod 3) 9) := #[
  ⟨⟨0,1⟩,0,1,0,1,2,1,3⟩,
  ⟨⟨0,2⟩,1,2,4,5,6,1,7⟩,
  ⟨⟨1,1⟩,2,1,0,8,0,1,3⟩,
  ⟨⟨2,1⟩,2,3,0,8,0,1,3⟩,
  ⟨⟨0,2⟩,3,1,4,1,2,1,3⟩,
  ⟨⟨2,2⟩,1,4,4,5,6,1,7⟩,
  ⟨⟨2,2⟩,4,1,0,5,6,1,3⟩,
  ⟨⟨2,2⟩,2,0,0,8,0,1,7⟩,
  ⟨⟨1,2⟩,1,0,4,5,6,1,7⟩]
private def vertices3 : Array (Four (ZMod 3) × ℕ) := #[
  ((1,1,0,0),0),
  ((2,2,0,1),3),
  ((1,1,0,1),0),
  ((2,2,0,0),3),
  ((1,1,0,2),0)]

def machine3 : Machine (ZMod 3) 9 where
  start := 0
  edge i := edges3.getD i.val ⟨⟨0,1⟩,0,1,0,1,2,1,3⟩
  vertex i := vertices3.getD i ((1,1,0,0),0)

theorem check3 : ∀ i, machine3.check i := by
  decide +kernel

theorem laws3 : Laws machine3.ab machine3.num :=
  machine3.laws (by rfl) check3

theorem num3 : machine3.num 0 = (1,1,0,0) := by
  unfold Machine.num Machine.atN
  rw [Machine.state_zero]
  rfl

private def edges7 : Array (Edge (ZMod 7) 208) := #[
  ⟨⟨3,6⟩,0,1,0,1,2,3,4⟩,
  ⟨⟨3,2⟩,1,2,5,6,7,8,9⟩,
  ⟨⟨1,2⟩,2,3,10,11,12,13,14⟩,
  ⟨⟨1,3⟩,3,4,15,16,17,18,19⟩,
  ⟨⟨6,3⟩,4,5,20,21,22,3,23⟩,
  ⟨⟨1,4⟩,5,6,24,25,26,18,27⟩,
  ⟨⟨6,3⟩,6,7,28,29,30,13,31⟩,
  ⟨⟨5,4⟩,7,8,32,16,17,18,19⟩,
  ⟨⟨3,6⟩,8,9,20,33,34,35,36⟩,
  ⟨⟨6,2⟩,9,10,37,38,39,40,41⟩,
  ⟨⟨3,5⟩,10,11,42,43,44,35,45⟩,
  ⟨⟨0,6⟩,11,12,46,47,48,18,27⟩,
  ⟨⟨2,5⟩,12,13,28,49,50,8,51⟩,
  ⟨⟨3,2⟩,13,14,52,53,54,3,55⟩,
  ⟨⟨6,5⟩,14,15,56,57,58,13,14⟩,
  ⟨⟨3,2⟩,15,1,15,1,2,3,4⟩,
  ⟨⟨6,2⟩,1,16,5,6,7,8,9⟩,
  ⟨⟨4,2⟩,16,17,10,53,54,3,4⟩,
  ⟨⟨2,5⟩,17,18,5,59,60,61,62⟩,
  ⟨⟨6,2⟩,18,19,63,64,65,35,66⟩,
  ⟨⟨2,5⟩,19,20,67,68,69,61,70⟩,
  ⟨⟨1,5⟩,20,14,71,72,73,3,55⟩,
  ⟨⟨4,5⟩,14,3,56,57,58,13,14⟩,
  ⟨⟨6,6⟩,4,21,20,21,22,3,74⟩,
  ⟨⟨1,1⟩,21,6,75,25,26,18,27⟩,
  ⟨⟨4,3⟩,6,22,28,29,30,13,31⟩,
  ⟨⟨1,5⟩,22,17,32,1,2,3,4⟩,
  ⟨⟨6,5⟩,18,23,63,64,65,35,76⟩,
  ⟨⟨2,2⟩,23,20,77,68,69,61,70⟩,
  ⟨⟨4,5⟩,20,24,71,72,73,3,55⟩,
  ⟨⟨6,2⟩,24,13,56,6,7,8,51⟩,
  ⟨⟨6,2⟩,14,22,56,57,58,13,31⟩,
  ⟨⟨3,5⟩,22,1,32,1,2,3,4⟩,
  ⟨⟨2,5⟩,20,25,71,72,73,3,55⟩,
  ⟨⟨4,6⟩,25,26,56,78,79,40,80⟩,
  ⟨⟨0,1⟩,26,27,81,82,83,84,85⟩,
  ⟨⟨6,2⟩,27,28,86,87,88,8,89⟩,
  ⟨⟨0,5⟩,28,29,90,91,92,84,93⟩,
  ⟨⟨2,1⟩,29,30,94,95,96,40,97⟩,
  ⟨⟨0,2⟩,30,31,98,99,100,61,100⟩,
  ⟨⟨6,1⟩,31,32,101,102,103,8,104⟩,
  ⟨⟨6,3⟩,32,33,105,106,107,61,70⟩,
  ⟨⟨6,4⟩,33,34,71,102,103,8,89⟩,
  ⟨⟨0,1⟩,34,35,90,106,107,61,108⟩,
  ⟨⟨2,2⟩,35,26,109,110,111,40,80⟩,
  ⟨⟨6,5⟩,27,36,86,87,88,8,104⟩,
  ⟨⟨0,2⟩,36,29,105,91,92,84,93⟩,
  ⟨⟨4,1⟩,29,37,94,95,96,40,97⟩,
  ⟨⟨2,6⟩,37,17,98,112,113,3,4⟩,
  ⟨⟨0,5⟩,20,38,71,72,73,3,55⟩,
  ⟨⟨3,2⟩,38,8,56,25,26,18,19⟩,
  ⟨⟨6,5⟩,9,39,37,38,39,40,114⟩,
  ⟨⟨3,2⟩,39,11,115,43,44,35,45⟩,
  ⟨⟨5,6⟩,11,6,46,47,48,18,27⟩,
  ⟨⟨6,4⟩,6,3,28,29,30,13,14⟩,
  ⟨⟨6,4⟩,4,40,20,21,22,3,116⟩,
  ⟨⟨1,3⟩,40,6,117,25,26,18,27⟩,
  ⟨⟨1,3⟩,6,41,28,29,30,13,31⟩,
  ⟨⟨3,2⟩,41,13,32,118,119,8,51⟩,
  ⟨⟨0,3⟩,6,42,28,29,30,13,31⟩,
  ⟨⟨1,4⟩,42,43,32,120,121,84,122⟩,
  ⟨⟨6,5⟩,43,44,123,124,125,61,108⟩,
  ⟨⟨6,6⟩,44,45,109,126,127,84,93⟩,
  ⟨⟨6,1⟩,45,46,94,124,125,61,100⟩,
  ⟨⟨3,5⟩,46,47,101,126,127,84,128⟩,
  ⟨⟨6,2⟩,47,26,129,95,96,40,80⟩,
  ⟨⟨6,3⟩,27,48,86,87,88,8,51⟩,
  ⟨⟨0,4⟩,48,29,52,91,92,84,93⟩,
  ⟨⟨6,1⟩,29,49,94,95,96,40,97⟩,
  ⟨⟨3,2⟩,49,43,98,82,83,84,122⟩,
  ⟨⟨6,1⟩,44,50,109,126,127,84,85⟩,
  ⟨⟨6,6⟩,50,46,86,124,125,61,100⟩,
  ⟨⟨1,5⟩,46,51,101,126,127,84,128⟩,
  ⟨⟨0,4⟩,51,3,129,130,131,13,14⟩,
  ⟨⟨6,5⟩,4,52,20,21,22,3,4⟩,
  ⟨⟨1,2⟩,52,6,5,25,26,18,27⟩,
  ⟨⟨6,4⟩,27,53,86,87,88,8,9⟩,
  ⟨⟨0,3⟩,53,29,10,91,92,84,93⟩,
  ⟨⟨5,3⟩,6,54,28,29,30,13,31⟩,
  ⟨⟨3,2⟩,54,31,32,132,133,61,100⟩,
  ⟨⟨6,5⟩,32,55,105,106,107,61,134⟩,
  ⟨⟨6,2⟩,55,34,135,102,103,8,89⟩,
  ⟨⟨2,1⟩,34,56,90,106,107,61,108⟩,
  ⟨⟨6,4⟩,56,23,109,64,65,35,76⟩,
  ⟨⟨1,5⟩,23,57,77,68,69,61,62⟩,
  ⟨⟨6,3⟩,57,58,63,136,137,18,27⟩,
  ⟨⟨1,4⟩,58,59,28,138,139,61,70⟩,
  ⟨⟨5,5⟩,59,60,71,64,65,35,66⟩,
  ⟨⟨6,2⟩,60,8,67,47,48,18,19⟩,
  ⟨⟨6,1⟩,9,61,37,38,39,40,80⟩,
  ⟨⟨3,6⟩,61,11,81,43,44,35,45⟩,
  ⟨⟨6,6⟩,11,62,46,47,48,18,27⟩,
  ⟨⟨5,2⟩,62,23,28,33,34,35,76⟩,
  ⟨⟨6,4⟩,57,63,63,136,137,18,19⟩,
  ⟨⟨1,3⟩,63,59,20,138,139,61,70⟩,
  ⟨⟨6,5⟩,59,19,71,64,65,35,66⟩,
  ⟨⟨2,4⟩,19,31,67,68,69,61,100⟩,
  ⟨⟨6,2⟩,32,64,105,106,107,61,140⟩,
  ⟨⟨6,5⟩,64,34,141,102,103,8,89⟩,
  ⟨⟨4,1⟩,34,44,90,106,107,61,108⟩,
  ⟨⟨6,5⟩,44,43,109,126,127,84,122⟩,
  ⟨⟨6,2⟩,43,46,123,124,125,61,100⟩,
  ⟨⟨4,5⟩,46,65,101,126,127,84,128⟩,
  ⟨⟨2,5⟩,65,8,129,142,143,18,19⟩,
  ⟨⟨6,6⟩,9,66,37,38,39,40,97⟩,
  ⟨⟨3,1⟩,66,11,98,43,44,35,45⟩,
  ⟨⟨2,6⟩,11,67,46,47,48,18,27⟩,
  ⟨⟨4,5⟩,67,43,28,144,145,84,122⟩,
  ⟨⟨6,2⟩,44,68,109,126,127,84,128⟩,
  ⟨⟨6,5⟩,68,46,129,124,125,61,100⟩,
  ⟨⟨6,5⟩,46,68,101,126,127,84,128⟩,
  ⟨⟨4,5⟩,68,31,129,124,125,61,100⟩,
  ⟨⟨3,1⟩,34,69,90,106,107,61,108⟩,
  ⟨⟨5,2⟩,69,3,109,146,147,13,14⟩,
  ⟨⟨6,4⟩,32,70,105,106,107,61,62⟩,
  ⟨⟨6,3⟩,70,34,63,102,103,8,89⟩,
  ⟨⟨6,1⟩,4,71,20,21,22,3,148⟩,
  ⟨⟨1,6⟩,71,6,149,25,26,18,27⟩,
  ⟨⟨2,2⟩,1,72,5,6,7,8,9⟩,
  ⟨⟨0,5⟩,72,8,10,150,151,18,19⟩,
  ⟨⟨4,2⟩,1,73,5,6,7,8,9⟩,
  ⟨⟨0,4⟩,73,23,10,152,153,35,76⟩,
  ⟨⟨6,1⟩,57,74,63,136,137,18,154⟩,
  ⟨⟨1,6⟩,74,59,155,138,139,61,70⟩,
  ⟨⟨1,5⟩,59,75,71,64,65,35,66⟩,
  ⟨⟨0,2⟩,75,43,67,156,157,84,122⟩,
  ⟨⟨0,5⟩,46,76,101,126,127,84,128⟩,
  ⟨⟨1,2⟩,76,23,129,158,159,35,76⟩,
  ⟨⟨6,6⟩,57,77,63,136,137,18,160⟩,
  ⟨⟨1,1⟩,77,59,161,138,139,61,70⟩,
  ⟨⟨0,5⟩,59,78,71,64,65,35,66⟩,
  ⟨⟨4,4⟩,78,13,67,162,163,8,51⟩,
  ⟨⟨1,2⟩,1,53,5,6,7,8,9⟩,
  ⟨⟨5,6⟩,53,43,10,91,92,84,122⟩,
  ⟨⟨6,4⟩,44,79,109,126,127,84,164⟩,
  ⟨⟨6,3⟩,79,46,165,124,125,61,100⟩,
  ⟨⟨2,5⟩,46,80,101,126,127,84,128⟩,
  ⟨⟨5,4⟩,80,17,129,166,167,3,4⟩,
  ⟨⟨5,5⟩,20,81,71,72,73,3,55⟩,
  ⟨⟨2,4⟩,81,43,56,168,169,84,122⟩,
  ⟨⟨6,3⟩,44,82,109,126,127,84,170⟩,
  ⟨⟨6,4⟩,82,46,171,124,125,61,100⟩,
  ⟨⟨2,5⟩,59,83,71,64,65,35,66⟩,
  ⟨⟨3,5⟩,83,17,67,172,173,3,4⟩,
  ⟨⟨3,5⟩,20,84,71,72,73,3,55⟩,
  ⟨⟨2,5⟩,84,23,56,174,175,35,76⟩,
  ⟨⟨5,5⟩,46,85,101,126,127,84,128⟩,
  ⟨⟨1,6⟩,85,13,129,87,88,8,51⟩,
  ⟨⟨6,2⟩,4,38,20,21,22,3,55⟩,
  ⟨⟨1,5⟩,38,6,56,25,26,18,27⟩,
  ⟨⟨3,6⟩,11,86,46,47,48,18,27⟩,
  ⟨⟨0,2⟩,86,17,28,21,22,3,4⟩,
  ⟨⟨4,6⟩,11,87,46,47,48,18,27⟩,
  ⟨⟨1,4⟩,87,26,28,176,177,40,80⟩,
  ⟨⟨6,4⟩,18,88,63,64,65,35,178⟩,
  ⟨⟨2,3⟩,88,20,179,68,69,61,70⟩,
  ⟨⟨3,1⟩,29,66,94,95,96,40,97⟩,
  ⟨⟨4,5⟩,66,23,98,43,44,35,76⟩,
  ⟨⟨4,5⟩,59,89,71,64,65,35,66⟩,
  ⟨⟨3,5⟩,89,26,67,38,39,40,80⟩,
  ⟨⟨6,3⟩,18,90,63,64,65,35,180⟩,
  ⟨⟨2,4⟩,90,20,181,68,69,61,70⟩,
  ⟨⟨1,1⟩,29,91,94,95,96,40,97⟩,
  ⟨⟨4,4⟩,91,8,98,182,183,18,19⟩,
  ⟨⟨6,5⟩,57,92,63,136,137,18,184⟩,
  ⟨⟨1,2⟩,92,59,185,138,139,61,70⟩,
  ⟨⟨3,5⟩,59,93,71,64,65,35,66⟩,
  ⟨⟨3,6⟩,93,3,67,186,187,13,14⟩,
  ⟨⟨3,3⟩,6,94,28,29,30,13,31⟩,
  ⟨⟨3,6⟩,94,23,32,188,189,35,76⟩,
  ⟨⟨6,2⟩,57,95,63,136,137,18,190⟩,
  ⟨⟨1,5⟩,95,59,191,138,139,61,70⟩,
  ⟨⟨5,1⟩,29,96,94,95,96,40,97⟩,
  ⟨⟨2,5⟩,96,3,98,192,193,13,14⟩,
  ⟨⟨2,3⟩,6,97,28,29,30,13,31⟩,
  ⟨⟨5,5⟩,97,26,32,194,195,40,80⟩,
  ⟨⟨6,5⟩,20,98,71,72,73,3,55⟩,
  ⟨⟨1,4⟩,98,31,56,59,60,61,100⟩,
  ⟨⟨6,6⟩,27,99,86,87,88,8,196⟩,
  ⟨⟨0,1⟩,99,29,197,91,92,84,93⟩,
  ⟨⟨6,1⟩,27,100,86,87,88,8,198⟩,
  ⟨⟨0,6⟩,100,29,199,91,92,84,93⟩,
  ⟨⟨1,1⟩,34,101,90,106,107,61,108⟩,
  ⟨⟨6,4⟩,101,17,109,72,73,3,4⟩,
  ⟨⟨6,6⟩,18,102,63,64,65,35,36⟩,
  ⟨⟨2,1⟩,102,20,37,68,69,61,70⟩,
  ⟨⟨0,1⟩,29,103,94,95,96,40,97⟩,
  ⟨⟨5,4⟩,103,13,98,200,201,8,51⟩,
  ⟨⟨5,2⟩,1,104,5,6,7,8,9⟩,
  ⟨⟨0,4⟩,104,26,10,202,203,40,80⟩,
  ⟨⟨6,1⟩,18,105,63,64,65,35,45⟩,
  ⟨⟨2,6⟩,105,20,46,68,69,61,70⟩,
  ⟨⟨6,1⟩,34,106,90,106,107,61,108⟩,
  ⟨⟨0,5⟩,106,13,109,102,103,8,51⟩,
  ⟨⟨0,2⟩,1,107,5,6,7,8,9⟩,
  ⟨⟨6,5⟩,107,31,10,106,107,61,100⟩,
  ⟨⟨6,3⟩,9,108,37,38,39,40,204⟩,
  ⟨⟨3,4⟩,108,11,205,43,44,35,45⟩,
  ⟨⟨6,4⟩,9,109,37,38,39,40,206⟩,
  ⟨⟨3,3⟩,109,11,207,43,44,35,45⟩,
  ⟨⟨5,1⟩,34,110,90,106,107,61,108⟩,
  ⟨⟨1,6⟩,110,8,109,136,137,18,19⟩,
  ⟨⟨1,6⟩,11,58,46,47,48,18,27⟩,
  ⟨⟨5,6⟩,58,31,28,138,139,61,100⟩,
  ⟨⟨6,1⟩,32,31,105,106,107,61,100⟩,
  ⟨⟨6,6⟩,31,34,101,102,103,8,89⟩,
  ⟨⟨6,6⟩,32,106,105,106,107,61,108⟩,
  ⟨⟨6,1⟩,106,34,109,102,103,8,89⟩]
private def vertices7 : Array (Four (ZMod 7) × ℕ) := #[
  ((6,2,5,1),0),
  ((4,0,2,0),5),
  ((5,4,2,2),10),
  ((2,3,4,0),15),
  ((5,2,5,1),19),
  ((1,0,4,6),21),
  ((2,5,2,4),23),
  ((5,4,3,0),22),
  ((5,2,5,4),19),
  ((5,5,3,0),28),
  ((4,1,2,0),33),
  ((2,2,4,3),36),
  ((2,5,2,2),23),
  ((2,3,5,1),39),
  ((3,0,5,3),40),
  ((2,3,4,5),15),
  ((5,4,2,6),10),
  ((4,0,2,2),5),
  ((1,2,1,4),45),
  ((4,4,1,5),48),
  ((6,5,6,0),50),
  ((2,0,1,5),52),
  ((5,4,3,2),22),
  ((3,3,6,2),53),
  ((3,0,5,0),40),
  ((3,0,5,2),40),
  ((2,4,1,3),55),
  ((4,0,3,6),58),
  ((6,2,1,2),61),
  ((3,0,4,0),63),
  ((5,3,6,1),64),
  ((2,4,2,5),43),
  ((1,5,6,1),66),
  ((6,5,6,1),50),
  ((6,2,1,6),61),
  ((5,3,5,1),68),
  ((1,5,6,5),66),
  ((5,3,6,6),64),
  ((3,0,5,4),40),
  ((3,6,5,0),70),
  ((6,0,3,1),71),
  ((5,4,3,5),22),
  ((5,4,3,6),22),
  ((6,0,1,3),74),
  ((5,3,5,4),68),
  ((3,0,4,5),63),
  ((2,4,2,3),43),
  ((1,0,6,0),77),
  ((2,3,5,3),39),
  ((5,3,6,4),64),
  ((4,0,3,2),58),
  ((1,0,6,2),77),
  ((4,0,2,3),5),
  ((5,4,2,4),10),
  ((5,4,3,1),22),
  ((3,6,3,4),79),
  ((5,3,5,6),68),
  ((1,2,1,2),45),
  ((2,5,2,1),23),
  ((6,5,6,3),50),
  ((4,4,1,6),48),
  ((2,4,1,0),55),
  ((2,5,2,3),23),
  ((5,2,5,6),19),
  ((4,1,4,3),82),
  ((1,0,6,6),77),
  ((5,3,6,0),64),
  ((2,5,2,0),23),
  ((1,0,6,4),77),
  ((5,3,5,5),68),
  ((1,2,1,6),45),
  ((5,0,6,2),38),
  ((5,4,2,3),10),
  ((5,4,2,1),10),
  ((3,4,3,5),88),
  ((4,4,1,3),48),
  ((1,0,6,3),77),
  ((4,3,4,2),90),
  ((4,4,1,4),48),
  ((2,0,5,1),92),
  ((1,0,6,1),77),
  ((3,0,5,6),40),
  ((5,0,2,6),95),
  ((4,4,1,2),48),
  ((3,0,5,1),40),
  ((1,0,6,5),77),
  ((2,5,2,6),23),
  ((2,5,2,5),23),
  ((1,1,2,3),99),
  ((4,4,1,0),48),
  ((6,6,5,4),100),
  ((5,3,6,2),64),
  ((1,6,1,4),102),
  ((4,4,1,1),48),
  ((5,4,3,3),22),
  ((6,1,6,3),105),
  ((5,3,6,5),64),
  ((5,4,3,4),22),
  ((3,0,5,5),40),
  ((4,6,3,6),108),
  ((3,1,4,1),109),
  ((5,3,5,0),68),
  ((5,5,3,1),28),
  ((5,3,6,3),64),
  ((5,4,2,0),10),
  ((2,2,4,6),36),
  ((5,3,5,2),68),
  ((5,4,2,5),10),
  ((6,5,3,0),31),
  ((1,2,4,0),106),
  ((5,3,5,3),68)]

def machine7 : Machine (ZMod 7) 208 where
  start := 0
  edge i := edges7.getD i.val ⟨⟨3,6⟩,0,1,0,1,2,3,4⟩
  vertex i := vertices7.getD i ((6,2,5,1),0)

theorem check7 : ∀ i, machine7.check i := by
  decide +kernel

theorem laws7 : Laws machine7.ab machine7.num :=
  machine7.laws (by rfl) check7

theorem num7 : machine7.num 0 = (6,2,5,1) := by
  unfold Machine.num Machine.atN
  rw [Machine.state_zero]
  rfl

end
end HanM2

/-! ## The two valuation laws -/

namespace HanM2
noncomputable section
open Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1000000
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

lemma model3 : model 3 (-1) (1,0,-1,-3) =
    (1 - 4*X + X^2 + 2*X^3 - 8*X^4 : Polynomial ℤ) := by
  norm_num [model, Finset.sum_range_succ, weight, digit]
  ring

lemma model7 : model 7 1 (0,-1,1,-1) =
    (1 + X - 6*X^2 + 8*X^3 - 6*X^4 : Polynomial ℤ) := by
  norm_num [model, Finset.sum_range_succ, weight, digit]
  ring

/-- Han's Conjecture 2.21, first congruence. -/
theorem han_M2_three (ρ : Polynomial ℤ) (hρ : ρ.coeff 0 = 1)
    (h9 : ρ.map (Int.castRingHom (ZMod 9)) =
      (1 - 4*X + X^2 + 2*X^3 - 8*X^4 : Polynomial ℤ).map (Int.castRingHom (ZMod 9)))
    (n : ℕ) (hn : 1 ≤ n) :
    padicValInt 3 (hankel (g ρ) n).det = n-1 ∧ (hankel (g ρ) n).det ≠ 0 := by
  rw [← model3] at h9
  have hi : machine3.num 0 = init (ZMod 3) (1,0,-1,-3) := by
    rw [num3]
    decide +kernel
  exact lift_det (g ρ) (-1) (by decide) (1,0,-1,-3)
    (digit_lift ρ hρ 3 (-1) (by decide) _ h9)
    (digit_regular laws3 _ hi) n hn

/-- Han's Conjecture 2.21, second congruence. -/
theorem han_M2_seven (ρ : Polynomial ℤ) (hρ : ρ.coeff 0 = 1)
    (h49 : ρ.map (Int.castRingHom (ZMod 49)) =
      (1 + X - 6*X^2 + 8*X^3 - 6*X^4 : Polynomial ℤ).map (Int.castRingHom (ZMod 49)))
    (n : ℕ) (hn : 1 ≤ n) :
    padicValInt 7 (hankel (g ρ) n).det = n-1 ∧ (hankel (g ρ) n).det ≠ 0 := by
  rw [← model7] at h49
  have hi : machine7.num 0 = init (ZMod 7) (0,-1,1,-1) := by
    rw [num7]
    decide +kernel
  exact lift_det (g ρ) 1 (by decide) (0,-1,1,-1)
    (digit_lift ρ hρ 7 1 (by decide) _ h49)
    (digit_regular laws7 _ hi) n hn

#print axioms HanM2.han_M2_three
#print axioms HanM2.han_M2_seven
end
end HanM2
