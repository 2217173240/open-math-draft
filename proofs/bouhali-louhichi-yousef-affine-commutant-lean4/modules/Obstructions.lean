import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
Scalar lemmas for the boundary and moment arguments in the accompanying paper.
The matrix-to-scalar passage is distinct from these lemmas.
-/

noncomputable section
namespace Bouhali
open Finset MeasureTheory
open scoped BigOperators

/-- A strict positive average over the whole row cannot realize a nonconstant
maximum. The point at index zero is allowed to have no row equation. -/
theorem positive_average_rigidity (m : ℕ) (hm : 0 < m) (V : ℕ → ℂ)
    (h : ∀ i < m, V i ≠ V 0 → ∃ p : ℕ → ℝ,
      (∀ j < m, 0 < p j) ∧ (∑ j ∈ range m, p j) = 1 ∧
      V i = ∑ j ∈ range m, p j • V j) :
    ∀ i < m, V i = V 0 := by
  obtain ⟨a, ha, hmax⟩ := (range m).exists_max_image (fun i => ‖V i - V 0‖)
    ⟨0, mem_range.mpr hm⟩
  have he : V a = V 0 := by
    by_contra hn
    obtain ⟨p, hp, hsum, hrow⟩ := h a (mem_range.mp ha) hn
    have eqn : V a - V 0 = ∑ j ∈ range m, p j • (V j - V 0) := by
      simp only [smul_sub, sum_sub_distrib, ← sum_smul, hsum, one_smul, ← hrow]
    have strict : ‖V a - V 0‖ < ‖V a - V 0‖ := by
      calc
        ‖V a - V 0‖ = ‖∑ j ∈ range m, p j • (V j - V 0)‖ := congrArg norm eqn
        _ ≤ ∑ j ∈ range m, ‖p j • (V j - V 0)‖ := norm_sum_le _ _
        _ < ∑ j ∈ range m, p j * ‖V a - V 0‖ := by
          apply sum_lt_sum
          · intro j hj
            have hjp := hp j (mem_range.mp hj)
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hjp]
            exact mul_le_mul_of_nonneg_left (hmax j hj) hjp.le
          · refine ⟨0, mem_range.mpr hm, ?_⟩
            rw [sub_self, smul_zero, norm_zero]
            exact mul_pos (hp 0 hm) (norm_pos_iff.mpr (sub_ne_zero.mpr hn))
        _ = ‖V a - V 0‖ := by rw [← sum_mul, hsum, one_mul]
    exact lt_irrefl _ strict
  intro i hi
  have hi' := hmax i (mem_range.mpr hi)
  rw [he, sub_self, norm_zero] at hi'
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hi')

def rowSum (b C : ℕ → ℂ) (q r : ℕ) : ℂ :=
  ∑ j ∈ range (r + 1 - q), ((j : ℂ) + 1) * b j * C (q + j)

/-- The rowSum equations obtained by taking adjacent differences along
each residue class. This is equation (6) in the paper. -/
def PrefixRows (m : ℕ) (b C : ℕ → ℂ) : Prop :=
  ∀ q : ℕ, q + 2 ≤ m → ∀ x : ℕ, 1 ≤ x → q + x < m →
    ∃ p : ℕ → ℝ, (∀ r < m, 0 < p r) ∧ (∑ r ∈ range m, p r) = 1 ∧
      rowSum b C q (q+x) = ∑ r ∈ range m, p r • rowSum b C q r

private theorem prefix_zero (b C : ℕ → ℂ) {q r : ℕ} (hr : r < q) :
    rowSum b C q r = 0 := by
  simp [rowSum, Nat.sub_eq_zero_of_le hr]

private theorem prefix_at (b C : ℕ → ℂ) (q : ℕ) :
    rowSum b C q q = b 0 * C q := by
  simp [rowSum]

private theorem prefix_succ (b C : ℕ → ℂ) (q j : ℕ) :
    rowSum b C q (q+(j+1)) = rowSum b C q (q+j) +
      (((j : ℂ) + 1) + 1) * b (j+1) * C (q+(j+1)) := by
  simp only [rowSum, show q+(j+1)+1-q = (j+1)+1 by omega,
    show q+j+1-q = j+1 by omega, sum_range_succ, Nat.cast_add, Nat.cast_one]

private theorem prefix_flat {m : ℕ} (hm : 3 ≤ m) {b C : ℕ → ℂ}
    (h : PrefixRows m b C) {q : ℕ} (hq : q+2 ≤ m)
    (hprev : q = 0 ∨ b 1 * C q = 0) :
    ∀ r < m, rowSum b C q r = rowSum b C q 0 := by
  apply positive_average_rigidity m (by omega)
  intro i hi hne
  by_cases hqi : q < i
  · have hrow := h q hq (i-q) (by omega) (by omega)
    rw [Nat.add_sub_of_le hqi.le] at hrow
    exact hrow
  have hqpos : 0 < q := by
    by_contra! hn
    have : i = 0 := by omega
    exact hne (by rw [this])
  have hiq : i = q := by
    by_contra hn
    exact hne ((prefix_zero b C (show i < q by omega)).trans
      (prefix_zero b C hqpos).symm)
  subst i
  have hbc := hprev.resolve_left hqpos.ne'
  rcases mul_eq_zero.mp hbc with hb | hc
  · have he : rowSum b C q (q+1) = rowSum b C q q := by
      simpa [hb] using prefix_succ b C q 0
    have hrow := h q hq 1 (by omega) (by omega)
    rw [he] at hrow
    exact hrow
  · exact (hne (by rw [prefix_at, hc, mul_zero, prefix_zero b C hqpos])).elim

private theorem prefix_products {m : ℕ} (hm : 3 ≤ m) {b C : ℕ → ℂ}
    (h : PrefixRows m b C) :
    ∀ q : ℕ, q+2 ≤ m → ∀ j : ℕ, 0 < j → q+j < m → b j * C (q+j) = 0 := by
  intro q
  induction q with
  | zero =>
    intro hq j hj hjm
    have hf := prefix_flat hm h hq (.inl rfl)
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    have he := prefix_succ b C 0 k
    rw [hf _ hjm, hf (0+k) (by omega)] at he
    have hz := (add_eq_left.mp he.symm)
    rw [mul_assoc] at hz
    exact (mul_eq_zero.mp hz).resolve_left (by
      exact_mod_cast (show k + 1 + 1 ≠ 0 by omega))
  | succ q ih =>
    intro hq j hj hjm
    have hprev : b 1 * C (q+1) = 0 := ih (by omega) 1 (by omega) (by omega)
    have hf := prefix_flat hm h hq (.inr hprev)
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    have he := prefix_succ b C (q+1) k
    rw [hf _ hjm, hf (q+1+k) (by omega)] at he
    have hz := (add_eq_left.mp he.symm)
    rw [mul_assoc] at hz
    exact (mul_eq_zero.mp hz).resolve_left (by
      exact_mod_cast (show k + 1 + 1 ≠ 0 by omega))

/-- Uniform elimination below the leading shift, including the constraints
on all Taylor coefficients up to index m−1 when C at that index is nonzero. -/
theorem below_degree {m : ℕ} (hm : 3 ≤ m) {b C : ℕ → ℂ}
    (hb : b 0 ≠ 0) (h : PrefixRows m b C) :
    (∀ q : ℕ, 0 < q → q+2 ≤ m → C q = 0) ∧
    (C (m-1) ≠ 0 → ∀ j : ℕ, 0 < j → j < m → b j = 0) := by
  have hp := prefix_products hm h
  constructor
  · intro q hq hqm
    have prev := hp (q-1) (by omega) 1 (by omega) (by omega)
    rw [show q-1+1 = q by omega] at prev
    have hf := prefix_flat hm h hqm (.inr prev) q (by omega)
    rw [prefix_at, prefix_zero b C hq] at hf
    exact (mul_eq_zero.mp hf).resolve_left hb
  · intro hc j hj hjm
    have hz := hp (m-1-j) (by omega) j hj (by omega)
    rw [show m-1-j+j = m-1 by omega] at hz
    exact (mul_eq_zero.mp hz).resolve_right hc

open Set

/-- A real moment, with integrability explicit to rule out default integrals. -/
def NullMoment (f : ℝ → ℝ) : Prop :=
  IntervalIntegrable f volume 0 1 ∧ (∫ t in (0:ℝ)..1, f t) = 0

private def prim (f : ℝ → ℝ) (x : ℝ) := ∫ t in (0:ℝ)..x, f t

private theorem primFacts {f : ℝ → ℝ} (h : NullMoment f)
    (hf : ContinuousOn f (Ioo 0 1)) :
    ContinuousOn (prim f) (Icc 0 1) ∧ prim f 0 = 0 ∧ prim f 1 = 0 ∧
    ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt (prim f) (f x) x := by
  refine ⟨?_, by simp [prim], h.2, ?_⟩
  · have hc := intervalIntegral.continuousOn_primitive_interval' h.1
      (left_mem_uIcc (a := (0:ℝ)) (b := 1))
    rwa [Set.uIcc_of_le zero_le_one] at hc
  · intro x hx
    have hsub : uIcc 0 x ⊆ uIcc (0:ℝ) 1 := by
      rw [Set.uIcc_of_le hx.1.le, Set.uIcc_of_le zero_le_one]
      exact Icc_subset_Icc le_rfl hx.2.le
    exact intervalIntegral.integral_hasDerivAt_right (h.1.mono_set hsub)
      (hf.stronglyMeasurableAtFilter isOpen_Ioo x hx)
      (hf.continuousAt (isOpen_Ioo.mem_nhds hx))

private theorem rolleSub {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hd : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt f (g x) x)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hfa : f a = 0) (hfb : f b = 0) :
    ∃ x ∈ Ioo a b, g x = 0 :=
  exists_hasDerivAt_eq_zero hab (hf.mono (Icc_subset_Icc ha hb))
    (hfa.trans hfb.symm) (fun x hx => hd x (Ioo_subset_Ioo ha hb hx))

private def prim2 (f : ℝ → ℝ) (x : ℝ) :=
  x * prim f x - prim (fun t => t * f t) x

private theorem prim2Facts {f : ℝ → ℝ} (hf : ContinuousOn f (Ioo 0 1))
    (h0 : NullMoment f) (h1 : NullMoment (fun t => t * f t)) :
    ContinuousOn (prim2 f) (Icc 0 1) ∧ prim2 f 0 = 0 ∧ prim2 f 1 = 0 ∧
    ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt (prim2 f) (prim f x) x := by
  obtain ⟨c0,a0,b0,d0⟩ := primFacts h0 hf
  obtain ⟨c1,a1,b1,d1⟩ := primFacts h1 (continuousOn_id.mul hf)
  refine ⟨(continuousOn_id.mul c0).sub c1, by simp [prim2,a1],
    by simp [prim2,b0,b1], ?_⟩
  intro x hx
  have hd := ((hasDerivAt_id' x).fun_mul (d0 x hx)).sub (d1 x hx)
  simp only [one_mul, add_sub_cancel_right] at hd
  exact hd

/-- A continuous density on the open interval with two vanishing moments
has two distinct interior zeros. No endpoint smoothness is required. -/
theorem two_moment_zeros {f : ℝ → ℝ} (hf : ContinuousOn f (Ioo 0 1))
    (h0 : NullMoment f) (h1 : NullMoment (fun t => t * f t)) :
    ∃ x y : ℝ, 0 < x ∧ x < y ∧ y < 1 ∧ f x = 0 ∧ f y = 0 := by
  obtain ⟨c0,a0,b0,d0⟩ := primFacts h0 hf
  obtain ⟨c1,a1,b1,d1⟩ := prim2Facts hf h0 h1
  obtain ⟨t,ht,ht0⟩ := rolleSub c1 d1 le_rfl zero_lt_one le_rfl a1 b1
  obtain ⟨x,hx,hx0⟩ := rolleSub c0 d0 le_rfl ht.1 ht.2.le a0 ht0
  obtain ⟨y,hy,hy0⟩ := rolleSub c0 d0 ht.1.le ht.2 le_rfl ht0 b0
  exact ⟨x,y,hx.1,hx.2.trans hy.1,hy.2,hx0,hy0⟩

/-- Three vanishing moments force three distinct zeros. The proof uses
a quadratic combination of three primitives and only interior derivatives. -/
theorem three_moment_zeros {f : ℝ → ℝ} (hf : ContinuousOn f (Ioo 0 1))
    (h0 : NullMoment f) (h1 : NullMoment (fun t => t * f t))
    (h2 : NullMoment (fun t => t * (t * f t))) :
    ∃ x y z : ℝ, 0 < x ∧ x < y ∧ y < z ∧ z < 1 ∧ f x = 0 ∧ f y = 0 ∧ f z = 0 := by
  obtain ⟨c0,a0,b0,d0⟩ := primFacts h0 hf
  obtain ⟨c1,a1,b1,d1⟩ := prim2Facts hf h0 h1
  obtain ⟨c2,a2,b2,d2⟩ := prim2Facts (f := fun t => t * f t)
      (continuousOn_id.mul hf) h1 h2
  let F : ℝ → ℝ := fun x => x * prim2 f x - prim2 (fun t => t * f t) x
  have cF : ContinuousOn F (Icc 0 1) := (continuousOn_id.mul c1).sub c2
  have dF : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt F (2 * prim2 f x) x := by
    intro x hx
    have hd := ((hasDerivAt_id' x).fun_mul (d1 x hx)).sub (d2 x hx)
    have he : 1 * prim2 f x + x * prim f x - prim (fun t => t * f t) x = 2 * prim2 f x := by
      unfold prim2
      ring
    rw [he] at hd
    exact hd
  have aF : F 0 = 0 := by simp [F,a2]
  have bF : F 1 = 0 := by simp [F,b1,b2]
  obtain ⟨t,ht,ht0⟩ := rolleSub cF (g := fun t => 2 * prim2 f t) dF
    le_rfl zero_lt_one le_rfl aF bF
  have ht' : prim2 f t = 0 := (mul_eq_zero.mp ht0).resolve_left (by norm_num)
  obtain ⟨a,ha,ha0⟩ := rolleSub c1 d1 le_rfl ht.1 ht.2.le a1 ht'
  obtain ⟨b,hb,hb0⟩ := rolleSub c1 d1 ht.1.le ht.2 le_rfl ht' b1
  obtain ⟨x,hx,hx0⟩ := rolleSub c0 d0 le_rfl ha.1 (ha.2.trans ht.2).le a0 ha0
  obtain ⟨y,hy,hy0⟩ := rolleSub c0 d0 ha.1.le (ha.2.trans hb.1) hb.2.le ha0 hb0
  obtain ⟨z,hz,hz0⟩ := rolleSub c0 d0 (ht.1.trans hb.1).le hb.2 le_rfl hb0 b0
  exact ⟨x,y,z,hx.1,hx.2.trans hy.1,hy.2.trans hz.1,hz.2,hx0,hy0,hz0⟩

/-- The portion of the constant-symbol density involving the Volterra integral.
For the notation in the paper the input to this operator is v(y)/y. -/
def volterra (d : ℕ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  (∫ y in x..1, y^d * u y) - x^d * ∫ y in x..1, u y

private theorem tailDeriv {u : ℝ → ℝ} (hu : ContinuousOn u (Ioc 0 1))
    {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun t => ∫ y in t..1, u y) (-u x) x := by
  have hc : ContinuousOn u (Ioo 0 1) := hu.mono Ioo_subset_Ioc_self
  exact intervalIntegral.integral_hasDerivAt_left
    ((hu.mono (Set.Icc_subset_Ioc hx.1 le_rfl)).intervalIntegrable_of_Icc hx.2.le)
    (hc.stronglyMeasurableAtFilter isOpen_Ioo x hx)
    (hc.continuousAt (isOpen_Ioo.mem_nhds hx))

theorem tailCont {u : ℝ → ℝ} (hu : ContinuousOn u (Ioc 0 1))
    {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    ContinuousOn (fun t => ∫ y in t..1, u y) (Icc a 1) := by
  have hi : IntegrableOn u (uIcc a 1) volume := by
    rw [Set.uIcc_of_le ha']
    exact (hu.mono (Set.Icc_subset_Ioc ha le_rfl)).integrableOn_Icc
  simpa only [Set.uIcc_of_le ha'] using
    (intervalIntegral.continuousOn_primitive_interval_left hi)

private theorem volterraDeriv (d : ℕ) {u : ℝ → ℝ} (hu : ContinuousOn u (Ioc 0 1))
    {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (volterra d u) (-(d * x^(d-1)) * ∫ y in x..1, u y) x := by
  have hv : ContinuousOn (fun y => y^d * u y) (Ioc (0:ℝ) 1) :=
    (continuousOn_id.pow d).mul hu
  have hd := (tailDeriv hv hx).sub ((hasDerivAt_pow d x).fun_mul (tailDeriv hu hx))
  have he : -(x^d * u x) - ((d:ℝ) * x^(d-1) * (∫ y in x..1, u y) +
      x^d * -u x) = -(d * x^(d-1)) * ∫ y in x..1, u y := by ring
  rw [he] at hd
  exact hd

/-- Strict decrease of the first convolution ratio, with no assumptions
at zero. In the paper u(t) is R_N(t)/t^(s+1). -/
theorem convolution_ratio_decreases {s : ℕ} (hs : 0 < s) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Ioc 0 1)) (hp : ∀ t ∈ Ioo (0:ℝ) 1, 0 < u t) :
    StrictAntiOn (fun t => volterra s u t / (1 - t^s)) (Ioo (0:ℝ) 1) := by
  have hpow : ∀ t ∈ Ioo (0:ℝ) 1, 0 < 1-t^s := fun t ht =>
    sub_pos.mpr (pow_lt_one₀ ht.1.le ht.2 hs.ne')
  have hd := fun (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) =>
    (volterraDeriv s hu ht).fun_div ((hasDerivAt_pow s t).const_sub 1)
      (hpow t ht).ne'
  apply strictAntiOn_of_deriv_neg (convex_Ioo 0 1)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
  intro t ht'
  have ht : t ∈ Ioo (0:ℝ) 1 := interior_subset ht'
  have hv : ContinuousOn (fun y => y^s * u y) (Ioc (0:ℝ) 1) :=
    (continuousOn_id.pow s).mul hu
  have hi : IntervalIntegrable u volume t 1 :=
    (hu.mono (Set.Icc_subset_Ioc ht.1 le_rfl)).intervalIntegrable_of_Icc ht.2.le
  have hj : IntervalIntegrable (fun y => y^s * u y) volume t 1 :=
    (hv.mono (Set.Icc_subset_Ioc ht.1 le_rfl)).intervalIntegrable_of_Icc ht.2.le
  have hdif : 0 < ∫ y in t..1, u y - y^s * u y := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on (hi.sub hj) _ ht.2
    intro y hy
    have hy' : y ∈ Ioo (0:ℝ) 1 := ⟨ht.1.trans hy.1,hy.2⟩
    exact sub_pos.mpr (mul_lt_of_lt_one_left (hp y hy') (sub_pos.mp (hpow y hy')))
  rw [intervalIntegral.integral_sub hi hj] at hdif
  rw [(hd t ht).deriv]
  apply div_neg_of_neg_of_pos _ (sq_pos_of_pos (hpow t ht))
  have ht0 := ht.1
  have hs' : 0 < (s:ℝ) * t^(s-1) := by positivity
  unfold volterra
  nlinarith only [mul_pos hs' hdif]

private theorem interiorRolle {F G : ℝ → ℝ}
    (hd : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt F (G x) x)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hfa : F a = 0) (hfb : F b = 0) :
    ∃ x ∈ Ioo a b, G x = 0 := by
  have hc : ContinuousOn F (Ioo 0 1) := fun x hx =>
    (hd x hx).continuousAt.continuousWithinAt
  exact exists_hasDerivAt_eq_zero hab (hc.mono (Set.Icc_subset_Ioo ha hb))
    (hfa.trans hfb.symm) (fun x hx => hd x (Set.Ioo_subset_Ioo ha.le hb.le hx))

/-- The last density in the constant-g calculation. -/
def lastDensity (d : ℕ) (b : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  b * (1 - x^d) + volterra d u x

private theorem lastRolle {d : ℕ} (hd : 0 < d) {b : ℝ} {u : ℝ → ℝ}
    (hu : ContinuousOn u (Ioc 0 1))
    {a c : ℝ} (ha : 0 < a) (hac : a < c) (hc : c ≤ 1)
    (hza : lastDensity d b u a = 0) (hzc : lastDensity d b u c = 0) :
    ∃ x ∈ Ioo a c, b + (∫ y in x..1, u y) = 0 := by
  have hv : ContinuousOn (fun y => y^d * u y) (Ioc (0:ℝ) 1) :=
    (continuousOn_id.pow d).mul hu
  have hcZ : ContinuousOn (lastDensity d b u) (Icc a 1) :=
    (continuousOn_const.mul (continuousOn_const.sub (continuousOn_id.pow d))).add
      ((tailCont hv ha (hac.le.trans hc)).sub
        ((continuousOn_id.pow d).mul (tailCont hu ha (hac.le.trans hc))))
  have hdZ : ∀ x ∈ Ioo a c, HasDerivAt (lastDensity d b u)
      (-(d * x^(d-1)) * (b + ∫ y in x..1, u y)) x := by
    intro x hx
    have he := (((hasDerivAt_pow d x).const_sub 1).const_mul b).add
      (volterraDeriv d hu (x := x) ⟨ha.trans hx.1, hx.2.trans_le hc⟩)
    rw [show b * -((d:ℝ) * x^(d-1)) + -((d:ℝ) * x^(d-1)) * (∫ y in x..1, u y) =
      -((d:ℝ) * x^(d-1)) * (b + ∫ y in x..1, u y) by ring] at he
    exact he
  obtain ⟨x,hx,hx0⟩ := exists_hasDerivAt_eq_zero
    (f' := fun x => -((d:ℝ) * x^(d-1)) * (b + ∫ y in x..1, u y)) hac
    (hcZ.mono (Set.Icc_subset_Icc le_rfl hc)) (hza.trans hzc.symm) hdZ
  have hxpos := ha.trans hx.1
  exact ⟨x, hx, (mul_eq_zero.mp hx0).resolve_left (neg_ne_zero.mpr (by positivity))⟩

/-- No positive weighting of the final density has its first three moments
zero if the input to the Volterra operator has at most one zero. -/
theorem constant_density_obstruction {d : ℕ} (hd : 0 < d) (b : ℝ) {u w : ℝ → ℝ}
    (hu : ContinuousOn u (Ioc 0 1))
    (hone : ∀ x y : ℝ, 0 < x → x < y → y < 1 → u x = 0 → u y = 0 → False)
    (hw : ∀ t ∈ Ioo (0:ℝ) 1, 0 < w t)
    (hf : ContinuousOn (fun t => w t * lastDensity d b u t) (Ioo 0 1))
    (h0 : NullMoment (fun t => w t * lastDensity d b u t))
    (h1 : NullMoment (fun t => t * (w t * lastDensity d b u t)))
    (h2 : NullMoment (fun t => t * (t * (w t * lastDensity d b u t)))) : False := by
  obtain ⟨x,y,z,hx,hxy,hyz,hz,hx0,hy0,hz0⟩ := three_moment_zeros hf h0 h1 h2
  have hy := hx.trans hxy
  have hy' := hyz.trans hz
  have hz' := hy.trans hyz
  have hzx := (mul_eq_zero.mp hx0).resolve_left (hw x ⟨hx,hxy.trans hy'⟩).ne'
  have hzy := (mul_eq_zero.mp hy0).resolve_left (hw y ⟨hy,hy'⟩).ne'
  have hzz := (mul_eq_zero.mp hz0).resolve_left (hw z ⟨hz',hz⟩).ne'
  have hz1 : lastDensity d b u 1 = 0 := by simp [lastDensity,volterra]
  obtain ⟨r,hr,hr0⟩ := lastRolle hd hu hx hxy hy'.le hzx hzy
  obtain ⟨s,hs,hs0⟩ := lastRolle hd hu hy hyz hz.le hzy hzz
  obtain ⟨t,ht,ht0⟩ := lastRolle hd hu hz' hz le_rfl hzz hz1
  have hder : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt
      (fun a => b + ∫ y in a..1, u y) (-u x) x :=
    fun x h => (tailDeriv hu h).const_add b
  obtain ⟨v,hv,hv0⟩ := interiorRolle (G := fun t => -u t) hder
    (hx.trans hr.1) (hr.2.trans hs.1) (hs.2.trans hz) hr0 hs0
  obtain ⟨a,ha,ha0⟩ := interiorRolle (G := fun t => -u t) hder
    (hy.trans hs.1) (hs.2.trans ht.1) ht.2 hs0 ht0
  exact hone v a ((hx.trans hr.1).trans hv.1) (hv.2.trans ha.1)
    (ha.2.trans ht.2) (neg_eq_zero.mp hv0) (neg_eq_zero.mp ha0)

/-- Geometric sum and the extra term t^(m+1)/S_m(t) in the trace. -/
def geom (m : ℕ) (t : ℝ) := ∑ i ∈ range m, t^i
def extra (m : ℕ) (t : ℝ) := t^(m+1) / geom m t

private def gDer (m : ℕ) (t : ℝ) := ∑ i ∈ range m, (i:ℝ) * t^(i-1)
private def numerator (m : ℕ) (t : ℝ) :=
  ∑ i ∈ range m, ((m:ℝ)+1-i) * t^i

private theorem geomDeriv (m : ℕ) (t : ℝ) : HasDerivAt (geom m) (gDer m t) t :=
  HasDerivAt.fun_sum (u := range m) (A := fun i t => t^i)
    (A' := fun i => (i:ℝ)*t^(i-1)) (fun i _ => hasDerivAt_pow i t)

private theorem geomOne {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : 0 < t) :
    1 ≤ geom m t := by
  have he := single_le_sum (s := range m) (f := fun i => t^i)
    (fun i _ => (pow_pos ht i).le) (mem_range.mpr hm)
  simpa [geom] using he

private theorem geomBound (m : ℕ) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    (m:ℝ)*t^m ≤ geom m t := by
  have h : (∑ _i ∈ range m, t^m) ≤ geom m t :=
    sum_le_sum fun i hi => pow_le_pow_of_le_one ht.1.le ht.2.le (mem_range.mp hi).le
  simpa using h

private theorem geomDominates (m : ℕ) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    2*t*gDer m t ≤ ((m:ℝ)-1)*geom m t := by
  induction m with
  | zero => simp [geom,gDer]
  | succ m ih =>
    have he : t * ((m:ℝ) * t^(m-1)) = (m:ℝ) * t^m := by
      cases m with
      | zero => simp
      | succ k => rw [Nat.add_sub_cancel, pow_succ]; ring
    have heg : geom (m+1) t = geom m t + t^m := sum_range_succ _ _
    have hed : gDer (m+1) t = gDer m t + m * t^(m-1) := sum_range_succ _ _
    rw [heg, hed, Nat.cast_add, Nat.cast_one]
    nlinarith only [ih, he, geomBound m ht]

private theorem geomRatioDeriv {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    0 < deriv (fun x => x^m / (geom m x)^2) t ∧
      DifferentiableAt ℝ (fun x => x^m / (geom m x)^2) t := by
  have hg : 0 < geom m t := lt_of_lt_of_le zero_lt_one (geomOne hm ht.1)
  have hd := (hasDerivAt_pow m t).fun_div ((geomDeriv m t).fun_pow 2)
    (pow_ne_zero 2 hg.ne')
  refine ⟨?_,hd.differentiableAt⟩
  rw [hd.deriv]
  apply div_pos _ (by positivity)
  have hpos : 0 < m * geom m t - 2*t*gDer m t := by
    linarith only [geomDominates m ht,hg]
  have ht' := ht.1
  have hm' : 0 < t^(m-1) * geom m t * (m*geom m t - 2*t*gDer m t) := by positivity
  rw [← pow_sub_one_mul hm.ne' t]
  norm_num
  nlinarith only [hm']

private theorem numPositive {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : 0 < t) :
    0 < numerator m t := by
  apply sum_pos _ ⟨0,mem_range.mpr hm⟩
  intro i hi
  have hlt : (i:ℝ) < m := by exact_mod_cast mem_range.mp hi
  exact mul_pos (by linarith) (pow_pos ht i)

private theorem numMono (m : ℕ) : MonotoneOn (numerator m) (Ioo 0 1) := by
  intro x hx y _ hxy
  apply sum_le_sum
  intro i hi
  have hlt : (i:ℝ) < m := by exact_mod_cast mem_range.mp hi
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1.le hxy i) (by linarith)

private theorem numIdentity (m : ℕ) (t : ℝ) :
    numerator m t = ((m:ℝ)+1) * geom m t - t * gDer m t := by
  unfold numerator geom gDer
  rw [mul_sum,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  cases i with
  | zero => simp
  | succ i => rw [Nat.add_sub_cancel, pow_succ]; ring

def extraSlope (m : ℕ) (t : ℝ) := (t^m / geom m t ^ 2) * numerator m t

private theorem extraDeriv {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (extra m) (extraSlope m t) t := by
  have hg : 0 < geom m t := lt_of_lt_of_le zero_lt_one (geomOne hm ht.1)
  have hd := (hasDerivAt_pow (m+1) t).fun_div (geomDeriv m t) hg.ne'
  have he : ((↑(m+1) : ℝ) * t^(m+1-1) * geom m t - t^(m+1)*gDer m t) /
      geom m t ^ 2 = extraSlope m t := by
    rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
    unfold extraSlope
    rw [numIdentity]
    ring
  rw [he] at hd
  exact hd

private theorem slopePositive {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    0 < extraSlope m t := by
  have hg : 0 < geom m t := lt_of_lt_of_le zero_lt_one (geomOne hm ht.1)
  exact mul_pos (div_pos (pow_pos ht.1 m) (sq_pos_of_pos hg)) (numPositive hm ht.1)

private theorem slopeMono {m : ℕ} (hm : 0 < m) : MonotoneOn (extraSlope m) (Ioo 0 1) := by
  have hs : StrictMonoOn (fun x => x^m / (geom m x)^2) (Ioo (0:ℝ) 1) :=
    strictMonoOn_of_deriv_pos (convex_Ioo 0 1)
      (fun t ht => (geomRatioDeriv hm ht).2.continuousAt.continuousWithinAt)
      (fun t ht => (geomRatioDeriv hm (interior_subset ht)).1)
  intro x hx y hy hxy
  exact mul_le_mul (hs.monotoneOn hx hy hxy) (numMono m hx hy hxy)
    (numPositive hm hx.1).le (div_nonneg (pow_pos hy.1 m).le (sq_nonneg _))

/-- Strict monotonicity of (tp)'/(1+p'). The proof factors p' into two
positive increasing factors, avoiding second derivatives. -/
theorem trace_ratio_increases {m : ℕ} (hm : 0 < m) :
    StrictMonoOn (fun t => (extra m t + t * extraSlope m t)/(1 + extraSlope m t))
      (Ioo (0:ℝ) 1) := by
  have hp : StrictMonoOn (extra m) (Ioo 0 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo 0 1)
      (fun x hx => (extraDeriv hm hx).continuousAt.continuousWithinAt)
    intro x hx
    rw [(extraDeriv hm (interior_subset hx)).deriv]
    exact slopePositive hm (interior_subset hx)
  intro x hx y hy hxy
  have hsx := slopePositive hm hx
  have hsy := slopePositive hm hy
  have hsm := slopeMono hm hx hy hxy.le
  have hex : extra m x < x := by
    have hg := geomOne hm hx.1
    unfold extra
    rw [div_lt_iff₀ (by linarith : 0 < geom m x), pow_succ]
    nlinarith only [mul_lt_mul_of_pos_right (pow_lt_one₀ hx.1.le hx.2 hm.ne') hx.1,
      mul_le_mul_of_nonneg_left hg hx.1.le]
  apply lt_of_le_of_lt (b := (extra m x + x*extraSlope m y)/(1+extraSlope m y))
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hex.le) (sub_nonneg.mpr hsm)]
  · exact div_lt_div_of_pos_right
      (add_lt_add (hp hx hy hxy) (mul_lt_mul_of_pos_right hxy hsy)) (by positivity)

/-- t R(t) in the linear case, with a = α + γ, b = γ. -/
def traceNumerator (m : ℕ) (a b t : ℝ) : ℝ :=
  a * (t + extra m t) + b * (t * extra m t)

def traceSlope (m : ℕ) (a b t : ℝ) : ℝ :=
  a * (1 + extraSlope m t) + b * (extra m t + t * extraSlope m t)

/-- The quotient K(t)/t from the trace calculation. -/
def traceQuotient (m : ℕ) (a b c t : ℝ) : ℝ :=
  -2*c - traceNumerator m a b t / t^2 +
    2 * ∫ y in t..1, traceNumerator m a b y / y^3

private theorem traceNumeratorDeriv {m : ℕ} (hm : 0 < m) (a b : ℝ)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (traceNumerator m a b) (traceSlope m a b t) t := by
  have h := (((hasDerivAt_id' t).fun_add (extraDeriv hm ht)).const_mul a).fun_add
    (((hasDerivAt_id' t).fun_mul (extraDeriv hm ht)).const_mul b)
  rw [one_mul] at h
  exact h

theorem traceDeriv {m : ℕ} (hm : 0 < m) (a b c : ℝ)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (traceQuotient m a b c) (-traceSlope m a b t / t^2) t := by
  have hc : ContinuousOn (extra m) (Ioc (0:ℝ) 1) := by
    intro y hy
    have hg : 0 < geom m y := lt_of_lt_of_le zero_lt_one (geomOne hm hy.1)
    exact ((hasDerivAt_pow (m+1) y).fun_div (geomDeriv m y)
      hg.ne').continuousAt.continuousWithinAt
  have hL : ContinuousOn (traceNumerator m a b) (Ioc 0 1) :=
    (continuousOn_const.mul (continuousOn_id.add hc)).add
      (continuousOn_const.mul (continuousOn_id.mul hc))
  have hI : ContinuousOn (fun y => traceNumerator m a b y / y^3) (Ioc (0:ℝ) 1) :=
    hL.div (continuousOn_id.pow 3) (fun y hy => pow_ne_zero 3 hy.1.ne')
  have hT := (((traceNumeratorDeriv hm a b ht).fun_div (hasDerivAt_pow 2 t)
    (pow_ne_zero 2 ht.1.ne')).const_sub (-2*c)).fun_add ((tailDeriv hI ht).const_mul 2)
  have he : -((traceSlope m a b t * t^2 -
      traceNumerator m a b t * ((↑(2:ℕ) : ℝ) * t^(2-1))) / (t^2)^2) +
      2 * -(traceNumerator m a b t / t^3) = -traceSlope m a b t / t^2 := by
    have ht0 := ht.1.ne'
    norm_num
    field_simp
    ring
  rw [he] at hT
  exact hT

private theorem traceRoot {m : ℕ} (hm : 0 < m) {a b c x y : ℝ}
    (hx : 0 < x) (hxy : x < y) (hy : y < 1)
    (hfx : traceQuotient m a b c x = 0) (hfy : traceQuotient m a b c y = 0) :
    ∃ t ∈ Ioo x y, a + b * ((extra m t + t * extraSlope m t)/(1 + extraSlope m t)) = 0 := by
  obtain ⟨t,ht,ht0⟩ := interiorRolle
    (G := fun t => -traceSlope m a b t / t^2) (fun _ h => traceDeriv hm a b c h)
    hx hxy hy hfx hfy
  have ht' : t ∈ Ioo (0:ℝ) 1 := ⟨hx.trans ht.1,ht.2.trans hy⟩
  have hs : traceSlope m a b t = 0 := neg_eq_zero.mp
    ((div_eq_zero_iff.mp ht0).resolve_right (pow_ne_zero 2 ht'.1.ne'))
  have hp := slopePositive hm ht'
  refine ⟨t,ht,?_⟩
  unfold traceSlope at hs
  have hd : 1 + extraSlope m t ≠ 0 := by positivity
  field_simp
  linarith only [hs]

/-- The two normalized trace cases. When b=0 the extra moment is not needed. -/
theorem linear_density_obstruction {m : ℕ} (hm : 0 < m) (a b c : ℝ)
    (hab : a ≠ 0 ∨ b ≠ 0) {w : ℝ → ℝ} (hw : ∀ t ∈ Ioo (0:ℝ) 1, 0 < w t)
    (hf : ContinuousOn (fun t => w t * traceQuotient m a b c t) (Ioo 0 1))
    (h0 : NullMoment (fun t => w t * traceQuotient m a b c t))
    (h1 : NullMoment (fun t => t * (w t * traceQuotient m a b c t)))
    (h2 : b ≠ 0 → NullMoment (fun t => t * (t * (w t * traceQuotient m a b c t)))) :
    False := by
  by_cases hb : b = 0
  · obtain ⟨x,y,hx,hxy,hy,hx0,hy0⟩ := two_moment_zeros hf h0 h1
    have he := (mul_eq_zero.mp hx0).resolve_left (hw x ⟨hx,hxy.trans hy⟩).ne'
    have he' := (mul_eq_zero.mp hy0).resolve_left (hw y ⟨hx.trans hxy,hy⟩).ne'
    obtain ⟨t,_,ht⟩ := traceRoot hm hx hxy hy he he'
    exact (hab.resolve_right (not_not.mpr hb)) (by simpa [hb] using ht)
  obtain ⟨x,y,z,hx,hxy,hyz,hz,hx0,hy0,hz0⟩ := three_moment_zeros hf h0 h1 (h2 hb)
  have hy := hx.trans hxy
  have hx' := (mul_eq_zero.mp hx0).resolve_left (hw x ⟨hx,hxy.trans (hyz.trans hz)⟩).ne'
  have hy' := (mul_eq_zero.mp hy0).resolve_left (hw y ⟨hy,hyz.trans hz⟩).ne'
  have hz' := (mul_eq_zero.mp hz0).resolve_left (hw z ⟨hy.trans hyz,hz⟩).ne'
  obtain ⟨r,hr,hr0⟩ := traceRoot hm hx hxy (hyz.trans hz) hx' hy'
  obtain ⟨s,hs,hs0⟩ := traceRoot hm hy hyz hz hy' hz'
  have he := mul_left_cancel₀ hb (add_left_cancel (hr0.trans hs0.symm))
  have hlt := trace_ratio_increases hm
    (show r ∈ Ioo (0:ℝ) 1 from ⟨hx.trans hr.1,hr.2.trans (hyz.trans hz)⟩)
    (show s ∈ Ioo (0:ℝ) 1 from ⟨hy.trans hs.1,hs.2.trans hz⟩) (hr.2.trans hs.1)
  exact hlt.ne he

/-- A pair of real test columns acting on complex coefficients. -/
theorem real_columns_injective {a b c d : ℝ} {u v : ℂ}
    (hdet : a*d - b*c ≠ 0) (h1 : a*u + b*v = 0) (h2 : c*u + d*v = 0) :
    u = 0 ∧ v = 0 := by
  have hd : (a:ℂ)*d - (b:ℂ)*c ≠ 0 := by
    simpa only [Complex.ofReal_sub, Complex.ofReal_mul] using
      (Complex.ofReal_ne_zero.mpr hdet)
  constructor
  · apply (mul_eq_zero.mp (show ((a:ℂ)*d - (b:ℂ)*c)*u = 0 from ?_)).resolve_left hd
    calc
      _ = d * ((a:ℂ)*u + b*v) - b * ((c:ℂ)*u + d*v) := by ring
      _ = 0 := by rw [h1,h2,mul_zero,mul_zero,sub_zero]
  · apply (mul_eq_zero.mp (show ((a:ℂ)*d - (b:ℂ)*c)*v = 0 from ?_)).resolve_left hd
    calc
      _ = a * ((c:ℂ)*u + d*v) - c * ((a:ℂ)*u + b*v) := by ring
      _ = 0 := by rw [h1,h2,mul_zero,mul_zero,sub_zero]

def lowerG (H : ℕ → ℝ) (x : ℕ) : ℝ := (H x - H 1) / (x * ((x:ℝ)+1))

theorem lowerG_dec (H : ℕ → ℝ)
    (hpos : ∀ n : ℕ, 1 ≤ n → 0 < H (n+1) - H n)
    (hdec : ∀ n : ℕ, 1 ≤ n → H (n+2) - H (n+1) < H (n+1) - H n) :
    ∀ x : ℕ, 2 ≤ x → lowerG H (x+1) < lowerG H x := by
  have hgap : ∀ n : ℕ, 2 ≤ n → ((n:ℝ)-1)*(H (n+1) - H n) < H n - H 1 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num; exact hdec 1 le_rfl
    | succ n hn ih =>
      rw [Nat.cast_add, Nat.cast_one]
      have hl := hdec n (by omega)
      have hp : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
      nlinarith only [ih, mul_lt_mul_of_pos_left hl hp]
  intro x hx
  have hx' : (2:ℝ) ≤ x := by exact_mod_cast hx
  have hn := hpos x (by omega)
  have he : (H (x+1) - H 1) * x < (H x - H 1) * ((x:ℝ)+1+1) := by
    nlinarith only [hgap x hx, mul_nonneg (sub_nonneg.mpr hx') hn.le]
  unfold lowerG
  rw [Nat.cast_add, Nat.cast_one]
  have hp : 0 < (x:ℝ) := by linarith
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_lt_mul_of_pos_right he (by positivity : 0 < (x:ℝ)+1)]

def lowerColumn (m : ℕ) (H : ℕ → ℝ) (x k : ℕ) :=
  lowerG H (x+m*k) - lowerG H (x+m*k+1)

/-- For the last two residue tests at q=-1, the first column is positive
and the second column changes sign. This rules out every complex b_m. -/
theorem lower_residue_obstruction {m : ℕ} (hm : 3 ≤ m) (H : ℕ → ℝ)
    (hpos : ∀ n : ℕ, 1 ≤ n → 0 < H (n+1) - H n)
    (hdec : ∀ n : ℕ, 1 ≤ n → H (n+2) - H (n+1) < H (n+1) - H n)
    (hsmall : H m - H (m-1) < 1 / ((m:ℝ) * (m+1)))
    (hs1 : Summable (lowerColumn m H (m-1))) (hs2 : Summable (lowerColumn m H m))
    {u v : ℂ} (hu : u ≠ 0)
    (he1 : ((∑' k, lowerColumn m H (m-1) k : ℝ) : ℂ)*u +
      ((H (m-1) - H m + 1 / ((m:ℝ)*(m+1)) : ℝ) : ℂ)*v = 0)
    (he2 : ((∑' k, lowerColumn m H m k : ℝ) : ℂ)*u +
      ((H m - H (m+1) : ℝ) : ℂ)*v = 0) : False := by
  have hcol : ∀ x : ℕ, 2 ≤ x → ∀ k, 0 < lowerColumn m H x k := by
    intro x hx k
    exact sub_pos.mpr (lowerG_dec H hpos hdec (x + m*k) (by omega))
  have ha := hs1.tsum_pos (fun k => (hcol _ (by omega) k).le) 0 (hcol _ (by omega) 0)
  have hc := hs2.tsum_pos (fun k => (hcol _ (by omega) k).le) 0 (hcol _ (by omega) 0)
  have hb : 0 < H (m-1) - H m + 1 / ((m:ℝ)*(m+1)) := by linarith
  have hd : H m - H (m+1) < 0 := by linarith [hpos m (by omega)]
  exact hu (real_columns_injective
    (sub_neg.mpr ((mul_neg_of_pos_of_neg ha hd).trans (mul_pos hb hc))).ne he1 he2).1

#print axioms positive_average_rigidity
#print axioms below_degree
#print axioms two_moment_zeros
#print axioms three_moment_zeros
#print axioms convolution_ratio_decreases
#print axioms constant_density_obstruction
#print axioms tailCont
#print axioms traceDeriv
#print axioms trace_ratio_increases
#print axioms linear_density_obstruction
#print axioms real_columns_injective
#print axioms lowerG_dec
#print axioms lower_residue_obstruction

end Bouhali
