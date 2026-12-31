import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Meromorphic.IsolatedZeros
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-!
# Median power sums of Poncelet triangles

The sole public theorem is `MedianPowers.median_power_classification`.
The input is an infinite set of actual unordered triples on a circle with a common
median power sum, each with three finite points of contact. No parametrization or
regularity of the family occurs in the hypotheses.

The first part derives the cubic pencil from the conic. The next part proves that
half the exponent is integral by gluing a summand of prescribed modulus. The last
part works with the moments of eight times the normalized squared medians.
-/

noncomputable section
open Filter Set Complex Topology
open scoped ComplexConjugate
namespace MedianPowers
set_option maxHeartbeats 900000

/-! ## Geometry and finite tangency

The actual circle has centre O and radius R. Multiplication by the unit d places the axes. -/

/-- In principal-axis coordinates centred at the outer circle, in units of its radius,
the conic has equation X²/A + Y²/B = 1 relative to m. The signed squared minor
or conjugate semiaxis B is negative for a hyperbola. -/
structure CentralConic where
  m : ℂ
  A : ℝ
  B : ℝ
  major : 0 < A
  minor : B ≠ 0
  axes : B ≤ A

/-- A finite point (X,Y) on the conic relative to m and its tangent through u,v.
There is no restriction on where the contact lies along the line. -/
def Tangent (C : CentralConic) (u v : ℂ) : Prop :=
  ∃ X Y : ℝ, X^2/C.A+Y^2/C.B = 1 ∧
    (u.re-C.m.re)*X/C.A + (u.im-C.m.im)*Y/C.B = 1 ∧
    (v.re-C.m.re)*X/C.A + (v.im-C.m.im)*Y/C.B = 1

private theorem normalized_normal {C : CentralConic} {u v : ℂ} (h : Tangent C u v) :
    ∃ x y : ℝ, C.A*x^2+C.B*y^2 = 1 ∧
      (u.re-C.m.re)*x + (u.im-C.m.im)*y = 1 ∧
      (v.re-C.m.re)*x + (v.im-C.m.im)*y = 1 := by
  obtain ⟨X,Y,h₀,h₁,h₂⟩ := h
  have na := C.major.ne'
  have nb := C.minor
  refine ⟨X/C.A,Y/C.B,?_,?_,?_⟩
  · rw [← h₀]
    field_simp
  · rw [← h₁]; ring
  · rw [← h₂]; ring

/-- A median is the distance to the midpoint of the opposite side. -/
def median (z u v : ℂ) : ℝ := ‖z - (u+v)/2‖

def J (p : ℝ) (z u v : ℂ) : ℝ :=
  median z u v ^ p + median u v z ^ p + median v z u ^ p

/-- The unit vector e specifies the principal-axis direction in the physical plane.
Coordinates z,u,v are in units of the outer radius with origin at O. -/
def vertices (O e : ℂ) (R : ℝ) (z u v : ℂ) : Set ℂ :=
  {O + R*e*z,O + R*e*u,O + R*e*v}

def Member (C : CentralConic) (z u v : ℂ) : Prop :=
  ‖z‖ = 1 ∧ ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ z ≠ u ∧ u ≠ v ∧ v ≠ z ∧
  Tangent C u v ∧ Tangent C v z ∧ Tangent C z u

/-- Infinite collection of distinct unordered triples of points on one outer circle,
having three finite tangent lines to C and common median power sum L. -/
def Invariant (C : CentralConic) (O e : ℂ) (R p L : ℝ) : Prop :=
  {T : Set ℂ | ∃ z u v, Member C z u v ∧ vertices O e R z u v = T ∧
    J p (O+R*e*z) (O+R*e*u) (O+R*e*v) = L}.Infinite

private def ss (C : CentralConic) := 2*C.m
private def qq (C : CentralConic) := C.m^2 - ((C.A:ℂ)-C.B)
private def tt (C : CentralConic) := 2*C.m*conj C.m - 2*((C.A:ℂ)+C.B)
private def axisEq (C : CentralConic) :=
  1+conj (qq C)*qq C-conj (ss C)*ss C+tt C = 0

private theorem uc {u : ℂ} (hu : ‖u‖ = 1) : u * conj u = 1 := by
  rw [Complex.mul_conj,normSq_eq_norm_sq,hu]; norm_num

private theorem unz {u : ℂ} (hu : ‖u‖ = 1) : u ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [hu]; norm_num)

private def dual (C : CentralConic) (d p : ℂ) :=
  d^2 - ss C*d - conj (ss C)*(p*d) + qq C + tt C*p + conj (qq C)*p^2

private theorem tangent_dual {C : CentralConic} {u v : ℂ} (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) (hn : u ≠ v) (h : Tangent C u v) : dual C (u+v) (u*v) = 0 := by
  obtain ⟨x,y,hc,h₁,h₂⟩ := normalized_normal h
  let m : ℂ := x - y*I
  let n : ℂ := x + y*I
  let l := 2 + m*C.m + n*conj C.m
  have ev (z : ℂ) (hz : (z.re-C.m.re)*x + (z.im-C.m.im)*y = 1) :
      m*z+n*conj z = l := by
    apply Complex.ext <;> simp [m,n,l] <;> linarith
  have eq (z : ℂ) (hz : ‖z‖ = 1) (e : m*z+n*conj z = l) :
      m*z^2+n = l*z := by linear_combination z*e - n*uc hz
  have ea := eq u hu (ev u h₁)
  have eb := eq v hv (ev v h₂)
  have em : m*(u+v) = l := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hn)
    linear_combination ea - eb
  have en : m*(u*v) = n := by linear_combination u*em - ea
  have nm : m ≠ 0 := by
    intro he
    have ne : n = 0 := by rw [← en,he,zero_mul]
    simp [l,he,ne] at em
  have hq : m*((u+v)-C.m-u*v*conj C.m) = 2 := by
    unfold l at em
    linear_combination em - conj C.m*en
  have hq' : m*(1+u*v) = m+n := by linear_combination en
  have eqn : ((C.A:ℂ)-C.B)*(m+n)^2+4*C.B*m*n = 4 := by
    have hxy : ((C.A:ℂ)*x^2+C.B*(y:ℂ)^2) = 1 := by exact_mod_cast hc
    have hn' : m*n = (x:ℂ)^2+(y:ℂ)^2 := by
      unfold m n; linear_combination -(y:ℂ)^2 * I_sq
    have hmn : m+n = 2*x := by unfold m n; ring
    rw [hmn,mul_assoc (4*(C.B:ℂ)) m n,hn']
    linear_combination 4*hxy
  have hf : dual C (u+v) (u*v) =
      ((u+v)-C.m-u*v*conj C.m)^2 - ((C.A:ℂ)-C.B)*(1+u*v)^2-4*C.B*(u*v) := by
    simp only [dual,ss,qq,tt,map_mul,map_sub,map_pow,map_ofNat,conj_ofReal]
    ring
  rw [hf]
  apply mul_left_cancel₀ (pow_ne_zero 2 nm)
  rw [mul_zero]
  linear_combination (m*((u+v)-C.m-u*v*conj C.m)+2)*hq -
    ((C.A:ℂ)-C.B)*(m*(1+u*v)+(m+n))*hq' - 4*C.B*m*en - eqn

private structure Fit (s q z u v : ℂ) : Prop where
  hz : ‖z‖ = 1
  hu : ‖u‖ = 1
  hv : ‖v‖ = 1
  sum : z+u+v = s + conj q*(z*u*v)
  pair : u*v+v*z+z*u = q + conj s*(z*u*v)

private theorem Fit.swap {s q z u v : ℂ} (h : Fit s q z u v) : Fit s q u z v :=
  ⟨h.hu,h.hz,h.hv,by linear_combination h.sum,by linear_combination h.pair⟩

private theorem member_fit {C : CentralConic} {z u v : ℂ} (h : Member C z u v) :
    Fit (ss C) (qq C) z u v ∧ axisEq C := by
  obtain ⟨hz,hu,hv,hzu,huv,hvz,h₁,h₂,h₃⟩ := h
  let A := z+u+v-ss C-conj (qq C)*(z*u*v)
  let B := 1+conj (qq C)*(u*v+v*z+z*u)-conj (ss C)*(z+u+v)+tt C
  let D := qq C-(u*v+v*z+z*u)+conj (ss C)*(z*u*v)
  have he : A*(u+v)+B*(u*v)+D = 0 := by
    unfold A B D; have ht := tangent_dual hu hv huv h₁; unfold dual at ht
    linear_combination ht
  have hf : A*(v+z)+B*(v*z)+D = 0 := by
    unfold A B D; have ht := tangent_dual hv hz hvz h₂; unfold dual at ht
    linear_combination ht
  have hg : A*(z+u)+B*(z*u)+D = 0 := by
    unfold A B D; have ht := tangent_dual hz hu hzu h₃; unfold dual at ht
    linear_combination ht
  have hv' : A+B*v = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hzu); linear_combination hf - he
  have hz' : A+B*z = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr huv); linear_combination hg - hf
  have eb : B = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hvz); linear_combination hv' - hz'
  have ea : A = 0 := by simpa [eb] using hv'
  have ed : D = 0 := by simpa [ea,eb] using he
  unfold A at ea
  unfold D at ed
  have e₁ : z+u+v = ss C + conj (qq C)*(z*u*v) := by linear_combination ea
  have e₂ : u*v+v*z+z*u = qq C + conj (ss C)*(z*u*v) := by linear_combination -ed
  refine ⟨⟨hz,hu,hv,e₁,e₂⟩,?_⟩
  unfold B at eb; unfold axisEq
  rw [e₁,e₂] at eb
  linear_combination eb

private theorem axis_ne {C : CentralConic} (ha : axisEq C)
    (hn : ¬ (C.m = 0 ∧ C.A = 1/4 ∧ C.B = 1/4)) :
    ss C ≠ 0 ∨ qq C ≠ 0 := by
  by_contra! e
  obtain ⟨hs,hq⟩ := e
  have hm : C.m = 0 := by simpa [ss] using hs
  apply hn
  unfold axisEq at ha
  rw [hs,hq] at ha
  simp [tt,hm] at ha
  simp [qq,hm] at hq
  have hsum := congrArg Complex.re ha
  have hd := congrArg Complex.re hq
  simp at hsum hd
  exact ⟨hm,by linarith,by linarith⟩

private def nn (s q z : ℂ) := z^2-s*z+q
private def dd (s q z : ℂ) := 1-conj s*z+conj q*z^2

private theorem nn_ne {C : CentralConic} (ha : axisEq C) {z : ℂ} (hz : ‖z‖ = 1) :
    nn (ss C) (qq C) z ≠ 0 := by
  intro hn
  have hq : qq C = (ss C-z)*z := by unfold nn at hn; linear_combination hn
  have e : conj (qq C)*qq C = (conj (ss C)-conj z)*(ss C-z) := by
    rw [hq,map_mul,map_sub]
    linear_combination (conj (ss C)-conj z)*(ss C-z)*uc hz
  unfold axisEq at ha
  rw [e] at ha
  simp only [tt,ss,map_mul,map_ofNat] at ha
  have h₁ : (z-C.m)*(conj z-conj C.m) = C.A + (C.B:ℂ) := by
    linear_combination ha/2 + (uc hz)/2
  have h₂ : (z-C.m)^2 = C.A - (C.B:ℂ) := by
    unfold nn ss qq at hn; linear_combination hn
  have h₃ := congrArg (starRingEnd ℂ) h₂
  simp only [map_pow,map_sub,conj_ofReal] at h₃
  have hr := congrArg (fun w : ℂ ↦ w^2) h₁
  rw [mul_pow,h₂,h₃] at hr
  have hbad : (4:ℂ)*C.A*C.B = 0 := by linear_combination -hr
  exact (mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr C.major.ne'))
    (ofReal_ne_zero.mpr C.minor)) hbad

private theorem dd_ne {s q z : ℂ} (hz : ‖z‖ = 1) (hn : nn s q z ≠ 0) :
    dd s q z ≠ 0 := by
  have he : conj (dd s q z)*z^2 = nn s q z := by
    simp only [dd,nn,map_add,map_sub,map_mul,map_pow,map_one,starRingEnd_self_apply]
    linear_combination (q*(z*conj z+1)-s*z)*uc hz
  intro e
  apply hn
  rw [← he,e,map_zero,zero_mul]

private def bb (s q z : ℂ) := nn s q z / dd s q z
private def aa (s q z : ℂ) := s + conj q * (z * bb s q z) - z

private theorem Fit.fiber {s q z u v : ℂ} (h : Fit s q z u v) (hn : nn s q z ≠ 0) :
    bb s q z = u*v ∧ aa s q z = u+v := by
  have hb : bb s q z = u*v := by
    apply (div_eq_iff (dd_ne h.hz hn)).2
    unfold nn dd
    linear_combination z*h.sum - h.pair
  refine ⟨hb,?_⟩
  unfold aa
  rw [hb]
  linear_combination -h.sum

/-! ## A rational parameter at a marked vertex

With z marked, aa and bb are the sum and product of the other vertices. The three
squared double medians have the form ff, gg + r, gg - r, where r² = delta. -/

private def Y (z u v : ℂ) := ‖2*z-u-v‖^2
private def total (β : ℝ) (z u v : ℂ) :=
  Y z u v ^ β + Y u v z ^ β + Y v z u ^ β

private theorem total_swap (β : ℝ) (z u v : ℂ) : total β u z v = total β z u v := by
  have hy (i j k : ℂ) : Y i j k = Y i k j := by unfold Y; rw [sub_right_comm]
  unfold total
  rw [hy u z v,hy z v u,hy v u z,add_comm (Y u v z ^ β)]

private theorem Y_pos {z u v : ℂ} (hz : ‖z‖ = 1) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hn : ¬(z = u ∧ z = v)) : 0 < Y z u v := by
  have h : 2*z-u-v ≠ 0 := by
    intro e
    apply hn
    have ht : u+v = 2*z := by linear_combination -e
    have hp := parallelogram_law_with_norm ℝ u v
    rw [ht,norm_mul,hz,hu,hv] at hp
    norm_num at hp
    constructor
    · linear_combination e/2-hp/2
    · linear_combination e/2+hp/2
  exact sq_pos_of_pos (norm_pos_iff.mpr h)

private theorem Y_as {z u v : ℂ} (hz : ‖z‖ = 1) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    (Y z u v : ℂ) = (2*z-u-v)*(2/z-1/u-1/v) := by
  have hi {w : ℂ} (hw : ‖w‖ = 1) : conj w = w⁻¹ :=
    eq_inv_of_mul_eq_one_right (uc hw)
  unfold Y
  rw [← normSq_eq_norm_sq,← Complex.mul_conj,map_sub,map_sub,map_mul,map_ofNat,
    hi hz,hi hu,hi hv]
  ring

private def ff (s q z : ℂ) := (2*z-aa s q z)*(2/z-aa s q z / bb s q z)
private def gg (s q z : ℂ) :=
  9+(z+aa s q z)*(1/z+aa s q z/bb s q z)-
    3/2*aa s q z*(1/z+aa s q z/bb s q z+(z+aa s q z)/bb s q z)
private def kk (s q z : ℂ) := 3/2*(z / bb s q z - 1/z)
private def discr (s q z : ℂ) := aa s q z ^ 2 - 4*bb s q z
private def delta (s q z : ℂ) := kk s q z ^ 2 * discr s q z

private theorem Fit.values {s q z u v : ℂ} (h : Fit s q z u v) (hn : nn s q z ≠ 0) :
    ff s q z = (Y z u v : ℂ) ∧
    gg s q z + kk s q z * (u-v) = (Y u v z : ℂ) ∧
    gg s q z - kk s q z * (u-v) = (Y v z u : ℂ) ∧
    discr s q z = (u-v)^2 := by
  obtain ⟨hb,ha⟩ := h.fiber hn
  have nz := unz h.hz
  have nu := unz h.hu
  have nv := unz h.hv
  simp only [ff,gg,kk,discr,hb,ha,Y_as h.hz h.hu h.hv,Y_as h.hu h.hv h.hz,
    Y_as h.hv h.hz h.hu]
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp <;> ring

private theorem fiber_an {s q z : ℂ} (hd : dd s q z ≠ 0) (hn : nn s q z ≠ 0)
    (hz : z ≠ 0) :
    AnalyticAt ℂ (ff s q) z ∧ AnalyticAt ℂ (gg s q) z ∧
      AnalyticAt ℂ (kk s q) z ∧ AnalyticAt ℂ (discr s q) z := by
  have hb : AnalyticAt ℂ (bb s q) z := by unfold bb nn dd; fun_prop (disch := exact hd)
  have nb : bb s q z ≠ 0 := div_ne_zero hn hd
  have ha : AnalyticAt ℂ (aa s q) z := by unfold aa; fun_prop
  unfold ff gg kk discr
  refine ⟨?_,?_,?_,?_⟩ <;> fun_prop (disch := assumption)

private theorem fiber_mero (s q : ℂ) :
    Meromorphic (ff s q) ∧ Meromorphic (gg s q) ∧ Meromorphic (delta s q) := by
  have hb : Meromorphic (bb s q) := by unfold bb nn dd; intro x; fun_prop
  have ha : Meromorphic (aa s q) := by unfold aa; intro x; fun_prop
  unfold ff gg delta discr kk
  refine ⟨?_,?_,?_⟩ <;> intro x <;> fun_prop

-- At s ≠ 0 the pole is zero, with a cancellation when q = 0.
-- At s = 0 choose a root of z² = -q, where the other two vertices have product zero.
private theorem pole {C : CentralConic} (ha : axisEq C)
    (hne : ss C ≠ 0 ∨ qq C ≠ 0) :
    ∃ p : ℂ, ∃ B : ℂ → ℂ, AnalyticAt ℂ B p ∧ B p ≠ 0 ∧
      ∀ᶠ z in 𝓝[≠] p, (z-p)*ff (ss C) (qq C) z = B z := by
  let s := ss C
  let q := qq C
  have an : ∀ z, AnalyticAt ℂ (nn s q) z := by intro z; unfold nn; fun_prop
  have ad : ∀ z, AnalyticAt ℂ (dd s q) z := by intro z; unfold dd; fun_prop
  have ab {z} (h : dd s q z ≠ 0) : AnalyticAt ℂ (bb s q) z := (an z).div (ad z) h
  have aa' {z} (h : dd s q z ≠ 0) : AnalyticAt ℂ (aa s q) z := by
    have := ab h; unfold aa; fun_prop
  by_cases hs : s = 0
  · have nq : q ≠ 0 := hne.resolve_left (not_not.mpr hs)
    obtain ⟨p,hp⟩ := IsAlgClosed.exists_pow_nat_eq (-q) (show 0 < 2 by norm_num)
    have np : p ≠ 0 := by intro e; rw [e] at hp; simp [nq] at hp
    have hnp : nn s q p = 0 := by simp [nn,hs,hp]
    have nd : dd s q p ≠ 0 := by
      intro e
      have ne : ‖q‖ ≠ 1 := by
        intro h
        have u : ‖p‖^2 = 1 := by rw [← norm_pow,hp,norm_neg,h]
        exact nn_ne ha (show ‖p‖ = 1 by nlinarith [norm_nonneg p]) hnp
      have h : q * conj q = 1 := by
        unfold dd at e
        rw [hp,hs,map_zero] at e
        linear_combination -e
      rw [Complex.mul_conj,← Complex.ofReal_one] at h
      have he := Complex.ofReal_injective h
      rw [normSq_eq_norm_sq] at he
      exact ne (by nlinarith [norm_nonneg q])
    have aa0 : aa s q p = -p := by unfold aa bb; rw [hnp,hs]; ring
    have h2 : p+p ≠ 0 := by rw [← two_mul]; exact mul_ne_zero (by norm_num) np
    have ah := aa' nd
    refine ⟨p,fun z ↦ (2*z-aa s q z)*(2*(z-p)/z-aa s q z*dd s q z/(z+p)),?_,?_,?_⟩
    · fun_prop (disch := assumption)
    · have h3 : 2*p - -p ≠ 0 := by
        rw [show 2*p - -p = 3*p by ring]
        exact mul_ne_zero (by norm_num) np
      simp only [aa0,sub_self,mul_zero,zero_div,zero_sub]
      exact mul_ne_zero h3 (neg_ne_zero.mpr (div_ne_zero (mul_ne_zero (neg_ne_zero.mpr np) nd) h2))
    · have hp' := (show ContinuousAt (fun z : ℂ ↦ z+p) p by fun_prop).eventually_ne h2
      filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds hp',
        eventually_nhdsWithin_of_eventually_nhds ((ad p).continuousAt.eventually_ne nd),
        eventually_nhdsWithin_of_eventually_nhds (continuousAt_id.eventually_ne np)] with z hz' h₂ h₃ h₄
      have hz : z-p ≠ 0 := sub_ne_zero.mpr hz'
      have he : bb s q z = (z-p)*(z+p)/dd s q z := by
        unfold bb nn; rw [hs]; congr 1; linear_combination hp
      change (z-p)*ff s q z = _
      unfold ff; rw [he]
      change z+p ≠ 0 at h₂
      change z ≠ 0 at h₄
      field_simp
  · have nd : dd s q 0 ≠ 0 := by simp [dd]
    have ah := aa' nd
    have az : aa s q 0 = s := by simp [aa]
    by_cases hq : q = 0
    · refine ⟨0,fun z ↦ (3*z-s)*(3-conj s*z),by fun_prop,?_,?_⟩
      · simp [hs]
      · have ns : (0:ℂ)-s ≠ 0 := by simpa using hs
        have h' := (show ContinuousAt (fun z : ℂ ↦ z-s) 0 by fun_prop).eventually_ne ns
        filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds h',
          eventually_nhdsWithin_of_eventually_nhds ((ad 0).continuousAt.eventually_ne nd)]
          with z nz h₂ h₃
        change z ≠ 0 at nz
        change z-s ≠ 0 at h₂
        have hbb : bb s q z = z*(z-s)/dd s q z := by
          unfold bb nn; rw [hq]; ring
        have haa : aa s q z = s-z := by simp [aa,hq]
        change (z-0)*ff s q z = _
        unfold ff; rw [haa,hbb]
        field_simp
        unfold dd; rw [hq,map_zero]; ring
    · have nb : bb s q 0 ≠ 0 := div_ne_zero (by simpa [nn] using hq) nd
      have hb := ab nd
      refine ⟨0,fun z ↦ (2*z-aa s q z)*(2-z*aa s q z/bb s q z),?_,?_,?_⟩
      · fun_prop (disch := assumption)
      · simp [az,hs]
      · filter_upwards [self_mem_nhdsWithin] with z hz
        change z ≠ 0 at hz
        change (z-0)*ff s q z = _
        unfold ff; rw [sub_zero]
        rw [mul_left_comm, mul_sub, mul_div_cancel₀ _ hz, ← mul_div_assoc]

/-! ## Comparison of analytic germs

A weight has the prescribed modulus locally. Two weights for the same datum
differ by a constant phase, by the maximum modulus principle. -/

private abbrev Fn := ℂ → ℂ

private theorem local_global {D : Set ℂ} (hd : IsPreconnected D) (P : ℂ → Prop)
    (h : ∀ z ∈ D, ∀ᶠ y in 𝓝 z, P z ↔ P y) {x y : ℂ} (hx : x ∈ D) (hy : y ∈ D) :
    P x ↔ P y :=
  hd.induction₂ (fun a b ↦ P a ↔ P b)
    (fun z hz ↦ eventually_nhdsWithin_of_eventually_nhds (h z hz))
    (fun _ _ _ _ _ _ hab hbc ↦ hab.trans hbc) (fun _ _ _ _ h' ↦ h'.symm) hx hy

private theorem punctured_local {P : ℂ → Prop} {z : ℂ} (h : ∀ᶠ w in 𝓝[≠] z, P w) :
    ∀ᶠ w in 𝓝[≠] z, ∀ᶠ y in 𝓝 w, P y := by
  rw [eventually_nhdsWithin_iff] at *
  filter_upwards [eventually_eventually_nhds.mpr h] with w hw hne
  exact (hw.and (isOpen_ne_fun continuous_id continuous_const |>.eventually_mem
    (show w ≠ z from hne))).mono (fun y hy ↦ hy.1 hy.2)

private theorem mero_ne {f : Fn} (hf : Meromorphic f) {x : ℂ}
    (ha : AnalyticAt ℂ f x) (hne : f x ≠ 0) (z : ℂ) :
    ∀ᶠ y in 𝓝[≠] z, f y ≠ 0 := by
  let P := fun t ↦ ∀ᶠ y in 𝓝[≠] t, f y ≠ 0
  have hh : ∀ t ∈ (univ : Set ℂ), ∀ᶠ w in 𝓝 t, P t ↔ P w := by
    intro t _
    rcases (hf t).eventually_eq_zero_or_eventually_ne_zero with h | h
    · have hn : ¬P t := fun k ↦ (k.and h).exists.elim fun _ he ↦ he.1 he.2
      filter_upwards [eventually_nhdsWithin_iff.mp (punctured_local h)] with w hw
      by_cases he : w = t
      · rw [he]
      · exact iff_of_false hn fun k ↦
          (k.and (eventually_nhdsWithin_of_eventually_nhds (hw he))).exists.elim fun _ u ↦ u.1 u.2
    · filter_upwards [eventually_nhdsWithin_iff.mp (punctured_local h)] with w hw
      by_cases he : w = t
      · rw [he]
      · exact iff_of_true h (eventually_nhdsWithin_of_eventually_nhds (hw he))
  exact (local_global isPreconnected_univ P hh (mem_univ x) (mem_univ z)).mp
    (eventually_nhdsWithin_of_eventually_nhds (ha.continuousAt.eventually_ne hne))

private theorem connected_good {D : Set ℂ} (h : ∀ z, ∀ᶠ y in 𝓝[≠] z, y ∈ D) :
    IsOpen D ∧ IsPreconnected D := by
  have hc : D ∈ codiscrete ℂ := by
    rw [codiscrete, mem_codiscreteWithin_iff_forall_mem_nhdsNE]
    intro x _
    simpa using h x
  obtain ⟨ho,hd⟩ := mem_codiscrete'.mp hc
  have ht := (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete hd
  exact ⟨ho, by simpa using (ht.isConnected_compl_of_one_lt_rank (by simp)).2⟩

private theorem sqrt_local {f : Fn} {x : ℂ} (ha : AnalyticAt ℂ f x) {v : ℂ}
    (hv : v^2 = f x) (hn : f x ≠ 0) :
    ∃ r : Fn, AnalyticAt ℂ r x ∧ r x = v ∧ ∀ᶠ z in 𝓝 x, r z ^ 2 = f z := by
  let t : Fn := fun y ↦ f y / f x
  have ht : AnalyticAt ℂ t x := ha.div analyticAt_const hn
  have ht1 : t x = 1 := div_self hn
  refine ⟨fun z ↦ v * (t z ^ ((1/2 : ℂ))), analyticAt_const.mul
    (ht.cpow analyticAt_const (by rw [ht1]; simp)), by simp [ht1], ?_⟩
  filter_upwards with z
  rw [mul_pow, hv, ← Complex.cpow_mul_nat]
  norm_num [t]
  field_simp

private structure Weight (β : ℝ) (f u : Fn) (x : ℂ) : Prop where
  an : AnalyticAt ℂ u x
  nz : u x ≠ 0
  mag : ∀ᶠ z in 𝓝 x, ‖u z‖ = ‖f z‖ ^ β

private theorem Weight.near {β : ℝ} {f u : Fn} {x : ℂ} (h : Weight β f u x) :
    ∀ᶠ y in 𝓝 x, Weight β f u y := by
  filter_upwards [h.an.eventually_analyticAt, h.an.continuousAt.eventually_ne h.nz,
    eventually_eventually_nhds.mpr h.mag] with y hy hn he using ⟨hy,hn,he⟩

private theorem Weight.rotate {β : ℝ} {f u : Fn} {x a : ℂ} (h : Weight β f u x) (ha : ‖a‖ = 1) :
    Weight β f (fun y ↦ a * u y) x := by
  refine ⟨analyticAt_const.mul h.an, mul_ne_zero (norm_ne_zero_iff.mp (by simp [ha])) h.nz, ?_⟩
  filter_upwards [h.mag] with z hz
  rw [norm_mul, ha, one_mul, hz]

private theorem Weight.phase {β : ℝ} {f g u v : Fn} {x : ℂ}
    (hu : Weight β f u x) (hv : Weight β g v x) (he : f =ᶠ[𝓝 x] g) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ ∀ᶠ z in 𝓝 x, u z = a * v z := by
  have hq : AnalyticAt ℂ (fun z ↦ u z / v z) x := hu.an.div hv.an hv.nz
  have hm : ∀ᶠ z in 𝓝 x, ‖u z / v z‖ = 1 := by
    filter_upwards [hu.mag,hv.mag,he,hv.an.continuousAt.eventually_ne hv.nz] with z h k e n
    rw [norm_div, show ‖u z‖ = ‖v z‖ by rw [h,k,e], div_self (norm_ne_zero_iff.mpr n)]
  have hk := Complex.eventually_eq_of_isLocalMax_norm
    (hq.eventually_analyticAt.mono fun _ h ↦ h.differentiableAt)
    (by filter_upwards [hm] with z hz using (hz.trans hm.self_of_nhds.symm).le)
  refine ⟨_, hm.self_of_nhds, ?_⟩
  filter_upwards [hk,hv.an.continuousAt.eventually_ne hv.nz] with z hz hn using
    (div_eq_iff hn).mp hz

private theorem weight_local {f : Fn} {x : ℂ} (ha : AnalyticAt ℂ f x) (hn : f x ≠ 0)
    (β : ℝ) : ∃ u, Weight β f u x := by
  let a : ℂ := (‖f x‖ : ℂ) / f x
  have hn' := norm_pos_iff.mpr hn
  have ha1 : ‖a‖ = 1 := by
    simp [a, div_self hn'.ne']
  have he : a * f x = (‖f x‖ : ℂ) := div_mul_cancel₀ _ hn
  refine ⟨fun z ↦ (a * f z) ^ (β : ℂ),
    (analyticAt_const.mul ha).cpow analyticAt_const (by
      change a * f x ∈ slitPlane
      rw [he]; exact Or.inl hn'), ?_, ?_⟩
  · apply norm_ne_zero_iff.mp
    rw [norm_cpow_real, norm_mul, ha1, one_mul]
    exact (Real.rpow_pos_of_pos hn' β).ne'
  · filter_upwards with z
    rw [norm_cpow_real, norm_mul, ha1, one_mul]

private structure Chart (β : ℝ) (f g d : Fn) (x : ℂ) (r u v w : Fn) : Prop where
  ar : AnalyticAt ℂ r x
  rr : ∀ᶠ z in 𝓝 x, r z ^ 2 = d z
  h1 : Weight β f u x
  h2 : Weight β (fun z ↦ g z + r z) v x
  h3 : Weight β (fun z ↦ g z - r z) w x

private theorem Chart.near {β : ℝ} {f g d r u v w : Fn} {x : ℂ}
    (h : Chart β f g d x r u v w) : ∀ᶠ y in 𝓝 x, Chart β f g d y r u v w := by
  filter_upwards [h.ar.eventually_analyticAt, eventually_eventually_nhds.mpr h.rr,
    h.h1.near,h.h2.near,h.h3.near] with y ha hb hc hd he using ⟨ha,hb,hc,hd,he⟩

private def Can (β : ℝ) (f g d : Fn) (K x t : ℂ) :=
  ∃ r u v w, Chart β f g d x r u v w ∧ u x = t ∧
    ∀ᶠ z in 𝓝 x, u z + v z + w z = K

private theorem Chart.express {β : ℝ} {f g d r u v w : Fn} {x K t : ℂ}
    (h : Chart β f g d x r u v w) (hc : Can β f g d K x t) :
    ∃ a b c : ℂ, ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ ‖c‖ = 1 ∧ a * u x = t ∧
      ∀ᶠ z in 𝓝 x, a * u z + b * v z + c * w z = K := by
  obtain ⟨r',u',v',w',h',ht,hh⟩ := hc
  obtain ⟨a,ha,eu⟩ := h'.h1.phase h.h1 .rfl
  have hr : ∀ᶠ z in 𝓝 x, r' z = r z ∨ r' z = -r z := by
    filter_upwards [h'.rr,h.rr] with z h₁ h₂ using
      eq_or_eq_neg_of_sq_eq_sq _ _ (h₁.trans h₂.symm)
  rcases frequently_or_distrib.mp (eventually_nhdsWithin_of_eventually_nhds
      (s := {x}ᶜ) hr).frequently with hr | hr
  · have he := (h'.ar.frequently_eq_iff_eventually_eq h.ar).mp hr
    obtain ⟨b,hb,ev⟩ := h'.h2.phase h.h2 (he.mono fun z e ↦ by simp [e])
    obtain ⟨c,hc,ew⟩ := h'.h3.phase h.h3 (he.mono fun z e ↦ by simp [e])
    refine ⟨a,b,c,ha,hb,hc,eu.self_of_nhds.symm.trans ht,?_⟩
    filter_upwards [eu,ev,ew,hh] with z e₁ e₂ e₃ e
    rw [← e₁,← e₂,← e₃, e]
  · have he := (h'.ar.frequently_eq_iff_eventually_eq h.ar.fun_neg).mp hr
    obtain ⟨b,hb,ew⟩ := h'.h3.phase h.h2 (he.mono fun z e ↦ by simp [e])
    obtain ⟨c,hc,ev⟩ := h'.h2.phase h.h3 (he.mono fun z e ↦ by simp [e,sub_eq_add_neg])
    refine ⟨a,b,c,ha,hb,hc,eu.self_of_nhds.symm.trans ht,?_⟩
    filter_upwards [eu,ev,ew,hh] with z e₁ e₂ e₃ e
    rw [← e₁,← e₂,← e₃,add_right_comm,e]

/-! ## Propagation and integrality

On each small disk the possible first summands are transported by a nonzero
scalar. Uniqueness at one point thus gives a holomorphic function on the regular set. -/

private theorem carry {β : ℝ} {f g d r u v w : Fn} {x y K t : ℂ} {D : Set ℂ}
    (ho : IsOpen D) (hc : IsPreconnected D)
    (hh : ∀ a ∈ D, Chart β f g d a r u v w)
    (hx : x ∈ D) (hy : y ∈ D) (hs : Can β f g d K x t) :
    Can β f g d K y (t / u x * u y) := by
  obtain ⟨a,b,c,ha,hb,hc',he,hk⟩ := (hh x hx).express hs
  have hm : AnalyticOnNhd ℂ (fun z ↦ a * u z + b * v z + c * w z) D := by
    intro z hz
    have h := hh z hz
    exact ((analyticAt_const.mul h.h1.an).add (analyticAt_const.mul h.h2.an)).add
      (analyticAt_const.mul h.h3.an)
  have heq := hm.eqOn_of_preconnected_of_eventuallyEq (g := fun _ ↦ K)
    (fun _ _ ↦ analyticAt_const) hc hx hk
  have h := hh y hy
  refine ⟨r,fun z ↦ a * u z,fun z ↦ b * v z,fun z ↦ c * w z,
    ⟨h.ar,h.rr,h.h1.rotate ha,h.h2.rotate hb,h.h3.rotate hc'⟩, ?_, ?_⟩
  · rw [← he,mul_div_cancel_right₀ _ (hh x hx).h1.nz]
  · exact (ho.eventually_mem hy).mono fun _ h' ↦ heq h'

private theorem can_unique {β : ℝ} {f g d : Fn} {K : ℂ} {D : Set ℂ}
    (hd : IsPreconnected D) (hh : ∀ x ∈ D, ∃ r u v w, Chart β f g d x r u v w)
    {x : ℂ} (hx : x ∈ D) (hu : ∃! t, Can β f g d K x t) :
    ∀ y ∈ D, ∃! t, Can β f g d K y t := by
  let P := fun y ↦ ∃! t, Can β f g d K y t
  have hl : ∀ a ∈ D, ∀ᶠ b in 𝓝 a, P a ↔ P b := by
    intro a ha
    obtain ⟨r,u,v,w,h⟩ := hh a ha
    obtain ⟨ε,hε,hb⟩ := Metric.eventually_nhds_iff.mp h.near
    let B := Metric.ball a ε
    have ht : ∀ z ∈ B, Chart β f g d z r u v w := fun _ hz ↦ hb hz
    have step : ∀ i ∈ B, ∀ j ∈ B, P i → P j := by
      rintro i hi j hj ⟨t,hc,huni⟩
      have tr : ∀ {x y t}, x ∈ B → y ∈ B → Can β f g d K x t →
          Can β f g d K y (t / u x * u y) :=
        fun i' j' c' ↦ carry Metric.isOpen_ball (convex_ball a ε).isPreconnected ht i' j' c'
      refine ⟨_,tr hi hj hc,fun y hy ↦ ?_⟩
      rw [← huni _ (tr hj hi hy),mul_div_cancel_right₀ _ (ht i hi).h1.nz,
        div_mul_cancel₀ _ (ht j hj).h1.nz]
    have ha' : a ∈ B := Metric.mem_ball_self hε
    filter_upwards [Metric.ball_mem_nhds a hε] with b hb' using
      ⟨step a ha' b hb', step b hb' a ha'⟩
  exact fun y hy ↦ (local_global hd P hl hx hy).mp hu

private theorem can_patch {β : ℝ} {f g d : Fn} {K : ℂ} {D : Set ℂ}
    (ho : IsOpen D) (hu : ∀ y ∈ D, ∃! t, Can β f g d K y t) :
    ∃ A : Fn, ∀ y ∈ D, Weight β f A y := by
  classical
  let A : Fn := fun y ↦ if hy : y ∈ D then (hu y hy).exists.choose else 0
  refine ⟨A,fun y hy ↦ ?_⟩
  obtain ⟨t,⟨r,u,v,w,h,_,hk⟩,_⟩ := hu y hy
  have he : u =ᶠ[𝓝 y] A := by
    filter_upwards [ho.eventually_mem hy,h.near,eventually_eventually_nhds.mpr hk] with z hz h' k
    exact (hu z hz).unique ⟨r,u,v,w,h',rfl,k⟩ (by
      simp only [A,dif_pos hz]
      exact (hu z hz).exists.choose_spec)
  refine ⟨h.h1.an.congr he,he.eq_of_nhds ▸ h.h1.nz,?_⟩
  filter_upwards [he,h.h1.mag] with z e m using e ▸ m

private theorem chart_away {f g d : Fn} {β : ℝ} {x : ℂ}
    (hf : Meromorphic f) (hg : Meromorphic g) (hd : Meromorphic d)
    (af : AnalyticAt ℂ f x) (nf : f x ≠ 0)
    (ap : AnalyticAt ℂ (fun z ↦ g z ^ 2 - d z) x) (np : g x ^ 2 - d x ≠ 0)
    (t : ℂ) : ∀ᶠ z in 𝓝[≠] t, ∃ r u v w, Chart β f g d z r u v w := by
  have hm : Meromorphic (fun z ↦ g z ^ 2 - d z) := (hg.pow).sub hd
  have hr : ∀ᶠ z in 𝓝[≠] t, ∃ r : Fn, AnalyticAt ℂ r z ∧ ∀ᶠ y in 𝓝 z, r y ^ 2 = d y := by
    rcases (hd t).eventually_eq_zero_or_eventually_ne_zero with he | he
    · filter_upwards [punctured_local he] with z hz
      exact ⟨fun _ ↦ 0,analyticAt_const,hz.mono fun y h ↦ by simpa using h.symm⟩
    · filter_upwards [he,(hd t).eventually_analyticAt] with z hz ha
      obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq (d z) (show 0 < 2 by norm_num)
      obtain ⟨r,ar,_,er⟩ := sqrt_local ha hv hz
      exact ⟨r,ar,er⟩
  filter_upwards [hr,(hf t).eventually_analyticAt,(hg t).eventually_analyticAt,
    mero_ne hf af nf t,mero_ne hm ap np t] with z hz ha hb hn hp
  obtain ⟨r,ar,er⟩ := hz
  have hne : (g z + r z) * (g z - r z) ≠ 0 := by
    rw [← sq_sub_sq,er.self_of_nhds]
    exact hp
  obtain ⟨u,hu⟩ := weight_local ha hn β
  obtain ⟨v,hv⟩ := weight_local (hb.fun_add ar) (left_ne_zero_of_mul hne) β
  obtain ⟨w,hw⟩ := weight_local (hb.fun_sub ar) (right_ne_zero_of_mul hne) β
  exact ⟨r,u,v,w,ar,er,hu,hv,hw⟩

-- Pull back to the left half-plane by t ↦ p + exp t. The normalized quotient
-- has constant modulus, and translating by 2πi forces exp(2πiβ) = 1.
private theorem integral_weight {A f : Fn} {β : ℝ} {p : ℂ} (hb : 0 < β)
    (ha : ∀ᶠ z in 𝓝[≠] p, Weight β f A z)
    (hp : ∃ B : Fn, AnalyticAt ℂ B p ∧ B p ≠ 0 ∧
      ∀ᶠ z in 𝓝[≠] p, (z-p) * f z = B z) :
    ∃ m : ℕ, β = (m : ℝ) := by
  obtain ⟨B,hb',hn,he⟩ := hp
  obtain ⟨U,hu⟩ := weight_local hb' hn β
  have hq : ∀ᶠ z in 𝓝[≠] p, AnalyticAt ℂ (fun y ↦ A y / U y) z ∧
      ‖A z / U z‖ = (‖z - p‖ ^ β)⁻¹ := by
    filter_upwards [ha,he,eventually_nhdsWithin_of_eventually_nhds hu.near] with z hz e u
    refine ⟨hz.an.div u.an u.nz,?_⟩
    have n : ‖f z‖ ^ β ≠ 0 := by rw [← hz.mag.self_of_nhds]; exact norm_ne_zero_iff.mpr hz.nz
    rw [norm_div,hz.mag.self_of_nhds,u.mag.self_of_nhds,← e,norm_mul,
      Real.mul_rpow (norm_nonneg _) (norm_nonneg _),mul_comm (‖z-p‖ ^ β),← div_div,
      div_self n,one_div]
  obtain ⟨ε,hε,hh⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hq)
  let D : Set ℂ := {z | z.re < Real.log ε}
  let T : Fn := fun t ↦ A (p + exp t) / U (p + exp t) * exp ((β : ℂ) * t)
  have ht : ∀ z ∈ D, AnalyticAt ℂ T z ∧ ‖T z‖ = 1 := by
    intro z hz
    have hzz : dist (p + exp z) p < ε := by
      rw [dist_eq_norm,add_sub_cancel_left,norm_exp]
      exact (Real.lt_log_iff_exp_lt hε).mp hz
    obtain ⟨h₁,h₂⟩ := hh hzz (by simp [exp_ne_zero])
    refine ⟨(h₁.comp (f := fun t ↦ p + exp t) (show AnalyticAt ℂ (fun t ↦ p + exp t) z by fun_prop)).mul
      (show AnalyticAt ℂ (fun t ↦ exp ((β : ℂ) * t)) z by fun_prop),?_⟩
    simp only [T,norm_mul,h₂,add_sub_cancel_left,norm_exp,mul_re,ofReal_re,ofReal_im,
      zero_mul,sub_zero,← Real.exp_mul, mul_comm z.re β,inv_mul_cancel₀ (Real.exp_pos _).ne']
  let a : ℂ := (Real.log ε - 1 : ℝ)
  let b : ℂ := 2 * Real.pi * I
  have aa : a ∈ D := by simp [D,a]
  have ab : a + b ∈ D := by simp [D,a,b]
  have ht' := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (f := T)
    (convex_halfSpace_lt Complex.reLm.isLinear (Real.log ε)).isPreconnected
    (isOpen_lt Complex.continuous_re continuous_const)
    (fun z hz ↦ (ht z hz).1.differentiableAt.differentiableWithinAt) aa
    (fun z hz ↦ ((ht z hz).2.trans (ht a aa).2.symm).le) ab
  have hb1 : exp b = 1 := Complex.exp_two_pi_mul_I
  have he' : T a * exp ((β : ℂ) * b) = T a := by
    change T (a+b) = T a at ht'
    simp only [T,Complex.exp_add,hb1,mul_one,mul_add,mul_assoc] at ht' ⊢
    exact ht'
  have hne : T a ≠ 0 := norm_ne_zero_iff.mp (by rw [(ht a aa).2]; norm_num)
  obtain ⟨n,en⟩ := Complex.exp_eq_one_iff.mp ((mul_eq_left₀ hne).mp he')
  have bn : b ≠ 0 := by unfold b; exact mul_ne_zero (mul_ne_zero (by norm_num)
    (ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero
  have eq : β = (n : ℝ) := by exact_mod_cast (mul_right_cancel₀ bn en : (β : ℂ) = n)
  have nn : 0 ≤ n := by exact_mod_cast (show (0:ℝ) ≤ n by linarith)
  exact ⟨n.toNat,by rw [eq]; exact_mod_cast (Int.toNat_of_nonneg nn).symm⟩

/-! ## Positivity selects the first summand

At a limit of actual triangles the sum of the three moduli is attained. -/

private def PosC (a : ℂ) := ∃ t : ℝ, 0 < t ∧ a = (t : ℂ)

private theorem pos_pow {β : ℝ} {f : Fn} {x : ℂ} (hf : AnalyticAt ℂ f x)
    (hx : PosC (f x)) :
    Weight β f (fun y ↦ f y ^ (β : ℂ)) x ∧
      (f x ^ (β : ℂ)).re = ‖f x ^ (β : ℂ)‖ := by
  obtain ⟨t,ht,he⟩ := hx
  refine ⟨⟨hf.cpow analyticAt_const (by rw [he]; exact Or.inl ht),?_,
    Eventually.of_forall (fun z ↦ norm_cpow_real _ _)⟩,?_⟩
  · rw [he,← ofReal_cpow ht.le]
    exact ofReal_ne_zero.mpr (Real.rpow_pos_of_pos ht β).ne'
  · rw [he,← ofReal_cpow ht.le,ofReal_re,norm_real,Real.norm_eq_abs,abs_of_pos
      (Real.rpow_pos_of_pos ht β)]

private theorem real_max {z : ℂ} (h : z.re = ‖z‖) : z = (‖z‖ : ℂ) := by
  refine Complex.ext h ?_
  have e := normSq_eq_norm_sq z
  rw [normSq_apply, h] at e
  simp only [ofReal_im]
  nlinarith [sq_nonneg z.im]

private theorem phase_integral {β K : ℝ} (hβ : 0 < β)
    {f g d r : Fn} {x p : ℂ}
    (hf : Meromorphic f) (hg : Meromorphic g) (hd : Meromorphic d)
    (af : AnalyticAt ℂ f x) (ag : AnalyticAt ℂ g x) (ar : AnalyticAt ℂ r x)
    (er : ∀ᶠ z in 𝓝 x, r z ^ 2 = d z)
    (h1 : PosC (f x)) (h2 : PosC (g x + r x)) (h3 : PosC (g x - r x))
    (hs : ∃ᶠ z in 𝓝[≠] x, f z ^ (β:ℂ) + (g z + r z) ^ (β:ℂ) +
      (g z - r z) ^ (β:ℂ) = (K:ℂ))
    (hp : ∃ B : Fn, AnalyticAt ℂ B p ∧ B p ≠ 0 ∧ ∀ᶠ z in 𝓝[≠] p, (z-p)*f z = B z) :
    ∃ m : ℕ, β = (m : ℝ) := by
  let u : Fn := fun z ↦ f z ^ (β:ℂ)
  let v : Fn := fun z ↦ (g z + r z) ^ (β:ℂ)
  let w : Fn := fun z ↦ (g z - r z) ^ (β:ℂ)
  obtain ⟨hu,eu⟩ := pos_pow (β := β) af h1
  obtain ⟨hv,ev⟩ := pos_pow (β := β) (ag.fun_add ar) h2
  obtain ⟨hw,ew⟩ := pos_pow (β := β) (ag.fun_sub ar) h3
  have h : Chart β f g d x r u v w := ⟨ar,er,hu,hv,hw⟩
  have hu' : ∀ᶠ z in 𝓝 x, u z + v z + w z = (K:ℂ) :=
    (((h.h1.an.fun_add h.h2.an).fun_add h.h3.an).frequently_eq_iff_eventually_eq
      (analyticAt_const (v := (K:ℂ)))).mp hs
  have hx : ∃! t, Can β f g d K x t := by
    refine ⟨u x,⟨r,u,v,w,h,rfl,hu'⟩,?_⟩
    intro t ht
    obtain ⟨a,b,c,ha,hb,hc,he,hk⟩ := h.express ht
    have e := congrArg Complex.re (hk.self_of_nhds.trans hu'.self_of_nhds.symm)
    change (u x).re = ‖u x‖ at eu
    change (v x).re = ‖v x‖ at ev
    change (w x).re = ‖w x‖ at ew
    rw [add_re,add_re,add_re,add_re,eu,ev,ew] at e
    have n₁ := re_le_norm (a * u x)
    have n₂ := re_le_norm (b * v x)
    have n₃ := re_le_norm (c * w x)
    rw [norm_mul,ha,one_mul] at n₁
    rw [norm_mul,hb,one_mul] at n₂
    rw [norm_mul,hc,one_mul] at n₃
    have et : (a * u x).re = ‖a * u x‖ := by rw [norm_mul,ha]; linarith
    rw [← he,real_max et,norm_mul,ha,one_mul]
    exact (real_max eu).symm
  have pn : ∀ z, PosC z → z ≠ 0 := by
    rintro z ⟨y,hy,rfl⟩
    exact ofReal_ne_zero.mpr hy.ne'
  have hn : g x ^ 2 - d x ≠ 0 := by
    rw [← er.self_of_nhds,sq_sub_sq]
    exact mul_ne_zero (pn _ h2) (pn _ h3)
  have ap : AnalyticAt ℂ (fun z ↦ g z ^ 2 - d z) x :=
    ((ag.fun_pow 2).fun_sub (ar.fun_pow 2)).congr (er.mono fun _ e ↦ by simp [e])
  let D := {z | ∃ r u v w, Chart β f g d z r u v w}
  have he : ∀ t, ∀ᶠ z in 𝓝[≠] t, z ∈ D := chart_away hf hg hd af (pn _ h1) ap hn
  obtain ⟨ho,hd'⟩ := connected_good he
  obtain ⟨A,hA⟩ := can_patch ho
    (can_unique hd' (fun _ h' ↦ h') (show x ∈ D from ⟨r,u,v,w,h⟩) hx)
  exact integral_weight hβ ((he p).mono hA) hp

/-! ## An arbitrary infinite family

Choose a subsequence in the compact product of circles. A double collision is allowed.
Mark one of the colliding vertices so that the other two remain distinct. -/

private theorem inj_lim {f : ℕ → ℂ} {x : ℂ} (hf : Function.Injective f)
    (ht : Tendsto f atTop (𝓝 x)) : Tendsto f atTop (𝓝[≠] x) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨ht,?_⟩
  by_cases h : ∃ i, f i = x
  · obtain ⟨i,rfl⟩ := h
    filter_upwards [eventually_gt_atTop i] with j hj using fun e ↦ hj.ne' (hf e)
  · exact Eventually.of_forall fun i hi ↦ h ⟨i,hi⟩

private def FitSeq (s q : ℂ) (β K : ℝ) (z u v : ℕ → ℂ) : Prop :=
  (∀ i, Fit s q (z i) (u i) (v i)) ∧
  (∀ i, total β (z i) (u i) (v i) = K) ∧
  Function.Injective (fun i ↦ z i*u i*v i)

private theorem FitSeq.swap {s q : ℂ} {β K : ℝ} {z u v : ℕ → ℂ}
    (h : FitSeq s q β K z u v) : FitSeq s q β K u z v := by
  refine ⟨fun i ↦ (h.1 i).swap,fun i ↦ (total_swap _ _ _ _).trans (h.2.1 i),?_⟩
  intro i j e
  apply h.2.2
  dsimp at *
  linear_combination e

private theorem from_limit {C : CentralConic} {β K : ℝ} {z u v : ℕ → ℂ}
    (ha : axisEq C) (hne : ss C ≠ 0 ∨ qq C ≠ 0) (hp : 0 < β)
    (h : FitSeq (ss C) (qq C) β K z u v)
    {x y w : ℂ} (hx : Tendsto z atTop (𝓝 x)) (hf : Fit (ss C) (qq C) x y w) (hy : y ≠ w) :
    ∃ m : ℕ, β = (m : ℝ) := by
  let s := ss C
  let q := qq C
  have hi : Function.Injective z := by
    intro i j e
    apply h.2.2
    have hf' (n) : z n*u n*v n = z n*bb s q (z n) := by
      rw [((h.1 n).fiber (nn_ne ha (h.1 n).hz)).1,mul_assoc]
    dsimp only
    rw [hf' i,hf' j,e]
  have hn := nn_ne ha hf.hz
  obtain ⟨af,ag,ak,ad⟩ := fiber_an (dd_ne hf.hz hn) hn (unz hf.hz)
  obtain ⟨f₀,g₀,g₁,hd⟩ := hf.values hn
  have nd : discr s q x ≠ 0 := hd.symm ▸ pow_ne_zero 2 (sub_ne_zero.mpr hy)
  obtain ⟨a,an,ae,ar⟩ := sqrt_local ad hd.symm nd
  let r := fun t ↦ kk s q t * a t
  have he : ∀ᶠ t in 𝓝 x, r t ^ 2 = delta s q t := by
    filter_upwards [ar] with t ht
    simp only [r,delta,mul_pow,ht,s,q]
  obtain ⟨fm,gm,dm⟩ := fiber_mero s q
  obtain ⟨p,pp⟩ := pole ha hne
  have pos₁ := Y_pos hf.hz hf.hu hf.hv (fun e ↦ hy (e.1.symm.trans e.2))
  have pos₂ := Y_pos hf.hu hf.hv hf.hz (fun e ↦ hy e.1)
  have pos₃ := Y_pos hf.hv hf.hz hf.hu (fun e ↦ hy e.2.symm)
  refine phase_integral (K := K) hp fm gm dm af ag (ak.fun_mul an) he
    ⟨_,pos₁,f₀⟩ ⟨_,pos₂,by simpa only [ae] using g₀⟩
    ⟨_,pos₃,by simpa only [ae] using g₁⟩ ?_ pp
  apply (inj_lim hi hx).frequently
  apply Eventually.frequently
  filter_upwards [hx.eventually ar] with i hai
  obtain ⟨f₁,g₂,g₃,d₁⟩ := (h.1 i).values (nn_ne ha (h.1 i).hz)
  have hs := congrArg Complex.ofReal (h.2.1 i)
  unfold total at hs
  rw [ofReal_add,ofReal_add,ofReal_cpow (by unfold Y; positivity),
    ofReal_cpow (by unfold Y; positivity),ofReal_cpow (by unfold Y; positivity)] at hs
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ (hai.trans d₁) with e | e
  · simp only [s,q,e,f₁,g₂,g₃]; exact hs
  · simp only [s,q,e,f₁,mul_neg,← sub_eq_add_neg,sub_neg_eq_add,g₂,g₃]
    rw [add_right_comm]; exact hs

private theorem subseq_unit {z : ℕ → ℂ} (hz : ∀ i, ‖z i‖ = 1) :
    ∃ x : ℂ, ‖x‖ = 1 ∧ ∃ f : ℕ → ℕ, StrictMono f ∧ Tendsto (z ∘ f) atTop (𝓝 x) := by
  obtain ⟨x,hx,f,hf,ht⟩ := (isCompact_sphere (0:ℂ) 1).tendsto_subseq
    (x := z) (fun i ↦ by simp [hz])
  exact ⟨x,by simpa [Metric.mem_sphere] using hx,f,hf,ht⟩

private theorem integer_beta {C : CentralConic} {β K : ℝ} {z u v : ℕ → ℂ}
    (ha : axisEq C) (hne : ss C ≠ 0 ∨ qq C ≠ 0) (hp : 0 < β) (hk : 0 < K)
    (h : FitSeq (ss C) (qq C) β K z u v) : ∃ m : ℕ, β = (m : ℝ) := by
  obtain ⟨x,nx,f,mf,tf⟩ := subseq_unit (z := z) fun i ↦ (h.1 i).hz
  obtain ⟨y,ny,g,mg,tg⟩ := subseq_unit (z := u ∘ f) fun i ↦ (h.1 (f i)).hu
  obtain ⟨w,nw,k,mk,tk⟩ := subseq_unit (z := v ∘ f ∘ g) fun i ↦ (h.1 (f (g i))).hv
  let l := f ∘ g ∘ k
  have ml : StrictMono l := mf.comp (mg.comp mk)
  have hx : Tendsto (z ∘ l) atTop (𝓝 x) := tf.comp (mg.comp mk).tendsto_atTop
  have hy : Tendsto (u ∘ l) atTop (𝓝 y) := tg.comp mk.tendsto_atTop
  have hw : Tendsto (v ∘ l) atTop (𝓝 w) := tk
  have hh : FitSeq (ss C) (qq C) β K (z ∘ l) (u ∘ l) (v ∘ l) :=
    ⟨fun i ↦ h.1 (l i),fun i ↦ h.2.1 (l i),h.2.2.comp ml.injective⟩
  have hfit : Fit (ss C) (qq C) x y w := by
    refine ⟨nx,ny,nw,?_,?_⟩
    · exact tendsto_nhds_unique_of_eventuallyEq ((hx.add hy).add hw)
        (tendsto_const_nhds.add (tendsto_const_nhds.mul ((hx.mul hy).mul hw)))
        (Eventually.of_forall fun i ↦ (hh.1 i).sum)
    · exact tendsto_nhds_unique_of_eventuallyEq (((hy.mul hw).add (hw.mul hx)).add (hx.mul hy))
        (tendsto_const_nhds.add (tendsto_const_nhds.mul ((hx.mul hy).mul hw)))
        (Eventually.of_forall fun i ↦ (hh.1 i).pair)
  by_cases hne' : y = w
  · by_cases hne'' : x = w
    · subst x y
      have t (a b c : ℕ → ℂ) (ta : Tendsto a atTop (𝓝 w)) (tb : Tendsto b atTop (𝓝 w))
          (tc : Tendsto c atTop (𝓝 w)) :
          Tendsto (fun i ↦ Y (a i) (b i) (c i) ^ β) atTop (𝓝 0) := by
        have t' := ((((tendsto_const_nhds (x := (2:ℂ))).mul ta).sub tb).sub tc).norm.pow 2
        have t'' := t'.rpow_const (Or.inr hp.le)
        simpa [Y,show 2*w-w-w = 0 by ring,Real.zero_rpow hp.ne'] using t''
      have e := tendsto_nhds_unique_of_eventuallyEq
        (((t _ _ _ hx hy hw).add (t _ _ _ hy hw hx)).add (t _ _ _ hw hx hy))
        (tendsto_const_nhds (x := K)) (Eventually.of_forall hh.2.1)
      exact False.elim (by linarith)
    · exact from_limit ha hne hp hh.swap hy hfit.swap hne''
  · exact from_limit ha hne hp hh hx hfit hne'

/-! ## Moments and monotonicity

The extra parameter h makes the recurrence homogeneous. The physical value is h = 1.
The recurrence at h = 0 controls the leading coefficient. -/

private theorem step3 {P : ℕ → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2)
    (h : ∀ n, P n → P (n+1) → P (n+2) → P (n+3)) (n : ℕ) : P n := by
  suffices P n ∧ P (n+1) ∧ P (n+2) from this.1
  induction n with
  | zero => exact ⟨h0,h1,h2⟩
  | succ n ih => exact ⟨ih.2.1,ih.2.2,h n ih.1 ih.2.1 ih.2.2⟩

private def mom {k : Type*} [Field k] (s u h : k) : ℕ → k
  | 0 => 3
  | 1 => 6*s
  | 2 => 18*(s^2-u)
  | n+3 => 6*s*mom s u h (n+2) - 9*(s^2+u)*mom s u h (n+1) +
      (4*s^3+36*u*(s-6*h))*mom s u h n

private theorem mom_roots {k : Type*} [Field k] {s u h a b c : k}
    (he : a+b+c = 6*s) (ht : a*b+b*c+c*a = 9*(s^2+u))
    (hp : a*b*c = 4*s^3 + 36*u*(s-6*h)) (n : ℕ) :
    mom s u h n = a^n+b^n+c^n := by
  induction n using step3 with
  | h0 => rw [mom]; ring
  | h1 => simpa [mom] using he.symm
  | h2 => rw [mom]; linear_combination -(a+b+c+6*s) * he + 2 * ht
  | h n h₀ h₁ h₂ =>
    rw [mom,h₀,h₁,h₂,← he,← ht,← hp]
    simp only [pow_add]
    ring

private theorem mom_scale {k : Type*} [Field k] (s u h r : k) (n : ℕ) :
    mom (r*s) (r^2*u) (r*h) n = r^n * mom s u h n := by
  induction n using step3 with
  | h0 => rw [mom,mom]; ring
  | h1 => rw [mom,mom]; ring
  | h2 => rw [mom,mom]; ring
  | h n h₀ h₁ h₂ =>
    simp only [mom,h₀,h₁,h₂]
    simp only [pow_add]
    ring

private theorem mom_cast (s u h : ℝ) (n : ℕ) :
    ((mom s u h n : ℝ) : ℂ) = mom (s:ℂ) (u:ℂ) (h:ℂ) n := by
  induction n using step3 with
  | h0 | h1 | h2 => simp [mom]
  | h n h₀ h₁ h₂ => simp [mom,h₀,h₁,h₂]

private theorem mom_analytic {s u h : ℂ → ℂ} {x : ℂ}
    (as' : AnalyticAt ℂ s x) (au : AnalyticAt ℂ u x) (ah : AnalyticAt ℂ h x) (n : ℕ) :
    AnalyticAt ℂ (fun z ↦ mom (s z) (u z) (h z) n) x := by
  induction n using step3 with
  | h0 | h1 | h2 => simp only [mom]; fun_prop
  | h n h₀ h₁ h₂ =>
    simp only [mom]
    exact (((analyticAt_const.mul as').mul h₂).sub
      ((analyticAt_const.mul ((as'.pow 2).add au)).mul h₁)).add
      (((analyticAt_const.mul (as'.pow 3)).add ((analyticAt_const.mul au).mul
        (as'.sub (analyticAt_const.mul ah)))).mul h₀)

private theorem mom_flat {k : Type*} [Field k] (t : k) (n : ℕ) :
    mom 1 0 t n = 4^n + 2 := by
  rw [mom_roots (a := 4) (b := 1) (c := 1) (by ring) (by ring) (by ring)]
  simp only [one_pow]
  ring

private def slope {k : Type*} [Field k] (n : ℕ) (z : k) : k :=
  -(n:k) * (9*((n:k)-1) + (6*4^n-72*(n:k)+48)*z)

private theorem mom_deriv {u : ℂ → ℂ} {z d : ℂ} (h : HasDerivAt u d z)
    (e : u z = 0) (n : ℕ) :
    HasDerivAt (fun w ↦ mom 1 (u w) w n) (slope n z * d) z := by
  induction n using step3 with
  | h0 => simp [mom,slope]; exact hasDerivAt_const _ _
  | h1 => norm_num [mom,slope]; exact hasDerivAt_const _ _
  | h2 =>
    simp only [mom]
    convert! ((hasDerivAt_const z ((1:ℂ)^2)).sub h).const_mul 18 using 1
    norm_num [slope]
  | h n h₀ h₁ h₂ =>
    have ha := (((hasDerivAt_const z ((1:ℂ)^2)).add h).const_mul 9).mul h₁
    have hb := ((h.const_mul 36).mul
      ((hasDerivAt_const z (1:ℂ)).sub ((hasDerivAt_id' z).const_mul 6))).const_add (4*(1:ℂ)^3)
    have hc := ((h₂.const_mul (6*(1:ℂ))).sub ha).add (hb.mul h₀)
    simp only [mom]
    convert! hc using 1
    simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply,e,mom_flat,slope,Nat.cast_add,
      Nat.cast_ofNat,Nat.cast_one,pow_add]
    ring

-- M, P and Q form a first-order system with nonnegative coefficients.
-- Strict comparison starts at the second moment and persists since a is positive.
private theorem step_mono (t : ℝ) (ht : 0 ≤ t) (hlt : t < 3)
    (u v : ℝ) (hu : u < v) (hv : v ≤ (3-t)^3*(1+t)) (n : ℕ) (hn : 2 ≤ n) :
    mom (9-t^2) v 1 n < mom (9-t^2) u 1 n := by
  let s := 9-t^2
  let a := 2*(3-t)^2
  let b := 2*(3-t)*(3+2*t)
  let e := 6*(t-1)^2
  let j := fun w ↦ 9*((3-t)^3*(1+t)-w)
  let M := fun w ↦ mom s w 1
  let P := fun w i ↦ M w (i+1) - a * M w i
  let Q := fun w i ↦ P w (i+1) - b * P w i
  have ha : 0 < a := by unfold a; exact mul_pos (by norm_num) (sq_pos_of_pos (by linarith))
  have hb : 0 ≤ b := by
    have : 0 < 3-t := by linarith
    unfold b
    positivity
  have he : 0 ≤ e := by unfold e; positivity
  have hj : 0 ≤ j v := by unfold j; linarith
  have hj' : j v < j u := by unfold j; linarith
  have mr (w : ℝ) (i : ℕ) : M w (i+1) = a * M w i + P w i := by unfold P; ring
  have pr (w : ℝ) (i : ℕ) : P w (i+1) = b * P w i + Q w i := by unfold Q; ring
  have qr (w : ℝ) (i : ℕ) :
      Q w (i+1) = b * Q w i + j w * (P w i + e * M w i) := by
    simp only [Q,P,M,mom,s,a,b,j,e]; ring
  have aux (i : ℕ) : (0 ≤ M v i ∧ M v i ≤ M u i) ∧ (0 ≤ P v i ∧ P v i ≤ P u i) ∧
      (0 ≤ Q v i ∧ Q v i ≤ Q u i) := by
    induction i with
    | zero =>
      have pb (w) : P w 0 = 12*t*(3-t) := by simp [P,M,s,a,mom]; ring
      have qb (w) : Q w 0 = 2*j w := by simp [Q,P,M,s,a,b,j,mom]; ring
      have hp : 0 ≤ 12*t*(3-t) := mul_nonneg (by positivity) (by linarith)
      rw [pb,pb,qb,qb]
      exact ⟨by norm_num [M,mom],⟨hp,le_rfl⟩,by constructor <;> linarith⟩
    | succ i ih =>
      obtain ⟨⟨m,m'⟩,⟨p,p'⟩,⟨q,q'⟩⟩ := ih
      rw [mr,mr u,pr,pr u,qr,qr u]
      refine ⟨⟨by positivity,add_le_add (mul_le_mul_of_nonneg_left m' ha.le) p'⟩,
        ⟨by positivity,add_le_add (mul_le_mul_of_nonneg_left p' hb) q'⟩,
        by positivity,add_le_add (mul_le_mul_of_nonneg_left q' hb) ?_⟩
      exact mul_le_mul hj'.le (add_le_add p' (mul_le_mul_of_nonneg_left m' he))
        (by positivity) (hj.trans hj'.le)
  change M v n < M u n
  induction n, hn using Nat.le_induction with
  | base => simp [M,mom]; linarith
  | succ i _ ih =>
    rw [mr,mr u]
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left ih ha) (aux i).2.1.2

/-! ## Exclusion of a quadratic relation

At a root of the area polynomial the repeated-root moment and its derivative are explicit.
Taking real parts gives a bound incompatible with any actual triangle. -/

private theorem large_c {c : ℝ} {n : ℕ} (hn : 3 ≤ n)
    (hc : mom 1 c 0 n = 0) : 2/3 < c := by
  by_contra! h
  rcases le_total c 0 with h₀ | h₀
  · let v := 3 * Real.sqrt (-c)
    have hv : v^2 = -9*c := by
      unfold v; rw [mul_pow,Real.sq_sqrt (by linarith)]; ring
    have ht : 0 ≤ v := by unfold v; positivity
    rw [mom_roots (a := 4) (b := 1+v) (c := 1-v) (by ring)
      (by nlinarith) (by nlinarith)] at hc
    have hb : |(1-v)^n| ≤ (1+v)^n := by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith,by linarith⟩) _
    linarith [neg_le_abs ((1-v)^n),show (0:ℝ)<4^n by positivity]
  · let v := 3 * (Real.sqrt c : ℂ) * I
    have hv : v^2 = -9*(c:ℂ) := by
      unfold v
      rw [mul_pow,mul_pow,I_sq,← ofReal_pow,Real.sq_sqrt h₀]
      ring
    have hu : mom 1 (c:ℂ) 0 n = 0 := by
      have ht := congrArg Complex.ofReal hc
      rw [mom_cast] at ht
      simpa only [ofReal_one,ofReal_zero] using ht
    rw [mom_roots (a := 4) (b := 1+v) (c := 1-v) (by ring)
      (by linear_combination -hv) (by linear_combination -4*hv)] at hu
    have h1 : ‖1+v‖ ≤ 3 := by
      have he : ‖1+v‖^2 = 1+9*c := by
        simp [v,Complex.sq_norm,normSq_apply]; nlinarith [Real.sq_sqrt h₀]
      nlinarith
    have h2 : ‖1-v‖ ≤ 3 := by
      have he : ‖1-v‖^2 = 1+9*c := by
        simp [v,Complex.sq_norm,normSq_apply]; nlinarith [Real.sq_sqrt h₀]
      nlinarith
    have hj : 2*(3:ℝ)^n < 4^n := by
      clear hc hu
      induction n, hn using Nat.le_induction with
      | base => norm_num
      | succ n _ ih =>
        rw [pow_succ,pow_succ]
        linarith [show (0:ℝ)<4^n by positivity]
    have h4 : (4:ℂ)^n = -((1+v)^n+(1-v)^n) := by linear_combination hu
    have hh := congrArg norm h4
    rw [norm_neg,norm_pow] at hh
    norm_num at hh
    have hu' := norm_add_le ((1+v)^n) ((1-v)^n)
    rw [norm_pow,norm_pow] at hu'
    linarith [pow_le_pow_left₀ (norm_nonneg _) h1 n,pow_le_pow_left₀ (norm_nonneg _) h2 n]

private theorem root_eq {a b c L : ℂ} {n : ℕ} (hn : 0 < n)
    (h : ∀ z : ℂ, mom z (c*z^2+b*z+a) 1 n = L)
    (j : ∀ z : ℂ, mom 1 (c+b*z+a*z^2) z n = L*z^n)
    (hl : L ≠ 0) {z : ℂ} (hz : c*z^2+b*z+a = 0) :
    (4^n+2)*z^n = L ∧ z ≠ 0 ∧
      (n:ℂ)*(4^n+2)*z^2 = (2*c*z+b)*(9*(n:ℂ)*((n:ℂ)-1)*z +
        (n:ℂ)*(6*4^n-72*(n:ℂ)+48)) := by
  have he : (4^n+2)*z^n = L := by
    rw [← h z,hz,mom_roots (a := 4*z) (b := z) (c := z)
      (by ring) (by ring) (by ring),mul_pow]
    ring
  have nz : z ≠ 0 := fun e ↦ hl (by rw [← he,e,zero_pow hn.ne',mul_zero])
  refine ⟨he,nz,?_⟩
  let V := fun w : ℂ ↦ c+b*w+a*w^2
  have hV : HasDerivAt V (b+2*a*z⁻¹) (z⁻¹) := by
    have hw := hasDerivAt_id' (z⁻¹)
    convert! ((hw.const_mul b).const_add c).add ((hw.pow 2).const_mul a) using 1
    simp; ring
  have hd := mom_deriv hV (by unfold V; field_simp; linear_combination hz) n
  have hd' : HasDerivAt (fun w : ℂ ↦ mom 1 (V w) w n)
      (L * ((n:ℂ) * (z⁻¹)^(n-1))) (z⁻¹) :=
    ((hasDerivAt_pow n (z⁻¹)).const_mul L).congr_of_eventuallyEq
      (Eventually.of_forall j)
  have hv := congrArg (fun w ↦ w * z⁻¹) (hd.unique hd')
  rw [mul_assoc L, mul_assoc (n:ℂ), ← pow_succ, Nat.sub_add_cancel hn,
    ← he,mul_assoc (4^n+2),mul_left_comm (z^n),← mul_pow,mul_inv_cancel₀ nz,one_pow,mul_one] at hv
  unfold slope at hv
  field_simp at hv
  apply mul_left_cancel₀ nz
  linear_combination -hv - 2*(n:ℂ)*(9*((n:ℂ)-1)*z+(6*4^n-72*(n:ℂ)+48))*hz

private theorem impossible_quad {a b c S L : ℝ} {n : ℕ} (hn : 3 ≤ n) (hl : 0 < L)
    (hS : 0 < S) (hs : c*S^2+b*S+a ≤ S^2/3)
    (h : ∀ z : ℂ, mom z ((c:ℂ)*z^2+b*z+a) 1 n = (L:ℂ)) : False := by
  have j : ∀ z : ℂ, mom 1 ((c:ℂ)+b*z+a*z^2) z n = L*z^n := by
    let f := fun z : ℂ ↦ mom 1 ((c:ℂ)+b*z+a*z^2) z n
    have hf : AnalyticOnNhd ℂ f univ :=
      fun z _ ↦ mom_analytic (s := fun _ ↦ 1) (u := fun x ↦ (c:ℂ)+b*x+a*x^2)
        (h := fun x ↦ x) analyticAt_const (by fun_prop) (by fun_prop) _
    have hq : AnalyticOnNhd ℂ (fun z : ℂ ↦ (L:ℂ)*z^n) univ := fun z _ ↦ by fun_prop
    have hnz : ∀ᶠ z in 𝓝 (1:ℂ), f z = L*z^n := by
      filter_upwards [continuousAt_id.eventually_ne (show (1:ℂ) ≠ 0 by norm_num)] with z hz
      change z ≠ 0 at hz
      have he := mom_scale z⁻¹ ((c:ℂ)*(z⁻¹)^2+b*z⁻¹+a) 1 z n
      rw [h, mul_inv_cancel₀ hz, mul_one, mul_comm (z^n),
        show z^2*((c:ℂ)*(z⁻¹)^2+b*z⁻¹+a) = c+b*z+a*z^2 by field_simp] at he
      exact he
    exact fun z ↦ hf.eqOn_of_preconnected_of_eventuallyEq hq isPreconnected_univ
      (mem_univ 1) hnz (mem_univ z)
  have hn' : 0 < n := by omega
  have hc : 2/3 < c := by
    apply large_c hn
    apply Complex.ofReal_injective
    rw [mom_cast]
    simpa [zero_pow hn'.ne'] using j 0
  have cp : 0 < c := by linarith
  let x := -b/(2*c)
  have hb : b = -2*c*x := by unfold x; field_simp
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq ((x:ℂ)^2 - a / (c:ℂ)) (show 0 < 2 by norm_num)
  have nc : (c:ℂ) ≠ 0 := ofReal_ne_zero.mpr cp.ne'
  have yh : (c:ℂ)*y^2 = c*(x:ℂ)^2 - a := by rw [hy]; field_simp
  have bh : (b:ℂ) = -2*c*(x:ℂ) := by exact_mod_cast hb
  obtain ⟨ep,np,dp⟩ := root_eq hn' h j (ofReal_ne_zero.mpr hl.ne') (z := x+y) (by rw [bh]; linear_combination yh)
  obtain ⟨em,_,dm⟩ := root_eq hn' h j (ofReal_ne_zero.mpr hl.ne') (z := x-y) (by rw [bh]; linear_combination yh)
  let E : ℝ := n*(4^n+2)
  let B : ℝ := 9*n*((n:ℝ)-1)
  let D : ℝ := n*(6*4^n-72*(n:ℝ)+48)
  have ne : (0:ℝ) < n := by exact_mod_cast hn'
  have pe : 0 < E := by unfold E; positivity
  have pb : 0 < B := by
    have hh : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    unfold B; exact mul_pos (by positivity) (sub_pos.mpr hh)
  have pd : 0 < D := by
    unfold D
    refine mul_pos ne ?_
    suffices 72*(n:ℝ) < 6*4^n + 48 by linarith
    clear * - hn
    induction n,hn using Nat.le_induction with
    | base => norm_num
    | succ i hi ih =>
      rw [pow_succ,Nat.cast_succ]
      have : (3:ℝ) ≤ i := by exact_mod_cast hi
      linarith
  have dp' : (E:ℂ)*(x+y)^2 = 2*c*y*((B:ℂ)*(x+y)+D) := by
    unfold E B D; push_cast; rw [bh] at dp; linear_combination dp
  have dm' : (E:ℂ)*(x-y)^2 = -2*c*y*((B:ℂ)*(x-y)+D) := by
    unfold E B D; push_cast; rw [bh] at dm; linear_combination dm
  have nx : x ≠ 0 := by
    intro ex
    rw [ex,ofReal_zero,zero_add] at dp' np
    rw [ex,ofReal_zero,zero_sub] at dm'
    have bad : 4*(c:ℂ)*y*D = 0 := by linear_combination dm' - dp'
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) nc) np)
      (ofReal_ne_zero.mpr pd.ne')) bad
  have ef : (4:ℂ)^n + 2 ≠ 0 := by
    intro e; rw [e,zero_mul] at ep; exact (ofReal_ne_zero.mpr hl.ne') ep.symm
  have ey := congrArg norm (mul_left_cancel₀ ef (ep.trans em.symm))
  rw [norm_pow,norm_pow] at ey
  have ey' := (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hn'.ne').mp ey
  have ey2 := congrArg (fun z : ℝ ↦ z^2) ey'
  simp only [Complex.sq_norm,normSq_apply,add_re,sub_re,add_im,sub_im,ofReal_re,ofReal_im] at ey2
  have ry : y.re = 0 := (mul_eq_zero.mp (show x*y.re = 0 by nlinarith)).resolve_left nx
  have re := congrArg Complex.re dp'
  have ra := congrArg Complex.re yh
  simp only [pow_two,mul_re,mul_im,add_re,add_im,sub_re,ofReal_re,ofReal_im,ry,
    zero_mul,mul_zero,sub_zero,zero_add,add_zero] at re ra
  norm_num at re
  have hxy : x^2 ≤ y.im^2 := by
    apply le_of_mul_le_mul_left _ pe
    nlinarith [mul_nonneg (mul_nonneg cp.le pb.le) (sq_nonneg y.im)]
  have ha : a = c*(x^2+y.im^2) := by nlinarith
  rw [ha,hb] at hs
  have hx : S^2/2 ≤ S^2-2*x*S+(x^2+y.im^2) := by nlinarith [sq_nonneg (S-2*x)]
  nlinarith [mul_le_mul_of_nonneg_left hx cp.le,
    mul_lt_mul_of_pos_right hc (sq_pos_of_pos hS)]

/-! ## Identities for an actual triangle

The auxiliary functions sigma and ups are the Laurent extensions of S and U.
The symmetric identities below follow by clearing powers of the vertex product. -/

private def H (s q l : ℂ) := s + conj q * l
private def G (s q l : ℂ) := conj s + q / l
private def sigma (s q l : ℂ) := 9 - H s q l * G s q l
private def ups (s q l : ℂ) :=
  27 - 18*(H s q l * G s q l) - (H s q l * G s q l)^2 +
    4*(H s q l ^ 3 / l + G s q l ^ 3 * l)
private def S (s q l : ℂ) : ℝ := 9 - ‖H s q l‖^2
private def U (s q l : ℂ) : ℝ :=
  27 - 18*‖H s q l‖^2 - (‖H s q l‖^2)^2 + 8*(H s q l ^ 3 / l).re

private theorem real_vals (s q : ℂ) {l : ℂ} (hl : ‖l‖ = 1) :
    sigma s q l = (S s q l : ℂ) ∧ ups s q l = (U s q l : ℂ) := by
  have eg : G s q l = conj (H s q l) := by
    unfold G H
    rw [map_add,map_mul,starRingEnd_self_apply,eq_inv_of_mul_eq_one_right (uc hl),div_eq_mul_inv]
  have er : H s q l * G s q l = (↑(‖H s q l‖^2) : ℂ) := by
    rw [eg,Complex.mul_conj,normSq_eq_norm_sq]
  have eq : H s q l ^ 3 / l + G s q l ^ 3 * l = 2*((H s q l ^ 3 / l).re:ℂ) := by
    have hc : conj (H s q l^3/l) = G s q l^3*l := by
      rw [map_div₀,map_pow,← eg,eq_inv_of_mul_eq_one_right (uc hl),div_inv_eq_mul]
    rw [← hc,Complex.add_conj,ofReal_mul,ofReal_ofNat]
  unfold sigma S ups U
  rw [er,eq]
  push_cast
  constructor <;> ring

private theorem U_bound (s q : ℂ) {l : ℂ} (hl : ‖l‖ = 1) :
    U s q l ≤ (3-‖H s q l‖)^3*(1+‖H s q l‖) := by
  have h := re_le_norm (H s q l ^ 3 / l)
  rw [norm_div,norm_pow,hl,div_one] at h
  unfold U
  linarith

private theorem Y_scaled {z u v : ℂ} (hz : ‖z‖ = 1) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    (2 * (Y z u v:ℂ)) * (z*u*v) = 2*(2*z-u-v)*(2*u*v-z*v-z*u) := by
  rw [Y_as hz hu hv]
  have nz := unz hz
  have nu := unz hu
  have nv := unz hv
  field_simp

private theorem Fit.scaled {s q z u v : ℂ} (h : Fit s q z u v) :
    sigma s q (z*u*v) * (z*u*v) = 9*(z*u*v)-(z+u+v)*(u*v+v*z+z*u) ∧
    ups s q (z*u*v) * (z*u*v)^2 = -(z-u)^2*(u-v)^2*(v-z)^2 := by
  have hn : z*u*v ≠ 0 := mul_ne_zero (mul_ne_zero (unz h.hz) (unz h.hu)) (unz h.hv)
  have eh : H s q (z*u*v) = z+u+v := h.sum.symm
  have eg : G s q (z*u*v) = (u*v+v*z+z*u)/(z*u*v) := by
    unfold G; rw [h.pair,add_div,mul_div_cancel_right₀ _ hn,add_comm]
  unfold sigma ups
  rw [eh,eg]
  generalize ht : z*u*v = l at hn ⊢
  constructor <;> field_simp
  rw [← ht]
  ring

private theorem Fit.moments {s q z u v : ℂ} (h : Fit s q z u v) (n : ℕ) :
    mom (S s q (z*u*v)) (U s q (z*u*v)) 1 n =
      (2*Y z u v)^n + (2*Y u v z)^n + (2*Y v z u)^n := by
  let l := z*u*v
  have hl : ‖l‖ = 1 := by simp [l,h.hz,h.hu,h.hv]
  have hn := unz hl
  have r₁ : (2 * (Y z u v:ℂ)) * l = 2*(2*z-u-v)*(2*u*v-z*v-z*u) :=
    Y_scaled h.hz h.hu h.hv
  have r₂ : (2 * (Y u v z:ℂ)) * l = 2*(2*u-v-z)*(2*v*z-u*z-u*v) := by
    rw [show l = u*v*z by unfold l; ring]; exact Y_scaled h.hu h.hv h.hz
  have r₃ : (2 * (Y v z u:ℂ)) * l = 2*(2*v-z-u)*(2*z*u-v*u-v*z) := by
    rw [show l = v*z*u by unfold l; ring]; exact Y_scaled h.hv h.hz h.hu
  obtain ⟨hs,hu⟩ := h.scaled
  obtain ⟨e₁,e₂⟩ := real_vals s q hl
  apply Complex.ofReal_injective
  rw [mom_cast,ofReal_one,← e₁,← e₂,ofReal_add,ofReal_add,ofReal_pow,ofReal_pow,ofReal_pow,
    ofReal_mul,ofReal_mul,ofReal_mul,ofReal_ofNat]
  apply mul_left_cancel₀ (pow_ne_zero n hn)
  rw [← mom_scale,mul_one,mul_add,mul_add,← mul_pow,← mul_pow,← mul_pow,
    mul_comm l (2*_),mul_comm l (2*_),mul_comm l (2*_),r₁,r₂,r₃,
    mul_comm l (sigma _ _ _),mul_comm (l^2) (ups _ _ _),hs,hu]
  unfold l
  apply mom_roots <;> ring

private theorem Fit.bounds {s q z u v : ℂ} (h : Fit s q z u v) (hn : z ≠ u) :
    0 < S s q (z*u*v) ∧ U s q (z*u*v) ≤ S s q (z*u*v)^2 / 3 := by
  have e₁ := h.moments 1
  have e₂ := h.moments 2
  rw [mom,pow_one,pow_one,pow_one] at e₁
  rw [mom] at e₂
  have hy := Y_pos h.hz h.hu h.hv (fun e ↦ hn e.1)
  constructor
  · linarith [show 0 ≤ Y u v z by unfold Y; positivity,show 0 ≤ Y v z u by unfold Y; positivity]
  · have hsq := congrArg (fun x : ℝ ↦ x^2) e₁
    nlinarith [sq_nonneg (Y z u v-Y u v z),sq_nonneg (Y v z u-Y u v z),
      sq_nonneg (Y z u v-Y v z u)]

/-! ## Extension from infinitely many parameters

The moment identity extends to the punctured complex plane. The comparison of U values
on the unit circle uses a bound valid even at parameters outside the family. -/

private theorem extend_unit {F : ℂ → ℂ} {L : ℂ} {l : ℕ → ℂ}
    (hf : ∀ x, x ≠ 0 → AnalyticAt ℂ F x)
    (hl : ∀ i, ‖l i‖ = 1) (hi : Function.Injective l) (he : ∀ i, F (l i) = L) :
    ∀ x : ℂ, x ≠ 0 → F x = L := by
  obtain ⟨x,hx,k,hk,ht⟩ := subseq_unit hl
  have hc : IsPreconnected ({(0:ℂ)}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp) (0:ℂ)).2
  have hF : AnalyticOnNhd ℂ F ({(0:ℂ)}ᶜ : Set ℂ) := fun z hz ↦ hf _ hz
  have hh : ∃ᶠ z in 𝓝[≠] x, F z = L :=
    (inj_lim (hi.comp hk.injective) ht).frequently
      (Eventually.of_forall fun i ↦ he (k i)).frequently
  exact fun _ hn ↦ hF.eqOn_of_preconnected_of_frequently_eq (g := fun _ ↦ L)
    (fun _ _ ↦ analyticAt_const) hc (show x ∈ {(0:ℂ)}ᶜ from unz hx) hh hn

private theorem extend_mom {s q : ℂ} {n : ℕ} {L : ℝ} {l : ℕ → ℂ}
    (hl : ∀ i, ‖l i‖ = 1) (hi : Function.Injective l)
    (he : ∀ i, mom (S s q (l i)) (U s q (l i)) 1 n = L) :
    ∀ z : ℂ, ‖z‖ = 1 → mom (S s q z) (U s q z) 1 n = L := by
  let f := fun z ↦ mom (sigma s q z) (ups s q z) 1 n
  have hf : ∀ z : ℂ, z ≠ 0 → AnalyticAt ℂ f z := by
    intro z hz
    apply mom_analytic (s := sigma s q) (u := ups s q) (h := fun _ ↦ 1)
    · unfold sigma H G; fun_prop (disch := exact hz)
    · unfold ups H G; fun_prop (disch := exact hz)
    · exact analyticAt_const
  have hcast (z : ℂ) (hz : ‖z‖ = 1) :
      ((mom (S s q z) (U s q z) 1 n : ℝ) : ℂ) = f z := by
    obtain ⟨hs,hu⟩ := real_vals s q hz
    rw [mom_cast,ofReal_one,← hs,← hu]
  have hm : ∀ i, f (l i) = (L:ℂ) := fun i ↦ by rw [← hcast _ (hl i),he]
  intro z hz
  exact ofReal_injective ((hcast z hz).trans (extend_unit hf hl hi hm _ (unz hz)))

private theorem equal_U {s q : ℂ} {n : ℕ} {L : ℝ} (hn : 2 ≤ n)
    (hm : ∀ z : ℂ, ‖z‖ = 1 → mom (S s q z) (U s q z) 1 n = L)
    {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hp : 0 < S s q x) (he : S s q x = S s q y) : U s q x = U s q y := by
  have ht : ‖H s q x‖ < 3 := by unfold S at hp; nlinarith
  have ht' : ‖H s q y‖ < 3 := by rw [he] at hp; unfold S at hp; nlinarith
  have eq := (hm x hx).trans (hm y hy).symm
  rcases lt_trichotomy (U s q x) (U s q y) with h | h | h
  · have hh := step_mono _ (norm_nonneg _) ht' _ _ h (U_bound s q hy) n hn
    rw [he] at eq
    exact False.elim (hh.ne eq.symm)
  · exact h
  · have hh := step_mono _ (norm_nonneg _) ht _ _ h (U_bound s q hx) n hn
    rw [← he] at eq
    exact False.elim (hh.ne eq)

private theorem unit_normalize {x : ℂ} (h : x ≠ 0) :
    ∃ l : ℂ, ‖l‖ = 1 ∧ x/l = (‖x‖ : ℂ) := by
  have nx := norm_pos_iff.mpr h
  refine ⟨x/(‖x‖:ℂ),by simp [div_self nx.ne'],?_⟩
  have h' := ofReal_ne_zero.mpr nx.ne'
  field_simp

private theorem sq_nonzero {s q : ℂ} {n : ℕ} {L : ℝ} (hn : 2 ≤ n)
    (hm : ∀ z : ℂ, ‖z‖ = 1 → mom (S s q z) (U s q z) 1 n = L)
    (hne : s ≠ 0 ∨ q ≠ 0) {l : ℂ} (hl : ‖l‖ = 1) (hp : 0 < S s q l) :
    s*q ≠ 0 := by
  intro eq
  rcases mul_eq_zero.mp eq with h | h
  · subst s
    have hq : q ≠ 0 := hne.resolve_left (by simp)
    have hq' : (q:ℂ)^3 ≠ 0 := pow_ne_zero 3 hq
    obtain ⟨u,hu,he⟩ := unit_normalize hq'
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq u (show 0 < 2 by norm_num)
    have hz' : ‖z‖ = 1 := by
      have h : ‖z‖^2 = 1 := by rw [← norm_pow,hz,hu]
      nlinarith [norm_nonneg z]
    have hi : ‖I*z‖ = 1 := by simp [hz']
    have hS (w : ℂ) (hw : ‖w‖ = 1) : S 0 q w = 9-‖q‖^2 := by simp [S,H,hw]
    rw [hS l hl] at hp
    have e := equal_U hn hm hz' hi (by rwa [hS z hz']) (by rw [hS z hz',hS _ hi])
    have h1 (w : ℂ) (hw : ‖w‖ = 1) :
        U 0 q w = 27 - 18*‖q‖^2 - (‖q‖^2)^2 + 8*(conj q ^ 3 * w^2).re := by
      have nw := unz hw
      have et : (conj q * w)^3 / w = conj q^3 * w^2 := by field_simp
      simp [U,H,hw,et]
    have eh : conj q ^ 3 * u = (‖q^3‖:ℂ) := by
      have et := congrArg (starRingEnd ℂ) he
      rwa [map_div₀,map_pow,conj_ofReal,eq_inv_of_mul_eq_one_right (uc hu),div_inv_eq_mul] at et
    rw [h1 z hz',h1 _ hi,mul_pow,I_sq,hz,eh,show conj q^3*(-1*u) = -↑‖q^3‖ by
      rw [← eh]; ring,neg_re,ofReal_re] at e
    linarith [norm_pos_iff.mpr hq']
  · subst q
    have hs : s ≠ 0 := hne.resolve_right (by simp)
    have hs' := pow_ne_zero 3 hs
    obtain ⟨z,hz,he⟩ := unit_normalize hs'
    have hz' : ‖-z‖ = 1 := by rw [norm_neg,hz]
    simp [S,H] at hp
    have e := equal_U hn hm hz hz' (by simpa [S,H] using hp) (by simp [S,H])
    simp [U,H,div_neg,he] at e
    rw [← ofReal_pow,ofReal_re,← norm_pow] at e
    linarith [norm_pos_iff.mpr hs']

/-! ## From reflection to a polynomial identity

Reflection conjugates tau. The symmetric average of U under this reflection is quadratic
in S. Surjectivity of sigma makes the resulting identity valid at every complex S. -/

private def centerS (s q : ℂ) : ℝ := 9-‖s‖^2-‖q‖^2
private def tau (s q l : ℂ) := conj (s*q)*l
private def reflect (s q l : ℂ) := conj (tau s q l)/conj (s*q)

private theorem sigma_exp {s q l : ℂ} (hl : l ≠ 0) :
    sigma s q l = (centerS s q:ℂ) - tau s q l - s*q/l := by
  unfold sigma H G centerS tau
  simp only [ofReal_sub,ofReal_ofNat,map_mul,← normSq_eq_norm_sq,← Complex.mul_conj]
  apply mul_right_cancel₀ hl
  field_simp
  ring

private theorem tau_sum (s q : ℂ) {l : ℂ} (hl : ‖l‖ = 1) :
    tau s q l + conj (tau s q l) = ((centerS s q - S s q l : ℝ) : ℂ) := by
  rw [ofReal_sub,← (real_vals s q hl).1,sigma_exp (unz hl)]
  have he : conj (tau s q l) = s*q/l := by
    rw [tau,map_mul,starRingEnd_self_apply,eq_inv_of_mul_eq_one_right (uc hl),div_eq_mul_inv]
  rw [he]; ring

private theorem refl_tau {s q l : ℂ} (hn : s*q ≠ 0) (hl : ‖l‖ = 1) :
    ‖reflect s q l‖ = 1 ∧ tau s q (reflect s q l) = conj (tau s q l) ∧
      S s q (reflect s q l) = S s q l := by
  have nd : conj (s*q) ≠ 0 := by simpa using hn
  have hu : ‖reflect s q l‖ = 1 := by
    rw [reflect,norm_div,norm_conj,tau,norm_mul,hl,mul_one,
      div_self (norm_ne_zero_iff.mpr nd)]
  have he : tau s q (reflect s q l) = conj (tau s q l) := mul_div_cancel₀ _ nd
  have e := tau_sum s q hu
  rw [he,starRingEnd_self_apply,add_comm,tau_sum s q hl] at e
  exact ⟨hu,he,by linarith [ofReal_injective e]⟩

private theorem quadratic_reduction {s q : ℂ} {n : ℕ} {L : ℝ} (hn : 2 ≤ n)
    (hm : ∀ z : ℂ, ‖z‖ = 1 → mom (S s q z) (U s q z) 1 n = L)
    (h : s*q ≠ 0) :
    ∃ a b c : ℝ, ∀ l : ℂ, ‖l‖ = 1 → 0 < S s q l →
      U s q l = c*(S s q l)^2+b*S s q l+a := by
  let A := (conj q)^3 / (conj (s*q))^2
  let B := 3*s*conj q^2/conj (s*q)
  let C := 3*s^2*conj q
  let D := s^3/(s*q)
  let T := centerS s q
  let k := ‖s*q‖^2
  let P := fun x : ℝ ↦ 27 - 18*(9-x) - (9-x)^2 +
    4 * (A.re * ((T-x)^2-2*k) + (B+D).re*(T-x)+2*C.re)
  have he (l : ℂ) (hl : ‖l‖ = 1) :
      H s q l ^ 3 / l =
        A*tau s q l ^ 2+B*tau s q l+C+D*conj (tau s q l) := by
    have e : conj (tau s q l) = s*q/l := by
      rw [tau,map_mul,starRingEnd_self_apply,eq_inv_of_mul_eq_one_right (uc hl),div_eq_mul_inv]
    have nd : conj (s*q) ≠ 0 := by simpa using h
    have nl := unz hl
    rw [e]
    unfold A B C D tau H
    have ns := left_ne_zero_of_mul h
    have nq := right_ne_zero_of_mul h
    field_simp; ring
  have hp (l : ℂ) (hl : ‖l‖ = 1) (hs : 0 < S s q l) : U s q l = P (S s q l) := by
    obtain ⟨hu,ht,hr⟩ := refl_tau h hl
    have hu' := equal_U hn hm hl hu hs hr.symm
    have heq : tau s q l * conj (tau s q l) = (k:ℂ) := by
      rw [Complex.mul_conj,normSq_eq_norm_sq]
      simp [tau,k,hl]
    have e : H s q l ^ 3 / l + H s q (reflect s q l)^3 / reflect s q l =
        A*((((T-S s q l)^2-2*k:ℝ):ℂ)) + (B+D)*((T-S s q l:ℝ):ℂ)+2*C := by
      rw [he l hl,he _ hu,ht,starRingEnd_self_apply,ofReal_sub,ofReal_pow,ofReal_mul,
        ofReal_ofNat,← heq,← tau_sum s q hl]
      ring
    have em := congrArg Complex.re e
    simp only [add_re,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero] at em
    norm_num at em
    have ee : ‖H s q (reflect s q l)‖^2 = ‖H s q l‖^2 := by unfold S at hr; linarith
    unfold U at hu' ⊢
    rw [ee] at hu'
    unfold P
    rw [show 9-S s q l = ‖H s q l‖^2 by unfold S; ring,add_re B D]
    linarith
  refine ⟨P 0,(P 1-P (-1))/2,(P 1+P (-1))/2-P 0,fun l hl hs ↦ ?_⟩
  rw [hp l hl hs]
  unfold P; ring

private theorem sigma_surj {s q : ℂ} (h : s*q ≠ 0) (x : ℂ) :
    ∃ l : ℂ, l ≠ 0 ∧ sigma s q l = x := by
  let a := conj (s*q)
  let b := x-(centerS s q:ℂ)
  have na : a ≠ 0 := by simpa [a] using h
  obtain ⟨d,hd⟩ := IsAlgClosed.exists_pow_nat_eq (b^2-4*a*(s*q)) (show 0 < 2 by norm_num)
  let l := (-b+d)/(2*a)
  have e : a*l^2+b*l+s*q = 0 := by
    unfold l; field_simp; linear_combination hd
  have ne : l ≠ 0 := by intro hl; rw [hl] at e; simp [h] at e
  refine ⟨l,ne,?_⟩
  rw [sigma_exp ne]
  apply mul_right_cancel₀ ne
  rw [sub_mul,div_mul_cancel₀ _ ne]
  unfold tau; unfold b a at e
  linear_combination -e

private theorem no_high {s q : ℂ} {n : ℕ} {L : ℝ} {l : ℕ → ℂ}
    (hn : 3 ≤ n) (hl : ∀ i, ‖l i‖ = 1) (hi : Function.Injective l)
    (hne : s ≠ 0 ∨ q ≠ 0) (hL : 0 < L)
    (hp : ∀ i, 0 < S s q (l i) ∧ U s q (l i) ≤ S s q (l i)^2/3)
    (he : ∀ i, mom (S s q (l i)) (U s q (l i)) 1 n = L) : False := by
  have hm := extend_mom hl hi he
  have hn' : 2 ≤ n := by omega
  have h := sq_nonzero hn' hm hne (hl 0) (hp 0).1
  obtain ⟨a,b,c,hp'⟩ := quadratic_reduction hn' hm h
  let f := fun z : ℂ ↦ mom (sigma s q z) ((c:ℂ)*(sigma s q z)^2+b*sigma s q z+a) 1 n
  have hf : ∀ z : ℂ, z ≠ 0 → AnalyticAt ℂ f z := by
    intro z hz
    have hs : AnalyticAt ℂ (sigma s q) z := by unfold sigma H G; fun_prop (disch := exact hz)
    exact mom_analytic (s := sigma s q) (u := fun z ↦ (c:ℂ)*(sigma s q z)^2+b*sigma s q z+a)
      (h := fun _ ↦ 1) hs (by fun_prop) analyticAt_const _
  have ha (i) : f (l i) = (L:ℂ) := by
    have hh := congrArg Complex.ofReal (he i)
    rw [mom_cast,hp' _ (hl i) (hp i).1] at hh
    push_cast at hh
    unfold f; rw [(real_vals s q (hl i)).1]
    exact hh
  have hb := (hp 0).2
  rw [hp' _ (hl 0) (hp 0).1] at hb
  apply impossible_quad hn hL (hp 0).1 hb
  intro z
  obtain ⟨w,hw,rfl⟩ := sigma_surj h z
  exact extend_unit hf hl hi ha w hw

/-! ## Unordered triples and physical distances

The vertex product determines the entire unordered triple by the cubic pencil. -/

private theorem cubic_mem {s q z u v : ℂ} (h : Fit s q z u v) (x : ℂ) :
    x ∈ ({z,u,v} : Set ℂ) ↔
      x^3 - (s+conj q*(z*u*v))*x^2 + (q+conj s*(z*u*v))*x - z*u*v = 0 := by
  rw [← h.sum,← h.pair,
    show x^3 - (z+u+v)*x^2 + (u*v+v*z+z*u)*x-z*u*v = (x-z)*(x-u)*(x-v) by ring]
  simp [mul_eq_zero,sub_eq_zero,or_assoc]

private theorem same_vertices {s q z u v w a b : ℂ} (h : Fit s q z u v)
    (h' : Fit s q w a b) (he : z*u*v = w*a*b) (O d : ℂ) (R : ℝ) :
    vertices O d R z u v = vertices O d R w a b := by
  have eq : ({z,u,v} : Set ℂ) = {w,a,b} := by
    ext x; rw [cubic_mem h,cubic_mem h',he]
  have ev (i j k : ℂ) : vertices O d R i j k =
      (fun x : ℂ ↦ O+R*d*x) '' ({i,j,k} : Set ℂ) := by
        simp only [vertices,image_insert_eq,image_singleton]
  rw [ev,ev w,eq]

private theorem actual_scale (O : ℂ) {d : ℂ} (hd : ‖d‖ = 1) {R : ℝ} (hr : 0 < R) (p : ℝ) (z u v : ℂ) :
    J p (O+R*d*z) (O+R*d*u) (O+R*d*v) = (R/2)^p * total (p/2) z u v := by
  have hm (a b c : ℂ) :
      median (O+R*d*a) (O+R*d*b) (O+R*d*c) ^ p = (R/2)^p * Y a b c ^ (p/2) := by
    have he : (O+R*d*a) - ((O+R*d*b)+(O+R*d*c))/2 = ((R/2:ℝ):ℂ) * d * (2*a-b-c) := by
      push_cast; ring
    unfold median Y
    rw [he,norm_mul,norm_mul,hd,mul_one,norm_real,Real.norm_eq_abs,abs_of_pos (by positivity),
      Real.mul_rpow (by positivity) (norm_nonneg _),
      ← Real.rpow_natCast_mul (norm_nonneg _) 2,show (↑(2:ℕ):ℝ)*(p/2)=p by push_cast; ring]
  unfold J total
  rw [hm,hm,hm,mul_add,mul_add]

/-- Negative answer to the median question after Corollary 12.1 of arXiv:2612.47043.
A positive exponent with an invariant median power sum is 2 or 4, unless the conic
is the concentric circle of half the outer radius. -/
theorem median_power_classification (C : CentralConic) (O d : ℂ) (R p L : ℝ) (hd : ‖d‖ = 1)
    (hr : 0 < R) (hp : 0 < p)
    (hne : ¬ (C.m = 0 ∧ C.A = 1/4 ∧ C.B = 1/4))
    (h : Invariant C O d R p L) : p = 2 ∨ p = 4 := by
  classical
  unfold Invariant at h
  let T := h.natEmbedding _
  have hT (i : ℕ) := (T i).property
  choose z u v hmem he hJ using hT
  let l := fun i ↦ z i*u i*v i
  have hf (i) := (member_fit (hmem i)).1
  have ha := (member_fit (hmem 0)).2
  have hn := axis_ne ha hne
  have hi : Function.Injective l := by
    intro i j e
    apply T.injective
    exact Subtype.ext ((he i).symm.trans
      ((same_vertices (hf i) (hf j) e O d R).trans (he j)))
  have hl (i) : ‖l i‖ = 1 := by simp [l,(hf i).hz,(hf i).hu,(hf i).hv]
  let K := L/(R/2)^p
  have hK (i) : total (p/2) (z i) (u i) (v i) = K := by
    apply (eq_div_iff (Real.rpow_pos_of_pos (by positivity : 0 < R/2) p).ne').2
    rw [mul_comm,← actual_scale O hd hr,hJ]
  have hk : 0 < K := by
    have hn0 : z 0 ≠ u 0 := (hmem 0).2.2.2.1
    have hy := Y_pos (hf 0).hz (hf 0).hu (hf 0).hv (fun e ↦ hn0 e.1)
    rw [← hK 0]
    unfold total
    exact add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hy _)
        (Real.rpow_nonneg (sq_nonneg _) _)) (Real.rpow_nonneg (sq_nonneg _) _)
  have hseq : FitSeq (ss C) (qq C) (p/2) K z u v := ⟨hf,hK,hi⟩
  obtain ⟨n,en⟩ := integer_beta ha hn (by positivity) hk hseq
  by_cases hhigh : 3 ≤ n
  · exfalso
    have hb (i) := (hf i).bounds (hmem i).2.2.2.1
    refine no_high hhigh hl hi hn (show 0 < (2:ℝ)^n*K by positivity) hb ?_
    intro i
    rw [(hf i).moments, ← hK i,en]
    simp only [total,Real.rpow_natCast,mul_pow,mul_add]
  · have hn' : 0 < n := by exact_mod_cast (show 0 < (n:ℝ) by linarith)
    have hn'' : n = 1 ∨ n = 2 := by omega
    rcases hn'' with rfl | rfl
    · left; norm_num at en; linarith
    · right; norm_num at en; linarith

#print axioms median_power_classification

end MedianPowers
