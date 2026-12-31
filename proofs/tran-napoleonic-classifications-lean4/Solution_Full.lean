import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- A direct model over the reals. See question_8_2, hyperbolic_families,
-- question_8_3, compare_centres and spherical_collapse for the main results.
-- All positions are actual triples, with Lorentzian time coordinate first.
noncomputable section
namespace Tran
set_option autoImplicit false

/-- Position vectors with time coordinate first in the hyperbolic model. -/
@[ext] structure V where
  t : ℝ
  u : ℝ
  v : ℝ

def dot (s : ℝ) (X Y : V) : ℝ := X.t * Y.t + s * (X.u * Y.u + X.v * Y.v)
def det (A B C : V) : ℝ :=
  A.t * (B.u * C.v - B.v * C.u) +
  A.u * (B.v * C.t - B.t * C.v) +
  A.v * (B.t * C.u - B.u * C.t)
def normal (s : ℝ) (B C : V) : V :=
  ⟨B.u * C.v - B.v * C.u, s * (B.v * C.t - B.t * C.v), s * (B.t * C.u - B.u * C.t)⟩
def Sign (e : ℝ) := e = 1 ∨ e = -1
def gram (p q r : ℝ) := 1 + 2*p*q*r - p^2 - q^2 - r^2

variable {s e p q r b n m a : ℝ} {A B C X Y : V}

theorem Sign.sq (h : Sign e) : e^2 = 1 := by
  rcases h with h | h <;> rw [h] <;> norm_num

theorem Sign.nz (h : Sign e) : e ≠ 0 := by
  rcases h with h | h <;> rw [h] <;> norm_num

theorem comm (s : ℝ) (A B : V) : dot s A B = dot s B A := by unfold dot; ring
theorem rot (A B C : V) : det A B C = det B C A := by unfold det; ring

theorem dual (hs : Sign s) (X B C : V) : dot s X (normal s B C) = det X B C := by
  rcases hs with h | h <;> rw [h] <;> unfold dot normal det <;> dsimp <;> ring

theorem cross (hs : Sign s) (A B C X : V) :
    dot s (normal s A B) (normal s C X) =
    dot s A C * dot s B X - dot s A X * dot s B C := by
  rcases hs with h | h <;> rw [h] <;> simp only [dot, normal] <;> ring

set_option maxHeartbeats 1200000 in
theorem mixed (hs : Sign s) (X Y B C : V) :
    det X B C * det Y B C =
    dot s X Y * (dot s B B * dot s C C - dot s B C ^ 2) -
    dot s X B * (dot s Y B * dot s C C - dot s Y C * dot s B C) -
    dot s X C * (dot s Y C * dot s B B - dot s Y B * dot s B C) := by
  rcases hs with h | h <;> rw [h] <;> unfold det dot <;> ring

theorem gram_id (hs : Sign s) (ha : dot s A A = 1) (hb : dot s B B = 1)
    (hc : dot s C C = 1) :
    det A B C ^ 2 = gram (dot s B C) (dot s C A) (dot s A B) := by
  rw [sq, mixed hs, ha, hb, hc, comm s C A]
  unfold gram
  ring

structure Base (s p : ℝ) (B C : V) : Prop where
  sig : Sign s
  bb : dot s B B = 1
  cc : dot s C C = 1
  bc : dot s B C = p
  plus : 0 < 1+p
  ne : 1-p ≠ 0

/-- Orthogonal components, recorded by scalar products and a signed volume. -/
structure Foot (p b n : ℝ) (s : ℝ) (B C X : V) : Prop where
  xb : dot s X B = b
  xc : dot s X C = b
  vol : det X B C = (1-p)*n

theorem Foot.proj (u : Base s p B C) (f : Foot p b n s B C X) (Y : V) :
    (1+p) * dot s X Y = b * (dot s Y B + dot s Y C) + n * det Y B C := by
  have h := mixed u.sig X Y B C
  rw [u.bb, u.cc, u.bc, f.xb, f.xc, f.vol] at h
  apply mul_left_cancel₀ u.ne
  linear_combination -h

theorem Foot.unit (u : Base s p B C) (f : Foot p b n s B C X)
    (h : 2*b^2+(1-p)*n^2=1+p) : dot s X X = 1 := by
  have w := f.proj u X
  rw [f.xb, f.xc, f.vol] at w
  apply mul_left_cancel₀ u.plus.ne'
  linear_combination w + h

theorem Foot.unique (u : Base s p B C) (f : Foot p b n s B C X)
    (g : Foot p b n s B C Y) : X = Y := by
  have w (Z : V) : dot s X Z = dot s Y Z :=
    mul_left_cancel₀ u.plus.ne' ((f.proj u Z).trans (g.proj u Z).symm)
  have w₁ := w ⟨1,0,0⟩
  have w₂ := w ⟨0,1,0⟩
  have w₃ := w ⟨0,0,1⟩
  simp only [dot, mul_one, mul_zero, zero_add, add_zero] at w₁ w₂ w₃
  exact V.ext w₁ (mul_left_cancel₀ u.sig.nz w₂) (mul_left_cancel₀ u.sig.nz w₃)

def build (s p b n : ℝ) (B C : V) : V :=
  let N := normal s B C
  ⟨(b*(B.t+C.t)+n*N.t)/(1+p), (b*(B.u+C.u)+n*N.u)/(1+p),
    (b*(B.v+C.v)+n*N.v)/(1+p)⟩

theorem build_foot (u : Base s p B C) (b n : ℝ) : Foot p b n s B C (build s p b n B C) := by
  have h (Y : V) : (1+p)*dot s (build s p b n B C) Y =
      b * (dot s Y B + dot s Y C) + n * det Y B C := by
    rw [← dual u.sig]
    have hp := u.plus.ne'
    simp only [build, dot]
    field_simp
    ring
  constructor
  · have h₁ := h B
    rw [u.bb, u.bc, show det B B C = 0 by unfold det; ring] at h₁
    apply mul_left_cancel₀ u.plus.ne'
    linear_combination h₁
  · have h₂ := h C
    rw [u.cc, comm s C B, u.bc, show det C B C = 0 by unfold det; ring] at h₂
    apply mul_left_cancel₀ u.plus.ne'
    linear_combination h₂
  · have h₃ := h (normal s B C)
    rw [comm s _ B, comm s _ C, dual u.sig B, dual u.sig C,
      show det B B C = 0 by unfold det; ring, show det C B C = 0 by unfold det; ring,
      ← dual u.sig (normal s B C), cross u.sig, comm s C B, u.bc, u.bb, u.cc,
      dual u.sig] at h₃
    apply mul_left_cancel₀ u.plus.ne'
    linear_combination h₃

theorem product (u : Base s p B C) (v : Base s q C A) (wr : dot s A B = r)
    (fx : Foot p b n s B C X) (fy : Foot q a m s C A Y) :
    (1+p)*(1+q)*dot s X Y = b*a*(1+p+q+r) + (b*m+n*a)*det A B C + n*m*(p*q-r) := by
  have t := fy.proj v B
  rw [u.bc, comm s B A, wr, ← rot A B C] at t
  have j := fy.proj v (normal s B C)
  rw [comm s _ C, comm s _ A, dual u.sig C, dual u.sig A,
    show det C B C = 0 by unfold det; ring, ← dual u.sig (normal s B C),
    cross u.sig, comm s B A, wr, u.bc, v.bc, u.cc, dual u.sig] at j
  have l := fx.proj u Y
  rw [fy.xb] at l
  linear_combination (1+q)*l + b*t + n*j

end Tran

namespace Tran
set_option autoImplicit false
open Real

variable {s p q r c k x y z e : ℝ} {A B C X Y Z : V}

structure Angle (c k : ℝ) : Prop where
  cp : 0 < c
  cl : c < 1
  kp : 0 < k
  unit : k^2 = 1-c^2

theorem angle {β : ℝ} (a : 0 < β) (b : β < π/2) : Angle (cos β) (sin β) := by
  have t := Real.pi_pos
  refine ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith, b⟩, ?_,
    Real.sin_pos_of_pos_of_lt_pi a (by linarith), ?_⟩
  · have h := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) (by linarith : β ≤ π) a
    simpa using h
  · linarith [Real.sin_sq_add_cos_sq β]

def side (c x : ℝ) := 2*c^2*(1+x^2)-1
def coord (c p : ℝ) := √((1+p)/(2*c^2)-1)
def allowed (s c p : ℝ) := 2*c^2-1 < p ∧ 0 < s*(1-p)
def On (s : ℝ) (A : V) := dot s A A = 1 ∧ (s = -1 → 0 < A.t)

structure Input (s c : ℝ) (A B C : V) : Prop where
  sig : Sign s
  a : On s A
  b : On s B
  d : On s C
  ori : 0 < det A B C
  bc : allowed s c (dot s B C)
  ca : allowed s c (dot s C A)
  ab : allowed s c (dot s A B)

theorem side_coord (cc : 0 < c) (h : 2*c^2-1 < p) :
    0 < coord c p ∧ side c (coord c p) = p := by
  have w : 0 < 2*c^2 := by positivity
  have j : 0 < (1+p)/(2*c^2)-1 := sub_pos.mpr ((lt_div_iff₀ w).mpr (by linarith))
  refine ⟨Real.sqrt_pos.mpr j, ?_⟩
  unfold side coord
  rw [Real.sq_sqrt j.le]
  field_simp
  ring

theorem side_inj (cc : 0 < c) (hx : 0 < x) (hy : 0 < y) :
    side c x = side c y ↔ x=y := by
  constructor
  · intro h
    unfold side at h
    have w : 2*c^2 ≠ 0 := by positivity
    have t := mul_left_cancel₀ w (sub_left_injective h)
    nlinarith
  · rintro rfl
    rfl

theorem coord_side (cc : 0 < c) (hx : 0 < x) : coord c (side c x) = x := by
  have h : 2*c^2-1 < side c x := by
    unfold side
    nlinarith [show 0 < c^2*x^2 by positivity]
  exact (side_inj cc (side_coord cc h).1 hx).mp (side_coord cc h).2

theorem strict_arc {β : ℝ} (a : 0 < β) (b : β < π/2) :
    allowed 1 (cos β) p ↔ 0 < arccos p ∧ arccos p < 2*β := by
  have t := Real.arccos_cos (by linarith : 0 ≤ 2*β) (by linarith)
  rw [Real.cos_two_mul] at t
  rw [Real.arccos_pos]
  constructor
  · rintro ⟨lo,hi⟩
    refine ⟨by linarith, ?_⟩
    have w := Real.arccos_lt_arccos (by nlinarith [sq_nonneg (cos β)]) lo (by linarith)
    exact w.trans_eq t
  · rintro ⟨hi,w⟩
    refine ⟨?_,by linarith⟩
    by_contra! h
    exact w.not_ge (t ▸ Real.arccos_le_arccos h : 2*β ≤ arccos p)

theorem light (X Y : V) (hx : dot (-1) X X = 1) (hy : dot (-1) Y Y = 1) :
    (X.t*Y.t-1)^2 - (X.u*Y.u+X.v*Y.v)^2 =
    (X.t-Y.t)^2+(X.u*Y.v-X.v*Y.u)^2 := by
  unfold dot at hx hy
  linear_combination (Y.t^2-1)*hx + (X.u^2+X.v^2)*hy

theorem future (hx : dot (-1) X X = 1) (hy : On (-1) Y) (hp : 0 < dot (-1) X Y) :
    0 < X.t := by
  have j := light X Y hx hy.1
  have f := hy.2 rfl
  have d := hy.1
  unfold dot at hx hp d
  by_contra! w
  have l : X.t*Y.t ≤ -1 := by
    have l₁ : X.t ≤ -1 := by nlinarith [sq_nonneg X.u,sq_nonneg X.v]
    have l₂ : 1 ≤ Y.t := by nlinarith [sq_nonneg Y.u,sq_nonneg Y.v]
    nlinarith
  have r : (X.u*Y.u+X.v*Y.v)^2 < (X.t*Y.t)^2 := by
    nlinarith only [j, sq_nonneg (X.u*Y.v-X.v*Y.u), hx, d,
      sq_nonneg X.u, sq_nonneg X.v, sq_nonneg Y.u, sq_nonneg Y.v]
  nlinarith only [l,r,hp]

theorem lorentz (hx : On (-1) X) (hy : On (-1) Y) :
    1 ≤ dot (-1) X Y ∧ (dot (-1) X Y = 1 → X = Y) := by
  have j := light X Y hx.1 hy.1
  have a := hx.1
  have b := hy.1
  have tx := hx.2 rfl
  have ty := hy.2 rfl
  unfold dot at a b ⊢
  have h₁ : 1 ≤ X.t := by nlinarith [sq_nonneg X.u,sq_nonneg X.v]
  have h₂ : 1 ≤ Y.t := by nlinarith [sq_nonneg Y.u,sq_nonneg Y.v]
  have h₃ : 0 ≤ X.t*Y.t-1 := by nlinarith
  constructor
  · nlinarith only [h₃, j, sq_nonneg (X.t-Y.t), sq_nonneg (X.u*Y.v-X.v*Y.u)]
  · intro w
    have g : X.t*Y.t-1 = X.u*Y.u+X.v*Y.v := by linarith
    rw [g] at j
    have t : X.t=Y.t := by nlinarith [sq_nonneg (X.u*Y.v-X.v*Y.u)]
    rw [t] at a w
    exact V.ext t (by nlinarith [sq_nonneg (X.v-Y.v)]) (by nlinarith [sq_nonneg (X.u-Y.u)])

theorem sphere_eq (hx : dot 1 X X = 1) (hy : dot 1 Y Y = 1) :
    dot 1 X Y ≤ 1 ∧ (dot 1 X Y = 1 → X=Y) := by
  unfold dot at *
  have l := sq_nonneg (X.t-Y.t)
  have m := sq_nonneg (X.u-Y.u)
  have n := sq_nonneg (X.v-Y.v)
  exact ⟨by nlinarith, fun h => V.ext (by nlinarith) (by nlinarith) (by nlinarith)⟩

theorem realize (hs : Sign s)
    (hp : allowed s c p) (hq : allowed s c q) (hr : allowed s c r)
    (hg : 0 < gram p q r) :
    ∃ A B C, Input s c A B C ∧ dot s B C = p ∧ dot s C A = q ∧ dot s A B = r := by
  have wr := hr.2
  have ar := hr.1
  have rp : 0 < 1+r := by nlinarith
  let w := √(s*(1-r^2))
  let d := √(gram p q r)
  have ww : 0 < s*(1-r^2) := by nlinarith [mul_pos wr rp]
  have wp : 0 < w := Real.sqrt_pos.mpr ww
  have ws : w^2 = s*(1-r^2) := Real.sq_sqrt ww.le
  have dp : 0 < d := Real.sqrt_pos.mpr hg
  have ds : d^2 = gram p q r := Real.sq_sqrt hg.le
  let A : V := ⟨1,0,0⟩
  let B : V := ⟨r,w,0⟩
  let C : V := ⟨q,s*(p-q*r)/w,d/w⟩
  have bc : dot s B C = p := by
    simp only [B,C,dot]
    field_simp
    linear_combination w*(p-q*r)*hs.sq
  have ca : dot s C A = q := by simp [C,A,dot]
  have ab : dot s A B = r := by simp [A,B,dot]
  refine ⟨A,B,C,⟨hs,⟨by simp [A,dot],fun _ => zero_lt_one⟩,⟨?_,?_⟩,⟨?_,?_⟩,?_,
    bc.symm ▸ hp,ca.symm ▸ hq,ab.symm ▸ hr⟩,bc,ca,ab⟩
  · simp only [B,dot]
    rw [← sq w, ws]
    linear_combination (1-r^2)*hs.sq
  · intro h
    rw [h] at wr
    change 0 < r
    linarith
  · simp only [C,dot]
    field_simp
    unfold gram at ds
    linear_combination (q^2-1)*ws + s*ds + s*(p-q*r)^2*hs.sq
  · intro h
    have l := hq.2
    rw [h] at l
    change 0 < q
    linarith
  · simp only [A,B,C,det]
    field_simp
    simpa using mul_pos wp dp

end Tran

namespace Tran
set_option autoImplicit false

variable {s c k e x y z p b n : ℝ} {A B C X Y : V}

structure Edge (s c x : ℝ) (B C : V) : Prop where
  base : Base s (side c x) B C
  pos : 0 < x
  dir : 0 < s*(1-side c x)
  onB : On s B
  onC : On s C

structure Config (s c x y z : ℝ) (A B C : V) : Prop where
  first : Edge s c x B C
  second : Edge s c y C A
  third : Edge s c z A B
  ori : 0 < det A B C

theorem Config.cyc (u : Config s c x y z A B C) : Config s c y z x B C A :=
  ⟨u.second,u.third,u.first,(rot A B C) ▸ u.ori⟩

theorem mkEdge (cc : 0 < c) (hs : Sign s) (hb : On s B) (hc : On s C)
    (h : allowed s c (dot s B C)) : Edge s c (coord c (dot s B C)) B C := by
  obtain ⟨hp, hh⟩ := side_coord cc h.1
  have w := h.2
  refine ⟨⟨hs,hb.1,hc.1,hh.symm,?_,?_⟩,hp,hh.symm ▸ w,hb,hc⟩
  · rw [hh]
    nlinarith [h.1]
  · rw [hh]
    exact right_ne_zero_of_mul w.ne'

theorem Input.cfg (u : Input s c A B C) (cc : 0 < c) :
    Config s c (coord c (dot s B C)) (coord c (dot s C A)) (coord c (dot s A B)) A B C :=
  ⟨mkEdge cc u.sig u.b u.d u.bc,mkEdge cc u.sig u.d u.a u.ca,
   mkEdge cc u.sig u.a u.b u.ab,u.ori⟩

theorem Config.gram (u : Config s c x y z A B C) :
    det A B C ^ 2 = Tran.gram (side c x) (side c y) (side c z) := by
  rw [gram_id u.first.base.sig u.second.base.cc u.first.base.bb u.first.base.cc,
    u.first.base.bc, u.second.base.bc, u.third.base.bc]

theorem Config.real (u : Config s c x y z A B C) (cc : 0<c) :
    Input s c A B C := by
  have w {P Q : V} {t : ℝ} (f : Edge s c t P Q) : allowed s c (dot s P Q) := by
    rw [f.base.bc]
    refine ⟨?_,f.dir⟩
    have t0 := f.pos
    unfold side
    nlinarith [show 0<c^2*t^2 by positivity]
  exact ⟨u.first.base.sig,u.second.onC,u.first.onB,u.first.onC,u.ori,
    w u.first,w u.second,w u.third⟩

theorem signed_sq {u v : ℝ} (h : u^2 = v^2) (hu : 0 < e*u) (hv : 0 < e*v) : u = v := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h|h
  · exact h
  · rw [h] at hu
    linarith

theorem getFoot (u : Base s p B C) (hx : dot s X X = 1) (hb : dot s X B = b)
    (hc : dot s X C = b) (hn : 2*b^2+(1-p)*n^2 = 1+p)
    (hd : e*det X B C < 0) (he : e*((1-p)*n) < 0) : Foot p b n s B C X := by
  refine ⟨hb,hc,signed_sq (e := -e) ?_ (by linarith) (by linarith)⟩
  rw [gram_id u.sig hx u.bb u.cc,u.bc,comm s C X,hc,hb]
  unfold gram
  linear_combination (p-1)*hn

def diff (P Q : V) : V := ⟨P.t-Q.t,P.u-Q.u,P.v-Q.v⟩
def tangent (X B : V) : V :=
  ⟨B.t-dot (-1) X B*X.t,B.u-dot (-1) X B*X.u,B.v-dot (-1) X B*X.v⟩

/-- Euclidean isosceles chord triangle. The angle is measured at D between B-D and C-D. -/
def Chord (c e : ℝ) (B C D : V) : Prop :=
  dot 1 D D = 1 ∧ 0 < dot 1 (diff B D) (diff B D) ∧
  dot 1 (diff B D) (diff B D) = dot 1 (diff C D) (diff C D) ∧
  dot 1 (diff B D) (diff C D) = c * dot 1 (diff B D) (diff B D) ∧ e * det D B C < 0

/-- Isosceles hyperbolic erection. The tangent metric on the future sheet is minus dot. -/
def Intrinsic (c e : ℝ) (B C X : V) : Prop :=
  On (-1) X ∧ 1 < dot (-1) X B ∧ dot (-1) X B = dot (-1) X C ∧
  - dot (-1) (tangent X B) (tangent X C) =
    (2*c^2-1) * (-dot (-1) (tangent X B) (tangent X B)) ∧ e * det X B C < 0

theorem diff_dot (X B C : V) (h : dot 1 X X=1) :
    dot 1 (diff B X) (diff C X) = dot 1 B C-dot 1 X B-dot 1 X C+1 := by
  simp only [dot,diff] at *
  linear_combination h

theorem tan_dot (X B C : V) (h : dot (-1) X X=1) :
    -dot (-1) (tangent X B) (tangent X C) =
    dot (-1) X B * dot (-1) X C - dot (-1) B C := by
  unfold tangent
  generalize hx : dot (-1) X B = t
  generalize hy : dot (-1) X C = u
  simp only [dot] at *
  linear_combination u*hx + t*hy - t*u*h

def sb (c x : ℝ) := c*(c*(1+x^2)-1)/(1-c)
def sn (c e x : ℝ) := -(e*c*x)/(1-c)
def hb (c k x : ℝ) := c*x/k
def hn (c k e : ℝ) := e*c/k

theorem chord_data (a : Angle c k) (he : Sign e) (f : Edge 1 c x B C) :
    2*(sb c x)^2 + (1-side c x)*(sn c e x)^2 = 1+side c x ∧
    e*((1-side c x)*sn c e x)<0 ∧
    2*(1-c)*sb c x = 1+side c x-2*c ∧ sb c x < 1 := by
  have t : 0 < 1-c := sub_pos.mpr a.cl
  have b : 0 < 1-side c x := by simpa using f.dir
  have l : 2*(1-c)*sb c x = 1+side c x-2*c := by
    unfold sb side
    field_simp
    ring
  refine ⟨?_,?_,l,?_⟩
  · unfold sb sn side
    rw [div_pow,div_pow,neg_sq,mul_pow (e*c),mul_pow e,he.sq]
    field_simp
    ring
  · have g : e*((1-side c x)*sn c e x) = -((1-side c x)*c*x/(1-c)) := by
      unfold sn
      linear_combination -((1-side c x)*c*x/(1-c))*he.sq
    rw [g]
    have cp := a.cp
    have xp := f.pos
    exact neg_neg_of_pos (by positivity)
  · nlinarith only [l,b,t]

theorem chord_iff (a : Angle c k) (he : Sign e) (f : Edge 1 c x B C) :
    Chord c e B C X ↔ Foot (side c x) (sb c x) (sn c e x) 1 B C X := by
  obtain ⟨hn₁,hn₂,t,l⟩ := chord_data a he f
  constructor
  · rintro ⟨d,_,i,j,o⟩
    rw [diff_dot _ _ _ d,diff_dot _ _ _ d,f.base.bb,f.base.cc] at i
    rw [diff_dot _ _ _ d,diff_dot _ _ _ d,f.base.bc,f.base.bb] at j
    have bc : dot 1 X B = dot 1 X C := by linarith
    rw [← bc] at j
    have b₁ : dot 1 X B = sb c x := by
      apply mul_left_cancel₀ (show 2*(1-c) ≠ 0 by have := a.cl; exact ne_of_gt (by linarith))
      linear_combination -j-t
    exact getFoot f.base d b₁ (bc.symm.trans b₁) hn₁ o hn₂
  · intro w
    have d := w.unit f.base hn₁
    refine ⟨d,?_,?_,?_,w.vol.symm ▸ hn₂⟩
    · rw [diff_dot _ _ _ d, f.base.bb, w.xb]
      linarith
    · rw [diff_dot _ _ _ d,diff_dot _ _ _ d,f.base.bb,f.base.cc,w.xb,w.xc]
    · rw [diff_dot _ _ _ d,diff_dot _ _ _ d,f.base.bc,f.base.bb,w.xb,w.xc]
      nlinarith only [t]

theorem hyp_data (a : Angle c k) (he : Sign e) (f : Edge (-1) c x B C) :
    2*(hb c k x)^2 + (1-side c x)*(hn c k e)^2 = 1+side c x ∧
    e*((1-side c x)*hn c k e)<0 ∧
    2*(1-c^2)*(hb c k x)^2 = side c x-(2*c^2-1) ∧ 1 < hb c k x := by
  have kp := a.kp
  have cp := a.cp
  have xp := f.pos
  have h := f.dir
  have j : 2*(1-c^2)*(hb c k x)^2 = side c x-(2*c^2-1) := by
    rw [← a.unit]
    unfold hb side
    field_simp
    ring
  refine ⟨?_,?_,j,?_⟩
  · unfold hb hn side
    rw [div_pow,div_pow,mul_pow e,he.sq]
    field_simp
    linear_combination -2*c^2*(1+x^2)*a.unit
  · have u : e*((1-side c x)*hn c k e) = (1-side c x)*c/k := by
      unfold hn
      linear_combination ((1-side c x)*c/k)*he.sq
    rw [u]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) cp) kp
  · have g : 0 < hb c k x := by unfold hb; positivity
    have b : 0 < 1-c^2 := by rw [← a.unit]; positivity
    have l : 1 < (hb c k x)^2 := by
      apply lt_of_mul_lt_mul_left _ b.le
      nlinarith only [j,h]
    nlinarith only [l,g]

theorem hyp_iff (a : Angle c k) (he : Sign e) (f : Edge (-1) c x B C) :
    Intrinsic c e B C X ↔ Foot (side c x) (hb c k x) (hn c k e) (-1) B C X := by
  obtain ⟨hn₁,hn₂,t,l⟩ := hyp_data a he f
  constructor
  · rintro ⟨d,v,i,j,o⟩
    rw [tan_dot _ _ _ d.1,tan_dot _ _ _ d.1,f.base.bc,f.base.bb,← i] at j
    have k0 : 0 < 1-c^2 := by rw [← a.unit]; exact sq_pos_of_pos a.kp
    have b₁ : dot (-1) X B = hb c k x := by
      have b₂ : (dot (-1) X B)^2 = (hb c k x)^2 := by
        apply mul_left_cancel₀ (show 2*(1-c^2) ≠ 0 by positivity)
        linear_combination j-t
      nlinarith only [b₂,v,l]
    exact getFoot f.base d.1 b₁ (i.symm.trans b₁) hn₁ o hn₂
  · intro w
    have d := w.unit f.base hn₁
    have b₁ : 1 < dot (-1) X B := by rw [w.xb]; exact l
    refine ⟨⟨d,fun _ => future d f.onB (by linarith)⟩,b₁,w.xb.trans w.xc.symm,?_,w.vol.symm ▸ hn₂⟩
    rw [tan_dot _ _ _ d,tan_dot _ _ _ d,f.base.bc,f.base.bb,w.xb,w.xc]
    nlinarith only [t]

theorem chord_exists (a : Angle c k) (he : Sign e) (f : Edge 1 c x B C) :
    ∃! D, Chord c e B C D := by
  have g := build_foot f.base (sb c x) (sn c e x)
  exact ⟨_,(chord_iff a he f).mpr g,fun _ h => ((chord_iff a he f).mp h).unique f.base g⟩

theorem hyp_exists (a : Angle c k) (he : Sign e) (f : Edge (-1) c x B C) :
    ∃! X, Intrinsic c e B C X := by
  have g := build_foot f.base (hb c k x) (hn c k e)
  exact ⟨_,(hyp_iff a he f).mpr g,fun _ h => ((hyp_iff a he f).mp h).unique f.base g⟩

end Tran

namespace Tran
set_option autoImplicit false

variable {s c k e x y z p q r d l m u v : ℝ} {A B C X Y Z : V}

def G (x y z : ℝ) := 1-(x*y+y*z+z*x)
def H (x y z : ℝ) := x+y+z-x*y*z
def R (c : ℝ) := 4*c^3
def alpha (c x y z : ℝ) := 1+side c x+side c y+side c z
def rad (x y z : ℝ) := G x y z ^ 2 + H x y z ^ 2
def areaSq (c x y z : ℝ) := gram (side c x) (side c y) (side c z)
def phaseL (c x y z d : ℝ) := (alpha c x y z * G x y z + d*H x y z)/rad x y z
def phaseM (c x y z d : ℝ) := (alpha c x y z * H x y z - d*G x y z)/rad x y z

theorem rad_eq (x y z : ℝ) : rad x y z = (1+x^2)*(1+y^2)*(1+z^2) := by
  unfold rad G H
  ring

theorem rad_pos (x y z : ℝ) : 0 < rad x y z := by rw [rad_eq]; positivity

theorem mass (c x y z : ℝ) :
    alpha c x y z ^ 2 + areaSq c x y z = R c ^2 * rad x y z := by
  rw [rad_eq]
  unfold alpha areaSq gram side R
  ring

structure Phase (c x y z d l m : ℝ) : Prop where
  re : alpha c x y z = l*G x y z+m*H x y z
  im : d = l*H x y z-m*G x y z
  circle : l^2 + m^2 = R c ^2

theorem Phase.cyc (w : Phase c x y z d l m) : Phase c y z x d l m := by
  have g : G y z x = G x y z := by unfold G; ring
  have h : H y z x = H x y z := by unfold H; ring
  have a : alpha c y z x = alpha c x y z := by unfold alpha; ring
  exact ⟨by rw [a,g,h,w.re], by rw [g,h,w.im], w.circle⟩

theorem phase_mk (hd : d^2 = areaSq c x y z) :
    Phase c x y z d (phaseL c x y z d) (phaseM c x y z d) := by
  have hp := (rad_pos x y z).ne'
  have t : alpha c x y z ^2 + d^2 = R c ^2 * rad x y z := by rw [hd, mass]
  constructor
  · unfold phaseL phaseM
    field_simp
    unfold rad
    ring
  · unfold phaseL phaseM
    field_simp
    unfold rad
    ring
  · unfold phaseL phaseM
    rw [div_pow,div_pow,← add_div, div_eq_iff (pow_ne_zero 2 hp)]
    unfold rad at *
    linear_combination (G x y z ^ 2 + H x y z ^ 2)*t

theorem Config.square (w : Config s c x y z A B C) (he : Sign e) :
    (e*det A B C)^2 = areaSq c x y z := by rw [mul_pow,he.sq,one_mul,w.gram]; rfl

theorem Phase.recover (w : Phase c x y z d l m) (od : 0 < e*d)
    (huv : u^2+v^2=R c ^2) :
    l=u ∧ m=v ↔ alpha c x y z = u*G x y z+v*H x y z ∧
                    0 < e*(u*H x y z-v*G x y z) := by
  constructor
  · rintro ⟨rfl,rfl⟩
    exact ⟨w.re,by rw [← w.im]; exact od⟩
  · rintro ⟨a,b⟩
    have j : l*G x y z+m*H x y z=u*G x y z+v*H x y z := w.re.symm.trans a
    have t : d^2=(u*H x y z-v*G x y z)^2 := by
      rw [w.im]
      linear_combination (G x y z ^ 2 + H x y z ^ 2)*(w.circle-huv) -
        (l*G x y z+m*H x y z+u*G x y z+v*H x y z)*j
    have i := signed_sq t od b
    rw [w.im] at i
    have nz := (rad_pos x y z).ne'
    constructor
    · apply mul_left_cancel₀ nz
      unfold rad
      linear_combination G x y z*j+H x y z*i
    · apply mul_left_cancel₀ nz
      unfold rad
      linear_combination H x y z*j-G x y z*i

theorem gram_filter (t : l^2 + m^2 = R c ^2)
    (w : alpha c x y z = l*G x y z+m*H x y z) :
    areaSq c x y z = (l*H x y z-m*G x y z)^2 := by
  have h := mass c x y z
  rw [w,← t] at h
  unfold rad at h
  linear_combination h

theorem orient (he : Sign e) (o : 0 < d) : 0 < e*(e*d) := by
  rw [← mul_assoc,← sq, he.sq, one_mul]
  exact o

def Equal (a b c : ℝ) : Prop := a=b ∧ b=c
def Equidistant (s : ℝ) (X Y Z : V) := Equal (dot s X Y) (dot s Y Z) (dot s Z X)
def Proper (s : ℝ) (X Y Z : V) := Equidistant s X Y Z ∧ det X Y Z ≠ 0

theorem input_eq (w : Config s c x y z A B C) (cc : 0<c) :
    Equidistant s A B C ↔ Equal x y z := by
  unfold Equidistant Equal
  rw [w.first.base.bc,w.second.base.bc,w.third.base.bc,
    side_inj cc w.third.pos w.first.pos,side_inj cc w.first.pos w.second.pos]
  exact ⟨fun h => ⟨h.2,h.2.symm.trans h.1.symm⟩,fun h => ⟨(h.1.trans h.2).symm,h.1⟩⟩

theorem equal_det (hs : Sign s) (hX : dot s X X = 1) (hY : dot s Y Y = 1) (hZ : dot s Z Z = 1)
    (w : Equidistant s X Y Z) :
    det X Y Z ^ 2 = (1-dot s X Y)^2*(1+2*dot s X Y) := by
  rw [gram_id hs hX hY hZ,← w.2,← w.1]
  unfold gram
  ring

theorem proper_s (hX : dot 1 X X = 1) (hY : dot 1 Y Y = 1) (hZ : dot 1 Z Z = 1)
    (w : Equidistant 1 X Y Z) :
    det X Y Z ≠ 0 ↔ -1/2 < dot 1 X Y ∧ dot 1 X Y < 1 := by
  have g := equal_det (Or.inl rfl) hX hY hZ w
  have l := (sphere_eq hX hY).1
  constructor
  · intro n
    have j : 0 < (1-dot 1 X Y)^2*(1+2*dot 1 X Y) := by rw [← g]; exact sq_pos_of_ne_zero n
    have h := pos_of_mul_pos_right j (sq_nonneg _)
    have i : 1-dot 1 X Y ≠ 0 := by intro z; rw [z] at j; norm_num at j
    exact ⟨by linarith, by contrapose! i; linarith⟩
  · rintro ⟨j,i⟩
    have k := mul_pos (sq_pos_of_pos (sub_pos.mpr i)) (by linarith : 0<1+2*dot 1 X Y)
    rw [← g] at k
    intro ht
    rw [ht] at k
    norm_num at k

theorem proper_h (hX : On (-1) X) (hY : On (-1) Y) (hZ : On (-1) Z)
    (w : Equidistant (-1) X Y Z) :
    det X Y Z ≠ 0 ↔ 1 < dot (-1) X Y := by
  have g := equal_det (Or.inr rfl) hX.1 hY.1 hZ.1 w
  constructor
  · intro h
    refine lt_of_le_of_ne (lorentz hX hY).1 ?_
    intro e
    rw [← e] at g
    nlinarith [sq_pos_of_ne_zero h]
  · intro h
    have k := mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr h.ne)) (by linarith : 0<1+2*dot (-1) X Y)
    rw [← g] at k
    intro ht
    rw [ht] at k
    norm_num at k

end Tran

namespace Tran
set_option autoImplicit false

variable {s c k e x y z d l m p q r t : ℝ} {A B C X Y Z : V}

def band (x y : ℝ) := (1+x^2)*(1+y^2)
def width (c x : ℝ) := c*(1+x^2)-1
def K (c : ℝ) := 4*c^2*(1-c)^2
def J (c k : ℝ) := 4*c^2*k^2
def P (c x y z l m : ℝ) :=
  c^2*alpha c x y z + l*(1-2*c+c*(x*y+y*z+z*x))-c*m*(x+y+z) +
  c*(R c-l)*x*y+(1-c)*m*z

theorem cross_pair (c x y z : ℝ) :
    side c x * side c y - side c z = 4*c^4*band x y-alpha c x y z := by
  unfold side band alpha
  unfold side
  ring

theorem edge_pair (c x y : ℝ) :
    (1+side c x)*(1+side c y)=4*c^4*band x y := by unfold side band; ring

theorem central_raw (a : Angle c k) (he : Sign e) (w : Config s c x y z A B C)
    (f : Foot (side c x) (hb c k x) (hn c k e) s B C X)
    (g : Foot (side c y) (hb c k y) (hn c k e) s C A Y) :
    band x y * (J c k * dot s X Y) = x*y*alpha c x y z + (e*det A B C)*(x+y)
      + (4*c^4*band x y-alpha c x y z) := by
  have h := product w.first.base w.second.base w.third.base.bc f g
  rw [edge_pair, cross_pair] at h
  change _ = _ * alpha c x y z + _ + _ at h
  unfold hb hn at h
  have kp := a.kp
  have cp := a.cp
  apply mul_left_cancel₀ (show c^2 ≠ 0 by positivity)
  unfold J
  clear cp
  field_simp at h
  linear_combination h + c^2*(4*c^4*band x y-alpha c x y z)*he.sq

theorem central_product (a : Angle c k) (he : Sign e) (w : Config s c x y z A B C)
    (f : Foot (side c x) (hb c k x) (hn c k e) s B C X)
    (g : Foot (side c y) (hb c k y) (hn c k e) s C A Y)
    (ph : Phase c x y z (-(e*det A B C)) l m) :
    J c k * dot s X Y = 4*c^4-l-m*z := by
  have h := central_raw a he w f g
  have bp : 0 < band x y := by unfold band; positivity
  apply mul_left_cancel₀ bp.ne'
  rw [h,ph.re,show e*det A B C = -(l*H x y z-m*G x y z) by rw [← ph.im,neg_neg]]
  unfold G H band
  ring

theorem chord_raw (a : Angle c k) (he : Sign e) (w : Config 1 c x y z A B C)
    (f : Chord c e B C X) (g : Chord c e C A Y) :
    band x y*(K c * dot 1 X Y) =
    width c x * width c y * alpha c x y z -
      e*det A B C*(width c x*y+width c y*x) + x*y*(4*c^4*band x y-alpha c x y z) := by
  have h := product w.first.base w.second.base w.third.base.bc
    ((chord_iff a he w.first).mp f) ((chord_iff a he w.second).mp g)
  rw [edge_pair, cross_pair] at h
  change _ = _ * alpha c x y z + _ + _ at h
  unfold sb sn at h
  have cp := a.cp
  have cl : 0 < 1-c := sub_pos.mpr a.cl
  apply mul_left_cancel₀ (show c^2 ≠ 0 by positivity)
  unfold K width
  clear cp
  field_simp at h
  linear_combination h + c^2*x*y*(4*c^4*band x y-alpha c x y z)*he.sq

set_option maxHeartbeats 950000 in
theorem chord_product (a : Angle c k) (he : Sign e) (w : Config 1 c x y z A B C)
    (f : Chord c e B C X) (g : Chord c e C A Y)
    (ph : Phase c x y z (e*det A B C) l m) :
    K c * dot 1 X Y = P c x y z l m := by
  have h := chord_raw a he w f g
  have bp : 0 < band x y := by unfold band; positivity
  apply mul_left_cancel₀ bp.ne'
  rw [h]
  unfold P
  rw [ph.re,ph.im]
  unfold width R G H band
  ring

theorem scaled_equal {i u v w : ℝ} (hi : i ≠ 0) (ha : i*p=u) (hb' : i*q=v) (hc : i*r=w) :
    Equal p q r ↔ Equal u v w := by
  rw [← ha,← hb',← hc]
  exact ⟨fun h => ⟨congrArg (i*·) h.1,congrArg (i*·) h.2⟩,
         fun h => ⟨mul_left_cancel₀ hi h.1,mul_left_cancel₀ hi h.2⟩⟩

theorem central_equal (a : Angle c k) (he : Sign e) (w : Config s c x y z A B C)
    (f : Foot (side c x) (hb c k x) (hn c k e) s B C X)
    (g : Foot (side c y) (hb c k y) (hn c k e) s C A Y)
    (h : Foot (side c z) (hb c k z) (hn c k e) s A B Z)
    (ph : Phase c x y z (-(e*det A B C)) l m) :
    Equidistant s X Y Z ↔ Equal x y z ∨ m=0 := by
  have l₁ := central_product a he w f g ph
  have l₂ := central_product a he w.cyc g h (by rw [← rot A B C]; exact ph.cyc)
    (l := l) (m := m)
  have l₃ := central_product a he w.cyc.cyc h f
    (by rw [← rot B C A,← rot A B C]; exact ph.cyc.cyc) (l := l) (m := m)
  have cp := a.cp
  have kp := a.kp
  have jj : J c k ≠ 0 := by unfold J; positivity
  rw [Equidistant,scaled_equal jj l₁ l₂ l₃]
  constructor
  · rintro ⟨i,j⟩
    by_cases h0 : m=0
    · exact Or.inr h0
    have xz : z=x := mul_left_cancel₀ h0 (by linarith : m*z=m*x)
    have xy : x=y := mul_left_cancel₀ h0 (by linarith : m*x=m*y)
    exact Or.inl ⟨xy,xy.symm.trans xz.symm⟩
  · rintro (⟨rfl,rfl⟩|h0)
    · exact ⟨rfl,rfl⟩
    · simp [Equal,h0]

end Tran

namespace Tran
set_option autoImplicit false

variable {c k e x y z d l m p : ℝ} {A B C X Y Z : V}

/-- The quadric with parameter a, including its constant term. -/
def Quad (a x y z : ℝ) :=
  a^2*(x^2+y^2+z^2)+2*a^3*(x*y+y*z+z*x)=(1-a)^2*(1+2*a)

theorem plus_quad (c x y z : ℝ) :
    alpha c x y z = R c*G x y z ↔ Quad c x y z := by
  unfold alpha side R G Quad
  constructor <;> intro h
  · linear_combination h/2
  · linear_combination 2*h

theorem minus_quad (c x y z : ℝ) :
    alpha c x y z = -(R c)*G x y z ↔ Quad (-c) x y z := by
  unfold alpha side R G Quad
  constructor <;> intro h
  · linear_combination h/2
  · linear_combination 2*h

theorem negSign (he : Sign e) : Sign (-e) := by
  rcases he with h|h
  · right; rw [h]
  · left; rw [h, neg_neg]

theorem h_phase (a : Angle c k) (he : Sign e) (w : Config (-1) c x y z A B C)
    (ph : Phase c x y z (-(e*det A B C)) l m) :
    l = -R c ∧ m = 0 ↔ Quad (-c) x y z ∧ 0 < e*H x y z := by
  have op : 0 < (-e)*(-(e*det A B C)) := by rw [neg_mul_neg]; exact orient he w.ori
  rw [ph.recover op (by ring),zero_mul,add_zero,zero_mul,sub_zero,minus_quad]
  have cp := a.cp
  have rp : 0 < R c := by unfold R; positivity
  rw [show (-e)*(-R c*H x y z)=R c*(e*H x y z) by ring,mul_pos_iff_of_pos_left rp]

theorem common_iff (f : Intrinsic c e B C X) (g : Intrinsic c e C A Y) (h : Intrinsic c e A B Z)
    (eq : Equidistant (-1) X Y Z) :
    X=Y ∧ Y=Z ↔ dot (-1) X Y=1 := by
  constructor
  · rintro ⟨rfl,rfl⟩
    exact f.1.1
  · intro t
    exact ⟨(lorentz f.1 g.1).2 t,(lorentz g.1 h.1).2 (eq.1.symm.trans t)⟩

theorem collapse_necessary (a : Angle c k) (he : Sign e) (w : Config (-1) c x y z A B C)
    (f : Intrinsic c e B C X) (g : Intrinsic c e C A X) (h : Intrinsic c e A B X) :
    Equal x y z ∧ e = -1 ∧ c = 1/2 := by
  have f₁ := (hyp_iff a he w.first).mp f
  have g₁ := (hyp_iff a he w.second).mp g
  have h₁ := (hyp_iff a he w.third).mp h
  have cp := a.cp
  have kp := a.kp
  have inj {u v : ℝ} (t : hb c k u = hb c k v) : u=v := by
    unfold hb at t
    exact mul_left_cancel₀ cp.ne' ((div_left_inj' kp.ne').mp t)
  have eq₁ := inj (f₁.xc.symm.trans g₁.xb)
  have eq₂ := inj (g₁.xc.symm.trans h₁.xb)
  subst y
  subst z
  have pr := f₁.proj w.first.base A
  rw [g₁.xc,w.third.base.bc,comm (-1) A C,w.second.base.bc] at pr
  unfold hb hn at pr
  have id : (1-side c x)*x = e*det A B C := by
    apply mul_left_cancel₀ (show c/k ≠ 0 by positivity)
    linear_combination pr
  have base : 0 < side c x-1 := by linarith [w.first.dir]
  have xp := w.first.pos
  have pos := w.ori
  have sign : e = -1 := by
    rcases he with h'|h'
    · rw [h'] at id
      nlinarith [mul_pos base xp]
    · exact h'
  have sqd := w.square he
  rw [← id] at sqd
  unfold areaSq gram at sqd
  have xeq : x^2=1+2*side c x := by
    apply mul_left_cancel₀ (pow_ne_zero 2 w.first.base.ne)
    linear_combination sqd
  unfold side at xeq
  have half : c = 1/2 := by
    apply mul_left_cancel₀ (show (2*c+1)*(1+x^2) ≠ 0 by positivity)
    linear_combination -xeq/2
  exact ⟨⟨rfl,rfl⟩,sign,half⟩

theorem collapse_sufficient (a : Angle c k) (he : Sign e) (w : Config (-1) c x y z A B C)
    (f : Intrinsic c e B C X) (g : Intrinsic c e C A Y)
    (d : Equal x y z) (sg : e = -1) (half : c=1/2) : dot (-1) X Y = 1 := by
  rcases d with ⟨rfl,rfl⟩
  subst e
  subst c
  have j := central_raw a he w ((hyp_iff a he w.first).mp f) ((hyp_iff a he w.second).mp g)
  have xp := w.first.pos
  have bp : 0 < side (1/2) x - 1 := by linarith [w.first.dir]
  have t : det A B C = (side (1/2) x-1)*x := by
    apply signed_sq (e := 1) _ (by rw [one_mul]; exact w.ori) (by positivity)
    rw [w.gram]
    unfold gram side
    ring
  rw [t] at j
  unfold J at j
  rw [a.unit] at j
  have hp : 0 < band x x * (4*(1/2:ℝ)^2*(1-(1/2:ℝ)^2)) := by unfold band; positivity
  apply mul_left_cancel₀ hp.ne'
  unfold band alpha side at *
  linear_combination j

def HTest (c e x y z : ℝ) :=
  Equal x y z ∨ (1/2<c ∧ Quad (-c) x y z ∧ 0<e*H x y z)

theorem hyper_aux (a : Angle c k) (he : Sign e) (w : Config (-1) c x y z A B C)
    (f : Intrinsic c e B C X) (g : Intrinsic c e C A Y) (h : Intrinsic c e A B Z) :
    (Equidistant (-1) X Y Z ↔ HTest c e x y z) ∧
    (X=Y ∧ Y=Z ↔ Equal x y z ∧ e = -1 ∧ c = 1/2) ∧
    (Proper (-1) X Y Z ↔ HTest c e x y z ∧ ¬(e = -1 ∧ c = 1/2)) ∧
    (Equidistant (-1) X Y Z → ¬ Equal x y z → dot (-1) X Y = c/(1-c)) := by
  obtain ⟨l,m,ph⟩ : ∃ l m, Phase c x y z (-(e*det A B C)) l m :=
    ⟨_,_,phase_mk (by rw [neg_sq,w.square he])⟩
  have f₁ := (hyp_iff a he w.first).mp f
  have g₁ := (hyp_iff a he w.second).mp g
  have h₁ := (hyp_iff a he w.third).mp h
  have eq := central_equal a he w f₁ g₁ h₁ ph
  have col : X=Y ∧ Y=Z ↔ Equal x y z ∧ e = -1 ∧ c = 1/2 := by
    constructor
    · rintro ⟨rfl,rfl⟩
      exact collapse_necessary a he w f g h
    · rintro ⟨d,sg,b⟩
      exact (common_iff f g h (eq.mpr (.inl d))).mpr (collapse_sufficient a he w f g d sg b)
  have proper : Equidistant (-1) X Y Z → (det X Y Z ≠ 0 ↔ ¬(e = -1 ∧ c = 1/2)) := by
    intro w₀
    rw [proper_h f.1 g.1 h.1 w₀]
    have lb := (lorentz f.1 g.1).1
    have q₀ := (common_iff f g h w₀).symm.trans col
    constructor
    · intro t b
      have t₀ := central_product a he w f₁ g₁ ph
      have d : Equal x y z := by
        rcases eq.mp w₀ with d|mm
        · exact d
        · have cc := ph.circle
          rw [mm,b.2] at t₀ cc
          have unit := a.unit
          rw [b.2] at unit
          unfold J at t₀
          rw [unit] at t₀
          unfold R at cc
          exfalso
          nlinarith only [cc,t₀,t]
      exact t.ne' (q₀.mpr ⟨d,b⟩)
    · intro n
      exact lt_of_le_of_ne lb (fun t => n ((q₀.mp t.symm).2))
  have nd (q₀ : Equidistant (-1) X Y Z) (n : ¬Equal x y z) :
      (1/2<c ∧ Quad (-c) x y z ∧ 0<e*H x y z) ∧ dot (-1) X Y = c/(1-c) := by
    have mm := (eq.mp q₀).resolve_left n
    have t := central_product a he w f₁ g₁ ph
    rw [mm,zero_mul,sub_zero] at t
    have cc := ph.circle
    rw [mm,zero_pow (by decide : 2 ≠ 0),add_zero] at cc
    have cp := a.cp
    have kp := a.kp
    have lp := (lorentz f.1 g.1).1
    have neg : l = -R c := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp cc with pos|neg
      · rw [pos] at t
        have left : 0<J c k * dot (-1) X Y := by
          have : 0<dot (-1) X Y := by linarith
          unfold J
          positivity
        unfold R at t
        nlinarith only [left,t,mul_pos (pow_pos cp 3) (sub_pos.mpr a.cl)]
      · exact neg
    have size : dot (-1) X Y * (1-c) = c := by
      rw [neg] at t
      unfold J R at t
      rw [a.unit] at t
      apply mul_left_cancel₀ (show 4*c^2*(1+c) ≠ 0 by positivity)
      linear_combination t
    have lt : 1 < dot (-1) X Y := lt_of_le_of_ne lp (fun hxy =>
      n (col.mp ((common_iff f g h q₀).mpr hxy.symm)).1)
    have gap := sub_pos.mpr a.cl
    refine ⟨⟨?_,(h_phase a he w ph).mp ⟨neg,mm⟩⟩,(eq_div_iff gap.ne').mpr size⟩
    nlinarith only [size,mul_lt_mul_of_pos_right lt gap]
  have test : Equidistant (-1) X Y Z ↔ HTest c e x y z := by
    constructor
    · intro t
      by_cases n : Equal x y z
      · exact Or.inl n
      · exact Or.inr (nd t n).1
    · rintro (d|⟨_,j⟩)
      · exact eq.mpr (.inl d)
      · exact eq.mpr (.inr ((h_phase a he w ph).mpr j).2)
  exact ⟨test,col,⟨fun v => ⟨test.mp v.1,(proper v.1).mp v.2⟩,
    fun v => ⟨test.mpr v.1,(proper (test.mpr v.1)).mpr v.2⟩⟩,fun t n => (nd t n).2⟩

end Tran

namespace Tran
set_option autoImplicit false
open Real

variable {s c k e x y z p q r β : ℝ} {A B C X Y Z : V}

/-- Input side products are realizable exactly on this open Gram region. -/
theorem gram_realization (hs : Sign s) (c p q r : ℝ) :
    (∃ A B C, Input s c A B C ∧ dot s B C=p ∧ dot s C A=q ∧ dot s A B=r) ↔
    allowed s c p ∧ allowed s c q ∧ allowed s c r ∧ 0 < gram p q r := by
  constructor
  · rintro ⟨A,B,C,w,rfl,rfl,rfl⟩
    exact ⟨w.bc,w.ca,w.ab,by rw [← gram_id hs w.a.1 w.b.1 w.d.1]; exact sq_pos_of_pos w.ori⟩
  · rintro ⟨u,v,w,g⟩
    exact realize hs u v w g

theorem cfg_realize (hs : Sign s) (cc : 0 < c)
    (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (dx : 0<s*(1-side c x)) (dy : 0<s*(1-side c y)) (dz : 0<s*(1-side c z))
    (h : 0<areaSq c x y z) : ∃ A B C, Config s c x y z A B C := by
  have w {u : ℝ} (hu : 0<u) : 2*c^2-1 < side c u := by
    unfold side
    nlinarith [show 0<c^2*u^2 by positivity]
  obtain ⟨A,B,C,i,u,v,t⟩ := realize hs ⟨w hx,dx⟩ ⟨w hy,dy⟩ ⟨w hz,dz⟩ h
  have j := i.cfg cc
  rw [u,v,t,coord_side cc hx,coord_side cc hy,coord_side cc hz] at j
  exact ⟨A,B,C,j⟩

theorem hyper_domain (a : Angle c k) : allowed (-1) c p ↔ 1<p := by
  have u := a.unit
  have kp := a.kp
  unfold allowed
  constructor
  · intro h
    linarith [h.2]
  · intro h
    constructor <;> nlinarith

theorem strict_parameter (a : Angle c k) (hx : 0<x) :
    (side c x < 1 ↔ x<k/c) ∧ (1<side c x ↔ k/c<x) := by
  have cp := a.cp
  have kp := a.kp
  have n := mul_pos hx cp
  rw [lt_div_iff₀ cp,div_lt_iff₀ cp]
  unfold side
  constructor <;> constructor <;> intro h <;> nlinarith [a.unit]

theorem threshold (lo : 0 < β) (hi : β < π/2) :
    (1/2 < cos β ↔ β < π/3) ∧ (cos β=1/2 ↔ β=π/3) := by
  have t := Real.pi_pos
  have h : β ∈ Set.Icc (0:ℝ) π := ⟨lo.le,by linarith⟩
  have b : π/3 ∈ Set.Icc (0:ℝ) π := ⟨by linarith,by linarith⟩
  rw [← Real.cos_pi_div_three]
  exact ⟨(Real.strictAntiOn_cos.lt_iff_gt b h),(Real.strictAntiOn_cos.injOn.eq_iff h b)⟩

/-- Tran 8.2, in the unit hyperboloid. All constructions are on the chosen side.
The half-angle is β. The three outputs may coincide in the equidistance test. -/
theorem question_8_2 (lo : 0<β) (hi : β<π/2) (he : Sign e)
    (i : Input (-1) (cos β) A B C) :
    (∃! X, Intrinsic (cos β) e B C X) ∧
    (∃! Y, Intrinsic (cos β) e C A Y) ∧
    (∃! Z, Intrinsic (cos β) e A B Z) ∧
    ∀ X Y Z, Intrinsic (cos β) e B C X → Intrinsic (cos β) e C A Y →
      Intrinsic (cos β) e A B Z →
      let x := coord (cos β) (dot (-1) B C)
      let y := coord (cos β) (dot (-1) C A)
      let z := coord (cos β) (dot (-1) A B)
      (Equidistant (-1) X Y Z ↔ HTest (cos β) e x y z) ∧
      (X=Y ∧ Y=Z ↔ Equidistant (-1) A B C ∧ e = -1 ∧ β = π/3) ∧
      (Proper (-1) X Y Z ↔ HTest (cos β) e x y z ∧ ¬(e = -1 ∧ β = π/3)) ∧
      (Equidistant (-1) X Y Z → ¬Equidistant (-1) A B C → dot (-1) X Y = cos β/(1-cos β)) := by
  have a := angle lo hi
  have w := i.cfg a.cp
  refine ⟨hyp_exists a he w.first,hyp_exists a he w.second,hyp_exists a he w.third,?_⟩
  intro X Y Z f g h
  dsimp only
  rw [input_eq w a.cp,← (threshold lo hi).2]
  exact hyper_aux a he w f g h

/-- This condition requires actual points, positive orientation, and a proper output. -/
def HyperExample (c e : ℝ) : Prop :=
  ∃ A B C X Y Z, Input (-1) c A B C ∧ ¬Equidistant (-1) A B C ∧
    Intrinsic c e B C X ∧ Intrinsic c e C A Y ∧ Intrinsic c e A B Z ∧ Proper (-1) X Y Z

theorem hyp_real (a : Angle c k) (he : Sign e) (h : 1/2<c)
    (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (dx : 1<side c x) (dy : 1<side c y) (dz : 1<side c z)
    (n : ¬Equal x y z) (quad : Quad (-c) x y z) (o : 0<e*H x y z) :
    ∃ A B C X Y Z, Config (-1) c x y z A B C ∧ ¬Equidistant (-1) A B C ∧
    Intrinsic c e B C X ∧ Intrinsic c e C A Y ∧ Intrinsic c e A B Z ∧ Proper (-1) X Y Z := by
  have t := (minus_quad c x y z).mpr quad
  have l := gram_filter (l := -R c) (m := 0) (x := x) (y := y) (z := z)
    (by ring) (by rw [zero_mul,add_zero]; exact t)
  have hp : 0<areaSq c x y z := by
    have hh : H x y z ≠ 0 := right_ne_zero_of_mul o.ne'
    have cp := a.cp
    rw [l,zero_mul,sub_zero]
    unfold R
    exact sq_pos_of_ne_zero (mul_ne_zero (neg_ne_zero.mpr (by positivity)) hh)
  obtain ⟨A,B,C,w⟩ := cfg_realize (s := -1) (Or.inr rfl) a.cp hx hy hz
      (by linarith) (by linarith) (by linarith) hp
  obtain ⟨X,f⟩ := (hyp_exists a he w.first).exists
  obtain ⟨Y,g⟩ := (hyp_exists a he w.second).exists
  obtain ⟨Z,j⟩ := (hyp_exists a he w.third).exists
  refine ⟨A,B,C,X,Y,Z,w,fun b => n ((input_eq w a.cp).mp b),f,g,j,?_⟩
  exact (hyper_aux a he w f g j).2.2.1.mpr ⟨.inr ⟨h,quad,o⟩,fun v => h.ne v.2.symm⟩

theorem example_shape (a : Angle c k) (he : Sign e) (h : 1/2<c) :
    ∃ t u, 0<t ∧ t<u ∧ 1<side c t ∧ Quad (-c) t t u ∧ 0<e*H t t u := by
  have cp := a.cp
  let b := (1+c)/(2*c^2)
  have bp : 0 < b := by unfold b; positivity
  have bm : 2*c^2*b = 1+c := by unfold b; field_simp
  have larger : 1 < side c (√b) := by
    unfold side
    rw [Real.sq_sqrt bp.le]
    nlinarith only [bm,h,mul_pos cp (by linarith : 0<2*c-1)]
  have rp : 0 < 2*c-1 := by linarith
  have form (t u j : ℝ) (tq : t^2=b+j) (uq : (u-2*c*t)^2=2*(2*c-1)*(1+c)*j) :
      Quad (-c) t t u := by
    unfold Quad
    linear_combination c^2*uq-2*c^2*(2*c-1)*(1+c)*tq-(2*c-1)*(1+c)*bm
  rcases he with h₁ | h₁
  · let t := √b
    have tp : 0 < t := Real.sqrt_pos.mpr bp
    have tq : t^2=b := Real.sq_sqrt bp.le
    have tm : 2*c^2*t^2=1+c := by rw [tq,bm]
    refine ⟨t,2*c*t,tp,by nlinarith only [mul_pos rp tp],larger,
      form t _ 0 (by rw [tq,add_zero]) (by ring),?_⟩
    rw [h₁,one_mul]
    have k₀ : 0 < 1+c-c*t^2 := by
      apply pos_of_mul_pos_right _ cp.le
      nlinarith only [tm,h,mul_pos cp rp]
    unfold H
    nlinarith only [mul_pos tp k₀]
  · let t := √(b+4)
    let v := √(8*(2*c-1)*(1+c))
    let u := 2*c*t+v
    have tp : 0<t := by unfold t; positivity
    have tq : t^2=b+4 := Real.sq_sqrt (by positivity)
    have vp : 0<v := by unfold v; positivity
    have vq : v^2=8*(2*c-1)*(1+c) := Real.sq_sqrt (by positivity)
    have tu : t<u := by unfold u; nlinarith only [mul_pos tp rp,vp]
    refine ⟨t,u,tp,tu,?_,form t u 4 tq ?_,?_⟩
    · unfold side at larger ⊢
      rw [Real.sq_sqrt bp.le] at larger
      rw [tq]
      nlinarith
    · unfold u
      rw [add_sub_cancel_left,vq]
      ring
    · rw [h₁]
      have m : 3 < t^2 := by linarith
      have up := tp.trans tu
      unfold H
      nlinarith only [tu,mul_lt_mul_of_pos_right m up]

/-- For either specified side choice this is an existence theorem with exact angular cutoff. -/
theorem hyperbolic_families (lo : 0<β) (hi : β<π/2) (he : Sign e) :
    HyperExample (cos β) e ↔ β < π/3 := by
  have a := angle lo hi
  rw [← (threshold lo hi).1]
  constructor
  · rintro ⟨A,B,C,X,Y,Z,i,n,f,g,h,p⟩
    have w := i.cfg a.cp
    have test := (hyper_aux a he w f g h).1.mp p.1
    exact (test.resolve_left (fun d => n ((input_eq w a.cp).mpr d))).1
  · intro h
    obtain ⟨t,u,tp,tu,d,q,o⟩ := example_shape a he h
    have up := tp.trans tu
    have j : 1 < side (cos β) u :=
      (strict_parameter a up).2.mpr (((strict_parameter a tp).2.mp d).trans tu)
    obtain ⟨A,B,C,X,Y,Z,w,n,f,g,i,p⟩ :=
      hyp_real a he h tp tp up d d j (fun a₀ => tu.ne a₀.2) q o
    exact ⟨A,B,C,X,Y,Z,w.real a.cp,n,f,g,i,p⟩

end Tran

namespace Tran
set_option autoImplicit false

variable {c k e x y z t l m d : ℝ} {A B C X Y Z : V}

def denom (c t : ℝ) := (c*t)^2 + (1-c)^2
def L₂ (c t : ℝ) := R c*((c*t)^2-(1-c)^2)/denom c t
def M₂ (c t : ℝ) := R c*(2*(c*t)*(1-c))/denom c t

theorem den_pos (a : Angle c k) (t : ℝ) : 0 < denom c t :=
  add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (sub_pos.mpr a.cl))

theorem second_circle (a : Angle c k) (t : ℝ) : (L₂ c t)^2+(M₂ c t)^2=R c ^2 := by
  have hp := den_pos a t
  unfold L₂ M₂
  field_simp
  unfold denom
  ring

theorem second_pos (a : Angle c k) (ht : 0<t) : 0<M₂ c t := by
  have cp := a.cp
  have cm := sub_pos.mpr a.cl
  have hp := den_pos a t
  unfold M₂ R
  positivity

def Axis (c l m t : ℝ) : Prop := c*t*(R c-l)=(1-c)*m
def Main (c l m : ℝ) := l=R c ∧ m=0
def Second (c l m t : ℝ) := l=L₂ c t ∧ m=M₂ c t

theorem main_axis (d : Main c l m) (t : ℝ) : Axis c l m t := by
  rcases d with ⟨rfl,rfl⟩
  simp [Axis]

theorem axis_iff (a : Angle c k) (circle : l^2+m^2=R c ^2) :
    Axis c l m t ↔ Main c l m ∨ Second c l m t := by
  have hp := den_pos a t
  have cm := sub_pos.mpr a.cl
  constructor
  · intro h
    unfold Axis at h
    by_cases w : R c-l=0
    · rw [w,mul_zero] at h
      exact Or.inl ⟨by linarith,(mul_eq_zero.mp h.symm).resolve_left cm.ne'⟩
    have j : (R c-l)*(denom c t*(R c-l)-2*R c*(1-c)^2)=0 := by
      unfold denom
      linear_combination (c*t*(R c-l)+(1-c)*m)*h+(1-c)^2*circle
    have u := (mul_eq_zero.mp j).resolve_left w
    right
    constructor
    · rw [L₂,eq_div_iff hp.ne']
      unfold denom at u ⊢
      linear_combination -u
    · rw [M₂,eq_div_iff hp.ne']
      apply mul_left_cancel₀ cm.ne'
      linear_combination c*t*u-denom c t*h
  · rintro (d|⟨rfl,rfl⟩)
    · exact main_axis d t
    · unfold Axis L₂ M₂
      field_simp
      unfold denom
      ring

theorem axis_two (a : Angle c k) (n : x ≠ y) (vx : Axis c l m x) (vy : Axis c l m y) :
    Main c l m := by
  unfold Axis at vx vy
  have t : c*(x-y)*(R c-l) = 0 := by linear_combination vx-vy
  have q := (mul_eq_zero.mp t).resolve_left (mul_ne_zero a.cp.ne' (sub_ne_zero.mpr n))
  rw [q,mul_zero] at vx
  exact ⟨by linarith,(mul_eq_zero.mp vx.symm).resolve_left (sub_pos.mpr a.cl).ne'⟩

theorem pair_gap (c x y z l m : ℝ) :
    P c x y z l m = P c y z x l m ↔ x=z ∨ Axis c l m y := by
  have w : P c x y z l m - P c y z x l m = (x-z)*(c*y*(R c-l)-(1-c)*m) := by
    unfold P alpha
    ring
  rw [← sub_eq_zero,w,mul_eq_zero,sub_eq_zero,sub_eq_zero]
  rfl

def IsoCase (c l m x y z : ℝ) := x=y ∧ x≠z ∧ Second c l m x

theorem branches (a : Angle c k) (circle : l^2+m^2=R c ^2) :
    Equal (P c x y z l m) (P c y z x l m) (P c z x y l m) ↔
      Equal x y z ∨ Main c l m ∨ IsoCase c l m x y z ∨
        IsoCase c l m y z x ∨ IsoCase c l m z x y := by
  constructor
  · rintro ⟨f,g⟩
    have h := (pair_gap _ _ _ _ _ _).mp (f.trans g).symm
    rw [pair_gap] at f g
    by_cases w : Main c l m
    · exact .inr (.inl w)
    have sec {t : ℝ} (j : Axis c l m t) : Second c l m t :=
      ((axis_iff a circle).mp j).resolve_left w
    by_cases xy : x=y
    · by_cases xz : x=z
      · exact .inl ⟨xy,xy.symm.trans xz⟩
      · exact .inr (.inr (.inl ⟨xy,xz,xy.symm ▸ sec (f.resolve_left xz)⟩))
    by_cases yz : y=z
    · exact .inr (.inr (.inr (.inl ⟨yz,Ne.symm xy,yz.symm ▸ sec (g.resolve_left (Ne.symm xy))⟩)))
    by_cases zx : z=x
    · exact .inr (.inr (.inr (.inr ⟨zx,Ne.symm yz,zx.symm ▸ sec (h.resolve_left (Ne.symm yz))⟩)))
    exact (w (axis_two a xy (h.resolve_left (Ne.symm yz)) (f.resolve_left (Ne.symm zx)))).elim
  · unfold Equal
    rw [pair_gap,pair_gap]
    have ax {t : ℝ} (v : Second c l m t) := (axis_iff a circle).mpr (.inr v)
    rintro (⟨rfl,rfl⟩|w|⟨rfl,_,j⟩|⟨rfl,_,j⟩|⟨rfl,_,j⟩)
    · exact ⟨.inl rfl,.inl rfl⟩
    · exact ⟨.inr (main_axis w _),.inr (main_axis w _)⟩
    · exact ⟨.inr (ax j),.inl rfl⟩
    · exact ⟨.inr (ax j),.inr (ax j)⟩
    · exact ⟨.inl rfl,.inr (ax j)⟩

/-- The real equation has degree two in the lone coordinate z. The sign retains
the chosen orientation and forces the input determinant to be nonzero. -/
def Extra (c e x y z : ℝ) :=
  x=y ∧ x≠z ∧ alpha c x x z = L₂ c x*G x x z + M₂ c x*H x x z ∧
               0<e*(L₂ c x*H x x z - M₂ c x*G x x z)

def Principal (c e x y z : ℝ) := Quad c x y z ∧ 0 < e*H x y z
def STest (c e x y z : ℝ) :=
  Equal x y z ∨ Principal c e x y z ∨ Extra c e x y z ∨ Extra c e y z x ∨ Extra c e z x y

theorem main_test (a : Angle c k) (od : 0<e*d) (ph : Phase c x y z d l m) :
    Main c l m ↔ Principal c e x y z := by
  have cp := a.cp
  have rp : 0<R c := by unfold R; positivity
  rw [Main,Principal,ph.recover od (by ring),zero_mul,add_zero,zero_mul,sub_zero,plus_quad]
  rw [show e*(R c*H x y z)=R c*(e*H x y z) by ring,mul_pos_iff_of_pos_left rp]

theorem iso_test (a : Angle c k) (od : 0<e*d) (ph : Phase c x y z d l m) :
    IsoCase c l m x y z ↔ Extra c e x y z := by
  by_cases h : x=y
  · subst y
    unfold IsoCase Extra Second
    rw [ph.recover od (second_circle a x)]
  · simp [IsoCase,Extra,h]

theorem test_equiv (a : Angle c k) (od : 0<e*d) (ph : Phase c x y z d l m) :
    Equal (P c x y z l m) (P c y z x l m) (P c z x y l m) ↔ STest c e x y z := by
  rw [branches a ph.circle,main_test a od ph,iso_test a od ph,
      iso_test a od ph.cyc,iso_test a od ph.cyc.cyc]
  rfl

theorem extra_gram (a : Angle c k) (w : Extra c e x y z) : 0<areaSq c x y z := by
  rcases w with ⟨rfl,_,u,v⟩
  rw [gram_filter (second_circle a x) u]
  exact sq_pos_of_ne_zero (right_ne_zero_of_mul v.ne')

theorem principal_gram (a : Angle c k) (w : Principal c e x y z) : 0<areaSq c x y z := by
  obtain ⟨q,o⟩ := w
  have j := (plus_quad c x y z).mpr q
  rw [gram_filter (l := R c) (m := 0) (by ring) (by rw [zero_mul,add_zero];exact j),
    zero_mul,sub_zero]
  have cp := a.cp
  have rn : R c ≠ 0 := by unfold R; positivity
  exact sq_pos_of_ne_zero (mul_ne_zero rn (right_ne_zero_of_mul o.ne'))

theorem area_cyc (c x y z : ℝ) : areaSq c x y z = areaSq c y z x := by
  unfold areaSq gram
  ring

end Tran

namespace Tran
set_option autoImplicit false
open Real
variable {c k e x y z β : ℝ} {A B C D E F : V}

/-- The scalar computed solely from the input, including the positive determinant root. -/
def rho (c e x y z : ℝ) :=
  let d := e*√(areaSq c x y z)
  P c x y z (phaseL c x y z d) (phaseM c x y z d) / K c

theorem K_pos (a : Angle c k) : 0<K c := by
  have cp := a.cp
  have t := sub_pos.mpr a.cl
  unfold K
  positivity

theorem sphere_aux (a : Angle c k) (he : Sign e) (w : Config 1 c x y z A B C)
    (f : Chord c e B C D) (g : Chord c e C A E) (h : Chord c e A B F) :
    dot 1 D E = rho c e x y z ∧
    (Equidistant 1 D E F ↔ STest c e x y z) ∧
    (Proper 1 D E F ↔ STest c e x y z ∧ -1/2<rho c e x y z ∧ rho c e x y z<1) ∧
    (D=E ∧ E=F ↔ STest c e x y z ∧ rho c e x y z=1) ∧
    (Equidistant 1 D E F ∧ det D E F=0 ∧ D≠E ↔ STest c e x y z ∧ rho c e x y z = -1/2) := by
  let l := phaseL c x y z (e*det A B C)
  let m := phaseM c x y z (e*det A B C)
  have ph : Phase c x y z (e*det A B C) l m := phase_mk (w.square he)
  have de := chord_product a he w f g ph
  have ef := chord_product a he w.cyc g h (l := l) (m := m)
    (by rw [← rot A B C]; exact ph.cyc)
  have fd := chord_product a he w.cyc.cyc h f (l := l) (m := m)
    (by rw [← rot B C A,← rot A B C]; exact ph.cyc.cyc)
  have kp := K_pos a
  have test : Equidistant 1 D E F ↔ STest c e x y z :=
    (scaled_equal kp.ne' de ef fd).trans (test_equiv a (orient he w.ori) ph)
  have r : dot 1 D E = rho c e x y z := by
    have root : √(areaSq c x y z)=det A B C := by
      change √(gram _ _ _)=_
      rw [← w.gram,Real.sqrt_sq w.ori.le]
    unfold rho
    rw [root]
    exact (eq_div_iff kp.ne').mpr ((mul_comm _ _).trans de)
  have u : dot 1 D E=1 ↔ D=E :=
    ⟨(sphere_eq f.1 g.1).2,by rintro rfl; exact f.1⟩
  refine ⟨r,test,?_,?_,?_⟩
  · rw [← test,← r]
    exact ⟨fun j => ⟨j.1,(proper_s f.1 g.1 h.1 j.1).mp j.2⟩,
      fun j => ⟨j.1,(proper_s f.1 g.1 h.1 j.1).mpr j.2⟩⟩
  · rw [← test,← r,u]
    constructor
    · rintro ⟨rfl,rfl⟩
      exact ⟨⟨rfl,rfl⟩,rfl⟩
    · rintro ⟨j,v⟩
      exact ⟨v,(sphere_eq g.1 h.1).2 (j.1.symm.trans (u.mpr v))⟩
  · rw [← test,← r,show D ≠ E ↔ ¬dot 1 D E=1 from not_congr u.symm]
    constructor
    · rintro ⟨j,v,n⟩
      have det₀ := equal_det (Or.inl rfl) f.1 g.1 h.1 j
      rw [v,zero_pow (by decide : 2≠0)] at det₀
      have t := (mul_eq_zero.mp det₀.symm).resolve_left (pow_ne_zero 2 (sub_ne_zero.mpr (Ne.symm n)))
      exact ⟨j,by linarith⟩
    · rintro ⟨j,v⟩
      have det₀ := equal_det (Or.inl rfl) f.1 g.1 h.1 j
      rw [v] at det₀
      exact ⟨j,by nlinarith only [det₀],by linarith⟩

/-- Tran 8.3. The angle is the Euclidean chord angle at each of D,E,F.
The final two equivalences separate collapse and a great-circle triple. -/
theorem question_8_3 (lo : 0<β) (hi : β<π/2) (he : Sign e)
    (i : Input 1 (cos β) A B C) :
    (∃! D, Chord (cos β) e B C D) ∧
    (∃! E, Chord (cos β) e C A E) ∧
    (∃! F, Chord (cos β) e A B F) ∧
    ∀ D E F, Chord (cos β) e B C D → Chord (cos β) e C A E →
      Chord (cos β) e A B F →
      let c := cos β
      let x := coord c (dot 1 B C)
      let y := coord c (dot 1 C A)
      let z := coord c (dot 1 A B)
      dot 1 D E = rho c e x y z ∧
      (Equidistant 1 D E F ↔ STest c e x y z) ∧
      (Proper 1 D E F ↔ STest c e x y z ∧ -1/2<rho c e x y z ∧ rho c e x y z<1) ∧
      (D=E ∧ E=F ↔ STest c e x y z ∧ rho c e x y z=1) ∧
      (Equidistant 1 D E F ∧ det D E F=0 ∧ D≠E ↔ STest c e x y z ∧ rho c e x y z = -1/2) := by
  have a := angle lo hi
  have w := i.cfg a.cp
  exact ⟨chord_exists a he w.first,chord_exists a he w.second,chord_exists a he w.third,
    fun _ _ _ f g h => sphere_aux a he w f g h⟩

theorem sphere_real (a : Angle c k) (he : Sign e)
    (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (dx : side c x<1) (dy : side c y<1) (dz : side c z<1)
    (n : ¬Equal x y z) (test : STest c e x y z) :
    ∃ A B C D E F, Config 1 c x y z A B C ∧ ¬Equidistant 1 A B C ∧
    Chord c e B C D ∧ Chord c e C A E ∧ Chord c e A B F ∧ Equidistant 1 D E F ∧
    (Proper 1 D E F ↔ -1/2<rho c e x y z ∧ rho c e x y z<1) := by
  have g : 0 < areaSq c x y z := by
    rcases test with d|q|u|v|t
    · exact (n d).elim
    · exact principal_gram a q
    · exact extra_gram a u
    · rw [area_cyc]
      exact extra_gram a v
    · rw [area_cyc,area_cyc c y]
      exact extra_gram a t
  obtain ⟨A,B,C,w⟩ := cfg_realize (s := 1) (.inl rfl) a.cp hx hy hz
      (by linarith) (by linarith) (by linarith) g
  obtain ⟨D,p⟩ := (chord_exists a he w.first).exists
  obtain ⟨E,q⟩ := (chord_exists a he w.second).exists
  obtain ⟨F,r⟩ := (chord_exists a he w.third).exists
  have j := sphere_aux a he w p q r
  exact ⟨A,B,C,D,E,F,w,fun t => n ((input_eq w a.cp).mp t),p,q,r,j.2.1.mpr test,
    j.2.2.1.trans (and_iff_right test)⟩

/-- The equality case of Tran's side bound leaves no oriented chord apex. -/
theorem chord_strict (a : Angle c k) (b : dot 1 B B=1) (d : dot 1 C C=1)
    (f : Chord c e B C D) : 2*c^2-1<dot 1 B C := by
  rcases f with ⟨t,_,i,j,u⟩
  rw [diff_dot _ _ _ t,diff_dot _ _ _ t,b,d] at i
  have r : dot 1 D C=dot 1 D B := by linarith
  rw [diff_dot _ _ _ t,diff_dot _ _ _ t,b,r] at j
  have id : 2*(1-c)^2 * det D B C ^ 2 = (1-dot 1 B C)^2*(1+dot 1 B C-2*c^2) := by
    rw [gram_id (.inl rfl) t b d,comm 1 C D,r]
    unfold gram
    linear_combination ((1-dot 1 B C)*(1+dot 1 B C-2*c+2*(1-c)*dot 1 D B))*j
  have p := mul_pos (mul_pos (by norm_num : (0:ℝ)<2) (sq_pos_of_pos (sub_pos.mpr a.cl)))
    (sq_pos_of_ne_zero (right_ne_zero_of_mul u.ne))
  rw [id] at p
  linarith [pos_of_mul_pos_right p (sq_nonneg _)]

end Tran

namespace Tran
set_option autoImplicit false

variable {c k e x y z p l m : ℝ} {A B C D E F X Y Z : V}

/-- The spherical circumcentre on the short-radius side. -/
def Centre (B C D X : V) :=
  dot 1 X X=1 ∧ 0<dot 1 X B ∧ dot 1 X B=dot 1 X C ∧ dot 1 X D=dot 1 X B

theorem centre_unique (f : Edge 1 c x B C) (v : Chord c e B C D)
    (a : Angle c k) (he : Sign e) (u : Centre B C D X) (w : Centre B C D Y) : X = Y := by
  have fd := (chord_iff a he f).mp v
  have cp := a.cp
  have cm := sub_pos.mpr a.cl
  have xp := f.pos
  have nn : sn c e x ≠ 0 := by
    unfold sn
    exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero he.nz cp.ne') xp.ne')) cm.ne'
  have pr {T : V} (h : Centre B C D T) :
      sn c e x*det T B C=(1+side c x-2*sb c x)*dot 1 T B := by
    have t := fd.proj f.base T
    rw [comm _ D T,h.2.2.2,← h.2.2.1] at t
    linear_combination -t
  have rat : det X B C*dot 1 Y B = det Y B C*dot 1 X B := by
    apply mul_left_cancel₀ nn
    linear_combination dot 1 Y B*pr u - dot 1 X B*pr w
  have gram₀ {T : V} (h : Centre B C D T) :
      det T B C ^ 2 = 1-(side c x)^2-2*(1-side c x)*(dot 1 T B)^2 := by
    rw [gram_id f.base.sig h.1 f.base.bb f.base.cc, f.base.bc, comm _ C T,← h.2.2.1]
    unfold gram
    ring
  have sqr := congrArg (fun z : ℝ => z^2) rat
  rw [mul_pow,mul_pow,gram₀ u,gram₀ w] at sqr
  have norm : dot 1 X B=dot 1 Y B := by
    have eq : (dot 1 X B)^2=(dot 1 Y B)^2 := by
      apply mul_left_cancel₀ (mul_ne_zero f.base.ne f.base.plus.ne')
      linear_combination -sqr
    nlinarith only [eq,u.2.1,w.2.1]
  have v₀ : det X B C=det Y B C := by
    rw [norm] at rat
    exact mul_right_cancel₀ w.2.1.ne' rat
  have hs : (1-side c x)*(det Y B C/(1-side c x))=det Y B C :=
    mul_div_cancel₀ _ f.base.ne
  have fx : Foot (side c x) (dot 1 Y B) (det Y B C/(1-side c x)) 1 B C X :=
    ⟨norm,u.2.2.1.symm.trans norm,v₀.trans hs.symm⟩
  exact fx.unique f.base ⟨rfl,w.2.2.1.symm,hs.symm⟩

theorem centre_candidate (a : Angle c k) (he : Sign e) (w : Edge 1 c x B C)
    (v : Chord c e B C D) (u : Foot (side c x) (hb c k x) (hn c k (-e)) 1 B C X) :
    Centre B C D X := by
  have cp := a.cp
  have xp := w.pos
  have kp := a.kp
  have fd := (chord_iff a he w).mp v
  have unit : 2*(hb c k x)^2+(1-side c x)*(hn c k (-e))^2=1+side c x := by
    unfold hb hn side
    rw [div_pow,div_pow,mul_pow (-e),neg_sq,he.sq]
    field_simp
    linear_combination -2*c^2*(1+x^2)*a.unit
  refine ⟨u.unit w.base unit,by rw [u.xb]; unfold hb; positivity, u.xb.trans u.xc.symm,?_⟩
  apply mul_left_cancel₀ w.base.plus.ne'
  rw [u.xb,u.proj w.base D,fd.xb,fd.xc,fd.vol]
  have cm := sub_pos.mpr a.cl
  unfold hb hn sn
  rw [show (-e*c/k)*((1-side c x)*(-(e*c*x)/(1-c))) =
      c*x/k*(c*(1-side c x)/(1-c)) by
        linear_combination (c^2*x*(1-side c x)/k/(1-c))*he.sq]
  have t := (chord_data a he w).2.2.1
  have p : 2*sb c x+c*(1-side c x)/(1-c)=1+side c x := by
    rw [← eq_sub_iff_add_eq' , div_eq_iff cm.ne']
    linear_combination t
  linear_combination (c*x/k)*p

theorem centre_iff (a : Angle c k) (he : Sign e) (w : Edge 1 c x B C)
    (v : Chord c e B C D) :
    Centre B C D X ↔ Foot (side c x) (hb c k x) (hn c k (-e)) 1 B C X := by
  constructor
  · intro t
    have p := build_foot w.base (hb c k x) (hn c k (-e))
    rw [centre_unique w v a he t (centre_candidate a he w v p)]
    exact p
  · exact centre_candidate a he w v

theorem centre_exists (a : Angle c k) (he : Sign e) (w : Edge 1 c x B C)
    (v : Chord c e B C D) : ∃! X, Centre B C D X := by
  have p := build_foot w.base (hb c k x) (hn c k (-e))
  have q := centre_candidate a he w v p
  exact ⟨_,q,fun _ h => centre_unique w v a he h q⟩

theorem centres_equal (a : Angle c k) (he : Sign e) (w : Config 1 c x y z A B C)
    (f : Chord c e B C D) (g : Chord c e C A E) (h : Chord c e A B F)
    (r : Centre B C D X) (t : Centre C A E Y) (u : Centre A B F Z)
    (ph : Phase c x y z (e*det A B C) l m) :
    (Equidistant 1 X Y Z ↔ Equal x y z ∨ m=0) ∧
    J c k * dot 1 X Y = 4*c^4-l-m*z := by
  have v : Phase c x y z (-(-e*det A B C)) l m := by rw [neg_mul,neg_neg];exact ph
  have rx := (centre_iff a he w.first f).mp r
  have ty := (centre_iff a he w.second g).mp t
  have uz := (centre_iff a he w.third h).mp u
  exact ⟨central_equal a (negSign he) w rx ty uz v,central_product a (negSign he) w rx ty v⟩

theorem principal_size (a : Angle c k) (w : Config 1 c x y z A B C)
    (he : Sign e) (f : Chord c e B C D) (g : Chord c e C A E)
    (ph : Phase c x y z (e*det A B C) (R c) 0) :
    (1-c)*dot 1 D E = c*(1-c+c*(x*y+y*z+z*x)) := by
  have t := chord_product a he w f g ph
  unfold P K at t
  rw [ph.re] at t
  have cp := a.cp
  have cm := sub_pos.mpr a.cl
  apply mul_left_cancel₀ (show 4*c^2*(1-c) ≠ 0 by positivity)
  unfold R G at t
  linear_combination t

theorem principal_bounds (a : Angle c k) (w : Config 1 c x y z A B C)
    (he : Sign e) (f : Chord c e B C D) (g : Chord c e C A E)
    (ph : Phase c x y z (e*det A B C) (R c) 0) (n : ¬Equal x y z) :
    c<dot 1 D E ∧ dot 1 D E<1 := by
  have cp := a.cp
  have cm := sub_pos.mpr a.cl
  have xx := w.first.pos
  have yy := w.second.pos
  have zz := w.third.pos
  have q := (main_test a (orient he w.ori) ph).mp ⟨rfl,rfl⟩
  have f₀ := q.1
  unfold Quad at f₀
  have strict : x*y+y*z+z*x < x^2+y^2+z^2 := by
    by_contra! fail
    apply n
    constructor
    · by_contra q₁
      nlinarith only [fail,sq_pos_of_ne_zero (sub_ne_zero.mpr q₁),sq_nonneg (x-z),sq_nonneg (y-z)]
    · by_contra q₂
      nlinarith only [fail,sq_pos_of_ne_zero (sub_ne_zero.mpr q₂),sq_nonneg (x-z),sq_nonneg (x-y)]
  have b : c^2*(x*y+y*z+z*x)<(1-c)^2 := by
    apply lt_of_mul_lt_mul_left _ (show 0≤1+2*c by positivity)
    nlinarith only [mul_lt_mul_of_pos_left strict (sq_pos_of_pos cp),f₀]
  have h := principal_size a w he f g ph
  have r : 0<c^2*(x*y+y*z+z*x) := by positivity
  constructor
  · apply lt_of_mul_lt_mul_left _ cm.le
    nlinarith only [h,r]
  · apply lt_of_mul_lt_mul_left _ cm.le
    nlinarith only [h,b]

end Tran

namespace Tran
set_option autoImplicit false

variable {c k e x y z t u v r l m : ℝ} {A B C D E F X Y Z : V}

/-- Two different surviving roots determine their sum. -/
theorem extra_sum (p : Extra c e t t u) (q : Extra c e t t v) (n : u≠v) :
    2*c^2*(u+v)+2*L₂ c t*t-M₂ c t*(1-t^2)=0 := by
  have x₁ := p.2.2.1
  have x₂ := q.2.2.1
  unfold alpha G H side at x₁ x₂
  apply mul_left_cancel₀ (sub_ne_zero.mpr n)
  linear_combination x₁-x₂

theorem at_most_two (a : Angle c k)
    (p : Extra c e t t u) (q : Extra c e t t v) (j : Extra c e t t r) :
    u=v ∨ v=r ∨ r=u := by
  by_cases uv : u=v
  · exact .inl uv
  by_cases vr : v=r
  · exact .inr (.inl vr)
  right; right
  have cp := a.cp
  apply mul_left_cancel₀ (show 2*c^2 ≠ 0 by positivity)
  linear_combination extra_sum q j vr-extra_sum p q uv

theorem extra_ne (a : Angle c k) (he : Sign e) (w : Config 1 c x y z A B C)
    (ph : Phase c x y z (e*det A B C) l m)
    (extra : Extra c e x y z ∨ Extra c e y z x ∨ Extra c e z x y) :
    0<m := by
  have o := orient he w.ori
  rcases extra with f|g|h
  · rw [((iso_test a o ph).mpr f).2.2.2]
    exact second_pos a w.first.pos
  · rw [((iso_test a o ph.cyc).mpr g).2.2.2]
    exact second_pos a w.second.pos
  · rw [((iso_test a o ph.cyc.cyc).mpr h).2.2.2]
    exact second_pos a w.third.pos

/-- Tran's centres distinguish the principal branch from the additional roots. -/
theorem compare_centres (a : Angle c k) (he : Sign e) (w : Config 1 c x y z A B C)
    (n : ¬Equal x y z) (f : Chord c e B C D) (g : Chord c e C A E) (h : Chord c e A B F)
    (r₁ : Centre B C D X) (r₂ : Centre C A E Y) (r₃ : Centre A B F Z) :
    (Principal c e x y z ↔ Proper 1 X Y Z ∧ dot 1 X Y<0) ∧
    (Principal c e x y z → Proper 1 D E F ∧ c<dot 1 D E ∧ dot 1 D E<1) ∧
    ((Extra c e x y z ∨ Extra c e y z x ∨ Extra c e z x y) → ¬Equidistant 1 X Y Z) ∧
    (x≠y → y≠z → z≠x → (Proper 1 D E F ↔ Proper 1 X Y Z ∧ dot 1 X Y<0)) := by
  obtain ⟨l,m,ph⟩ : ∃ l m, Phase c x y z (e*det A B C) l m :=
    ⟨_,_,phase_mk (w.square he)⟩
  obtain ⟨cn,cs⟩ := centres_equal a he w f g h r₁ r₂ r₃ ph
  have mt := main_test a (orient he w.ori) ph
  have cp := a.cp
  have kp := a.kp
  have jp : 0<J c k := by unfold J; positivity
  have id : Principal c e x y z ↔ Proper 1 X Y Z ∧ dot 1 X Y<0 := by
    constructor
    · intro q
      have b := mt.mpr q
      have ex := cn.mpr (.inr b.2)
      rw [b.1,b.2] at cs
      unfold J R at cs
      rw [a.unit] at cs
      have j : (1+c)*dot 1 X Y= -c := by
        have g₀ := sub_pos.mpr a.cl
        apply mul_left_cancel₀ (show 4*c^2*(1-c) ≠ 0 by positivity)
        linear_combination cs
      have pos : 0<1+c := by positivity
      have i : dot 1 X Y < 0 := by
        apply lt_of_mul_lt_mul_left _ pos.le
        linarith only [j,cp]
      have t : -1/2 < dot 1 X Y := by
        apply lt_of_mul_lt_mul_left _ pos.le
        linarith only [j,a.cl]
      exact ⟨⟨ex,(proper_s r₁.1 r₂.1 r₃.1 ex).mpr ⟨t,by linarith⟩⟩,i⟩
    · rintro ⟨q,t⟩
      have mm := (cn.mp q.1).resolve_left n
      have cc := ph.circle
      rw [mm,zero_pow (by decide : 2≠0),add_zero] at cc
      refine mt.mp ⟨?_,mm⟩
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp cc with i|i
      · exact i
      · rw [i,mm,zero_mul,sub_zero,sub_neg_eq_add] at cs
        have pp : 0 < 4*c^4+R c := by unfold R; positivity
        exact ((mul_neg_of_pos_of_neg jp t).not_ge (cs.symm ▸ pp.le)).elim
  have suff (q : Principal c e x y z) : Proper 1 D E F ∧ c<dot 1 D E ∧ dot 1 D E<1 := by
    obtain ⟨rfl,rfl⟩ := mt.mpr q
    have bounds := principal_bounds a w he f g ph n
    have eq := (sphere_aux a he w f g h).2.1.mpr (.inr (.inl q))
    have pos := cp.trans bounds.1
    exact ⟨⟨eq,(proper_s f.1 g.1 h.1 eq).mpr ⟨by linarith,bounds.2⟩⟩,bounds⟩
  refine ⟨id,suff,?_,?_⟩
  · intro extra t
    exact (extra_ne a he w ph extra).ne' ((cn.mp t).resolve_left n)
  · intro xy yz zx
    rw [← id]
    constructor
    · intro q
      rcases (sphere_aux a he w f g h).2.1.mp q.1 with d|p|i|j|t
      · exact (n d).elim
      · exact p
      · exact (xy i.1).elim
      · exact (yz j.1).elim
      · exact (zx t.1).elim
    · exact fun q => (suff q).1

theorem collapsed_input (a : Angle c k) (he : Sign e) (w : Config 1 c x y z A B C)
    (f : Chord c e B C X) (g : Chord c e C A X) (h : Chord c e A B X) :
    Equal x y z := by
  have fd := (chord_iff a he w.first).mp f
  have ge := (chord_iff a he w.second).mp g
  have hf := (chord_iff a he w.third).mp h
  have cp := a.cp
  have cm := sub_pos.mpr a.cl
  have inj {t u : ℝ} (tp : 0<t) (up : 0<u) (l₀ : sb c t = sb c u) : t=u := by
    unfold sb at l₀
    have j := mul_left_cancel₀ cp.ne' ((div_left_inj' cm.ne').mp l₀)
    have b₀ := mul_left_cancel₀ cp.ne' (sub_left_injective j)
    nlinarith only [b₀,tp,up]
  exact ⟨inj w.first.pos w.second.pos (fd.xc.symm.trans ge.xb),
    inj w.second.pos w.third.pos (ge.xc.symm.trans hf.xb)⟩

end Tran

namespace Tran
set_option autoImplicit false

variable {c k e x y z : ℝ} {A B C D E F : V}

theorem collapsed_phase (a : Angle c k) (he : Sign e) (w : Config 1 c x x x A B C)
    (f : Chord c e B C D) (g : Chord c e C A D) : Principal c e x x x := by
  have fd := (chord_iff a he w.first).mp f
  have gd := (chord_iff a he w.second).mp g
  have pr := fd.proj w.first.base A
  rw [gd.xc,w.third.base.bc,comm 1 A C,w.second.base.bc] at pr
  have id : (1-side c x)*sb c x = sn c e x*det A B C := by linear_combination pr
  have ds : det A B C ^2 = (1-side c x)^2 * (1+2*side c x) := by
    rw [w.gram]
    unfold gram
    ring
  have j := congrArg (fun u : ℝ => u^2) id
  rw [mul_pow,mul_pow,ds] at j
  have bs : sb c x ^2 = sn c e x ^2*(1+2*side c x) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 w.first.base.ne)
    linear_combination j
  have ns : 3*sn c e x ^2=1 := by
    apply mul_left_cancel₀ w.first.base.plus.ne'
    linear_combination (chord_data a he w.first).1-2*bs
  have cp := a.cp
  have cm := sub_pos.mpr a.cl
  have xp := w.first.pos
  have q : 3*c^2*x^2 = (1-c)^2 := by
    unfold sn at ns
    rw [div_pow,neg_sq,mul_pow (e*c),mul_pow e,he.sq] at ns
    field_simp at ns
    linear_combination ns
  have d : e*det A B C = R c*H x x x := by
    have q₁ : (1-side c x)*(c*(1+x^2)-1) + x*(e*det A B C) = 0 := by
      unfold sb sn at id
      apply mul_left_cancel₀ (show c/(1-c) ≠ 0 by positivity)
      linear_combination id
    apply mul_left_cancel₀ xp.ne'
    unfold side at q₁
    unfold R H
    linear_combination q₁-(2*(1+c)-2*c*x^2)*q
  constructor
  · unfold Quad
    linear_combination (1+2*c)*q
  · have rp : 0<R c := by unfold R; positivity
    apply pos_of_mul_pos_right _ rp.le
    rw [show R c*(e*H x x x)=e*(R c*H x x x) by ring,← d]
    exact orient he w.ori

/-- Even on the diagonal the positive branch has a geometric meaning.
It characterizes the complete collapse of the chord apices. -/
theorem spherical_collapse (a : Angle c k) (he : Sign e) (w : Config 1 c x y z A B C)
    (f : Chord c e B C D) (g : Chord c e C A E) (h : Chord c e A B F) :
    D=E ∧ E=F ↔ Equal x y z ∧ Principal c e x y z := by
  constructor
  · rintro ⟨rfl,rfl⟩
    obtain ⟨rfl,rfl⟩ := collapsed_input a he w f g h
    exact ⟨⟨rfl,rfl⟩,collapsed_phase a he w f g⟩
  · rintro ⟨⟨rfl,rfl⟩,p⟩
    obtain ⟨l,m,ph⟩ : ∃ l m, Phase c x x x (e*det A B C) l m :=
      ⟨_,_,phase_mk (w.square he)⟩
    obtain ⟨rfl,rfl⟩ := (main_test a (orient he w.ori) ph).mpr p
    have j := principal_size a w he f g ph
    have q := p.1
    unfold Quad at q
    have cp := a.cp
    have cm := sub_pos.mpr a.cl
    have de : dot 1 D E=1 := by
      apply mul_left_cancel₀ (show (1+2*c)*(1-c)≠0 by positivity)
      linear_combination (1+2*c)*j+q
    have eq := (sphere_aux a he w f g h).2.1.mpr (.inr (.inl p))
    exact ⟨(sphere_eq f.1 g.1).2 de,(sphere_eq g.1 h.1).2 (eq.1.symm.trans de)⟩

end Tran

namespace Tran
set_option autoImplicit false
open Real

variable {c k e x z : ℝ} {A B C D E F : V}

/-- On the exceptional branch the common product is independent of the chosen root.
Its value is also the product of D with a base vertex. -/
theorem extra_size (a : Angle c k) (he : Sign e) (w : Config 1 c x x z A B C)
    (f : Chord c e B C D) (g : Chord c e C A E) (h : Chord c e A B F)
    (u : Extra c e x x z) :
    Equidistant 1 D E F ∧ dot 1 D E = dot 1 D B ∧
    2*(1-c)*dot 1 D E=1+side c x-2*c ∧
    (Proper 1 D E F ↔ 3*c-2<side c x) ∧
    (det D E F=0 ↔ side c x=3*c-2) := by
  obtain ⟨l,m,ph⟩ : ∃ l m, Phase c x x z (e*det A B C) l m :=
    ⟨_,_,phase_mk (w.square he)⟩
  obtain ⟨rfl,rfl⟩ := ((iso_test a (orient he w.ori) ph).mpr u).2.2
  have eq := (sphere_aux a he w f g h).2.1.mpr (.inr (.inr (.inl u)))
  have p := chord_product a he w f g ph
  have opt : P c x x z (L₂ c x) (M₂ c x) = K c * sb c x := by
    have cm := sub_pos.mpr a.cl
    have dp := den_pos a x
    unfold P
    rw [ph.re]
    unfold L₂ M₂ K sb
    field_simp
    unfold denom G H R
    ring
  have de := mul_left_cancel₀ (K_pos a).ne' (p.trans opt)
  have fd := (chord_iff a he w.first).mp f
  have t := (chord_data a he w.first).2.2
  have l₀ : -1/2 < sb c x ↔ 3*c-2<side c x := by
    rw [← mul_lt_mul_iff_right₀ (show 0<2*(1-c) by linarith [a.cl]),t.1]
    constructor <;> intro b <;> linarith
  have j : Proper 1 D E F ↔ 3*c-2<side c x := by
    rw [Proper,and_iff_right eq,proper_s f.1 g.1 h.1 eq,de,l₀,and_iff_left t.2]
  refine ⟨eq,de.trans fd.xb.symm,by rw [de]; exact t.1,j,?_⟩
  have lb : -1/2 ≤ sb c x := by
    have d := equal_det (Or.inl rfl) f.1 g.1 h.1 eq
    rw [de] at d
    have w₀ := nonneg_of_mul_nonneg_right (d ▸ sq_nonneg (det D E F) :
      0 ≤ (1-sb c x)^2*(1+2*sb c x)) (sq_pos_of_pos (sub_pos.mpr t.2))
    linarith
  constructor
  · intro d
    have b : ¬ -1/2 < sb c x := fun h₀ => (j.mpr (l₀.mp h₀)).2 d
    have m₀ := le_antisymm (not_lt.mp b) lb
    have t₀ := t.1
    rw [m₀] at t₀
    linarith
  · intro b
    by_contra n
    exact (j.mp ⟨eq,n⟩).ne b.symm

/-- The bound two is attained for the same sign, with nondegenerate outputs. -/
theorem sharp_roots :
    ∃ t u v : ℝ, 0<t ∧ 0<u ∧ 0<v ∧ u≠v ∧
    side (2/3) t<1 ∧ side (2/3) u<1 ∧ side (2/3) v<1 ∧
    3*(2/3)-2<side (2/3) t ∧ Extra (2/3) (-1) t t u ∧ Extra (2/3) (-1) t t v := by
  let t := √(3/20 : ℝ)
  have tp : 0<t := by unfold t; positivity
  have ts : t^2=3/20 := Real.sq_sqrt (by norm_num)
  have sl : side (2/3) t=1/45 := by rw [side,ts];norm_num
  have dl : denom (2/3) t=8/45 := by rw [denom,mul_pow,ts];norm_num
  have l : L₂ (2/3) t = -8/27 := by rw [L₂,dl,mul_pow,ts];norm_num [R]
  have m : M₂ (2/3) t = 80/27*t := by rw [M₂,dl];unfold R;ring
  have s₁ : side (2/3) (8/3*t)=113/135 := by rw [side,mul_pow,ts];norm_num
  have s₂ : side (2/3) (5/6*t)= -1/54 := by rw [side,mul_pow,ts];norm_num
  have w {u r : ℝ} (hu : u=r*t) : G t t u=1-(1+2*r)*(3/20) ∧ H t t u=(2+r-r*(3/20))*t := by
    subst u
    unfold G H
    constructor
    · linear_combination -(1+2*r)*ts
    · linear_combination -r*t*ts
  refine ⟨t,8/3*t,5/6*t, tp,by positivity,by positivity,by linarith,
    by rw [sl];norm_num,by rw [s₁];norm_num,by rw [s₂]; norm_num,by rw [sl];norm_num,
    ⟨rfl,by linarith,?_⟩,⟨rfl,by linarith,?_⟩⟩
  · obtain ⟨a,b⟩ := w (u := 8/3*t) (r := 8/3) rfl
    rw [alpha,sl,s₁,l,m,a,b]
    constructor
    · linear_combination -(80/27)*(2+8/3-(8/3)*(3/20))*ts
    · linarith
  · obtain ⟨a,b⟩ := w (u := 5/6*t) (r := 5/6) rfl
    rw [alpha,sl,s₂,l,m,a,b]
    constructor
    · linear_combination -(80/27)*(2+5/6-(5/6)*(3/20))*ts
    · linarith

end Tran

end

-- Kernel dependency report for every named theorem.
#print axioms Tran.Sign.sq
#print axioms Tran.Sign.nz
#print axioms Tran.comm
#print axioms Tran.rot
#print axioms Tran.dual
#print axioms Tran.cross
#print axioms Tran.mixed
#print axioms Tran.gram_id
#print axioms Tran.Foot.proj
#print axioms Tran.Foot.unit
#print axioms Tran.Foot.unique
#print axioms Tran.build_foot
#print axioms Tran.product
#print axioms Tran.angle
#print axioms Tran.side_coord
#print axioms Tran.side_inj
#print axioms Tran.coord_side
#print axioms Tran.strict_arc
#print axioms Tran.light
#print axioms Tran.future
#print axioms Tran.lorentz
#print axioms Tran.sphere_eq
#print axioms Tran.realize
#print axioms Tran.Config.cyc
#print axioms Tran.mkEdge
#print axioms Tran.Input.cfg
#print axioms Tran.Config.gram
#print axioms Tran.Config.real
#print axioms Tran.signed_sq
#print axioms Tran.getFoot
#print axioms Tran.diff_dot
#print axioms Tran.tan_dot
#print axioms Tran.chord_data
#print axioms Tran.chord_iff
#print axioms Tran.hyp_data
#print axioms Tran.hyp_iff
#print axioms Tran.chord_exists
#print axioms Tran.hyp_exists
#print axioms Tran.rad_eq
#print axioms Tran.rad_pos
#print axioms Tran.mass
#print axioms Tran.Phase.cyc
#print axioms Tran.phase_mk
#print axioms Tran.Config.square
#print axioms Tran.Phase.recover
#print axioms Tran.gram_filter
#print axioms Tran.orient
#print axioms Tran.input_eq
#print axioms Tran.equal_det
#print axioms Tran.proper_s
#print axioms Tran.proper_h
#print axioms Tran.cross_pair
#print axioms Tran.edge_pair
#print axioms Tran.central_raw
#print axioms Tran.central_product
#print axioms Tran.chord_raw
#print axioms Tran.chord_product
#print axioms Tran.scaled_equal
#print axioms Tran.central_equal
#print axioms Tran.plus_quad
#print axioms Tran.minus_quad
#print axioms Tran.negSign
#print axioms Tran.h_phase
#print axioms Tran.common_iff
#print axioms Tran.collapse_necessary
#print axioms Tran.collapse_sufficient
#print axioms Tran.hyper_aux
#print axioms Tran.gram_realization
#print axioms Tran.cfg_realize
#print axioms Tran.hyper_domain
#print axioms Tran.strict_parameter
#print axioms Tran.threshold
#print axioms Tran.question_8_2
#print axioms Tran.hyp_real
#print axioms Tran.example_shape
#print axioms Tran.hyperbolic_families
#print axioms Tran.den_pos
#print axioms Tran.second_circle
#print axioms Tran.second_pos
#print axioms Tran.main_axis
#print axioms Tran.axis_iff
#print axioms Tran.axis_two
#print axioms Tran.pair_gap
#print axioms Tran.branches
#print axioms Tran.main_test
#print axioms Tran.iso_test
#print axioms Tran.test_equiv
#print axioms Tran.extra_gram
#print axioms Tran.principal_gram
#print axioms Tran.area_cyc
#print axioms Tran.K_pos
#print axioms Tran.sphere_aux
#print axioms Tran.question_8_3
#print axioms Tran.sphere_real
#print axioms Tran.chord_strict
#print axioms Tran.centre_unique
#print axioms Tran.centre_candidate
#print axioms Tran.centre_iff
#print axioms Tran.centre_exists
#print axioms Tran.centres_equal
#print axioms Tran.principal_size
#print axioms Tran.principal_bounds
#print axioms Tran.extra_sum
#print axioms Tran.at_most_two
#print axioms Tran.extra_ne
#print axioms Tran.compare_centres
#print axioms Tran.collapsed_input
#print axioms Tran.collapsed_phase
#print axioms Tran.spherical_collapse
#print axioms Tran.extra_size
#print axioms Tran.sharp_roots
