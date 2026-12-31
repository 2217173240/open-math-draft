import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Marc Alexa, arXiv:2609.00917v1, introduction and §9.
The kernel uses strictly positive oriented volumes, just as (3) uses positive areas.
The squared Euclidean norm has no factor of one half, following (7). -/
noncomputable section
namespace HarmonicFan

structure Pt where
  x : ℝ
  y : ℝ
  z : ℝ

def minus (p q : Pt) : Pt := ⟨p.x - q.x, p.y - q.y, p.z - q.z⟩
def times (s : ℝ) (p : Pt) : Pt := ⟨s*p.x, s*p.y, s*p.z⟩
def dot (a b : Pt) := a.x*b.x + a.y*b.y + a.z*b.z
def sq (p : Pt) := dot p p
def cross (a b : Pt) : Pt :=
  ⟨a.y*b.z - a.z*b.y, a.z*b.x - a.x*b.z, a.x*b.y - a.y*b.x⟩
def triple (a b c : Pt) := dot a (cross b c)
def O : Pt := ⟨0,0,0⟩

inductive Pole | A | B deriving DecidableEq
inductive Belt | C | D | E deriving DecidableEq
inductive Vertex | top (i : Pole) | mid (j : Belt) deriving DecidableEq
open Pole Belt Vertex
abbrev Face := Pole × Belt

def v : Vertex → Pt
  | top A => ⟨-1/16,-1/4,0⟩
  | top B => ⟨1/8,1/2,0⟩
  | mid C => ⟨-1/16,1/4,0⟩
  | mid D => ⟨1/8,-1/2,-3/2⟩
  | mid E => ⟨1/8,-1/2,3/2⟩

def h : Vertex → ℝ | top _ => 1 | mid _ => 0

/-- Oriented triangles, indexed by the two omitted vertices. -/
def base : Face → Vertex × Vertex × Vertex
  | (A,C) => (top B, mid E, mid D)
  | (A,D) => (top B, mid C, mid E)
  | (A,E) => (top B, mid D, mid C)
  | (B,C) => (top A, mid D, mid E)
  | (B,D) => (top A, mid E, mid C)
  | (B,E) => (top A, mid C, mid D)

def den (p : Pt) (e : Face) :=
  triple (minus (v (base e).1) p) (minus (v (base e).2.1) p) (minus (v (base e).2.2) p)
def volume (p : Pt) (e : Face) := den p e / 6
def inside (p : Pt) := ∀ e, 0 < den p e

def a : Pole → Pt | A => ⟨4,1,0⟩ | B => ⟨-8,-2,0⟩
def n : Face → Pt
  | (A,C) => ⟨8,0,0⟩
  | (A,D) => ⟨-4,3,2⟩
  | (A,E) => ⟨-4,3,-2⟩
  | (B,C) => ⟨-4,-3,0⟩
  | (B,D) => ⟨-16,0,2⟩
  | (B,E) => ⟨-16,0,-2⟩

def w : Face → ℝ
  | (A,C) => 4/9
  | (A,_) => 1/9
  | (B,C) => 2/9
  | (B,_) => 1/18

def s (p : Pt) (e : Face) := 1 - dot (n e) p
def m (p : Pt) (u : ℝ) (e : Face) := u - dot (a e.1) p
def total (f : Face → ℝ) :=
  f (A,C) + f (A,D) + f (A,E) + f (B,C) + f (B,D) + f (B,E)
def volP : ℝ := 9/64

private theorem wpos (e : Face) : 0 < w e := by
  rcases e with ⟨i,j⟩
  cases i <;> cases j <;> norm_num [w]

private theorem nnpos (e : Face) : 0 < sq (n e) := by
  rcases e with ⟨i,j⟩
  cases i <;> cases j <;> norm_num [sq, dot, n]

/-- Direct evaluation of the six oriented scalar triple products. -/
theorem determinant (p : Pt) (e : Face) : den p e = 6 * volP * w e * s p e := by
  rcases e with ⟨i,j⟩
  cases i <;> cases j <;>
    simp only [den, triple, base, v, dot, minus, cross, volP, w, s, n] <;> ring

theorem kernel (p : Pt) : inside p ↔ ∀ e, 0 < s p e := by
  have hp : 0 < 6 * volP := by norm_num [volP]
  unfold inside
  apply forall_congr'
  intro e
  rw [determinant, mul_pos_iff_of_pos_left (mul_pos hp (wpos e))]

theorem volume_sum (p : Pt) : total (volume p) = 9/64 := by
  simp only [total, volume, determinant, s, n, dot, w, volP]
  ring

/-- The weighted dependence also tests if the data extend affinely. -/
theorem nonaffine : ¬ ∃ (g : Pt) (b : ℝ), ∀ i, dot g (v i) + b = h i := by
  rintro ⟨g,b,H⟩
  have hA := H (top A)
  have hB := H (top B)
  have hC := H (mid C)
  have hD := H (mid D)
  have hE := H (mid E)
  simp only [dot, v, h] at hA hB hC hD hE
  linarith only [hA,hB,hC,hD,hE]

/-- No prescribed vertex can be discarded. Each uniquely maximizes a linear functional. -/
def expose : Vertex → Pt
  | top A => ⟨-8,-1,0⟩
  | top B => ⟨0,1,0⟩
  | mid C => ⟨-8,1,0⟩
  | mid D => ⟨0,0,-1⟩
  | mid E => ⟨0,0,1⟩

theorem exposed (i j : Vertex) (hij : i ≠ j) :
    dot (expose i) (v j) < dot (expose i) (v i) := by
  rcases i with (i|i) <;> cases i <;> rcases j with (j|j) <;> cases j <;>
    first | exact (hij rfl).elim | norm_num [dot, expose, v]

theorem span3 : triple (minus (v (top B)) (v (top A)))
    (minus (v (mid C)) (v (top A))) (minus (v (mid D)) (v (top A))) ≠ 0 := by
  norm_num [triple, minus, dot, cross, v]

/-- A proper supporting plane cuts out this set of vertices. -/
def Supported (F : Set Vertex) :=
  ∃ (g : Pt) (b : ℝ), (∀ i, 0 ≤ b - dot g (v i)) ∧
    (∃ i, 0 < b - dot g (v i)) ∧ ∀ i, i ∈ F ↔ b - dot g (v i) = 0

def Facet (F : Set Vertex) := Supported F ∧ ∀ G, Supported G → F ⊆ G → G ⊆ F
def verts (e : Face) : Set Vertex := {i | i ≠ top e.1 ∧ i ≠ mid e.2}

theorem base_incidence (e : Face) (i : Vertex) :
    i ∈ verts e ↔ i = (base e).1 ∨ i = (base e).2.1 ∨ i = (base e).2.2 := by
  rcases e with ⟨l,r⟩
  cases l <;> cases r <;> rcases i with (i|i) <;> cases i <;> simp [verts, base]

private theorem listed (e : Face) : Supported (verts e) := by
  refine ⟨n e,1,?_,⟨top e.1,?_⟩,?_⟩
  · intro i
    rcases e with ⟨l,r⟩
    cases l <;> cases r <;> rcases i with (i|i) <;> cases i <;> norm_num [dot,n,v]
  · rcases e with ⟨l,r⟩
    cases l <;> cases r <;> norm_num [dot,n,v]
  · intro i
    rcases e with ⟨l,r⟩
    cases l <;> cases r <;> rcases i with (i|i) <;> cases i <;> norm_num [verts,dot,n,v] <;> decide

private theorem sub_face {F : Set Vertex} (H : Supported F) : ∃ e, F ⊆ verts e := by
  obtain ⟨g,b,hn,⟨k,hk⟩,hz⟩ := H
  let l := fun i => b - dot g (v i)
  have lin : 4*l (top A) + 2*l (top B) = 4*l (mid C) + l (mid D) + l (mid E) := by
    simp only [l, dot, v]
    ring
  have pos : 0 < 4*l (top A) + 2*l (top B) := by
    change 0 < l k at hk
    change ∀ i, 0 ≤ l i at hn
    rcases k with (k|k) <;> cases k <;>
      linarith only [lin,hk,hn (top A),hn (top B),hn (mid C),hn (mid D),hn (mid E)]
  have hp : ∃ i, 0 < l (top i) := by
    by_contra! h0
    linarith only [pos,h0 A,h0 B]
  have hq : ∃ j, 0 < l (mid j) := by
    by_contra! h0
    linarith only [lin,pos,h0 C,h0 D,h0 E]
  obtain ⟨i,hi⟩ := hp
  obtain ⟨j,hj⟩ := hq
  refine ⟨(i,j),fun k h => ⟨?_,?_⟩⟩
  · rintro rfl
    exact hi.ne' ((hz _).mp h)
  · rintro rfl
    exact hj.ne' ((hz _).mp h)

/-- Exactly the six displayed triangles are maximal proper exposed faces. -/
theorem facets (F : Set Vertex) : Facet F ↔ ∃ e, F = verts e := by
  constructor
  · intro H
    obtain ⟨e,he⟩ := sub_face H.1
    exact ⟨e,Set.Subset.antisymm he (H.2 _ (listed e) he)⟩
  · rintro ⟨⟨i,j⟩,rfl⟩
    refine ⟨listed _,fun G hG hsub => ?_⟩
    obtain ⟨⟨l,r⟩,h⟩ := sub_face hG
    have i_eq : l = i := by
      by_contra hne
      have H := h (hsub (show top l ∈ verts (i,j) from ⟨by simpa using hne,by simp⟩))
      exact H.1 rfl
    have j_eq : r = j := by
      by_contra hne
      have H := h (hsub (show mid r ∈ verts (i,j) from ⟨by simp,by simpa using hne⟩))
      exact H.2 rfl
    subst l r
    exact h
/-- The geometric gradient is specified by the three interpolation equations,
with the inserted value itself giving the additive constant at the apex. -/
def fits (p : Pt) (u : ℝ) (e : Face) (g : Pt) :=
  ∀ i ∈ verts e, dot g (minus (v i) p) = h i - u

def grad (p : Pt) (u : ℝ) (e : Face) :=
  minus (a e.1) (times (m p u e / s p e) (n e))

private theorem trace_values (e : Face) (i : Vertex) (hi : i ∈ verts e) :
    dot (a e.1) (v i) = h i ∧ dot (n e) (v i) = 1 := by
  rw [base_incidence] at hi
  rcases hi with rfl | rfl | rfl <;> rcases e with ⟨l,r⟩ <;>
    cases l <;> cases r <;> norm_num [base,dot,a,n,h,v]

private theorem dot_sub_scale (a b x y : Pt) (c : ℝ) :
    dot (minus a (times c b)) (minus x y) =
      (dot a x - dot a y) - c * (dot b x - dot b y) := by
  simp only [minus, dot, times]
  ring

theorem interpolation {p : Pt} (hp : inside p) (u : ℝ) (e : Face) :
    fits p u e (grad p u e) := by
  intro i hi
  obtain ⟨ha,hn⟩ := trace_values e i hi
  rw [grad,dot_sub_scale,ha,hn,← s,div_mul_cancel₀ _ (((kernel p).mp hp e).ne')]
  unfold m
  ring

private theorem nonsingular (x y z g g' : Pt) (hd : triple x y z ≠ 0)
    (hx : dot g x = dot g' x) (hy : dot g y = dot g' y) (hz : dot g z = dot g' z) :
    g = g' := by
  have H : ∀ q : Pt, triple x y z * dot g q = triple x y z * dot g' q := by
    intro q
    simp only [triple, cross, dot] at hx hy hz ⊢
    linear_combination (q.x*(y.y*z.z-y.z*z.y)+q.y*(y.z*z.x-y.x*z.z)+q.z*(y.x*z.y-y.y*z.x))*hx +
      (q.x*(z.y*x.z-z.z*x.y)+q.y*(z.z*x.x-z.x*x.z)+q.z*(z.x*x.y-z.y*x.x))*hy +
      (q.x*(x.y*y.z-x.z*y.y)+q.y*(x.z*y.x-x.x*y.z)+q.z*(x.x*y.y-x.y*y.x))*hz
  have e1 := mul_left_cancel₀ hd (H ⟨1,0,0⟩)
  have e2 := mul_left_cancel₀ hd (H ⟨0,1,0⟩)
  have e3 := mul_left_cancel₀ hd (H ⟨0,0,1⟩)
  cases g
  cases g'
  simp [dot] at e1 e2 e3
  congr

theorem unique_gradient {p : Pt} (hp : inside p) (u : ℝ) (e : Face) :
    ∃! g, fits p u e g := by
  have hg := interpolation hp u e
  refine ⟨grad p u e,hg,fun g hg' => ?_⟩
  have H : ∀ i ∈ verts e, dot g (minus (v i) p) = dot (grad p u e) (minus (v i) p) :=
    fun i hi => (hg' i hi).trans (hg i hi).symm
  apply nonsingular _ _ _ _ _ (show triple (minus (v (base e).1) p)
    (minus (v (base e).2.1) p) (minus (v (base e).2.2) p) ≠ 0 from (hp e).ne')
  · exact H _ ((base_incidence _ _).mpr (.inl rfl))
  · exact H _ ((base_incidence _ _).mpr (.inr (.inl rfl)))
  · exact H _ ((base_incidence _ _).mpr (.inr (.inr rfl)))

/-- Integrated squared gradient in physical units. -/
def energy (p : Pt) (u : ℝ) := total fun e => volume p e * sq (grad p u e)
def Ebar (p : Pt) (u : ℝ) := energy p u / volP
def row (p : Pt) (u : ℝ) (e : Face) :=
  w e * (sq (a e.1) * s p e - 2 * dot (a e.1) (n e) * m p u e +
    sq (n e) * m p u e ^ 2 / s p e)

private theorem expand_sq (a n : Pt) (t : ℝ) :
    sq (minus a (times t n)) = sq a - 2*dot a n*t + sq n*t^2 := by
  simp only [sq,minus,times,dot]
  ring

private theorem row_energy {p : Pt} (hp : inside p) (u : ℝ) (e : Face) :
    volume p e * sq (grad p u e) = volP * row p u e := by
  rw [volume, determinant, grad, expand_sq, row]
  have hs := ((kernel p).mp hp e).ne'
  field_simp

theorem row_sum {p : Pt} (hp : inside p) (u : ℝ) : Ebar p u = total (row p u) := by
  unfold Ebar energy total
  simp only [row_energy hp]
  rw [div_eq_iff (show volP ≠ 0 by norm_num [volP])]
  ring

private theorem add_total (f g : Face → ℝ) :
    (total fun e => f e + g e) = total f + total g := by unfold total; ring

private theorem scale_total (f : Face → ℝ) (c : ℝ) :
    (total fun e => f e * c) = total f * c := by unfold total; ring

private theorem total_nonneg {f : Face → ℝ} (hf : ∀ e, 0 ≤ f e) : 0 ≤ total f := by
  unfold total
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (hf _) (hf _))
    (hf _)) (hf _)) (hf _)) (hf _)

private theorem total_mono {f g : Face → ℝ} (hf : ∀ e, f e ≤ g e) : total f ≤ total g := by
  unfold total
  exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (hf _) (hf _))
    (hf _)) (hf _)) (hf _)) (hf _)

def stiff (p : Pt) (e : Face) := w e * sq (n e) / s p e
def load (p : Pt) (e : Face) :=
  w e * dot (a e.1) (n e) + stiff p e * dot (a e.1) p
def harmonic (p : Pt) := total (load p) / total (stiff p)
def reduced (p : Pt) := Ebar p (harmonic p)

private theorem stiff_pos {p : Pt} (hp : inside p) (e : Face) : 0 < stiff p e :=
  div_pos (mul_pos (wpos e) (nnpos e)) ((kernel p).mp hp e)

private theorem stiffness {p : Pt} (hp : inside p) : 0 < total (stiff p) := by
  have h := stiff_pos hp
  unfold total
  exact add_pos (add_pos (add_pos (add_pos (add_pos (h _) (h _)) (h _)) (h _)) (h _)) (h _)

private theorem quadratic {p : Pt} (hp : inside p) (u : ℝ) :
    Ebar p u = total (row p 0) + total (stiff p) * u^2 + total (load p) * (-2*u) := by
  rw [row_sum hp, ← scale_total, ← scale_total, ← add_total, ← add_total]
  apply congrArg total
  funext e
  simp only [row,m,load,stiff]
  ring

/-- Elimination of the inserted value, before the spatial minimization. -/
theorem square_completion {p : Pt} (hp : inside p) (u : ℝ) :
    Ebar p u = reduced p + total (stiff p) * (u - harmonic p)^2 := by
  rw [reduced,quadratic hp,quadratic hp,harmonic]
  have hn := (stiffness hp).ne'
  field_simp
  ring

theorem harmonic_minimum {p : Pt} (hp : inside p) (u : ℝ) :
    reduced p ≤ Ebar p u ∧ (Ebar p u = reduced p ↔ u = harmonic p) := by
  rw [square_completion hp]
  have ha := stiffness hp
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg ha.le (sq_nonneg _))
  · simp [ha.ne',sub_eq_zero]
/-- Reference fractions on the six cones. Equality is required only in the limit. -/
def r : Face → ℝ
  | (A,C) => 1/2
  | (A,_) => 0
  | (B,C) => 1
  | (B,_) => 32/65
def lower : ℝ := 2534/195

def residual (p : Pt) (u : ℝ) (e : Face) := m p u e - r e * s p e
def remainder (p : Pt) (u : ℝ) (e : Face) := stiff p e * residual p u e ^ 2
def support (p : Pt) (u : ℝ) (e : Face) :=
  w e * (sq (a e.1) * s p e - 2 * dot (a e.1) (n e) * m p u e +
    sq (n e) * (2*r e*m p u e - r e^2*s p e))

private theorem decomposition {p : Pt} (hp : inside p) (u : ℝ) (e : Face) :
    row p u e = support p u e + remainder p u e := by
  unfold row support remainder stiff residual
  have hn := ((kernel p).mp hp e).ne'
  field_simp
  ring

private theorem support_sum (p : Pt) (u : ℝ) :
    total (support p u) = lower + 782/585 * s p (A,C) := by
  simp only [total,support,sq,dot,m,s,a,n,w,r,lower]
  ring

/-- Exact gap for every real lift, including values outside the lifted simplex. -/
theorem certificate {p : Pt} (hp : inside p) (u : ℝ) :
    Ebar p u = 2534/195 + 782/585 * (1-8*p.x) + total (remainder p u) := by
  rw [row_sum hp,show row p u = _ from funext (decomposition hp u),add_total,support_sum]
  simp [lower,s,dot,n]

private theorem rem_nn {p : Pt} (hp : inside p) (u : ℝ) (e : Face) :
    0 ≤ remainder p u e := mul_nonneg (stiff_pos hp e).le (sq_nonneg _)

private theorem first_slack {p : Pt} (hp : inside p) : 0 < 1-8*p.x := by
  simpa [s,n,dot] using (kernel p).mp hp (A,C)

theorem sharp_lower {p : Pt} (hp : inside p) (u : ℝ) :
    2534/195 < Ebar p u := by
  rw [certificate hp]
  have hgap := mul_pos (by norm_num : (0:ℝ) < 782/585) (first_slack hp)
  exact (lt_add_of_pos_right _ hgap).trans_le
    (le_add_of_nonneg_right (total_nonneg (rem_nn hp u)))

def limitPt : Pt := ⟨1/8,-1/130,0⟩
def limitVal : ℝ := 32/65

/-- The collapsed face BED has strictly positive barycentric weights 64,33,33 over 130. -/
theorem facet_limit :
    ¬ inside limitPt ∧ den limitPt (A,C) = 0 ∧
    (∀ e, e ≠ (A,C) → 0 < den limitPt e) ∧
    limitVal = 64/130 * h (top B) + 33/130 * h (mid E) + 33/130 * h (mid D) ∧
    (∀ g : Pt, dot g limitPt =
      64/130 * dot g (v (top B)) + 33/130 * dot g (v (mid E)) +
      33/130 * dot g (v (mid D))) := by
  refine ⟨fun hp => ?_,?_,?_,?_,?_⟩
  · have H := first_slack hp
    norm_num [limitPt] at H
  · norm_num [determinant,volP,w,s,dot,n,limitPt]
  · rintro ⟨i,j⟩ hne
    cases i <;> cases j <;>
      first | exact (hne rfl).elim | norm_num [determinant,volP,w,s,dot,n,limitPt]
  · norm_num [h,limitVal]
  · intro g
    simp only [dot,v,limitPt]
    ring

private theorem limit_exact (e : Face) : residual limitPt limitVal e = 0 := by
  rcases e with ⟨i,j⟩
  cases i <;> cases j <;> norm_num [residual,limitPt,limitVal,r,m,s,dot,a,n]

def path (t : ℝ) := times (1-t) limitPt
def liftPath (t : ℝ) := (1-t)*limitVal + t/2

private theorem path_slack (t : ℝ) (e : Face) :
    s (path t) e = (1-t)*s limitPt e + t := by
  simp only [s,path,times,dot]
  ring

private theorem path_ge {t : ℝ} (ht : t ≤ 1) (e : Face) : t ≤ s (path t) e := by
  rw [path_slack]
  have hh : 0 ≤ s limitPt e := by
    rcases e with ⟨i,j⟩
    cases i <;> cases j <;> norm_num [s,limitPt,dot,n]
  exact le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr ht) hh)

theorem path_inside {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) : inside (path t) :=
  (kernel _).mpr fun e => ht.trans_le (path_ge ht' e)

private theorem path_residual (t : ℝ) (e : Face) :
    residual (path t) (liftPath t) e = (1/2 - r e)*t := by
  have H := limit_exact e
  rw [residual,path_slack]
  simp only [residual,m,path,times,dot,liftPath] at H ⊢
  linear_combination (1-t)*H

private def cost (e : Face) := w e * sq (n e) * (1/2 - r e)^2
private theorem cost_total : total cost + 782/585 = 282/65 := by
  norm_num [total,cost,w,sq,n,dot,r]

private theorem rem_le {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (e : Face) :
    remainder (path t) (liftPath t) e ≤ cost e * t := by
  have hs := path_ge ht' e
  have hd := ht.trans_le hs
  have hc : 0 ≤ cost e := mul_nonneg (mul_pos (wpos e) (nnpos e)).le (sq_nonneg _)
  rw [remainder,path_residual,stiff,div_mul_eq_mul_div,div_le_iff₀ hd]
  calc
    _ = cost e * t * t := by unfold cost; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (mul_nonneg hc ht.le)

/-- In particular the minimizing lift is allowed to vary independently of the trial lift. -/
theorem path_estimate {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    2534/195 < reduced (path t) ∧ reduced (path t) ≤ 2534/195 + (282/65)*t := by
  have hp := path_inside ht ht'
  refine ⟨sharp_lower hp _,(harmonic_minimum hp (liftPath t)).1.trans ?_⟩
  rw [certificate hp]
  have H := total_mono (rem_le ht ht')
  rw [scale_total] at H
  have Hx : 1-8*(path t).x = t := by simp only [path,times,limitPt]; ring
  rw [Hx]
  have hc : total cost = 282/65 - 782/585 := by linarith only [cost_total]
  rw [hc] at H
  linarith only [H]

def attainable := { y : ℝ | ∃ p, inside p ∧ reduced p = y }

theorem infimum : IsGLB attainable (2534/195) := by
  constructor
  · rintro _ ⟨p,hp,rfl⟩
    exact (sharp_lower hp _).le
  · intro b hb
    by_contra! hn
    let t := min 1 ((b - 2534/195)/5)
    have ht : 0 < t := lt_min (by norm_num) (by linarith only [hn])
    have ht' : t ≤ 1 := min_le_left _ _
    have hsmall : t ≤ (b - 2534/195)/5 := min_le_right _ _
    have z : b ≤ reduced (path t) := hb ⟨_,path_inside ht ht',rfl⟩
    linarith only [z,hsmall,ht,(path_estimate ht ht').2]

/-- Literal nonexistence for the physical energy, after freely optimizing the apex value. -/
theorem no_interior_center :
    ¬ ∃ p, inside p ∧ ∀ q, inside q → energy p (harmonic p) ≤ energy q (harmonic q) := by
  rintro ⟨p,hp,hm⟩
  have hmin : reduced p ∈ lowerBounds attainable := by
    rintro _ ⟨q,hq,rfl⟩
    exact div_le_div_of_nonneg_right (hm q hq) (by norm_num [volP])
  exact (sharp_lower hp (harmonic p)).not_ge (infimum.2 hmin)
private theorem le_total {f : Face → ℝ} (hf : ∀ e, 0 ≤ f e) (e : Face) :
    f e ≤ total f := by
  rcases e with ⟨i,j⟩
  unfold total
  cases i <;> cases j <;>
    linarith only [hf (A,C),hf (A,D),hf (A,E),hf (B,C),hf (B,D),hf (B,E)]

private theorem stiffness_uniform {p : Pt} (hp : inside p) (e : Face) :
    1/4 ≤ stiff p e := by
  have one : (total fun f => w f * s p f) = 1 := by
    simp only [total,w,s,n,dot]
    ring
  have hs := (kernel p).mp hp
  have hbound : w e * s p e ≤ 1 :=
    (le_total (f := fun f => w f * s p f)
      (fun f => (mul_pos (wpos f) (hs f)).le) e).trans_eq one
  have hn : 1/4 ≤ w e * (w e * sq (n e)) := by
    rcases e with ⟨i,j⟩
    cases i <;> cases j <;> norm_num [w,sq,n,dot]
  rw [stiff,le_div_iff₀ (hs e)]
  apply le_of_mul_le_mul_left _ (wpos e)
  linarith only [hbound,hn]

private theorem close_residual {p : Pt} (hp : inside p) {u δ : ℝ}
    (hd : 0 < δ) (he : Ebar p u < 2534/195 + δ^2 / 4) (e : Face) :
    -δ < residual p u e ∧ residual p u e < δ := by
  have H := le_total (rem_nn hp u) e
  rw [remainder] at H
  have hle := mul_le_mul_of_nonneg_right (stiffness_uniform hp e)
    (sq_nonneg (residual p u e))
  rw [certificate hp] at he
  have Hsq : residual p u e ^ 2 < δ^2 := by
    linarith only [H,hle,he,first_slack hp]
  constructor
  · by_contra! h0
    nlinarith only [Hsq,hd,h0]
  · by_contra! h0
    nlinarith only [Hsq,hd,h0]

/-- Uniform isolation of the unique limiting location and height.
This quantifies over all near-minimizers, not just the chosen ray. -/
theorem only_at_facet (ε : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ (p : Pt) (u : ℝ), inside p → Ebar p u < 2534/195 + η →
      |p.x - 1/8| < ε ∧ |p.y + 1/130| < ε ∧ |p.z| < ε ∧ |u - 32/65| < ε := by
  let δ := ε/10
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨min δ (δ^2/4),lt_min hd (by positivity),?_⟩
  intro p u hp he
  have h1 := he.trans_le (add_le_add_right (min_le_left _ _) _)
  have h2 := he.trans_le (add_le_add_right (min_le_right _ _) _)
  have hs := first_slack hp
  rw [certificate hp] at h1
  have h3 : 1-8*p.x < δ := by linarith only [h1,hs,total_nonneg (rem_nn hp u)]
  obtain ⟨a₁,a₂⟩ := close_residual hp hd h2 (A,C)
  obtain ⟨b₁,b₂⟩ := close_residual hp hd h2 (B,D)
  obtain ⟨c₁,c₂⟩ := close_residual hp hd h2 (B,E)
  simp only [residual,m,s,dot,r,n,a,δ] at a₁ a₂ b₁ b₂ c₁ c₂ h3
  simp only [abs_lt]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
    linarith only [a₁,a₂,b₁,b₂,c₁,c₂,hε,h3,hs]

/-- Actual barycentric combinations of the five vertices. -/
def combine (f : Pt → ℝ) (a b c d e : ℝ) :=
  a*f (v (top A)) + b*f (v (top B)) + c*f (v (mid C)) +
    d*f (v (mid D)) + e*f (v (mid E))

def mixture (p : Pt) (a b c d e : ℝ) :=
  a+b+c+d+e=1 ∧ p.x=combine Pt.x a b c d e ∧
  p.y=combine Pt.y a b c d e ∧ p.z=combine Pt.z a b c d e

def hull (P : ℝ → Prop) (p : Pt) :=
  ∃ a b c d e, P a ∧ P b ∧ P c ∧ P d ∧ P e ∧ mixture p a b c d e

private def low (p : Pt) := max (4*p.x+p.y) (-8*p.x-2*p.y)
private def high (p : Pt) :=
  min (1-4*p.x+p.y) (min (1+8*p.x-2*p.y-2*p.z) (1+8*p.x-2*p.y+2*p.z))

private theorem inverse_mix (p : Pt) (u : ℝ) :
    mixture p
      (2/3*(u-(4*p.x+p.y))) (1/3*(u-(-8*p.x-2*p.y)))
      (2/3*(1-4*p.x+p.y-u)) (1/6*(1+8*p.x-2*p.y-2*p.z-u))
      (1/6*(1+8*p.x-2*p.y+2*p.z-u)) := by
  simp only [mixture,combine,v]
  exact ⟨by ring,by ring,by ring,by ring⟩

private theorem mix_slacks {p : Pt} {b₀ b₁ c₀ c₁ c₂ : ℝ} (hm : mixture p b₀ b₁ c₀ c₁ c₂) :
    s p (A,C) = 3/2*b₀ + 3/2*c₀ ∧ s p (A,D) = 3/2*b₀ + 6*c₁ ∧
    s p (A,E) = 3/2*b₀ + 6*c₂ ∧ s p (B,C) = 3*b₁ + 3/2*c₀ ∧
    s p (B,D) = 3*b₁ + 6*c₁ ∧ s p (B,E) = 3*b₁ + 6*c₂ := by
  obtain ⟨hs,hx,hy,hz⟩ := hm
  simp only [s,dot,n,hx,hy,hz,combine,v]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linear_combination -hs

private theorem six (P : Face → Prop) :
    (∀ e, P e) ↔ P (A,C) ∧ P (A,D) ∧ P (A,E) ∧ P (B,C) ∧ P (B,D) ∧ P (B,E) := by
  constructor
  · intro H
    exact ⟨H _,H _,H _,H _,H _,H _⟩
  · rintro ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ ⟨i,j⟩
    cases i <;> cases j <;> assumption

theorem closed_hull (p : Pt) : hull (0 ≤ ·) p ↔ ∀ e, 0 ≤ den p e := by
  have hs : ∀ e, 0 ≤ den p e ↔ 0 ≤ s p e := by
    intro e
    rw [determinant,mul_nonneg_iff_of_pos_left
      (mul_pos (show 0 < 6*volP by norm_num [volP]) (wpos e))]
  simp_rw [hs]
  rw [six]
  constructor
  · rintro ⟨b₀,b₁,c₀,c₁,c₂,h₀,h₁,h₂,h₃,h₄,hm⟩
    obtain ⟨q₁,q₂,q₃,q₄,q₅,q₆⟩ := mix_slacks hm
    rw [q₁,q₂,q₃,q₄,q₅,q₆]
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> positivity
  · intro H
    simp only [s,dot,n] at H
    obtain ⟨q₁,q₂,q₃,q₄,q₅,q₆⟩ := H
    have hle : low p ≤ high p := by
      simp only [low,high,max_le_iff,le_min_iff]
      repeat' first | constructor | linarith only [q₁,q₂,q₃,q₄,q₅,q₆]
    have hu := le_max_left (4*p.x+p.y) (-8*p.x-2*p.y)
    have hv := le_max_right (4*p.x+p.y) (-8*p.x-2*p.y)
    simp only [high,le_min_iff] at hle
    obtain ⟨hl,hr,ht⟩ := hle
    refine ⟨_,_,_,_,_,?_,?_,?_,?_,?_,inverse_mix p (low p)⟩ <;>
      unfold low at * <;> linarith only [hu,hv,hl,hr,ht]

theorem interior_hull (p : Pt) : hull (0 < ·) p ↔ inside p := by
  rw [kernel,six]
  constructor
  · rintro ⟨b₀,b₁,c₀,c₁,c₂,h₀,h₁,h₂,h₃,h₄,hm⟩
    obtain ⟨q₁,q₂,q₃,q₄,q₅,q₆⟩ := mix_slacks hm
    rw [q₁,q₂,q₃,q₄,q₅,q₆]
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> positivity
  · intro H
    simp only [s,dot,n] at H
    obtain ⟨q₁,q₂,q₃,q₄,q₅,q₆⟩ := H
    have hlt : low p < high p := by
      simp only [low,high,max_lt_iff,lt_min_iff]
      repeat' first | constructor | linarith only [q₁,q₂,q₃,q₄,q₅,q₆]
    obtain ⟨u,hu,hv⟩ := exists_between hlt
    simp only [low,max_lt_iff] at hu
    simp only [high,lt_min_iff] at hv
    obtain ⟨h₁,h₂⟩ := hu
    obtain ⟨h₃,h₄,h₅⟩ := hv
    refine ⟨_,_,_,_,_,?_,?_,?_,?_,?_,inverse_mix p u⟩ <;>
      linarith only [h₁,h₂,h₃,h₄,h₅]

/-! A different model. Permit closed-hull locations, require the fixed boundary
trace there, and delete precisely the zero-volume cells. -/
def compatible (p : Pt) (u : ℝ) :=
  hull (0 ≤ ·) p ∧ ∀ e, den p e = 0 → m p u e = 0

def relaxed (p : Pt) (u : ℝ) := (total fun e =>
  if den p e = 0 then 0 else volume p e * sq (grad p u e)) / volP

private theorem closed_row {p : Pt} {u : ℝ} (hp : compatible p u) (e : Face) :
    (if den p e = 0 then 0 else volume p e * sq (grad p u e)) =
      volP * (support p u e + remainder p u e) := by
  have h0 := mul_pos (show 0 < 6*volP by norm_num [volP]) (wpos e)
  by_cases hZ : den p e = 0
  · have hm := hp.2 e hZ
    have hs := (mul_eq_zero.mp ((determinant p e).symm.trans hZ)).resolve_left h0.ne'
    simp [hZ,support,remainder,residual,hm,hs]
  · have hs : s p e ≠ 0 := by
      intro h
      exact hZ (by rw [determinant,h,mul_zero])
    rw [if_neg hZ,volume,determinant,grad,expand_sq]
    unfold support remainder stiff residual
    field_simp
    ring

private theorem closed_cases {p : Pt} {u : ℝ} (hp : compatible p u) (e : Face) :
    0 ≤ remainder p u e ∧ (remainder p u e = 0 → residual p u e = 0) := by
  have hd := (closed_hull p).mp hp.1 e
  rcases hd.eq_or_lt with h|h
  · have hm := hp.2 e h.symm
    have hs := (mul_eq_zero.mp ((determinant p e).symm.trans h.symm)).resolve_left
      (mul_pos (show 0 < 6*volP by norm_num [volP]) (wpos e)).ne'
    simp [remainder,residual,hm,hs]
  · rw [determinant,mul_pos_iff_of_pos_left
      (mul_pos (show 0 < 6*volP by norm_num [volP]) (wpos e))] at h
    have hc : 0 < stiff p e := div_pos (mul_pos (wpos e) (nnpos e)) h
    exact ⟨mul_nonneg hc.le (sq_nonneg _),fun hm =>
      sq_eq_zero_iff.mp ((mul_eq_zero.mp hm).resolve_left hc.ne')⟩

private theorem closed_gap {p : Pt} {u : ℝ} (hp : compatible p u) :
    relaxed p u = 2534/195 + 782/585 * (1-8*p.x) + total (remainder p u) := by
  have hh : relaxed p u = total (support p u) + total (remainder p u) := by
    unfold relaxed total
    simp only [closed_row hp]
    rw [div_eq_iff (show volP ≠ 0 by norm_num [volP])]
    ring
  rw [hh,support_sum]
  simp [lower,s,dot,n]

/-- The alternative closed model really attains the bound at the stated trace. -/
theorem relaxed_attainment : compatible limitPt limitVal ∧
    relaxed limitPt limitVal = 2534/195 := by
  have hp : compatible limitPt limitVal := by
    constructor
    · apply (closed_hull _).mpr
      intro e
      by_cases h : e = (A,C)
      · subst e
        exact facet_limit.2.1.ge
      · exact (facet_limit.2.2.1 e h).le
    · intro e he
      have heq : e = (A,C) := by
        by_contra hn
        exact (facet_limit.2.2.1 e hn).ne' he
      subst e
      norm_num [m,limitPt,limitVal,a,dot]
  refine ⟨hp,?_⟩
  rw [closed_gap hp]
  have H : total (remainder limitPt limitVal) = 0 := by
    simp [total,remainder,limit_exact]
  rw [H]
  norm_num [limitPt]

theorem relaxed_optimum {p : Pt} {u : ℝ} (hp : compatible p u) :
    2534/195 ≤ relaxed p u ∧
    (relaxed p u = 2534/195 ↔ p = limitPt ∧ u = limitVal) := by
  have hs := (closed_hull _).mp hp.1 (A,C)
  rw [determinant,mul_nonneg_iff_of_pos_left
    (mul_pos (show 0 < 6*volP by norm_num [volP]) (wpos _))] at hs
  have hx : 0 ≤ 1-8*p.x := by simpa [s,n,dot] using hs
  have nn := fun e => (closed_cases hp e).1
  have ht := total_nonneg nn
  have he := closed_gap hp
  refine ⟨by linarith only [he,ht,hx],?_,?_⟩
  · intro hz
    have H : ∀ e, residual p u e = 0 := by
      intro e
      apply (closed_cases hp e).2
      linarith only [nn e,le_total nn e,he,hx,hz]
    have h₁ := H (A,C)
    have h₂ := H (B,D)
    have h₃ := H (B,E)
    simp only [residual,m,s,r,a,n,dot] at h₁ h₂ h₃
    have h₀ : p.x = 1/8 := by linarith only [ht,hx,he,hz]
    have hy : p.y = -1/130 := by linarith only [h₀,h₁,h₂,h₃]
    have hz' : p.z = 0 := by linarith only [h₂,h₃]
    have hu : u = 32/65 := by linarith only [hy,h₁]
    refine ⟨?_,hu⟩
    cases p
    simp [limitPt] at h₀ hy hz' ⊢
    exact ⟨h₀,hy,hz'⟩
  · rintro ⟨rfl,rfl⟩
    exact relaxed_attainment.2

/-- Set of physical energies of all positive fans described exclusively
by their spoke equations. This definition does not use the gradient formula. -/
def physical : Set ℝ :=
  {y | ∃ (p : Pt) (u : ℝ) (G : Face → Pt), inside p ∧
    (∀ e, fits p u e (G e)) ∧ (total fun e => volume p e * sq (G e)) = y}

private theorem raw_fan {p : Pt} (hp : inside p) (u : ℝ) : energy p u ∈ physical :=
  ⟨p,u,grad p u,hp,interpolation hp u,rfl⟩

private theorem raw_identity (p : Pt) (u : ℝ) :
    energy p u = volP * Ebar p u := by
  rw [Ebar,mul_div_cancel₀ _ (by norm_num [volP] : volP ≠ 0)]

theorem physical_strict {y : ℝ} (hy : y ∈ physical) : 3801/2080 < y := by
  obtain ⟨p,u,G,hp,hG,rfl⟩ := hy
  have he : G = grad p u := by
    funext e
    exact (unique_gradient hp u e).unique (hG e) (interpolation hp u e)
  rw [he]
  change 3801/2080 < energy p u
  rw [raw_identity,volP]
  linarith only [sharp_lower hp u]

theorem physical_infimum : IsGLB physical (3801/2080) := by
  refine ⟨fun _ hy => (physical_strict hy).le,?_⟩
  intro b hb
  have hlow : b / volP ∈ lowerBounds attainable := by
    rintro _ ⟨p,hp,rfl⟩
    exact div_le_div_of_nonneg_right (hb (raw_fan hp (harmonic p))) (by norm_num [volP])
  have H := infimum.2 hlow
  change b / volP ≤ 2534/195 at H
  rw [volP] at H
  linarith only [H]

theorem no_least_physical_energy : ¬ ∃ y, IsLeast physical y := by
  rintro ⟨y,hy,hm⟩
  exact (physical_strict hy).not_ge (physical_infimum.2 hm)

/-! A dimension-independent geometric criterion for the fixed fan.
Use joint coordinates z = (p,u). The affine forms S and M are the inward
distance and the discrepancy from the tangential trace extension. The coefficient
W is base area divided by dimension, and A2 is squared tangential slope. -/
namespace Balance
variable {I J : Type} [Fintype I] [Fintype J]

structure Fan (I J : Type) where
  normal : J → I → ℝ
  discrepancy : J → I → ℝ
  offset : J → ℝ
  constant : J → ℝ
  W : J → ℝ
  A2 : J → ℝ
  positive : ∀ j, 0 < W j

def pair (l z : I → ℝ) := ∑ i, l i * z i
def step (z d : I → ℝ) (t : ℝ) : I → ℝ := fun i => z i + t * d i

variable (F : Fan I J)
def S (z : I → ℝ) (j : J) := F.offset j + pair (F.normal j) z
def M (z : I → ℝ) (j : J) := F.constant j + pair (F.discrepancy j) z
def valid (z : I → ℝ) := ∀ j, 0 < S F z j
def slope (z : I → ℝ) (j : J) := M F z j / S F z j

def value (z : I → ℝ) :=
  ∑ j, F.W j * (F.A2 j * S F z j + M F z j ^ 2 / S F z j)

def force (q : J → ℝ) (i : I) :=
  ∑ j, F.W j * ((F.A2 j - q j ^ 2) * F.normal j i +
                 2*q j * F.discrepancy j i)

def stress (q : J → ℝ) (d : I → ℝ) :=
  ∑ j, F.W j * ((F.A2 j - q j ^ 2) * pair (F.normal j) d +
                 2*q j * pair (F.discrepancy j) d)

private theorem stress_pair (q : J → ℝ) (d : I → ℝ) :
    stress F q d = pair (force F q) d := by
  unfold stress pair force
  simp only [Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem pair_step (l z d : I → ℝ) (t : ℝ) :
    pair l (step z d t) = pair l z + t * pair l d := by
  simp only [pair,step,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

omit [Fintype J] in
private theorem slack_step (z d : I → ℝ) (t : ℝ) (j : J) :
    S F (step z d t) j = S F z j + t * pair (F.normal j) d := by
  rw [S,S,pair_step,add_assoc]

omit [Fintype J] in
private theorem mismatch_step (z d : I → ℝ) (t : ℝ) (j : J) :
    M F (step z d t) j = M F z j + t * pair (F.discrepancy j) d := by
  rw [M,M,pair_step,add_assoc]

private theorem one_cell (a w s m n b q t : ℝ)
    (hm : m = q*s) (ht : 0 < s+t*n) :
    w * (a*(s+t*n) + (m+t*b)^2/(s+t*n)) =
      w * (a*s + q^2*s) + t*(w*((a-q^2)*n+2*q*b)) +
      t^2 * (w*(b-q*n)^2/(s+t*n)) := by
  rw [hm]
  have h := ht.ne'
  field_simp
  ring

private def delta (q : J → ℝ) (d : I → ℝ) (j : J) :=
  pair (F.discrepancy j) d - q j * pair (F.normal j) d

private def penalty (q : J → ℝ) (d y : I → ℝ) :=
  ∑ j, F.W j * delta F q d j ^ 2 / S F y j

private theorem variation {z : I → ℝ} (hz : valid F z) (d : I → ℝ) (t : ℝ)
    (ht : valid F (step z d t)) :
    value F (step z d t) = value F z + t * pair (force F (slope F z)) d +
      t^2 * penalty F (slope F z) d (step z d t) := by
  rw [← stress_pair]
  unfold value stress penalty
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have hm : M F z j = slope F z j * S F z j := (div_mul_cancel₀ _ (hz j).ne').symm
  have hq : M F z j ^ 2 / S F z j = slope F z j ^ 2 * S F z j := by
    rw [hm]
    have hs := (hz j).ne'
    field_simp
  rw [slack_step,mismatch_step,hq]
  exact one_cell _ _ _ _ _ _ _ _ hm (by rw [← slack_step]; exact ht j)

private theorem small_scalar (a b : ℝ) (ha : 0 < a) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 < t → t ≤ ε → a/2 ≤ a + t*b := by
  by_cases hb : 0 ≤ b
  · refine ⟨1,by norm_num,fun t ht _ => ?_⟩
    linarith only [ha,mul_nonneg ht.le hb]
  · have hneg : 0 < -b := by linarith only [hb]
    refine ⟨(a/2)/(-b), by positivity,fun t _ ht => ?_⟩
    linarith only [(le_div_iff₀ hneg).mp ht]

omit [Fintype J] in
private theorem small_set {z : I → ℝ} (hz : valid F z) (d : I → ℝ) (L : Finset J) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 < t → t ≤ ε → ∀ j ∈ L,
      S F z j/2 ≤ S F (step z d t) j := by
  classical
  induction L using Finset.induction_on with
  | empty => exact ⟨1,by norm_num,by simp⟩
  | @insert j L _ ih =>
    obtain ⟨ε,he,H⟩ := ih
    obtain ⟨δ,hd,H'⟩ := small_scalar _ (pair (F.normal j) d) (hz j)
    refine ⟨min ε δ,lt_min he hd,?_⟩
    intro t ht ht' k hk
    rcases Finset.mem_insert.mp hk with rfl|h
    · rw [slack_step]
      exact H' t ht (ht'.trans (min_le_right _ _))
    · exact H t ht (ht'.trans (min_le_left _ _)) k h

private theorem nonneg_penalty (q : J → ℝ) (d : I → ℝ) {y : I → ℝ}
    (hy : valid F y) : 0 ≤ penalty F q d y :=
  Finset.sum_nonneg fun j _ =>
    div_nonneg (mul_nonneg (F.positive j).le (sq_nonneg _)) (hy j).le

private theorem penalty_bound (q : J → ℝ) (d : I → ℝ) {z y : I → ℝ}
    (hz : valid F z) (h : ∀ j, S F z j / 2 ≤ S F y j) :
    penalty F q d y ≤ 2 * penalty F q d z := by
  unfold penalty
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have hpos : 0 < S F z j/2 := half_pos (hz j)
  calc
    _ ≤ F.W j * delta F q d j ^ 2 / (S F z j/2) :=
      div_le_div_of_nonneg_left (mul_nonneg (F.positive j).le (sq_nonneg _)) hpos (h j)
    _ = _ := by ring

private theorem directional {z : I → ℝ} (hz : valid F z)
    (hmin : ∀ y, valid F y → value F z ≤ value F y) (d : I → ℝ) :
    0 ≤ pair (force F (slope F z)) d := by
  by_contra! hneg
  let L := pair (force F (slope F z)) d
  let B := penalty F (slope F z) d z
  have hn : 0 < -L := neg_pos.mpr hneg
  obtain ⟨δ,hd,H⟩ := small_scalar _ (-(2*B)) hn
  obtain ⟨ε,he,K⟩ := small_set F hz d Finset.univ
  let t := min ε δ
  have ht : 0 < t := lt_min he hd
  have hy : ∀ j, S F z j / 2 ≤ S F (step z d t) j :=
    fun j => K t ht (min_le_left _ _) j (Finset.mem_univ _)
  have hv : valid F (step z d t) := fun j => (half_pos (hz j)).trans_le (hy j)
  have hab := penalty_bound F (slope F z) d hz hy
  have hs : L + t * penalty F (slope F z) d (step z d t) < 0 := by
    change penalty F (slope F z) d (step z d t) ≤ 2*B at hab
    linarith only [hn,H t ht (min_le_right _ _),mul_le_mul_of_nonneg_left hab ht.le]
  have hg := hmin _ hv
  rw [variation F hz d t hv] at hg
  change value F z ≤ value F z + t*L + _ at hg
  linarith only [hg,mul_neg_of_pos_of_neg ht hs]

/-- Necessary and sufficient finite balance equations on the open domain.
The unknown normal slopes are constrained by linear incidence in the joint point. -/
theorem geometric_criterion {z : I → ℝ} (hz : valid F z) :
    (∀ y, valid F y → value F z ≤ value F y) ↔
    ∃ q : J → ℝ, (∀ j, M F z j = q j * S F z j) ∧ (∀ i, force F q i = 0) := by
  classical
  constructor
  · intro hmin
    refine ⟨slope F z,fun j => (div_mul_cancel₀ _ (hz j).ne').symm,?_⟩
    intro i
    have hp := directional F hz hmin (fun k => if i = k then 1 else 0)
    have hn := directional F hz hmin (fun k => if i = k then -1 else 0)
    simp [pair] at hp hn
    exact le_antisymm hn hp
  · rintro ⟨q,hq,hw⟩ y hy
    have eq : slope F z = q := by
      funext j
      exact (div_eq_iff (hz j).ne').mpr (hq j)
    let d : I → ℝ := fun i => y i - z i
    have he : step z d 1 = y := by
      funext i
      simp [step,d]
    have h := variation F hz d 1 (he.symm ▸ hy)
    rw [he,eq] at h
    have hzero : pair (force F q) d = 0 := by simp [pair,hw]
    rw [h,hzero,mul_zero,add_zero,one_pow,one_mul]
    exact le_add_of_nonneg_right (nonneg_penalty F q d hy)

/-! Geometric specialization. Spatial coordinates are indexed by I,
simplicial bases by J. A joint coordinate vector uses none for u. -/
structure Geometry (I J : Type) [Fintype I] where
  inward : J → I → ℝ
  tangent : J → I → ℝ
  normal_offset : J → ℝ
  trace_offset : J → ℝ
  baseMeasureOverDim : J → ℝ
  unit : ∀ j, pair (inward j) (inward j) = 1
  perpendicular : ∀ j, pair (tangent j) (inward j) = 0
  positive : ∀ j, 0 < baseMeasureOverDim j

variable (G : Geometry I J)

def horizontal (z : Option I → ℝ) (i : I) := z (some i)
def distTo (p : I → ℝ) (j : J) := G.normal_offset j + pair (G.inward j) p
def traceAt (p : I → ℝ) (j : J) := G.trace_offset j + pair (G.tangent j) p
def interiorPoint (z : Option I → ℝ) := ∀ j, 0 < distTo G (horizontal z) j

def normalSlope (z : Option I → ℝ) (j : J) :=
  (z none - traceAt G (horizontal z) j) / distTo G (horizontal z) j

def coneGradient (z : Option I → ℝ) (j : J) (i : I) :=
  G.tangent j i + normalSlope G z j * G.inward j i

def dirichlet (z : Option I → ℝ) :=
  ∑ j, (G.baseMeasureOverDim j * distTo G (horizontal z) j) *
    pair (coneGradient G z j) (coneGradient G z j)

omit [Fintype J] in
theorem spoke {z : Option I → ℝ} (hz : interiorPoint G z)
    (j : J) (v : I → ℝ) (hv : distTo G v j = 0) :
    pair (coneGradient G z j) (fun i => v i - horizontal z i) = traceAt G v j - z none := by
  have hd : normalSlope G z j * distTo G (horizontal z) j =
      z none - traceAt G (horizontal z) j := div_mul_cancel₀ _ (hz j).ne'
  have hstep : pair (coneGradient G z j) (fun i => v i - horizontal z i) =
      traceAt G v j - traceAt G (horizontal z) j +
        normalSlope G z j * (distTo G v j - distTo G (horizontal z) j) := by
    unfold traceAt distTo
    rw [add_sub_add_left_eq_sub,add_sub_add_left_eq_sub]
    simp only [pair,coneGradient,← Finset.sum_sub_distrib,Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hstep,hv,zero_sub,mul_neg,hd]
  ring

private def toFan : Fan (Option I) J where
  normal := fun j => fun | none => 0 | some i => G.inward j i
  discrepancy := fun j => fun | none => 1 | some i => -G.tangent j i
  offset := G.normal_offset
  constant := fun j => -G.trace_offset j
  W := G.baseMeasureOverDim
  A2 := fun j => pair (G.tangent j) (G.tangent j)
  positive := G.positive

omit [Fintype J] in
private theorem geomS (z : Option I → ℝ) (j : J) :
    S (toFan G) z j = distTo G (horizontal z) j := by
  simp [S,distTo,pair,toFan,Fintype.sum_option,horizontal]

omit [Fintype J] in
private theorem geomM (z : Option I → ℝ) (j : J) :
    M (toFan G) z j = z none - traceAt G (horizontal z) j := by
  simp [M,traceAt,pair,toFan,Fintype.sum_option,horizontal,Finset.sum_neg_distrib]
  ring

omit [Fintype J] in
private theorem grad_norm (z : Option I → ℝ) (j : J) :
    pair (coneGradient G z j) (coneGradient G z j) =
      pair (G.tangent j) (G.tangent j) + normalSlope G z j ^ 2 := by
  calc
    _ = pair (G.tangent j) (G.tangent j) +
        2 * normalSlope G z j * pair (G.tangent j) (G.inward j) +
        normalSlope G z j ^ 2 * pair (G.inward j) (G.inward j) := by
      simp only [pair,coneGradient,Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [G.unit,G.perpendicular]; ring

private theorem geometric_energy {z : Option I → ℝ} (hz : interiorPoint G z) :
    dirichlet G z = value (toFan G) z := by
  unfold dirichlet value
  apply Finset.sum_congr rfl
  intro j _
  rw [grad_norm,geomS,geomM,normalSlope]
  change _ = G.baseMeasureOverDim j * (pair (G.tangent j) (G.tangent j) * _ + _)
  have hn := (hz j).ne'
  field_simp

omit [Fintype J] in
private theorem valid_geom (z : Option I → ℝ) :
    valid (toFan G) z ↔ interiorPoint G z := by
  simp only [valid,interiorPoint,geomS]

/-- Geometric balance, directly for volume times squared Euclidean gradient.
The first equation enforces a common lifted point on the cell planes.
The second and third are vertical and horizontal equilibrium. -/
theorem normal_test {z : Option I → ℝ} (hz : interiorPoint G z) :
    (∀ y, interiorPoint G y → dirichlet G z ≤ dirichlet G y) ↔
    ∃ q : J → ℝ,
      (∀ j, z none - traceAt G (horizontal z) j = q j * distTo G (horizontal z) j) ∧
      (∑ j, G.baseMeasureOverDim j * q j) = 0 ∧
      ∀ i, (∑ j, G.baseMeasureOverDim j *
        ((pair (G.tangent j) (G.tangent j) - q j ^ 2) * G.inward j i -
        2*q j*G.tangent j i)) = 0 := by
  have hv := (valid_geom G z).mpr hz
  have hmin : (∀ y, interiorPoint G y → dirichlet G z ≤ dirichlet G y) ↔
      (∀ y, valid (toFan G) y → value (toFan G) z ≤ value (toFan G) y) := by
    constructor
    · intro H y hy
      have hi := (valid_geom G y).mp hy
      rw [← geometric_energy G hz,← geometric_energy G hi]
      exact H y hi
    · intro H y hy
      rw [geometric_energy G hz,geometric_energy G hy]
      exact H y ((valid_geom G y).mpr hy)
  rw [hmin,geometric_criterion _ hv]
  simp only [geomM,geomS]
  apply exists_congr
  intro q
  apply and_congr_right
  intro _
  have hnone : force (toFan G) q none = 2 * ∑ j, G.baseMeasureOverDim j * q j := by
    unfold force
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [toFan]
    ring
  have hsome : ∀ i, force (toFan G) q (some i) =
      ∑ j, G.baseMeasureOverDim j *
        ((pair (G.tangent j) (G.tangent j) - q j ^ 2) * G.inward j i -
        2*q j*G.tangent j i) := by
    intro i
    unfold force
    apply Finset.sum_congr rfl
    intro j _
    simp only [toFan]
    ring
  constructor
  · intro H
    exact ⟨by linarith only [hnone,H none],fun i => (hsome i).symm.trans (H _)⟩
  · rintro ⟨hn,hs⟩ (_|i)
    · rw [hnone,hn,mul_zero]
    · rw [hsome,hs]

end Balance

end HarmonicFan

#print axioms HarmonicFan.determinant
#print axioms HarmonicFan.kernel
#print axioms HarmonicFan.volume_sum
#print axioms HarmonicFan.nonaffine
#print axioms HarmonicFan.exposed
#print axioms HarmonicFan.span3
#print axioms HarmonicFan.base_incidence
#print axioms HarmonicFan.facets
#print axioms HarmonicFan.interpolation
#print axioms HarmonicFan.unique_gradient
#print axioms HarmonicFan.row_sum
#print axioms HarmonicFan.square_completion
#print axioms HarmonicFan.harmonic_minimum
#print axioms HarmonicFan.certificate
#print axioms HarmonicFan.sharp_lower
#print axioms HarmonicFan.facet_limit
#print axioms HarmonicFan.path_inside
#print axioms HarmonicFan.path_estimate
#print axioms HarmonicFan.infimum
#print axioms HarmonicFan.no_interior_center
#print axioms HarmonicFan.only_at_facet
#print axioms HarmonicFan.closed_hull
#print axioms HarmonicFan.interior_hull
#print axioms HarmonicFan.relaxed_attainment
#print axioms HarmonicFan.relaxed_optimum
#print axioms HarmonicFan.physical_strict
#print axioms HarmonicFan.physical_infimum
#print axioms HarmonicFan.no_least_physical_energy
#print axioms HarmonicFan.Balance.geometric_criterion

#print axioms HarmonicFan.Balance.spoke
#print axioms HarmonicFan.Balance.normal_test
