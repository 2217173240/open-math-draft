import Numeric
import Matrix

noncomputable section
namespace Bouhali.Three
open Filter Finset Mellin
open scoped Topology

def Response (x : ℕ) (f : ℕ → ℝ) (z : ℝ) := HasSum (seq f x) z

private theorem response (i : ℕ) {x : ℕ} (hx : 1 ≤ x) :
    Response x (kernel i) (r x i) := ((kernel_down i).summable hx).hasSum

private theorem Response.add {x : ℕ} {f g : ℕ → ℝ} {a b : ℝ} (h : Response x f a)
    (j : Response x g b) : Response x (fun n => f n + g n) (a+b) := by
  unfold Response at *
  apply (h.add j).congr_fun
  intro k
  simp only [seq]
  ring

private theorem Response.sub {x : ℕ} {f g : ℕ → ℝ} {a b : ℝ} (h : Response x f a)
    (j : Response x g b) : Response x (fun n => f n - g n) (a-b) := by
  unfold Response at *
  apply (h.sub j).congr_fun
  intro k
  simp only [seq]
  ring

private theorem Response.left {x : ℕ} {f : ℕ → ℝ} {a : ℝ} (h : Response x f a)
    (b : ℝ) : Response x (fun n => b*f n) (b*a) := by
  unfold Response at *
  apply (h.mul_left b).congr_fun
  intro k
  simp only [seq]
  ring

private theorem Response.right {x : ℕ} {f : ℕ → ℝ} {a : ℝ} (h : Response x f a)
    (b : ℝ) : Response x (fun n => f n*b) (a*b) := by
  unfold Response at *
  apply (h.mul_right b).congr_fun
  intro k
  simp only [seq]
  ring

private theorem Response.neg {x : ℕ} {f : ℕ → ℝ} {a : ℝ} (h : Response x f a) :
    Response x (fun n => -f n) (-a) := by
  simpa only [neg_one_mul] using h.left (-1)

theorem response_zero {x : ℕ} {f : ℕ → ℝ} {a : ℝ} (h : Response x f a)
    (F : ℕ → ℝ) (hs : Tendsto (fun n => F n - F (n+1)) atTop (𝓝 0))
    (he : ∀ n ≥ x, F n - F (n+3) = f n)
    (hF : F x = 0) (hG : F (x+1) = 0) : a = 0 := by
  have hh : Tendsto (fun k : ℕ => x+3*k) atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_id
    intro k
    change k ≤ x+3*k
    omega
  have ht := (hs.comp hh).neg
  rw [neg_zero] at ht
  unfold Response at h
  apply tendsto_nhds_unique h.tendsto_sum_nat
  apply ht.congr
  intro k
  let g := fun j : ℕ => F (x+3*j) - F (x+3*j+1)
  have hsum := sum_range_sub' g k
  rw [show g 0 = 0 by simp [g,hF,hG],zero_sub] at hsum
  refine hsum.symm.trans (sum_congr rfl ?_)
  intro i _
  unfold seq g
  rw [← he _ (by omega),← he _ (by omega),show x+3*(i+1)=x+3*i+3 by omega,
    show x+3*i+3+1=x+3*i+1+3 by omega]
  ring

def rowT (u v : ℝ) (y : ℕ) :=
  -(2*kernel 0 y)*u + (kernel 6 y+2*kernel 2 y-kernel 5 y)*v +
    2*(kernel 8 y+2*kernel 3 y-kernel 7 y)

def rowM (u v c : ℝ) (y : ℕ) :=
  -kernel 0 y*u + kernel 2 y*v + (kernel 8 y+2*kernel 3 y+2*kernel 4 y-kernel 7 y)
    - 2*kernel 1 y*c

def rowF (c w : ℝ) (y : ℕ) :=
  (P 2 1 * kernel 9 y - kernel 10 y)*c - (V 1*kernel 9 y - kernel 11 y)
    - (kernel 5 y - kernel 6 y)*w

theorem rowT_response {x : ℕ} (hx : 1 ≤ x) (u v : ℝ) :
    Response x (rowT u v) (-(A0 x)*u + A4 x*v + 2*A5 x) := by
  have hh := fun i => response i hx
  exact ((((hh 0).left 2).neg.right u).add
    ((((hh 6).add ((hh 2).left 2)).sub (hh 5)).right v)).add
      ((((hh 8).add ((hh 3).left 2)).sub (hh 7)).left 2)

theorem rowM_response (u v c : ℝ) :
    Response 1 (rowM u v c) (-(r 1 0)*u + r 1 2*v + C0 - 2*r 1 1*c) := by
  have hh := fun i => response i (le_refl 1)
  exact ((((hh 0).neg.right u).add ((hh 2).right v)).add
    ((((hh 8).add ((hh 3).left 2)).add ((hh 4).left 2)).sub (hh 7))).sub
      (((hh 1).left 2).right c)

theorem rowF_response {x : ℕ} (hx : 1 ≤ x) (c w : ℝ) :
    Response x (rowF c w) (X x*c - Z x - Y x*w) := by
  have hh := fun i => response i hx
  exact (((((hh 9).left (P 2 1)).sub (hh 10)).right c).sub
      (((hh 9).left (V 1)).sub (hh 11))).sub (((hh 5).sub (hh 6)).right w)

def specialA (u v : ℝ) (x : ℕ) := u - P 4 x*v - 2*P 5 x

private theorem trace_mode (n y : ℕ) (hy : 1 ≤ y) :
    ((↑(y-1:ℕ):ℝ)/(↑(y-1:ℕ)+2)) * (-P n (y-1)) -
    ((y:ℝ)/(y+2)) * (-P n y) =
    B y * G n y + 2 * (L 1 y*P n y) - G n y := by
  unfold B G L
  rw [Nat.cast_sub hy,Nat.cast_one,show (y:ℝ)-1+2=y+1 by ring]
  norm_num
  rw [show (y:ℝ)+1+1=y+2 by ring]
  field_simp
  ring

theorem rowT_identity (u v : ℝ) (y : ℕ) (hy : 1 ≤ y) :
    (↑(y-1:ℕ):ℝ)/(↑(y-1:ℕ)+2) * specialA u v (y-1) -
    (y:ℝ)/(y+2) * specialA u v y = rowT u v y := by
  have h1 : (↑(y-1:ℕ):ℝ)/(↑(y-1:ℕ)+2) - (y:ℝ)/(y+2) = -(2*L 1 y) := by
    rw [L_eq]
    unfold shiftD
    rw [Nat.cast_sub hy,Nat.cast_one,show (y:ℝ)-1+2=y+1 by ring,
      show (y:ℝ)+1+1=y+2 by ring]
    field_simp
    ring
  unfold rowT specialA
  simp only [kernel]
  linear_combination u*h1 + v*trace_mode 4 y hy + 2*trace_mode 5 y hy

theorem rowM_identity (u v c : ℝ) (y : ℕ) (hy : 1 ≤ y) :
    shiftD 1 y * specialA u v y +
    (((y:ℝ)-1)/(y+1)*(c + H 3 5 (y-1)) - ((y:ℝ)+1)/(y+3)*(c + H 3 5 y)) =
    rowM u v c y := by
  have h1 : ((y:ℝ)-1)/(y+1) = 1-B y := by unfold B; field_simp; ring
  have h2 : ((y:ℝ)-1)/(y+1) - ((y:ℝ)+1)/(y+3) = -(2*L 2 y) := by
    rw [L_eq]
    unfold shiftD
    push_cast
    rw [show (y:ℝ)+2+1=y+3 by ring]
    field_simp
    ring
  unfold rowM specialA
  simp only [kernel,G,P]
  rw [← neg_eq_iff_eq_neg.mpr (L_eq 1 y)]
  linear_combination (H 3 5 (y-1)-H 3 5 y)*h1 + (c + H 3 5 y)*h2

theorem rowF_identity (c w : ℝ) (y : ℕ) :
    K y * (c*(H 3 2 y-H 3 2 1) + V y - V 1) +
      w * (((y:ℝ)-1)/(y+1)) * (H 3 4 (y-1)-H 3 4 y) = rowF c w y := by
  have h1 : ((y:ℝ)-1)/(y+1) = 1-B y := by unfold B; field_simp; ring
  rw [h1]
  unfold rowF
  simp only [kernel,G,P]
  ring
