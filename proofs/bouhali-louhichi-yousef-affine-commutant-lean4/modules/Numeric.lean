import Grid

noncomputable section
namespace Bouhali.Three

def r (x i : ℕ) := residue (kernel i) x
def A0 (x : ℕ) := 2*r x 0
def A4 (x : ℕ) := (r x 6 + 2*r x 2) - r x 5
def A5 (x : ℕ) := (r x 8 + 2*r x 3) - r x 7
def C0 := (r 1 8 + 2*r 1 3 + 2*r 1 4) - r 1 7
def X (x : ℕ) := P 2 1 * r x 9 - r x 10
def Z (x : ℕ) := V 1 * r x 9 - r x 11
def Y (x : ℕ) := r x 5 - r x 6

def den := A0 2*A4 1 - A0 1*A4 2
def uNum := 2*(A5 2*A4 1 - A5 1*A4 2)
def vNum := 2*(A0 2*A5 1 - A0 1*A5 2)
def cNum := (den*C0 - r 1 0*uNum) - r 1 2*vNum
def cDen := 2*r 1 1*den
def detX := X 2*Y 3 - X 3*Y 2
def detZ := Z 2*Y 3 - Z 3*Y 2

private theorem less {I J : Box} {x y : ℝ} (h : I.Holds x) (g : J.Holds y)
    (ht : I.hi < J.lo) : x < y := by
  have hn : (I.hi:ℝ) < J.lo := by exact_mod_cast ht
  exact lt_of_mul_lt_mul_left (h.2.trans_lt (hn.trans_le g.1)) (Nat.cast_nonneg _)

private theorem gap {I J : Box} {x y : ℝ} (h : I.Holds x) (g : J.Holds y)
    (ht : J.hi < I.lo) : (I.minus J).Holds (x-y) :=
  h.sub g (less g h ht).le

private theorem pos {I : Box} {x : ℝ} (h : I.Holds x) (ht : 0 < I.lo) : 0 < x :=
  pos_of_mul_pos_right (lt_of_lt_of_le (by exact_mod_cast ht : (0:ℝ) < I.lo) h.1)
    (Nat.cast_nonneg _)

private theorem two : (Box.mk 2000000000000000 2000000000000000).Holds 2 := by
  norm_num [Box.Holds,S]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
theorem certified_signs : 0 < den ∧ 0 < cNum ∧ cNum < cDen ∧
    0 < detX ∧ detX < detZ := by
  have a1 := two.mul row_1_0
  have a2 := two.mul row_2_0
  have b1 := gap (row_1_6.add (two.mul row_1_2)) row_1_5 (by decide +kernel)
  have b2 := gap (row_2_6.add (two.mul row_2_2)) row_2_5 (by decide +kernel)
  have p1 := gap (row_1_8.add (two.mul row_1_3)) row_1_7 (by decide +kernel)
  have p2 := gap (row_2_8.add (two.mul row_2_3)) row_2_7 (by decide +kernel)
  have d := gap (a2.mul b1) (a1.mul b2) (by decide +kernel)
  have u := two.mul (gap (p2.mul b1) (p1.mul b2) (by decide +kernel))
  have v := two.mul (gap (a2.mul p1) (a1.mul p2) (by decide +kernel))
  have n := gap ((row_1_8.add (two.mul row_1_3)).add (two.mul row_1_4)) row_1_7
    (by decide +kernel)
  have cn := gap (gap (d.mul n) (row_1_0.mul u) (by decide +kernel))
    (row_1_2.mul v) (by decide +kernel)
  have cd := (two.mul row_1_1).mul d
  have x2 := gap (seed_0.mul row_2_9) row_2_10 (by decide +kernel)
  have x3 := gap (seed_0.mul row_3_9) row_3_10 (by decide +kernel)
  have z2 := gap (seed_3.mul row_2_9) row_2_11 (by decide +kernel)
  have z3 := gap (seed_3.mul row_3_9) row_3_11 (by decide +kernel)
  have y2 := gap row_2_5 row_2_6 (by decide +kernel)
  have y3 := gap row_3_5 row_3_6 (by decide +kernel)
  have dx := gap (x2.mul y3) (x3.mul y2) (by decide +kernel)
  have dz := gap (z2.mul y3) (z3.mul y2) (by decide +kernel)
  exact ⟨pos d (by decide +kernel),pos cn (by decide +kernel),
    less cn cd (by decide +kernel),pos dx (by decide +kernel),less dx dz (by decide +kernel)⟩

/-- Five real equations in four unknowns, including the two final
q = -1 tests. All numerical estimates used here reduce in the kernel. -/
theorem exceptional_system (u v c w : ℝ)
    (h1 : -(A0 1)*u + A4 1*v + 2*A5 1 = 0)
    (h2 : -(A0 2)*u + A4 2*v + 2*A5 2 = 0)
    (h3 : -(r 1 0)*u + r 1 2*v + C0 - 2*r 1 1*c = 0)
    (h4 : X 2*c - Z 2 - Y 2*w = 0)
    (h5 : X 3*c - Z 3 - Y 3*w = 0) : False := by
  have hu : den*u = uNum := by
    unfold den uNum
    linear_combination A4 2 * h1 - A4 1 * h2
  have hv : den*v = -vNum := by
    unfold den vNum
    linear_combination A0 2 * h1 - A0 1 * h2
  have hc : cDen*c = cNum := by
    unfold cDen cNum
    linear_combination -den * h3 - r 1 0 * hu + r 1 2 * hv
  have hel : detX*c = detZ := by
    unfold detX detZ
    linear_combination Y 3 * h4 - Y 2 * h5
  obtain ⟨_,hn,hd,hx,hz⟩ := certified_signs
  have hlt : c < 1 := lt_of_mul_lt_mul_left
    (by rw [hc,mul_one]; exact hd) (hn.trans hd).le
  exact (mul_lt_of_lt_one_right hx hlt).not_ge (hz.le.trans hel.symm.le)
