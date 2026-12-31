import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/- Marc Alexa, arXiv:2609.00917v1, Remark 1.
   Coordinates are finite. Every occurrence of the fan quotient in a theorem
   is guarded by the four nonzero double areas. -/
noncomputable section
namespace Alexa
open Complex
set_option autoImplicit false

def det (a b : ℂ) : ℝ := a.re * b.im - a.im * b.re
def dot (a b : ℂ) : ℝ := a.re * b.re + a.im * b.im
def tri (a b c : ℂ) : ℝ := det (b-a) (c-a)
def area2 (a b c d : ℂ) : ℝ := tri a b c + tri c d a
def mix (a b : ℂ) (x : ℝ) : ℂ := a + (x : ℂ) * (b-a)
def Apart (a b c d : ℂ) : Prop :=
  ∀ x y : ℝ, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 → mix a b x ≠ mix c d y

/-- Distinct corners with disjoint closed opposite sides. -/
structure Simple (a b c d : ℂ) : Prop where
  ab : a ≠ b
  ac : a ≠ c
  ad : a ≠ d
  bc : b ≠ c
  bd : b ≠ d
  cd : c ≠ d
  first : Apart a b c d
  second : Apart b c d a

/-- The numerator and denominator of the opposite-corner involution, as in the paper. -/
def top (a b c d v : ℂ) :=
  (b*(d-a)+a*(b-c))*v - (b*c*(d-a)+a*d*(b-c))
def bot (a b c d v : ℂ) :=
  ((b-c)+(d-a))*v - (c*(d-a)+d*(b-c))
def Fixed (a b c d v : ℂ) : Prop :=
  bot a b c d v ≠ 0 ∧ top a b c d v / bot a b c d v = v

def Regular (a b c d v : ℂ) : Prop :=
  tri v a b ≠ 0 ∧ tri v b c ≠ 0 ∧ tri v c d ≠ 0 ∧ tri v d a ≠ 0
def cotSum (a b c d v : ℂ) : ℝ :=
  normSq (b-a) / (2*tri v a b) + normSq (c-b) / (2*tri v b c) +
  normSq (d-c) / (2*tri v c d) + normSq (a-d) / (2*tri v d a)
def numerator (a b c d v : ℂ) : ℝ :=
  normSq (b-a) * tri v b c * tri v c d * tri v d a +
  normSq (c-b) * tri v c d * tri v d a * tri v a b +
  normSq (d-c) * tri v d a * tri v a b * tri v b c +
  normSq (a-d) * tri v a b * tri v b c * tri v c d

variable {a b c d v : ℂ}

private lemma ratio {x y : ℝ} (h : x*y ≤ 0) (hn : x-y ≠ 0) :
    x/(x-y) ∈ Set.Icc (0:ℝ) 1 := by
  rcases mul_nonpos_iff.mp h with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · have hp : 0 < x-y := by rcases lt_or_gt_of_ne hn with e | e <;> linarith
    exact ⟨div_nonneg hx hp.le, (div_le_one hp).2 (by linarith)⟩
  · have hp : x-y < 0 := by rcases lt_or_gt_of_ne hn with e | e <;> linarith
    exact ⟨(le_div_iff_of_neg hp).2 (by linarith), (div_le_iff_of_neg hp).2 (by linarith)⟩

private lemma onLine (hab : a ≠ b) (h : tri a b c = 0) : ∃ x, c = mix a b x := by
  have he : ((c-a)/(b-a)).im = 0 := by
    rw [div_im, ← sub_div, show (c-a).im * (b-a).re - (c-a).re * (b-a).im =
      tri a b c by unfold tri det; ring, h, zero_div]
  refine ⟨((c-a)/(b-a)).re, ?_⟩
  have hx : (((c-a)/(b-a)).re : ℂ) = (c-a)/(b-a) :=
    Complex.ext rfl (by rw [ofReal_im, he])
  rw [mix, hx, div_mul_cancel₀ _ (sub_ne_zero.mpr hab.symm)]; ring

private lemma zeroMix (a b : ℂ) (x y : ℝ) (h : x-y ≠ 0) :
    mix (mix a b x) (mix a b y) (x/(x-y)) = a := by
  have hn : (x : ℂ) - y ≠ 0 := by exact_mod_cast h
  simp only [mix, ofReal_div, ofReal_sub]
  field_simp
  ring

-- Even collinearity of the whole polygon is excluded by segment disjointness.
private lemma nonflat (hab : a ≠ b) (h : Apart a b c d) (k : Apart b c d a)
    (hc : tri a b c = 0) (hd : tri d a b = 0) : False := by
  have hd' : tri a b d = 0 := by
    rw [show tri a b d = tri d a b by simp only [tri, det, sub_re, sub_im]; ring, hd]
  obtain ⟨x, rfl⟩ := onLine hab hc
  obtain ⟨y, rfl⟩ := onLine hab hd'
  have z : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have o : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have m0 (u w : ℂ) : mix u w 0 = u := by simp [mix]
  have m1 (u w : ℂ) : mix u w 1 = w := by simp [mix]
  have hx : 0 < x := by
    by_contra! hn
    have ne : 1-x ≠ 0 := by linarith
    apply k _ 1 (ratio (by simpa using hn : 1*x ≤ 0) ne) o
    simpa only [m1] using zeroMix a b 1 x ne
  have hy : y < 0 := by
    by_contra! hn
    by_cases e : y ≤ 1
    · exact h y 1 ⟨hn,e⟩ o (m1 _ _).symm
    have hp : 0 < y := by linarith
    have h1 := (div_le_one hp).2 (show 1 ≤ y by linarith)
    apply k 0 (1-1/y) z ⟨by linarith, sub_le_self _ (by positivity)⟩
    have hne : (y:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    simp only [mix, ofReal_sub, ofReal_div, ofReal_one, ofReal_zero]
    field_simp
    ring
  have hn : x-y ≠ 0 := by linarith
  exact h 0 _ z (ratio (mul_nonpos_of_nonneg_of_nonpos hx.le hy.le) hn)
    ((m0 _ _).trans (zeroMix a b x y hn).symm)

private lemma mixRat (a b : ℂ) (x y : ℝ) (h : x-y ≠ 0) :
    mix a b (x/(x-y)) = ((x:ℂ)*b - y*a)/↑(x-y) := by
  have hn : ((x-y:ℝ):ℂ) ≠ 0 := by exact_mod_cast h
  rw [mix, ofReal_div, eq_div_iff hn, add_mul, mul_right_comm _ (b-a), div_mul_cancel₀ _ hn,
      ofReal_sub]
  ring

private lemma separated (hab : a ≠ b) (h : Apart a b c d) (k : Apart b c d a) :
    0 < tri a b c * tri d a b ∨ 0 < tri c d a * tri b c d := by
  by_contra! bad
  obtain ⟨h1,h2⟩ := bad
  have he : -tri c d a - -tri b c d = tri a b c - tri d a b := by
    simp only [tri, det, sub_re, sub_im]; ring
  have hn : tri a b c - tri d a b ≠ 0 := by
    intro e
    have hf : tri a b c = 0 := by nlinarith [sub_eq_zero.mp e]
    exact nonflat hab h k hf (by linarith)
  have hm := ne_of_eq_of_ne he hn
  apply h _ _ (ratio (by simpa only [neg_mul_neg] using h2 :
    -tri c d a * -tri b c d ≤ 0) hm) (ratio h1 hn)
  rw [mixRat _ _ _ _ hm, mixRat _ _ _ _ hn, he]
  congr 1
  apply Complex.ext <;> simp only [ofReal_neg, sub_re, sub_im,
    mul_re, mul_im, neg_re, neg_im, ofReal_re, ofReal_im, tri, det] <;> ring

private lemma link {x y z : ℝ} (h : 0 < x*y) (k : 0 < x*z) : 0 < y*z := by
  exact pos_of_mul_pos_right (show 0 < x^2*(y*z) by
    rw [show x^2*(y*z) = x*y*(x*z) by ring]; exact mul_pos h k) (sq_nonneg x)

private lemma diagonal (h : Simple a b c d) :
    0 < tri a b c * tri c d a ∨ 0 < tri b c d * tri d a b := by
  have h0 := separated h.ab h.first h.second
  have h1 := separated h.bc h.second (fun x y hx hy => (h.first y x hy hx).symm)
  rcases h0 with u | u <;> rcases h1 with w | w
  · exact .inr (link (by rwa [mul_comm]) u)
  · exact .inl (link (by rwa [mul_comm]) w)
  · exact .inl (link w (by rwa [mul_comm]))
  · exact .inr (link u (by rwa [mul_comm]))

-- Clear the actual fractional fixed-point equation, then exclude each corner.
private lemma inverted (h : Simple a b c d) (f : Fixed a b c d v) :
    a-v ≠ 0 ∧ b-v ≠ 0 ∧ c-v ≠ 0 ∧ d-v ≠ 0 ∧
    (a-v)⁻¹ + (c-v)⁻¹ = (b-v)⁻¹ + (d-v)⁻¹ := by
  have e := (div_eq_iff f.1).mp f.2
  unfold top bot at e
  have k : (b-v)*(c-v)*(d-v) - (a-v)*(c-v)*(d-v) +
      (a-v)*(b-v)*(d-v) - (a-v)*(b-v)*(c-v) = 0 := by
    linear_combination -e
  have ha : a-v ≠ 0 := by
    apply sub_ne_zero.mpr; rintro rfl
    simp [sub_eq_zero, h.ab.symm, h.ac.symm, h.ad.symm] at k
  have hb : b-v ≠ 0 := by
    apply sub_ne_zero.mpr; rintro rfl
    simp [sub_eq_zero, h.ab, h.bc.symm, h.bd.symm] at k
  have hc : c-v ≠ 0 := by
    apply sub_ne_zero.mpr; rintro rfl
    simp [sub_eq_zero, h.ac, h.bc, h.cd.symm] at k
  have hd : d-v ≠ 0 := by
    apply sub_ne_zero.mpr; rintro rfl
    simp [sub_eq_zero, h.ad, h.bd, h.cd] at k
  refine ⟨ha,hb,hc,hd,?_⟩
  field_simp
  linear_combination k

-- Multiply each inverted triangle by positive radial factors. These formulas
-- remain polynomial even when a fan triangle has collapsed.
private def U (p q r : ℂ) : ℝ :=
  -det p q * normSq r + -det q r * normSq p - -det p r * normSq q

private def N (p q r s : ℂ) : ℝ :=
  normSq (q-p) * -det q r * -det r s * -det s p +
  normSq (r-q) * -det r s * -det s p * -det p q +
  normSq (s-r) * -det s p * -det p q * -det q r +
  normSq (p-s) * -det p q * -det q r * -det r s

private lemma invDet (a b v : ℂ) :
    -det (a-v)⁻¹ (b-v)⁻¹ = tri v a b * (normSq (a-v)⁻¹ * normSq (b-v)⁻¹) := by
  simp only [tri, det, inv_re, inv_im, normSq_inv, div_eq_mul_inv]; ring

private lemma invEdge (ha : a-v ≠ 0) (hb : b-v ≠ 0) :
    normSq ((b-v)⁻¹ - (a-v)⁻¹) = normSq (b-a) * (normSq (a-v)⁻¹ * normSq (b-v)⁻¹) := by
  have e : (b-v)⁻¹ - (a-v)⁻¹ = -(b-a) * ((a-v)⁻¹ * (b-v)⁻¹) := by field_simp; ring
  rw [e, map_mul, normSq_neg, map_mul]

private lemma invTurn (a b c v : ℂ) : U (a-v)⁻¹ (b-v)⁻¹ (c-v)⁻¹ =
    tri a b c * (normSq (a-v)⁻¹ * normSq (b-v)⁻¹ * normSq (c-v)⁻¹) := by
  have e : tri a b c = tri v a b + tri v b c - tri v a c := by
    simp only [tri, det, sub_re, sub_im]; ring
  rw [U, invDet, invDet, invDet, e]; ring

private lemma invNum (ha : a-v ≠ 0) (hb : b-v ≠ 0) (hc : c-v ≠ 0) (hd : d-v ≠ 0) :
    N (a-v)⁻¹ (b-v)⁻¹ (c-v)⁻¹ (d-v)⁻¹ = numerator a b c d v *
    (normSq (a-v)⁻¹ * normSq (b-v)⁻¹ * normSq (c-v)⁻¹ * normSq (d-v)⁻¹)^2 := by
  simp only [N, numerator, invDet, invEdge ha hb, invEdge hb hc, invEdge hc hd, invEdge hd ha]
  ring

private lemma gram (a b : ℂ) (x y : ℝ) :
    4 * dot a b ^ 2 * (x*y) ≤ (normSq a*x + normSq b*y)^2 := by
  have h : normSq a * normSq b = dot a b ^ 2 + det a b ^ 2 := by
    simp only [normSq_apply, dot, det]; ring
  rcases le_total (x*y) 0 with hn | hp
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hn).trans (sq_nonneg _)
  · have e : (normSq a*x + normSq b*y)^2 - 4 * dot a b ^ 2 * (x*y) =
        (normSq a*x - normSq b*y)^2 + 4 * det a b ^ 2 * (x*y) := by
      linear_combination 4*x*y*h
    apply sub_nonneg.mp
    rw [e]
    positivity

private lemma certificate {u w D M G : ℝ} (hu : 0 < u*w) (hs : u+w = 2*D*M)
    (hb : (D*u-G)*(D*w-G) ≤ G^2) : 0 < D*G*(u+w) := by
  have hn : D ≠ 0 := by
    intro h
    have h0 : u+w = 0 := by rw [hs,h]; ring
    have hy : w = -u := by linarith
    rw [hy] at hu
    nlinarith [sq_nonneg u]
  have hp := mul_pos (sq_pos_of_ne_zero hn) hu
  nlinarith only [hp,hb]

-- No coordinates in a possibly singular basis are needed.
private lemma resolve (a b z t : ℂ) :
    det a b * dot z t = det z b * dot a t + det a z * dot b t := by
  simp only [dot, det]; ring

private lemma model (p a b : ℂ) (h : 0 < U p (p+a) (p+a+b) * U (p+a+b) (p+b) p) :
    0 < N p (p+a) (p+a+b) (p+b) * (U p (p+a) (p+a+b) + U (p+a+b) (p+b) p) := by
  let r := p+a+b
  let x := det p b
  let y := det a p
  let X := det r b
  let Y := det a r
  let D := det a b
  let G := normSq a*(x*X) + normSq b*(y*Y)
  have ex : X = x+D := by simp only [X,r,x,D,det,add_re,add_im]; ring
  have ey : Y = y+D := by simp only [Y,r,y,D,det,add_re,add_im]; ring
  have en : N p (p+a) r (p+b) = D*G := by
    have q0 : -det p (p+a) = y := by simp only [y,det,add_re,add_im]; ring
    have q1 : -det (p+a) r = -X := by simp only [X,r,det,add_re,add_im]; ring
    have q2 : -det r (p+b) = -Y := by simp only [Y,r,det,add_re,add_im]; ring
    have q3 : -det (p+b) p = x := by simp only [x,det,add_re,add_im]; ring
    unfold N G
    rw [q0,q1,q2,q3,show p+a-p=a by ring, show r-(p+a)=b by unfold r; ring,
        show p+b-r = -a by unfold r; ring, show p-(p+b) = -b by ring,
        normSq_neg, normSq_neg, ex, ey]
    ring
  have eu : U p (p+a) r = X*dot p a + y*dot r b := by
    simp only [U,X,y,r,dot,det,normSq_apply,add_re,add_im]; ring
  have ew : U r (p+b) p = x*dot r a + Y*dot p b := by
    simp only [U,x,Y,r,dot,det,normSq_apply,add_re,add_im]; ring
  change 0 < N p (p+a) r (p+b) * (U p (p+a) r + U r (p+b) p)
  rw [en]
  apply certificate (M := dot p r) h
  · rw [eu,ew]
    have e := resolve a b p r
    have f := resolve a b r p
    have sym (z t : ℂ) : dot z t = dot t z := by unfold dot; ring
    rw [sym a r, sym b r] at e
    rw [sym a p, sym b p, sym r p] at f
    exact (show X*dot p a + y*dot r b + (x*dot r a + Y*dot p b) = 2*D*dot p r by
      linear_combination -e - f)
  · have pa (z : ℂ) : D * dot z a = det z b * normSq a + det a z * dot a b := by
      rw [show D = det a b from rfl, resolve]; simp only [dot,normSq_apply]; ring
    have pb (z : ℂ) : D * dot z b = det z b * dot a b + det a z * normSq b := by
      rw [show D = det a b from rfl, resolve]; simp only [dot,normSq_apply]
    have du : D * U p (p+a) r - G = 2*dot a b*X*y := by
      rw [eu]; unfold G x X y Y
      linear_combination det r b * pa p + det a p * pb r
    have dw : D * U r (p+b) p - G = 2*dot a b*x*Y := by
      rw [ew]; unfold G x X y Y
      linear_combination det p b * pa r + det a r * pb p
    rw [du, dw, show 2*dot a b*X*y*(2*dot a b*x*Y) =
       4*dot a b^2*((x*X)*(y*Y)) by ring]
    exact gram a b (x*X) (y*Y)

private lemma pair {p q r s : ℂ} (he : p+r = q+s) (h : 0 < U p q r * U r s p) :
    0 < N p q r s * (U p q r + U r s p) := by
  have m := model p (q-p) (s-p)
  rw [show p+(q-p)+(s-p) = r by linear_combination -he,
      show p+(q-p)=q by ring, show p+(s-p)=s by ring] at m
  exact m h

private lemma unscale {x y n g r s : ℝ}
    (hg : 0 < g) (hr : 0 < r) (hs : 0 < s) (hxy : 0 < x*y)
    (h : 0 < n*g*(x*r+y*s)) : 0 < n*(x+y) := by
  rw [mul_right_comm] at h
  have hn := pos_of_mul_pos_left h hg.le
  rcases mul_pos_iff.mp hxy with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · exact mul_pos (pos_of_mul_pos_left hn (by positivity)) (add_pos hx hy)
  · have hw := add_neg (mul_neg_of_neg_of_pos hx hr) (mul_neg_of_neg_of_pos hy hs)
    exact mul_pos_of_neg_of_neg (neg_of_mul_pos_left hn hw.le) (add_neg hx hy)

private lemma signedPair (ha : a-v ≠ 0) (hb : b-v ≠ 0) (hc : c-v ≠ 0) (hd : d-v ≠ 0)
    (he : (a-v)⁻¹ + (c-v)⁻¹ = (b-v)⁻¹ + (d-v)⁻¹)
    (ht : 0 < tri a b c * tri c d a) : 0 < numerator a b c d v * area2 a b c d := by
  have h0 := normSq_pos.mpr (inv_ne_zero ha)
  have h1 := normSq_pos.mpr (inv_ne_zero hb)
  have h2 := normSq_pos.mpr (inv_ne_zero hc)
  have h3 := normSq_pos.mpr (inv_ne_zero hd)
  have h := pair he (by
    rw [invTurn, invTurn, mul_mul_mul_comm]
    exact mul_pos ht (by positivity))
  rw [invNum ha hb hc hd, invTurn, invTurn] at h
  exact unscale (by positivity) (by positivity) (by positivity) ht h

/-- The cleared numerator has the orientation of the polygon, including at poles. -/
theorem numerator_sign (h : Simple a b c d) (f : Fixed a b c d v) :
    0 < numerator a b c d v * area2 a b c d := by
  obtain ⟨ha,hb,hc,hd,he⟩ := inverted h f
  rcases diagonal h with ht | ht
  · exact signedPair ha hb hc hd he ht
  · rw [show numerator a b c d v = numerator b c d a v by unfold numerator; ring,
        show area2 a b c d = area2 b c d a by simp only [area2,tri,det,sub_re,sub_im]; ring]
    exact signedPair hb hc hd ha (he.symm.trans (add_comm _ _)) ht

/-- In either orientation the signed sum has the sign of area times the fan product. -/
theorem cotSum_sign (h : Simple a b c d) (f : Fixed a b c d v) (r : Regular a b c d v) :
    0 < cotSum a b c d v * (tri v a b * tri v b c * tri v c d * tri v d a) *
      area2 a b c d := by
  obtain ⟨ha,hb,hc,hd⟩ := r
  have e : cotSum a b c d v * (tri v a b * tri v b c * tri v c d * tri v d a) =
      numerator a b c d v / 2 := by
    unfold cotSum numerator
    field_simp
  rw [e,div_mul_eq_mul_div]
  exact div_pos (numerator_sign h f) (by norm_num)

/-- Remark 1. The finite fixed point can be either root. -/
theorem cotSum_ne_zero (h : Simple a b c d) (f : Fixed a b c d v)
    (r : Regular a b c d v) : cotSum a b c d v ≠ 0 := by
  intro e
  have hs := cotSum_sign h f r
  rw [e,zero_mul,zero_mul] at hs
  exact (lt_irrefl _ hs)

end Alexa
#print axioms Alexa.numerator_sign
#print axioms Alexa.cotSum_sign
#print axioms Alexa.cotSum_ne_zero
