import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

noncomputable section
open Finset Set
namespace Lawless
open scoped Real
set_option maxHeartbeats 1000000

def coeff (N l j : ℕ) : ℝ := (l.choose j : ℝ) / N.choose j

def quotient (N l : ℕ) (w : ℂ) : ℂ :=
  ∑ j ∈ range (l+1), (coeff N l j : ℂ) * w ^ j

def scale (m k : ℕ) : ℝ := (k : ℝ) / (m+k : ℝ)

def u (m k j : ℕ) : ℝ := coeff (m+k) k j * (((m:ℝ)+k)/k)^j

def F (m k : ℕ) (z : ℂ) : ℂ := ∑ j ∈ range (k+1), (u m k j : ℂ) * z^j

def delta (m k : ℕ) : ℝ := (m:ℝ) / (k * ((m:ℝ)+k-1))

def mass (m k j : ℕ) := u m k j - u m k (j+1)

variable {m k j : ℕ}

theorem F_eq_quotient (m k : ℕ) (z : ℂ) :
    F m k z = quotient (m+k) k (z / (scale m k : ℂ)) := by
  unfold F quotient
  refine sum_congr rfl fun j _ => ?_
  simp only [u, scale, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_div,
    Complex.ofReal_add, Complex.ofReal_natCast]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv, mul_pow]
  ring

theorem u0 (m k : ℕ) : u m k 0 = 1 := by simp [u, coeff]

theorem u1 (hm : 1 ≤ m) (hk : 1 ≤ k) : u m k 1 = 1 := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  simp only [u, coeff, Nat.choose_one_right, Nat.cast_add, pow_one]
  field_simp

theorem u_end (m k : ℕ) : u m k (k+1) = 0 := by simp [u, coeff]

theorem u_nn (m k j : ℕ) : 0 ≤ u m k j := by unfold u coeff; positivity

theorem u_rec (hm : 1 ≤ m) (hk : 1 ≤ k) (hj : j ≤ k) :
    u m k (j+1) = u m k j * ((k : ℝ) - j) * ((m:ℝ)+k) / (k * ((m:ℝ)+k-j)) := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hn : 0 < (m:ℝ)+k-j := by
    rw [← Nat.cast_add, sub_pos]
    exact_mod_cast (show j < m+k by omega)
  have hc : 0 < ((m+k).choose j : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hd : 0 < ((m+k).choose (j+1) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have aux (l : ℕ) (hl : j ≤ l) :
      (l.choose (j+1) : ℝ) = (l.choose j : ℝ) * (l-j : ℝ) / (j+1 : ℝ) := by
    rw [eq_div_iff (by positivity : (j:ℝ)+1 ≠ 0), ← Nat.cast_sub hl, ← Nat.cast_add_one]
    exact_mod_cast Nat.choose_succ_right_eq l j
  unfold u coeff
  rw [aux k hj, aux (m+k) (by omega), Nat.cast_add, pow_succ]
  field_simp

theorem mass_eq (hm : 1 ≤ m) (hk : 1 ≤ k) (hj : j ≤ k) :
    mass m k j = u m k j * j * m / (k * ((m:ℝ)+k-j)) := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hn : 0 < (m:ℝ)+k-j := by
    rw [← Nat.cast_add, sub_pos]
    exact_mod_cast (show j < m+k by omega)
  unfold mass
  rw [u_rec hm hk hj]
  field_simp
  ring

theorem mass_nn (hm : 1 ≤ m) (hk : 1 ≤ k) (j : ℕ) : 0 ≤ mass m k j := by
  by_cases hj : j ≤ k
  · have hn : 0 < (m:ℝ)+k-j := by
      rw [← Nat.cast_add, sub_pos]
      exact_mod_cast (show j < m+k by omega)
    have := u_nn m k j
    rw [mass_eq hm hk hj]
    positivity
  · simp [mass, u, coeff, Nat.choose_eq_zero_of_lt (show k < j by omega),
      Nat.choose_eq_zero_of_lt (show k < j+1 by omega)]

theorem u_le_one (hm : 1 ≤ m) (hk : 1 ≤ k) (j : ℕ) : u m k j ≤ 1 := by
  induction j with
  | zero => exact (u0 _ _).le
  | succ j ih => exact (sub_nonneg.mp (mass_nn hm hk j)).trans ih

theorem mass0 (hm : 1 ≤ m) (hk : 1 ≤ k) : mass m k 0 = 0 := by
  simp [mass, u0, u1 hm hk]

theorem mass1 (hm : 1 ≤ m) (hk : 1 ≤ k) : mass m k 1 = delta m k := by
  rw [mass_eq hm hk hk, u1 hm hk]
  simp [delta]

theorem total_mass (m k : ℕ) : ∑ j ∈ range (k+1), mass m k j = 1 := by
  unfold mass
  rw [Finset.sum_range_sub', u0, u_end, sub_zero]

theorem abel (m k : ℕ) (z : ℂ) :
    (1-z) * F m k z = 1 - ∑ j ∈ range (k+1), (mass m k j : ℂ) * z^(j+1) := by
  have tel := Finset.sum_range_sub' (fun j => (u m k j : ℂ) * z^j) (k+1)
  simp only [u_end, u0, Complex.ofReal_zero, Complex.ofReal_one, zero_mul, pow_zero, one_mul,
    sub_zero] at tel
  rw [eq_sub_iff_add_eq, F, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Eq.trans ?_ tel
  apply Finset.sum_congr rfl
  intro j _
  simp only [mass, Complex.ofReal_sub, pow_succ]
  ring

theorem delta_pos (hm : 1 ≤ m) (hk : 1 ≤ k) : 0 < delta m k := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have : 0 < (m:ℝ)+k-1 := by linarith
  unfold delta
  positivity

theorem delta_le (hm : 1 ≤ m) (hk : 1 ≤ k) : delta m k ≤ 1 / (k:ℝ) := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have : 0 < (m:ℝ)+k-1 := by linarith
  unfold delta
  field_simp
  linarith

theorem delta_lower (hm : 1 ≤ m) (hk : 1 ≤ k) : 1 / (k:ℝ)^2 ≤ delta m k := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have : 0 < (m:ℝ)+k-1 := by linarith
  unfold delta
  field_simp
  nlinarith

end Lawless
end

noncomputable section
open Finset Set
namespace Lawless
open scoped Real
set_option maxHeartbeats 1000000

variable {m k j : ℕ}

theorem u2_eq (hm : 1 ≤ m) (hk : 1 ≤ k) : u m k 2 = 1 - delta m k := by
  have h := mass1 hm hk
  unfold mass at h
  rw [u1 hm hk] at h
  linarith

theorem ratio_lower (hm : 1 ≤ m) (hk : 1 ≤ k) (hj : j ≤ k) :
    u m k j * ((k:ℝ)-j) / k ≤ u m k (j+1) := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hj' : (j:ℝ) ≤ k := by exact_mod_cast hj
  have hn : 0 < (m:ℝ)+k-j := by
    rw [← Nat.cast_add, sub_pos]
    exact_mod_cast (show j < m+k by omega)
  rw [u_rec hm hk hj]
  field_simp
  exact mul_le_mul_of_nonneg_left (by linarith : (m:ℝ)+k-j ≤ m+k)
    (mul_nonneg (u_nn m k j) (sub_nonneg.mpr hj'))

theorem ratio_mass (hm : 1 ≤ m) (hk : 1 ≤ k) (j : ℕ) :
    mass m k (j+1) * j ≤ (1+1/(k:ℝ)) * (j+1 : ℝ) * mass m k j := by
  by_cases hj : j+1 ≤ k
  · have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
    have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
    have hn : 0 < (m:ℝ)+k-((j:ℝ)+1) := by
      rw [← Nat.cast_add, sub_pos, ← Nat.cast_add_one]
      exact_mod_cast (show j+1 < m+k by omega)
    have hn' : 0 < (m:ℝ)+k-j := by linarith
    have key : ((k:ℝ)-j)*(m+k) ≤ (k+1)*((m:ℝ)+k-(j+1)) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hm') (show (0:ℝ) ≤ j by positivity)]
    rw [mass_eq hm hk hj, mass_eq hm hk (show j ≤ k by omega), u_rec hm hk (by omega),
      Nat.cast_add_one]
    field_simp
    have h := mul_le_mul_of_nonneg_left key
      (show 0 ≤ u m k j * j by have := u_nn m k j; positivity)
    linarith only [h]
  · have hzero : mass m k (j+1) = 0 := by
      simp [mass, u, coeff, Nat.choose_eq_zero_of_lt (show k < j+1 by omega),
        Nat.choose_eq_zero_of_lt (show k < j+1+1 by omega)]
    rw [hzero, zero_mul]
    have := mass_nn hm hk j
    positivity

theorem mass_upper (hm : 1 ≤ m) (hk : 4 ≤ k) (j : ℕ) :
    mass m k (j+1) ≤ ((j:ℝ)+1) * (5/4)^j * delta m k := by
  have hk1 : 1 ≤ k := by omega
  have hd := (delta_pos hm hk1).le
  have hk' : (4:ℝ) ≤ k := by exact_mod_cast hk
  have h4 : 1+1/(k:ℝ) ≤ 5/4 := by
    rw [← le_sub_iff_add_le', div_le_iff₀ (show (0:ℝ)<k by linarith)]
    linarith
  induction j with
  | zero => simp [mass1 hm hk1]
  | succ j ih =>
    have h := ratio_mass hm hk1 (j+1)
    refine le_of_mul_le_mul_right (h.trans ?_) (by positivity)
    calc
      _ ≤ 5/4 * ((↑(j+1 : ℕ) : ℝ)+1) * (((j:ℝ)+1) * (5/4)^j * delta m k) := by
        have := mass_nn hm hk1 (j+1)
        gcongr
      _ = _ := by push_cast; ring

theorem early_mass (hm : 1 ≤ m) (hk : 4 ≤ k) :
    delta m k ≤ mass m k 2 ∧ mass m k 3 ≤ 2 * mass m k 2 := by
  have hk1 : 1 ≤ k := by omega
  have hk' : (4:ℝ) ≤ k := by exact_mod_cast hk
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hu : 3/4 ≤ u m k 2 := by
    rw [u2_eq hm hk1]
    have h := delta_le hm hk1
    have hv : 1/(k:ℝ) ≤ 1/4 := by
      rw [div_le_div_iff₀ (by linarith : (0:ℝ)<k) (by norm_num : (0:ℝ)<4)]
      linarith
    linarith
  constructor
  · have h1 : 0 < (m:ℝ)+k-1 := by linarith
    have h2 : 0 < (m:ℝ)+k-2 := by linarith
    rw [mass_eq hm hk1 (show 2 ≤ k by omega)]
    unfold delta
    push_cast
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) h1.le]
  · have h := ratio_mass hm hk1 2
    norm_num at h
    have he : 1/(k:ℝ) ≤ 1/4 := by
      rw [div_le_div_iff₀ (by linarith : (0:ℝ)<k) (by norm_num : (0:ℝ)<4)]
      linarith
    rw [one_div] at he
    have h2 := mass_nn hm hk1 2
    nlinarith [mul_nonneg (sub_nonneg.mpr he) h2]

theorem mass_tiny (hm : 1 ≤ m) (hk : 1 ≤ k) {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1/10)
    (hd : delta m k ≤ s^2) (hj : j ≤ k) (hsmall : ((j:ℝ)+1)^2*s ≤ 5) :
    mass m k j ≤ 21/10 * j * s^2 := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hk0 : (0:ℝ) < k := by linarith
  have hl := (delta_lower hm hk).trans hd
  have hs1 : 1/(k:ℝ) ≤ s := by
    rw [show 1/(k:ℝ)^2 = (1/(k:ℝ))^2 by ring] at hl
    nlinarith
  have hj0 : (0:ℝ) ≤ j := by positivity
  have hjs : ((j:ℝ)-1)*s ≤ 13/25 := by
    have hs2 : (((j:ℝ)+1)*s)^2 ≤ 5*s := by nlinarith [mul_le_mul_of_nonneg_right hsmall hs]
    by_contra! h
    have e : (13/25 + 2*s)^2 ≤ (((j:ℝ)+1)*s)^2 := by
      apply pow_le_pow_left₀ (by positivity)
      linarith
    nlinarith [sq_nonneg (s-1/10)]
  have hr : (m:ℝ)+k-1 ≤ 21/10 * ((m:ℝ)+k-j) := by
    have hw : (j:ℝ)-1 ≤ 13/25*k := by
      by_cases hj1 : (1:ℝ) ≤ j
      · have hh := (mul_le_mul_of_nonneg_left hs1 (sub_nonneg.mpr hj1)).trans hjs
        rw [← mul_div_assoc, div_le_iff₀ hk0] at hh
        linarith
      · linarith
    linarith
  have hn : 0 < (m:ℝ)+k-j := by
    rw [← Nat.cast_add, sub_pos]
    exact_mod_cast (show j < m+k by omega)
  have hb : 0 < (m:ℝ)+k-1 := by linarith
  rw [mass_eq hm hk hj]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hd (show (0:ℝ) ≤ 21/10*j by positivity))
  unfold delta
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr (u_le_one hm hk j)) hb.le]

end Lawless
end

noncomputable section
open Finset Set
namespace Lawless
open scoped Real
set_option maxHeartbeats 1000000

variable {m k j : ℕ} {z : ℂ}

theorem circle_relation (hz : z.re = ‖z‖^2) : ‖z‖^2 + ‖1-z‖^2 = 1 := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.normSq_apply]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hz
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]
  nlinarith

theorem zquad (hz : z.re = ‖z‖^2) : z^2 = 2 * (‖z‖^2 : ℝ) * z - (‖z‖^2 : ℝ) := by
  have h : z.re*z.re+z.im*z.im = ‖z‖^2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  apply Complex.ext <;> simp only [pow_two, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]
  · nlinarith [congrArg (fun a : ℝ => a * z.re) hz]
  · nlinarith [congrArg (fun a : ℝ => a * z.im) hz]

theorem real_rec (hz : z.re = ‖z‖^2) (j : ℕ) :
    (z^(j+2)).re = 2 * ‖z‖^2 * (z^(j+1)).re - ‖z‖^2 * (z^j).re := by
  have h : z^(j+2) = (2 * (‖z‖^2 : ℝ) : ℂ)*z^(j+1) - (‖z‖^2 : ℝ)*z^j := by
    rw [pow_add, zquad hz, pow_succ]; ring
  rw [h]
  simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_ofNat, Complex.im_ofNat]
  ring

theorem real_two (hz : z.re = ‖z‖^2) :
    (z^2).re = 2 * (‖z‖^2)^2 - ‖z‖^2 := by
  have h := real_rec hz 0
  norm_num [hz] at h
  nlinarith

theorem real_three (hz : z.re = ‖z‖^2) :
    (z^3).re = 4 * (‖z‖^2)^3 - 3 * (‖z‖^2)^2 := by
  have h := real_rec hz 1
  norm_num [hz, real_two hz] at h
  linarith

theorem real_four (hz : z.re = ‖z‖^2) :
    (z^4).re = 8 * (‖z‖^2)^4 - 8 * (‖z‖^2)^3 + (‖z‖^2)^2 := by
  have h := real_rec hz 2
  norm_num [real_two hz, real_three hz] at h
  linarith

theorem norm_linear (hz : z.re = ‖z‖^2) (a b : ℝ) :
    ‖(a:ℂ) + b*z‖^2 = a^2 + (2*a*b+b^2)*‖z‖^2 := by
  have h : z.re*z.re+z.im*z.im = ‖z‖^2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im]
  linear_combination b^2 * h + (2*a*b)*hz

theorem low_degree_identity (hz : z.re = ‖z‖^2) (b c : ℝ) :
    ‖1+z+(b:ℂ)*z^2+(c:ℂ)*z^3‖^2 =
    1+(3-2*b)*‖z‖^2 + (‖z‖^2)^2 *
       (b^2 + 6*b - 8*c + ‖z‖^2*(12*c+2*b*c+c^2)) := by
  let x := ‖z‖^2
  have hc : z^3 = ((4*x^2-x : ℝ) : ℂ)*z - ((2*x^2 : ℝ) : ℂ) := by
    have h : z^2 = 2*(x:ℂ)*z - x := zquad hz
    push_cast
    rw [pow_succ z 2, h, sub_mul, mul_assoc, ← pow_two, h]; ring
  have hi : 1+z+(b:ℂ)*z^2+(c:ℂ)*z^3 =
      ((1-b*x-2*c*x^2 : ℝ) : ℂ) + ((1+2*b*x+c*(4*x^2-x) : ℝ) : ℂ)*z := by
    rw [hc, zquad hz]
    unfold x
    push_cast
    ring
  rw [hi, norm_linear hz]
  unfold x
  ring

theorem low_degree (hm : 1 ≤ m) (hk : 1 ≤ k) (hu : k ≤ 3) (hz : z.re = ‖z‖^2) :
    1+(1+2*delta m k)*‖z‖^2 ≤ ‖F m k z‖^2 := by
  have e : F m k z = 1+z+(u m k 2:ℂ)*z^2+(u m k 3:ℂ)*z^3 := by
    interval_cases k <;>
      simp [F, Finset.sum_range_succ, u0, u1 hm (by omega : 1 ≤ 1),
        u1 hm (by omega : 1 ≤ 2), u1 hm (by omega : 1 ≤ 3), u_end,
        show u m 1 3 = 0 by simp [u, coeff, Nat.choose_eq_zero_of_lt (by decide : 1 < 3)]]
  have h3 : 8*u m k 3 ≤ 6*u m k 2 := by
    rcases lt_or_ge k 3 with h | h
    · have he : u m k 3 = 0 := by simp [u, coeff, Nat.choose_eq_zero_of_lt h]
      rw [he]; linarith [u_nn m k 2]
    · have ke : k = 3 := by omega
      subst k
      rw [u_rec hm hk (by decide : 2 ≤ 3)]
      have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
      have h2 := u_nn m 3 2
      norm_num
      have hd : 0 < (m:ℝ)+3-2 := by linarith
      field_simp
      nlinarith [mul_nonneg (sub_nonneg.mpr hm') h2]
  rw [e, low_degree_identity hz, show 1+2*delta m k = 3-2*u m k 2 by linarith [u2_eq hm hk]]
  have hb := u_nn m k 2
  have hc := u_nn m k 3
  have hg : 0 ≤ u m k 2 ^ 2 + 6 * u m k 2 - 8*u m k 3 := by nlinarith
  exact le_add_of_nonneg_right (by positivity)

theorem geometric_diff (hz : ‖z‖ ≤ 1) (j : ℕ) : ‖1-z^j‖ ≤ j*‖1-z‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 1-z^(j+1) = 1-z^j + z^j*(1-z) by ring, Nat.cast_add_one]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_pow, add_mul, one_mul]
    exact add_le_add ih (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz))

theorem real_lower (hz : z.re = ‖z‖^2) (j : ℕ) :
    1 - (j:ℝ)*(j+1)/2 * ‖1-z‖^2 ≤ (z^j).re := by
  have he := circle_relation hz
  have hn : ‖z‖ ≤ 1 := by nlinarith [norm_nonneg z, sq_nonneg ‖1-z‖]
  induction j with
  | zero => simp
  | succ j ih =>
    have h : (-(1-z)*(1-z^j)).re ≤ ‖1-z‖ * (j * ‖1-z‖) := by
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul, norm_neg]
      exact mul_le_mul_of_nonneg_left (geometric_diff hn j) (norm_nonneg _)
    rw [show -(1-z)*(1-z^j) = z^j - z^(j+1) - (1-z) by ring,
        Complex.sub_re, Complex.sub_re, Complex.sub_re, Complex.one_re] at h
    push_cast
    linarith

theorem summation_by_parts (m k : ℕ) :
    ∑ j ∈ range (k+1), ((j:ℝ)+1) * mass m k j = ∑ j ∈ range (k+1), u m k j := by
  have h := Finset.sum_range_sub' (fun j => (j:ℝ) * u m k j) (k+1)
  simp only [u_end, Nat.cast_zero, zero_mul, mul_zero, sub_zero] at h
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold mass
  push_cast
  ring

theorem moment (hm : 1 ≤ m) (hk : 1 ≤ k) (hj : j ≤ k) :
    u m k j * j * delta m k ≤ mass m k j := by
  by_cases h : j = 0
  · subst j; simp [mass0 hm hk]
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  have hn : 0 < (m:ℝ)+k-j := by
    rw [← Nat.cast_add, sub_pos]
    exact_mod_cast (show j < m+k by omega)
  have hb : 0 < (m:ℝ)+k-1 := by linarith
  rw [mass_eq hm hk hj]
  unfold delta
  have := u_nn m k j
  field_simp
  nlinarith

theorem small_angle (hm : 1 ≤ m) (hk : 4 ≤ k) (hz : z.re = ‖z‖^2)
    (hs : ‖1-z‖^2 ≤ delta m k) : 1+(1+2*delta m k)*‖z‖^2 ≤ ‖F m k z‖^2 := by
  have hk1 : 1 ≤ k := by omega
  have hsum : (∑ j ∈ range (k+1), u m k j) ≤ 2 * (F m k z).re := by
    have h : ∑ j ∈ range (k+1), (2*u m k j-((j:ℝ)+1)*mass m k j) ≤
        ∑ j ∈ range (k+1), 2*(u m k j*(z^j).re) := by
      apply Finset.sum_le_sum
      intro j hj
      have hu := u_nn m k j
      have hmom := moment hm hk1 (show j ≤ k by simpa using Finset.mem_range.mp hj)
      have hh := (mul_le_mul_of_nonneg_left hs (mul_nonneg hu (Nat.cast_nonneg j))).trans hmom
      linarith only [mul_le_mul_of_nonneg_left (real_lower hz j) hu,
        mul_le_mul_of_nonneg_left hh (show 0 ≤ (j:ℝ)+1 by positivity)]
    rw [sum_sub_distrib, ← mul_sum, summation_by_parts, ← mul_sum] at h
    simp only [F, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero]
    linarith
  have hk' : (4:ℝ) ≤ k := by exact_mod_cast hk
  have hd : delta m k ≤ 1/4 := by
    refine (delta_le hm hk1).trans ?_
    rw [div_le_div_iff₀ (by linarith : (0:ℝ)<k) (by norm_num : (0:ℝ)<4)]; linarith
  have hu : 3/4 ≤ u m k 2 := by linarith [u2_eq hm hk1]
  have hv : 3/8 ≤ u m k 3 := by
    refine le_trans ?_ (ratio_lower hm hk1 (show 2 ≤ k by omega))
    rw [le_div_iff₀ (by linarith : (0:ℝ)<k)]
    push_cast
    nlinarith
  have hw : 3/32 ≤ u m k 4 := by
    refine le_trans ?_ (ratio_lower hm hk1 (show 3 ≤ k by omega))
    rw [le_div_iff₀ (by linarith : (0:ℝ)<k)]
    push_cast
    nlinarith
  have h4 : 103/32 ≤ ∑ j ∈ range (k+1), u m k j := by
    refine le_trans (b := ∑ j ∈ range 5, u m k j) ?_ ?_
    · norm_num [Finset.sum_range_succ, u0, u1 hm hk1]
      linarith
    · exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun i _ _ => u_nn m k i)
  have hn : ‖z‖^2 ≤ 1 := by nlinarith [circle_relation hz, sq_nonneg ‖1-z‖]
  have hs' : 103/64 ≤ ‖F m k z‖ := by linarith [Complex.re_le_norm (F m k z)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hd) (sq_nonneg ‖z‖)]

end Lawless
end

noncomputable section
open Finset Set
namespace Lawless
open scoped Real
set_option maxHeartbeats 1000000

open Real

theorem gaussian {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ π/2) :
    cos t ≤ exp (-(t^2/2)) := by
  let f (v : ℝ) := cos v * exp (v^2/2)
  have h : AntitoneOn f (Icc 0 (π/2)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (by unfold f; fun_prop) (by unfold f; fun_prop)
    intro v hv
    rw [interior_Icc] at hv
    have hv' := Real.cos_pos_of_mem_Ioo (show v ∈ Ioo (-(π/2)) (π/2) from
      ⟨by linarith [hv.1, Real.pi_pos], hv.2⟩)
    have htan := Real.le_tan hv.1.le hv.2
    rw [Real.tan_eq_sin_div_cos, le_div_iff₀ hv'] at htan
    have hd : deriv f v = (-sin v + cos v * v) * exp (v ^ 2 / 2) := by
      unfold f
      simp (disch := fun_prop)
      ring
    rw [hd]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (exp_pos _).le
  rw [Real.exp_neg, ← one_div, le_div_iff₀ (exp_pos _)]
  simpa [f] using h (left_mem_Icc.mpr Real.pi_div_two_pos.le) (show t ∈ Icc 0 (π/2) from
    ⟨ht, hu⟩) ht

theorem first_quadrant {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ π/2) :
    2/5 * t^2 ≤ 1 - cos t := by
  have hp := Real.pi_pos
  have hc := strictConcaveOn_sin_Icc.concaveOn.2
    (show (0:ℝ) ∈ Icc 0 π from ⟨le_rfl, hp.le⟩)
    (show π/4 ∈ Icc 0 π from ⟨by linarith, by linarith⟩)
    (show 0 ≤ 1 - 2*t/π by rw [sub_nonneg, div_le_iff₀ hp]; linarith)
    (show 0 ≤ 2*t/π by positivity) (by ring)
  simp only [smul_eq_mul, mul_zero, sin_zero, zero_add, sin_pi_div_four] at hc
  rw [show 2*t/π * (π/4) = t/2 by field_simp; ring] at hc
  have sq := pow_le_pow_left₀ (by positivity) hc 2
  rw [Real.sin_sq_eq_half_sub, show 2 * (t / 2) = t by ring, mul_pow, div_pow,
    div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at sq
  have hp10 : π^2 ≤ 10 := by nlinarith [Real.pi_lt_d2]
  field_simp at sq
  nlinarith [mul_nonneg (sub_nonneg.mpr hp10) (sub_nonneg.mpr (Real.cos_le_one t))]

theorem return_bound {t v : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1)
    (hv : 3*π/2 ≤ v) : exp (-(v*t/2)) * cos v ≤ exp (-(3*t)) := by
  by_cases h : 2*π ≤ v
  · refine (mul_le_of_le_one_right (exp_pos _).le (cos_le_one _)).trans ?_
    apply exp_le_exp.mpr
    nlinarith [mul_nonneg (show 0 ≤ v-6 by linarith [Real.pi_gt_three]) ht]
  have hp := gaussian (show 0 ≤ 2*π-v by linarith) (by linarith)
  rw [Real.cos_two_pi_sub] at hp
  refine (mul_le_mul_of_nonneg_left hp (exp_pos _).le).trans ?_
  rw [← exp_add, exp_le_exp]
  nlinarith [sq_nonneg (2*π-v-t/2), mul_nonneg (show 0 ≤ π-3.14 by linarith [Real.pi_gt_d2]) ht,
    mul_nonneg (sub_nonneg.mpr hu) ht]

theorem re_power_angle (z : ℂ) (l : ℕ) :
    (z^l).re = ‖z‖^l * Real.cos (l * |z.arg|) := by
  have e := congrArg (fun w : ℂ => (w^l).re) (Complex.norm_mul_cos_add_sin_mul_I z)
  change (((‖z‖ : ℂ) * (Complex.cos z.arg + Complex.sin z.arg * Complex.I)) ^ l).re = _ at e
  rw [mul_pow, ← Complex.ofReal_pow,
    Complex.cos_add_sin_mul_I_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin] at e
  rw [← abs_of_nonneg (Nat.cast_nonneg l : 0 ≤ (l:ℝ)), ← abs_mul, Real.cos_abs]
  simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
    Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero] using e.symm

theorem cutoff {z : ℂ} {s : ℝ} (hz : z.re = ‖z‖^2) (hs : 0 ≤ s)
    (hs2 : ‖z‖^2+s^2 = 1) (hsu : s ≤ 1/2) (l : ℕ) :
    min (2/5 * (l:ℝ)^2 * s^2) (1 - exp (-(3*s))) ≤ 1 - (z^l).re := by
  have hnorm : ‖z‖ ≠ 0 := by intro h; nlinarith
  let t := |z.arg|
  have htn : 0 ≤ t := abs_nonneg _
  have htu : t ≤ π/2 := Complex.abs_arg_le_pi_div_two_iff.mpr (by rw [hz]; positivity)
  have hcos : Real.cos t = ‖z‖ := by
    rw [show t = |z.arg| from rfl, Real.cos_abs, Complex.cos_arg (norm_ne_zero_iff.mp hnorm), hz]
    field_simp
  have hsin : Real.sin t = s := by
    have a := Real.sin_nonneg_of_nonneg_of_le_pi htn (by linarith [Real.pi_pos])
    have h := Real.sin_sq_add_cos_sq t
    rw [hcos] at h
    nlinarith
  have hst : s ≤ t := hsin ▸ Real.sin_le htn
  have ht1 : t ≤ 1 := by
    have b := Real.mul_le_sin htn htu
    rw [hsin, div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos] at b
    nlinarith [Real.pi_lt_four, Real.pi_pos]
  rw [re_power_angle]
  change _ ≤ 1 - ‖z‖^l * cos (l*t)
  have hll : 0 ≤ (l:ℝ) := Nat.cast_nonneg _
  rcases le_or_gt ((l:ℝ)*t) (π/2) with h | h
  · apply (min_le_left _ _).trans
    have hpos := Real.cos_nonneg_of_mem_Icc (show (l:ℝ)*t ∈ Icc (-(π/2)) (π/2) from
      ⟨by linarith [mul_nonneg hll htn, Real.pi_pos], h⟩)
    have hn : ‖z‖^l ≤ 1 := pow_le_one₀ (norm_nonneg _) (by nlinarith [norm_nonneg z])
    have hp := first_quadrant (mul_nonneg hll htn) h
    nlinarith [mul_nonneg (sub_nonneg.mpr hn) hpos, mul_nonneg (sq_nonneg (l:ℝ))
      (show 0 ≤ t^2-s^2 by nlinarith)]
  apply (min_le_right _ _).trans
  apply sub_le_sub_left
  by_cases hneg : cos (l*t) ≤ 0
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg).trans (exp_pos _).le
  have hv : 3*π/2 ≤ (l:ℝ)*t := by
    by_contra! hv
    exact hneg (Real.cos_nonpos_of_pi_div_two_le_of_le h.le (by linarith))
  have hg := gaussian htn htu
  rw [hcos] at hg
  have hp := pow_le_pow_left₀ (norm_nonneg _) hg l
  rw [← Real.exp_nat_mul, show (l:ℝ) * -(t^2/2) = -((l*t)*t/2) by ring] at hp
  refine (mul_le_mul_of_nonneg_right hp (le_of_not_ge hneg)).trans ?_
  exact (return_bound htn ht1 hv).trans (exp_le_exp.mpr (by linarith))

theorem cap_chord {s a c : ℝ} (hs : 0 ≤ s) (ha : 0 < a) (hsa : s ≤ a)
    (hc : exp (-(3*a)) ≤ 1 - c*a) : c*s ≤ 1 - exp (-(3*s)) := by
  have hw : 0 ≤ s/a := by positivity
  have h := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (-(3*a)))
    (show 0 ≤ 1 - s/a by rw [sub_nonneg, div_le_iff₀ ha]; linarith) hw (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, exp_zero, mul_one] at h
  rw [show s/a * -(3*a) = -(3*s) by field_simp] at h
  have h' := h.trans (add_le_add (le_refl (1 - s/a)) (mul_le_mul_of_nonneg_left hc hw))
  have h'' : 1 - s/a + s/a * (1-c*a) = 1 - c*s := by field_simp; ring
  linarith

theorem cap1 {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1/4) :
    2*s ≤ 1 - exp (-(3*s)) := by
  apply cap_chord hs (by norm_num) hu
  rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 3*(1/4)) 7
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

theorem cap2 {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ 2/5) :
    1.74*s ≤ 1 - exp (-(3*s)) := by
  apply cap_chord hs (by norm_num) hu
  rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 3*(2/5)) 7
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

theorem cap3 {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1/2) :
    1.55*s ≤ 1 - exp (-(3*s)) := by
  apply cap_chord hs (by norm_num) hu
  rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 3*(1/2)) 7
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

end Lawless
end

noncomputable section
open Finset Set
namespace Lawless
open scoped Real
set_option maxHeartbeats 1000000

theorem bern5 {x : ℝ} (hp : 0 ≤ x) (hu : x ≤ 3/4) :
    (5) * x^3 - (20) * x^4 + (16) * x^5 ≤ x^2 / 2 := by
  by_cases h16 : x ≤ 3/16
  · have ha : 0 ≤ x - 0 := by linarith
    have hb : 0 ≤ 3/16 - x := by linarith
    rw [← sub_nonneg, show x^2/2 - ((5) * x^3 - (20) * x^4 + (16) * x^5) =
        x^2 * ((2048/27) * (3/16 - x)^3 * (x - 0)^0 +
          (256/3) * (3/16 - x)^2 * (x - 0)^1 +
          (448/9) * (3/16 - x)^1 * (x - 0)^2 +
          (656/27) * (3/16 - x)^0 * (x - 0)^3) by ring]
    positivity
  by_cases h8 : x ≤ 3/8
  · have ha : 0 ≤ x - 3/16 := by linarith
    have hb : 0 ≤ 3/8 - x := by linarith
    rw [← sub_nonneg, show x^2/2 - ((5) * x^3 - (20) * x^4 + (16) * x^5) =
        x^2 * ((656/27) * (3/8 - x)^3 * (x - 3/16)^0 +
          (96) * (3/8 - x)^2 * (x - 3/16)^1 +
          (1600/9) * (3/8 - x)^1 * (x - 3/16)^2 +
          (2432/27) * (3/8 - x)^0 * (x - 3/16)^3) by ring]
    positivity
  · have ha : 0 ≤ x - 3/8 := by linarith
    have hb : 0 ≤ 3/4 - x := by linarith
    rw [← sub_nonneg, show x^2/2 - ((5) * x^3 - (20) * x^4 + (16) * x^5) =
        x^2 * ((304/27) * (3/4 - x)^3 * (x - 3/8)^0 +
          (512/9) * (3/4 - x)^2 * (x - 3/8)^1 +
          (256/3) * (3/4 - x)^1 * (x - 3/8)^2 +
          (640/27) * (3/4 - x)^0 * (x - 3/8)^3) by ring]
    positivity

theorem bern6 {x : ℝ} (hp : 0 ≤ x) (hu : x ≤ 3/4) :
    (-1) * x^3 + (18) * x^4 - (48) * x^5 + (32) * x^6 ≤ x^2 / 2 := by
  by_cases h8 : x ≤ 3/8
  · have ha : 0 ≤ x - 0 := by linarith
    have hb : 0 ≤ 3/8 - x := by linarith
    rw [← sub_nonneg, show x^2/2 - ((-1) * x^3 + (18) * x^4 - (48) * x^5 + (32) * x^6) =
        x^2 * ((2048/81) * (3/8 - x)^4 * (x - 0)^0 +
          (9728/81) * (3/8 - x)^3 * (x - 0)^1 +
          (2176/27) * (3/8 - x)^2 * (x - 0)^2 +
          (2432/81) * (3/8 - x)^1 * (x - 0)^3 +
          (992/81) * (3/8 - x)^0 * (x - 0)^4) by ring]
    positivity
  · have ha : 0 ≤ x - 3/8 := by linarith
    have hb : 0 ≤ 3/4 - x := by linarith
    rw [← sub_nonneg, show x^2/2 - ((-1) * x^3 + (18) * x^4 - (48) * x^5 + (32) * x^6) =
        x^2 * ((992/81) * (3/4 - x)^4 * (x - 3/8)^0 +
          (5504/81) * (3/4 - x)^3 * (x - 3/8)^1 +
          (5248/27) * (3/4 - x)^2 * (x - 3/8)^2 +
          (18944/81) * (3/4 - x)^1 * (x - 3/8)^3 +
          (5120/81) * (3/4 - x)^0 * (x - 3/8)^4) by ring]
    positivity

theorem bern7 {x : ℝ} (hp : 0 ≤ x) (hu : x ≤ 3/4) :
    (-7) * x^4 + (56) * x^5 - (112) * x^6 + (64) * x^7 ≤ x^2 / 2 := by
  by_cases h8 : x ≤ 3/8
  · have ha : 0 ≤ x - 0 := by linarith
    have hb : 0 ≤ 3/8 - x := by linarith
    rw [← sub_nonneg, show x^2/2 - ((-7) * x^4 + (56) * x^5 - (112) * x^6 + (64) * x^7) =
        x^2 * ((16384/243) * (3/8 - x)^5 * (x - 0)^0 +
          (81920/243) * (3/8 - x)^4 * (x - 0)^1 +
          (196096/243) * (3/8 - x)^3 * (x - 0)^2 +
          (163840/243) * (3/8 - x)^2 * (x - 0)^3 +
          (57728/243) * (3/8 - x)^1 * (x - 0)^4 +
          (8896/243) * (3/8 - x)^0 * (x - 0)^5) by ring]
    positivity
  · have ha : 0 ≤ x - 3/8 := by linarith
    have hb : 0 ≤ 3/4 - x := by linarith
    rw [← sub_nonneg, show x^2/2 - ((-7) * x^4 + (56) * x^5 - (112) * x^6 + (64) * x^7) =
        x^2 * ((8896/243) * (3/4 - x)^5 * (x - 3/8)^0 +
          (31232/243) * (3/4 - x)^4 * (x - 3/8)^1 +
          (57856/243) * (3/4 - x)^3 * (x - 3/8)^2 +
          (113152/243) * (3/4 - x)^2 * (x - 3/8)^3 +
          (128000/243) * (3/4 - x)^1 * (x - 3/8)^4 +
          (34816/243) * (3/4 - x)^0 * (x - 3/8)^5) by ring]
    positivity

theorem bern8 {x : ℝ} (hp : 0 ≤ x) (hu : x ≤ 3/4) :
    (1) * x^4 - (32) * x^5 + (160) * x^6 - (256) * x^7 + (128) * x^8 ≤ x^2 / 2 := by
  by_cases h8 : x ≤ 3/8
  · have ha : 0 ≤ x - 0 := by linarith
    have hb : 0 ≤ 3/8 - x := by linarith
    rw [← sub_nonneg, show x^2/2 - ((1) * x^4 - (32) * x^5 + (160) * x^6 - (256) * x^7 + (128) * x^8) =
        x^2 * ((131072/729) * (3/8 - x)^6 * (x - 0)^0 +
          (262144/243) * (3/8 - x)^5 * (x - 0)^1 +
          (643072/243) * (3/8 - x)^4 * (x - 0)^2 +
          (2916352/729) * (3/8 - x)^3 * (x - 0)^3 +
          (747520/243) * (3/8 - x)^2 * (x - 0)^4 +
          (268288/243) * (3/8 - x)^1 * (x - 0)^5 +
          (111488/729) * (3/8 - x)^0 * (x - 0)^6) by ring]
    positivity
  · have ha : 0 ≤ x - 3/8 := by linarith
    have hb : 0 ≤ 3/4 - x := by linarith
    rw [← sub_nonneg, show x^2/2 - ((1) * x^4 - (32) * x^5 + (160) * x^6 - (256) * x^7 + (128) * x^8) =
        x^2 * ((111488/729) * (3/4 - x)^6 * (x - 3/8)^0 +
          (177664/243) * (3/4 - x)^5 * (x - 3/8)^1 +
          (294400/243) * (3/4 - x)^4 * (x - 3/8)^2 +
          (667648/729) * (3/4 - x)^3 * (x - 3/8)^3 +
          (206848/243) * (3/4 - x)^2 * (x - 3/8)^4 +
          (237568/243) * (3/4 - x)^1 * (x - 3/8)^5 +
          (204800/729) * (3/4 - x)^0 * (x - 3/8)^6) by ring]
    positivity

theorem late_real {z : ℂ} (hz : z.re = ‖z‖^2) (hu : ‖z‖^2 ≤ 3/4)
    (l : ℕ) (hl : 5 ≤ l) : (z^l).re ≤ (‖z‖^2)^2 / 2 := by
  by_cases hh : 9 ≤ l
  · refine (Complex.re_le_norm _).trans ?_
    rw [norm_pow]
    have hn := norm_nonneg z
    have hb : ‖z‖ ≤ 1 := by nlinarith
    have h5 : ‖z‖^5 ≤ 1/2 := by
      have hm := pow_le_pow_left₀ (sq_nonneg _) hu 5
      nlinarith [pow_nonneg hn 5]
    refine (pow_le_pow_of_le_one hn hb hh).trans ?_
    linarith [mul_le_mul_of_nonneg_left h5 (show 0 ≤ ‖z‖^4 by positivity)]
  let x := ‖z‖^2
  have h2 : (z^2).re = 2*x^2-x := real_two hz
  have h3 : (z^3).re = 4*x^3-3*x^2 := real_three hz
  have h4 : (z^4).re = 8*x^4-8*x^3+x^2 := real_four hz
  have h5 : (z^5).re = (5) * x^3 - (20) * x^4 + (16) * x^5 := by
    have h : (z^5).re = 2*x*(z^4).re-x*(z^3).re := real_rec hz 3
    rw [h, h4, h3]; ring
  have h6 : (z^6).re = (-1) * x^3 + (18) * x^4 - (48) * x^5 + (32) * x^6 := by
    have h : (z^6).re = 2*x*(z^5).re-x*(z^4).re := real_rec hz 4
    rw [h, h5, h4]; ring
  have h7 : (z^7).re = (-7) * x^4 + (56) * x^5 - (112) * x^6 + (64) * x^7 := by
    have h : (z^7).re = 2*x*(z^6).re-x*(z^5).re := real_rec hz 5
    rw [h, h6, h5]; ring
  have h8 : (z^8).re = (1) * x^4 - (32) * x^5 + (160) * x^6 - (256) * x^7 + (128) * x^8 := by
    have h : (z^8).re = 2*x*(z^7).re-x*(z^6).re := real_rec hz 6
    rw [h, h7, h6]; ring
  change (z^l).re ≤ x^2 / 2
  interval_cases l
  · rw [h5]; exact bern5 (sq_nonneg _) hu
  · rw [h6]; exact bern6 (sq_nonneg _) hu
  · rw [h7]; exact bern7 (sq_nonneg _) hu
  · rw [h8]; exact bern8 (sq_nonneg _) hu

end Lawless
end

noncomputable section
open Finset Set
namespace Lawless
open scoped Real
set_option maxHeartbeats 1000000

variable {m k : ℕ} {z : ℂ}

theorem abel_bound (m k : ℕ) (z : ℂ) :
    (∑ j ∈ range (k+1), mass m k j * (1 - (z^(j+1)).re)) ≤ ‖1-z‖ * ‖F m k z‖ := by
  have h := Complex.re_le_norm ((1-z)*F m k z)
  rw [norm_mul, abel] at h
  simp only [Complex.sub_re, Complex.one_re, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] at h
  simp only [mul_sub, mul_one, sum_sub_distrib, total_mass]
  exact h

theorem combine_early {x a b d : ℝ} (hx : 0 ≤ x) (hu : x ≤ 3/4) (hd : 0 ≤ d)
    (ha : d ≤ a) (hb : 0 ≤ b) (hc : b ≤ 2*a) :
    d * (2*x^2-x-x^2/2) + a * (4*x^3-3*x^2-x^2/2) +
      b * (8*x^4-8*x^3+x^2-x^2/2) ≤ d*x^2-d*x := by
  have h : d/2 ≤ a * (7/2-4*x) + b * (-1/2+8*x-8*x^2) := by
    by_cases hz : 1/4 ≤ x
    · have e : 0 ≤ -1/2+8*x-8*x^2 := by nlinarith
      nlinarith [mul_nonneg hb e, mul_nonneg (hd.trans ha) (show 0 ≤ 3-4*x by linarith)]
    · have e : -1/2 ≤ -1/2+8*x-8*x^2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left e hb, mul_nonneg (hd.trans ha)
        (show 0 ≤ 2-4*x by linarith)]
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg x)]

theorem large_angle (hm : 1 ≤ m) (hk : 4 ≤ k) (hz : z.re = ‖z‖^2) (hu : ‖z‖^2 ≤ 3/4) :
    1 + (1+2*delta m k)*‖z‖^2 ≤ ‖F m k z‖^2 := by
  have hk1 : 1 ≤ k := by omega
  let x := ‖z‖^2
  let d := delta m k
  have hx : 0 ≤ x := sq_nonneg _
  have hd : 0 ≤ d := (delta_pos hm hk1).le
  let g (j : ℕ) := mass m k j * ((z^(j+1)).re - x^2/2)
  have he : ∑ j ∈ range 4, g j ≤ d*x^2-d*x := by
    have h := combine_early hx hu hd (early_mass hm hk).1 (mass_nn hm hk1 3) (early_mass hm hk).2
    norm_num [sum_range_succ, g, mass0 hm hk1, mass1 hm hk1, real_two hz, real_three hz,
      real_four hz]
    exact h
  have hg : ∑ j ∈ range (k+1), g j ≤ d*x^2-d*x := by
    refine le_trans ?_ he
    rw [← Finset.sum_range_add_sum_Ico g (show 4 ≤ k+1 by omega)]
    apply add_le_of_nonpos_right
    apply Finset.sum_nonpos
    intro j hj
    exact mul_nonpos_of_nonneg_of_nonpos (mass_nn hm hk1 j) (sub_nonpos.mpr
      (late_real hz hu _ (by have := (Finset.mem_Ico.mp hj).1; omega)))
  have hb := abel_bound m k z
  simp only [g, mul_sub, sum_sub_distrib, ← sum_mul, total_mass, one_mul] at hg
  simp only [mul_sub, mul_one, sum_sub_distrib, total_mass] at hb
  have hlin : 1 + d*x - (1/2+d)*x^2 ≤ ‖1-z‖ * ‖F m k z‖ := by linarith
  have hs : ‖1-z‖^2 = 1-x := by unfold x; linarith [circle_relation hz]
  have hspos : 0 < ‖1-z‖^2 := by change x ≤ 3/4 at hu; linarith
  apply le_of_mul_le_mul_left _ hspos
  change ‖1-z‖^2 * (1+(1+2*d)*x) ≤ _
  have ht := sq_nonneg (‖1-z‖ * ‖F m k z‖ - 1)
  rw [← mul_pow, hs]
  nlinarith only [ht, hlin]

theorem abel_finish (m k : ℕ) (z : ℂ) (hz : z.re = ‖z‖^2)
    (hs : 0 < ‖1-z‖) (hd : delta m k ≤ ‖1-z‖^2)
    (h : 1.46 * ‖1-z‖ ≤ ∑ j ∈ range (k+1), mass m k j * (1-(z^(j+1)).re)) :
    1+(1+2*delta m k)*‖z‖^2 ≤ ‖F m k z‖^2 := by
  have h' : 1.46 ≤ ‖F m k z‖ :=
    le_of_mul_le_mul_right ((h.trans (abel_bound _ _ _)).trans_eq (mul_comm _ _)) hs
  have e := circle_relation hz
  nlinarith [mul_nonneg (sub_nonneg.mpr hd) (sq_nonneg ‖z‖),
    sq_nonneg (‖z‖^2-3/4), congrArg (fun y : ℝ => y * ‖z‖^2) e]

end Lawless
end

noncomputable section
open Finset Set
namespace Lawless
open scoped Real
set_option maxHeartbeats 1000000

variable {m k j : ℕ} {z : ℂ} {s c : ℝ}

def charge (m k : ℕ) (z : ℂ) (s c : ℝ) (j : ℕ) : ℝ :=
  mass m k j * (c*s - (1 - (z^(j+1)).re))

theorem charge_sum (m k : ℕ) (z : ℂ) (s c : ℝ) :
    ∑ j ∈ range (k+1), charge m k z s c j =
      c*s - ∑ j ∈ range (k+1), mass m k j * (1-(z^(j+1)).re) := by
  simp only [charge, mul_sub, sum_sub_distrib, ← sum_mul, total_mass, one_mul]

def potential (s : ℝ) (j : ℕ) :=
  21/16 * s^2 * (max (2-2/5 * (j:ℝ)^2*s) 0)^2

theorem tiny_charge (hm : 1 ≤ m) (hk : 1 ≤ k) (hz : z.re = ‖z‖^2)
    (hn : ‖z‖^2+s^2=1) (hs : 0 ≤ s) (hu : s ≤ 1/10) (hd : delta m k ≤ s^2)
    (hj : j ≤ k) :
    charge m k z s 2 j ≤ potential s j - potential s (j+1) := by
  have h := cutoff hz hs hn (by linarith) (j+1)
  rw [Nat.cast_add_one] at h
  have ht := (min_le_min_left _ (cap1 hs (by linarith))).trans h
  have hmono : 2-2/5*((j:ℝ)+1)^2*s ≤ 2-2/5*(j:ℝ)^2*s := by
    nlinarith [mul_nonneg (Nat.cast_nonneg j : (0:ℝ) ≤ j) hs]
  have hmn := mass_nn hm hk j
  unfold charge potential
  rw [Nat.cast_add_one]
  by_cases hpos : 0 < 2-2/5*((j:ℝ)+1)^2*s
  · have hc : 2/5*((j:ℝ)+1)^2*s^2 ≤ 2*s := by
      linarith only [mul_nonneg hpos.le hs]
    rw [min_eq_left hc] at ht
    have hw := mass_tiny hm hk hs hu hd hj (by linarith)
    rw [max_eq_left hpos.le, max_eq_left (hpos.le.trans hmono)]
    refine le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left ht (2*s)) hmn) ?_
    refine le_trans (mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr hc)) ?_
    have h0 := mul_nonneg (show 0 ≤ s^2 by positivity) (sq_nonneg
      ((2-2/5*(j:ℝ)^2*s)-(2-2/5*((j:ℝ)+1)^2*s)))
    linarith only [h0, mul_nonneg (pow_nonneg hs 3) hpos.le]
  · have hc : 2*s ≤ 2/5*((j:ℝ)+1)^2*s^2 := by
      linarith only [mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hpos) hs]
    rw [min_eq_right hc] at ht
    rw [max_eq_right (le_of_not_gt hpos), zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero]
    exact (mul_nonpos_of_nonneg_of_nonpos hmn (sub_nonpos.mpr ht)).trans (by positivity)

theorem tiny_bound (hm : 1 ≤ m) (hk : 1 ≤ k) (hz : z.re = ‖z‖^2)
    (hn : ‖z‖^2+s^2=1) (hs : 0 ≤ s) (hu : s ≤ 1/10) (hd : delta m k ≤ s^2) :
    1.46*s ≤ ∑ j ∈ range (k+1), mass m k j * (1-(z^(j+1)).re) := by
  have ht : ∑ j ∈ range (k+1), charge m k z s 2 j ≤
      ∑ j ∈ range (k+1), (potential s j - potential s (j+1)) := by
    exact sum_le_sum fun j hj => tiny_charge hm hk hz hn hs hu hd
      (show j ≤ k by simpa using Finset.mem_range.mp hj)
  rw [charge_sum, Finset.sum_range_sub'] at ht
  have hq : 0 ≤ potential s (k+1) := by unfold potential; positivity
  have h0 : potential s 0 = 21/4*s^2 := by norm_num [potential]; ring
  nlinarith

theorem cubic {b u : ℝ} (hs : 0 ≤ s) (hb : 0 ≤ b) (hu : 0 ≤ u)
    (h : 0 ≤ (u^2-s^2)*(c-3*b*u/2)) :
    s^2 * (c-b*s) ≤ u^2 * (c-b*u) := by
  linarith only [h, mul_nonneg (mul_nonneg hb (sq_nonneg (s-u))) (show 0 ≤ 2*s+u by linarith)]

theorem pay {b u v : ℝ} (hm : 1 ≤ m) (hk : 4 ≤ k) (hs : 0 ≤ s)
    (hd : delta m k ≤ s^2) (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hc : min (b*s^2) (c*s) ≤ 1 - (z^(j+1+1)).re)
    (he : 0 ≤ (u^2-s^2)*(c-3*b*u/2))
    (hf : ((j:ℝ)+1)*(5/4)^j * (u^2 * (c-b*u)) ≤ v) :
    charge m k z s c (j+1) ≤ v*s := by
  have hmn := mass_nn hm (show 1 ≤ k by omega) (j+1)
  unfold charge
  rcases le_total (b*s^2) (c*s) with h | h
  · rw [min_eq_left h] at hc
    have hw := (mass_upper hm hk j).trans
      (mul_le_mul_of_nonneg_left hd (by positivity))
    refine (mul_le_mul_of_nonneg_left (sub_le_sub_left hc _) hmn).trans ?_
    refine (mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr h)).trans ?_
    have hq := mul_le_mul_of_nonneg_left (cubic hs hb hu he)
      (show 0 ≤ ((j:ℝ)+1)*(5/4)^j by positivity)
    linarith only [mul_le_mul_of_nonneg_right (hq.trans hf) hs]
  · rw [min_eq_right h] at hc
    exact (mul_nonpos_of_nonneg_of_nonpos hmn (sub_nonpos.mpr hc)).trans (mul_nonneg hv hs)

theorem charge_free (hm : 1 ≤ m) (hk : 4 ≤ k) (_hs : 0 ≤ s)
    (hc : c*s ≤ 1 - (z^(j+1)).re) : charge m k z s c j ≤ 0*s := by
  rw [charge, zero_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (mass_nn hm (by omega) j) (sub_nonpos.mpr hc)

theorem charge_six {a b d e f g : ℝ} (hm : 1 ≤ m) (hk : 4 ≤ k)
    (hz : z.re = ‖z‖^2) (hn : ‖z‖^2+s^2=1) (hs : 1/10 ≤ s) (hu : s ≤ 1/2)
    (hcap : c*s ≤ 1 - Real.exp (-(3*s))) (hc : c ≤ 2)
    (h1 : charge m k z s c 1 ≤ a*s) (h2 : charge m k z s c 2 ≤ b*s)
    (h3 : charge m k z s c 3 ≤ d*s) (h4 : charge m k z s c 4 ≤ e*s)
    (h5 : charge m k z s c 5 ≤ f*s) (h6 : charge m k z s c 6 ≤ g*s)
    (ha : 1.46 + a+b+d+e+f+g ≤ c) :
    1.46*s ≤ ∑ j ∈ range (k+1), mass m k j * (1-(z^(j+1)).re) := by
  have hs0 : 0 ≤ s := by linarith
  have hk1 : 1 ≤ k := by omega
  have hl : ∑ j ∈ range (k+1), charge m k z s c j ≤
      ∑ j ∈ range 7, charge m k z s c j := by
    have eq : ∑ j ∈ range (k+1), charge m k z s c j =
        ∑ j ∈ range (k+7), charge m k z s c j := by
      refine Finset.sum_subset (range_mono (by omega)) ?_
      intro j _ h
      have hj : k < j := by simp only [Finset.mem_range] at h; omega
      simp [charge, mass, u, coeff, Nat.choose_eq_zero_of_lt hj,
        Nat.choose_eq_zero_of_lt (show k < j+1 by omega)]
    rw [eq, ← Finset.sum_range_add_sum_Ico _ (show 7 ≤ k+7 by omega)]
    apply add_le_of_nonpos_right
    refine Finset.sum_nonpos fun j hj => ?_
    have hj' : (8:ℝ) ≤ ((j+1 : ℕ) : ℝ) := by
      exact_mod_cast (show 8 ≤ j+1 by have := (Finset.mem_Ico.mp hj).1; omega)
    have hcut := cutoff hz hs0 hn hu (j+1)
    have hge : c*s ≤ 2/5*((j+1 : ℕ):ℝ)^2*s^2 := by
      have hh : c ≤ 2/5*((j+1 : ℕ):ℝ)^2*s := by
        nlinarith [mul_le_mul_of_nonneg_right (show (64:ℝ) ≤ ((j+1 : ℕ):ℝ)^2 by nlinarith) hs0]
      linarith only [mul_le_mul_of_nonneg_right hh hs0]
    exact (charge_free hm hk hs0 ((le_min hge hcap).trans hcut)).trans_eq (zero_mul _)
  rw [charge_sum] at hl
  have h0 : charge m k z s c 0 = 0 := by simp [charge, mass0 hm hk1]
  simp only [sum_range_succ, sum_range_zero, h0, zero_add] at hl
  rw [Finset.sum_range_succ]
  linarith only [h1,h2,h3,h4,h5,h6,hl,mul_le_mul_of_nonneg_right ha hs0]

theorem short_two (hz : z.re = ‖z‖^2) (hn : ‖z‖^2+s^2=1)
    (hs : 0 ≤ s) (hu : s ≤ 1/2) : 5/2*s^2 ≤ 1 - (z^2).re := by
  rw [real_two hz, show ‖z‖^2 = 1-s^2 by linarith]
  nlinarith [mul_nonneg (show 0 ≤ 1/4-s^2 by nlinarith) (sq_nonneg s)]

theorem short_three {b : ℝ} (hz : z.re = ‖z‖^2) (hn : ‖z‖^2+s^2=1)
    (hb : b ≤ 6-9*s^2+4*s^4) : b*s^2 ≤ 1 - (z^3).re := by
  rw [real_three hz, show ‖z‖^2 = 1-s^2 by linarith]
  linarith only [mul_le_mul_of_nonneg_right hb (sq_nonneg s)]

theorem short_later (hz : z.re = ‖z‖^2) (hn : ‖z‖^2+s^2=1)
    (hs : 0 ≤ s) (hu : s ≤ 1/2) (hcap : c*s ≤ 1-Real.exp (-(3*s))) (l : ℕ) :
    min (2/5*(l:ℝ)^2*s^2) (c*s) ≤ 1 - (z^l).re :=
  (min_le_min_left _ hcap).trans (cutoff hz hs hn hu l)

end Lawless
end

noncomputable section
open Finset Set
namespace Lawless
open scoped Real
set_option maxHeartbeats 1000000

variable {m k : ℕ} {z : ℂ} {s : ℝ}

theorem medium1 (hm : 1 ≤ m) (hk : 4 ≤ k) (hz : z.re = ‖z‖^2)
    (hn : ‖z‖^2+s^2=1) (hs : 1/10 ≤ s) (hu : s ≤ 1/4) (hd : delta m k ≤ s^2) :
    1.46*s ≤ ∑ j ∈ range (k+1), mass m k j * (1-(z^(j+1)).re) := by
  have hs0 : 0 ≤ s := by linarith
  have hs1 : s ≤ 1/2 := by linarith
  have hc := cap1 hs0 hu
  have hh : 5 ≤ 6-9*s^2+4*s^4 := by
    nlinarith [sq_nonneg (s^2-1/4), sq_nonneg (s^2)]
  refine charge_six (a := 0.086) (b := 0.118) (d := 0.136) (e := 0.093) (f := 0.069) (g := 0.008)
    hm hk hz hn (by linarith) hs1 hc (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_ (by norm_num)
  · refine pay (j := 0) (b := 5/2) (u := 1/4) hm hk hs0 hd
      (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num)
    · exact (min_le_left _ _).trans (short_two hz hn hs0 hs1)
    · norm_num; nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hu)]
  · refine pay (j := 1) (b := 5) (u := 1/4) hm hk hs0 hd
      (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num)
    · exact (min_le_left _ _).trans (short_three hz hn hh)
    · norm_num; nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hu)]
  · refine pay (j := 2) (b := 2/5*(4:ℝ)^2) (u := 5/24) hm hk hs0 hd
      (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num)
    · exact by simpa using short_later hz hn hs0 hs1 hc 4
    · norm_num
  · refine pay (j := 3) (b := 2/5*(5:ℝ)^2) (u := 2/15) hm hk hs0 hd
      (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num)
    · exact by simpa using short_later hz hn hs0 hs1 hc 5
    · norm_num
  · refine pay (j := 4) (b := 2/5*(6:ℝ)^2) (u := 1/10) hm hk hs0 hd
      (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num)
    · exact by simpa using short_later hz hn hs0 hs1 hc 6
    · norm_num; nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hu)]
  · refine pay (j := 5) (b := 2/5*(7:ℝ)^2) (u := 1/10) hm hk hs0 hd
      (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num)
    · exact by simpa using short_later hz hn hs0 hs1 hc 7
    · norm_num; nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hu)]

theorem medium2 (hm : 1 ≤ m) (hk : 4 ≤ k) (hz : z.re = ‖z‖^2)
    (hn : ‖z‖^2+s^2=1) (hs : 1/4 ≤ s) (hu : s ≤ 2/5) (hd : delta m k ≤ s^2) :
    1.46*s ≤ ∑ j ∈ range (k+1), mass m k j * (1-(z^(j+1)).re) := by
  have hs0 : 0 ≤ s := by linarith
  have hs1 : s ≤ 1/2 := by linarith
  have hc := cap2 hs0 hu
  have hh : 9/2 ≤ 6-9*s^2+4*s^4 := by
    nlinarith [sq_nonneg (s^2-1/4), sq_nonneg (s^2)]
  refine charge_six (a := 0.119) (b := 0.097) (d := 0.042) (e := 0) (f := 0) (g := 0)
    hm hk hz hn (by linarith) hs1 hc (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_ (by norm_num)
  · refine pay (j := 0) (b := 5/2) (u := 2/5) hm hk hs0 hd
      (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num)
    · exact (min_le_left _ _).trans (short_two hz hn hs0 hs1)
    · norm_num; nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hu)]
  · refine pay (j := 1) (b := 9/2) (u := 58/225) hm hk hs0 hd
      (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num)
    · exact (min_le_left _ _).trans (short_three hz hn hh)
    · norm_num
  · refine pay (j := 2) (b := 2/5*(4:ℝ)^2) (u := 1/4) hm hk hs0 hd
      (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num)
    · exact by simpa using short_later hz hn hs0 hs1 hc 4
    · norm_num; nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hu)]
  · apply charge_free hm hk hs0
    refine (le_min ?_ hc).trans (cutoff hz hs0 hn hs1 5)
    norm_num
    nlinarith
  · apply charge_free hm hk hs0
    refine (le_min ?_ hc).trans (cutoff hz hs0 hn hs1 6)
    norm_num
    nlinarith
  · apply charge_free hm hk hs0
    refine (le_min ?_ hc).trans (cutoff hz hs0 hn hs1 7)
    norm_num
    nlinarith

theorem medium3 (hm : 1 ≤ m) (hk : 4 ≤ k) (hz : z.re = ‖z‖^2)
    (hn : ‖z‖^2+s^2=1) (hs : 2/5 ≤ s) (hu : s ≤ 1/2) (hd : delta m k ≤ s^2) :
    1.46*s ≤ ∑ j ∈ range (k+1), mass m k j * (1-(z^(j+1)).re) := by
  have hs0 : 0 ≤ s := by linarith
  have hs1 : s ≤ 1/2 := by linarith
  have hc := cap3 hs0 hu
  have hh : 4 ≤ 6-9*s^2+4*s^4 := by
    nlinarith [sq_nonneg (s^2-1/4), sq_nonneg (s^2)]
  refine charge_six (a := 0.089) (b := 0) (d := 0) (e := 0) (f := 0) (g := 0)
    hm hk hz hn (by linarith) hs1 hc (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_ (by norm_num)
  · refine pay (j := 0) (b := 5/2) (u := 31/75) hm hk hs0 hd
      (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num)
    · exact (min_le_left _ _).trans (short_two hz hn hs0 hs1)
    · norm_num
  · apply charge_free hm hk hs0
    refine le_trans ?_ (short_three hz hn hh)
    nlinarith
  · apply charge_free hm hk hs0
    refine (le_min ?_ hc).trans (cutoff hz hs0 hn hs1 4)
    norm_num
    nlinarith
  · apply charge_free hm hk hs0
    refine (le_min ?_ hc).trans (cutoff hz hs0 hn hs1 5)
    norm_num
    nlinarith
  · apply charge_free hm hk hs0
    refine (le_min ?_ hc).trans (cutoff hz hs0 hn hs1 6)
    norm_num
    nlinarith
  · apply charge_free hm hk hs0
    refine (le_min ?_ hc).trans (cutoff hz hs0 hn hs1 7)
    norm_num
    nlinarith

theorem boundary (hm : 1 ≤ m) (hk : 1 ≤ k) (hz : z.re = ‖z‖^2) :
    1 + (1+2*delta m k) * ‖z‖^2 ≤ ‖F m k z‖^2 := by
  by_cases hlow : k ≤ 3
  · exact low_degree hm hk hlow hz
  have hk4 : 4 ≤ k := by omega
  by_cases hlarge : ‖z‖^2 ≤ 3/4
  · exact large_angle hm hk4 hz hlarge
  by_cases hsmall : ‖1-z‖^2 ≤ delta m k
  · exact small_angle hm hk4 hz hsmall
  have hn := circle_relation hz
  have hs0 : 0 < ‖1-z‖ := by nlinarith [delta_pos hm hk, norm_nonneg (1-z)]
  have hs1 : ‖1-z‖ ≤ 1/2 := by nlinarith
  have hd := le_of_not_ge hsmall
  apply abel_finish m k z hz hs0 hd
  rcases le_total ‖1-z‖ (1/10) with h1 | h1
  · exact tiny_bound hm hk hz hn hs0.le h1 hd
  rcases le_total ‖1-z‖ (1/4) with h2 | h2
  · exact medium1 hm hk4 hz hn h1 h2 hd
  rcases le_total ‖1-z‖ (2/5) with h3 | h3
  · exact medium2 hm hk4 hz hn h2 h3 hd
  · exact medium3 hm hk4 hz hn h3 hs1 hd

end Lawless
end

noncomputable section
open Finset Set
namespace Lawless
open scoped Real
set_option maxHeartbeats 1000000

open Filter Topology
variable {m k : ℕ} {z : ℂ}

def sharp (m k : ℕ) : ℝ := Real.sqrt (2+2*delta m k) - 1

def admissible (m k : ℕ) (c : ℝ) : Prop :=
  ∀ z : ℂ, ‖z-1/2‖ ≤ 1/2 → ‖1+(c:ℂ)*z‖ ≤ ‖F m k z‖

theorem exists_circle {r x : ℝ} (hr : 0 ≤ r) (hx : x ∈ Set.Icc (-r) r) :
    ∃ w : ℂ, ‖w‖ = r ∧ w.re = x := by
  have a : 0 ≤ r^2-x^2 := by nlinarith [hx.1,hx.2]
  refine ⟨(x:ℂ) + (Real.sqrt (r^2-x^2):ℂ)*Complex.I, ?_, by simp⟩
  have h := Complex.normSq_add_mul_I x (Real.sqrt (r^2-x^2))
  rw [Complex.normSq_eq_norm_sq, Real.sq_sqrt a] at h
  exact (sq_eq_sq₀ (norm_nonneg _) hr).mp (by linarith)

theorem disk_eq (z : ℂ) : ‖z-1/2‖^2 = ‖z‖^2-z.re+1/4 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq]
  norm_num [Complex.normSq_apply, Complex.mul_re]
  ring

def abelSum (m k : ℕ) (z : ℂ) := ∑ j ∈ range (k+1), (mass m k j : ℂ)*z^(j+1)

theorem abelSum_norm (hm : 1 ≤ m) (hk : 1 ≤ k) (hz : ‖z‖ ≤ 1) :
    ‖abelSum m k z‖ ≤ ‖z‖ ∧ ‖abelSum m k z‖ ≤ (delta m k + ‖z‖)*‖z‖^2 := by
  have h : ‖abelSum m k z‖ ≤ ∑ j ∈ range (k+1), mass m k j * ‖z‖^(j+1) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mass_nn hm hk j), norm_pow]
  constructor
  · refine h.trans ?_
    calc
      _ ≤ ∑ j ∈ range (k+1), mass m k j * ‖z‖ := by
        refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (mass_nn hm hk j)
        simpa using pow_le_pow_of_le_one (norm_nonneg z) hz (show 1 ≤ j+1 by omega)
      _ = _ := by rw [← sum_mul, total_mass, one_mul]
  · refine h.trans ?_
    calc
      _ ≤ ∑ j ∈ range (k+1), ((if j=1 then delta m k * ‖z‖^2 else 0) +
             mass m k j * ‖z‖^3) := by
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases h1 : j=1
        · subst j
          simp only [if_true, mass1 hm hk]
          exact le_add_of_nonneg_right (mul_nonneg (delta_pos hm hk).le (by positivity))
        rw [if_neg h1, zero_add]
        by_cases h0 : j=0
        · simp [h0, mass0 hm hk]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg _) hz
          (show 3 ≤ j+1 by omega)) (mass_nn hm hk j)
      _ = _ := by
        rw [sum_add_distrib, ← sum_mul, total_mass]
        simp [show 1 < k+1 by omega]
        ring

theorem no_zero (hm : 1 ≤ m) (hk : 1 ≤ k) (hz : ‖z-1/2‖ ≤ 1/2) : F m k z ≠ 0 := by
  have hu : ‖z‖^2 ≤ z.re := by nlinarith [disk_eq z, norm_nonneg (z-1/2)]
  intro he
  rcases hu.eq_or_lt with h | h
  · have hb := boundary hm hk h.symm
    rw [he, norm_zero] at hb
    nlinarith [mul_nonneg (delta_pos hm hk).le (sq_nonneg ‖z‖)]
  · have hlt : ‖z‖ < 1 := by nlinarith [Complex.re_le_norm z]
    have ha : (1-z) * F m k z = 1 - abelSum m k z := abel m k z
    rw [he, mul_zero] at ha
    have h1 := (abelSum_norm hm hk hlt.le).1
    rw [← sub_eq_zero.mp ha.symm, norm_one] at h1
    linarith

theorem comp_norm (hz : z.re = ‖z‖^2) (c : ℝ) :
    ‖1+(c:ℂ)*z‖^2 = 1 + (2*c+c^2)*‖z‖^2 := by
  simpa using norm_linear hz 1 c

theorem sharp_admissible (hm : 1 ≤ m) (hk : 1 ≤ k) : admissible m k (sharp m k) := by
  have hd := delta_pos hm hk
  have hc : 2*sharp m k + sharp m k ^2 = 1+2*delta m k := by
    unfold sharp
    nlinarith [Real.sq_sqrt (show 0 ≤ 2+2*delta m k by positivity)]
  let g (w : ℂ) := (1+(sharp m k : ℂ)*w)/F m k w
  have hf : DiffContOnCl ℂ g (Metric.ball (1/2 : ℂ) (1/2)) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ (by norm_num : (1/2:ℝ) ≠ 0)]
    refine DifferentiableOn.div (by fun_prop) ?_ ?_
    · unfold F; fun_prop
    · intro w hw
      exact no_zero hm hk (by simpa [Metric.mem_closedBall, dist_eq_norm] using hw)
  intro w hw
  have ht : ‖g w‖ ≤ 1 := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hf ?_ ?_
    · rw [frontier_ball _ (by norm_num : (1/2:ℝ) ≠ 0)]
      intro y hy
      rw [Metric.mem_sphere, dist_eq_norm] at hy
      have hz : y.re = ‖y‖^2 := by nlinarith [disk_eq y]
      unfold g
      rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr (no_zero hm hk hy.le)), one_mul]
      apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [comp_norm hz, hc]
      exact boundary hm hk hz
    · rwa [closure_ball _ (by norm_num : (1/2:ℝ) ≠ 0), Metric.mem_closedBall, dist_eq_norm]
  unfold g at ht
  rwa [norm_div, div_le_iff₀ (norm_pos_iff.mpr (no_zero hm hk hw)), one_mul] at ht

theorem sharp_upper (hm : 1 ≤ m) (hk : 1 ≤ k) {c : ℝ} (hc : admissible m k c) :
    c ≤ sharp m k := by
  let d := delta m k
  let a := 2*c+c^2
  let g (r : ℝ) := 1 + 2*(d+r) + ((d+r)^2+a)*r^2
  have h : ∀ r ∈ Set.Ioc (0:ℝ) 1, a ≤ g r := by
    intro r hr
    obtain ⟨hr0,hr1⟩ := hr
    obtain ⟨w,hw,hw'⟩ := exists_circle hr0.le (x := r^2) ⟨by nlinarith,by nlinarith⟩
    have hwq : w.re = ‖w‖^2 := by rw [hw, hw']
    have hcirc : ‖w-1/2‖ ≤ 1/2 := by nlinarith [disk_eq w, norm_nonneg (w-1/2)]
    have hb := pow_le_pow_left₀ (norm_nonneg _) (hc w hcirc) 2
    rw [comp_norm hwq, hw] at hb
    have ha : ‖(1-w)*F m k w‖ ≤ 1+(d+r)*r^2 := by
      rw [abel]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one]
      have hu := (abelSum_norm hm hk (show ‖w‖ ≤ 1 by rwa [hw])).2
      rw [hw] at hu
      exact add_le_add le_rfl hu
    have he := (mul_le_mul_of_nonneg_left hb (sq_nonneg ‖1-w‖)).trans
      (by rw [← mul_pow, ← norm_mul]; exact pow_le_pow_left₀ (norm_nonneg _) ha 2 :
        ‖1-w‖^2*‖F m k w‖^2 ≤ (1+(d+r)*r^2)^2)
    have hlin := circle_relation hwq
    rw [hw] at hlin
    rw [show ‖1-w‖^2 = 1-r^2 by linarith] at he
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hr0)
    unfold g a
    linarith only [he]
  have hg : Continuous g := by unfold g; fun_prop
  have hle : a ≤ g 0 := by
    apply ge_of_tendsto (hg.continuousWithinAt (s := Set.Ioi 0) (x := 0))
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show (0:ℝ)<1 by norm_num))] with r hr0 hr1
    exact h r ⟨hr0,le_of_lt hr1⟩
  have hd : 0 < d := delta_pos hm hk
  simp only [g, a, add_zero, zero_pow (by decide : 2 ≠ 0), mul_zero] at hle
  change c ≤ Real.sqrt (2+2*d)-1
  nlinarith [Real.sq_sqrt (show 0 ≤ 2+2*d by positivity), Real.sqrt_nonneg (2+2*d)]

theorem sharp_constant (hm : 1 ≤ m) (hk : 1 ≤ k) :
    IsGreatest {c : ℝ | ∀ z : ℂ, ‖z-1/2‖ ≤ 1/2 →
      ‖1+(c:ℂ)*z‖ ≤ ‖quotient (m+k) k (z / (scale m k : ℂ))‖}
      (Real.sqrt (2+2*(m:ℝ)/(k*((m:ℝ)+k-1))) - 1) := by
  have h : IsGreatest {c | admissible m k c} (sharp m k) :=
    ⟨sharp_admissible hm hk, fun _ hc => sharp_upper hm hk hc⟩
  simpa only [admissible, F_eq_quotient, sharp, delta, mul_div_assoc] using h

end Lawless
end

noncomputable section
open Finset Set
namespace Lawless
open scoped Real
set_option maxHeartbeats 1000000

open Polynomial
abbrev Pair := ℝ[X] × ℝ[X]

def value (w : ℂ) (a : Pair) : ℂ :=
  ((a.1.eval w.re : ℝ) : ℂ) + ((a.2.eval w.re * w.im : ℝ) : ℂ)*Complex.I

def point : Pair := (X,1)
def scalar (t : ℝ) : Pair := (C t, 0)
def ys (r : ℝ) : ℝ[X] := C (r^2) - X^2
def times (r : ℝ) (a b : Pair) : Pair :=
  (a.1*b.1 - ys r*a.2*b.2, a.1*b.2+a.2*b.1)
def power (r : ℝ) (a : Pair) : ℕ → Pair
  | 0 => scalar 1
  | j+1 => times r (power r a j) a
def square (r : ℝ) (a : Pair) : ℝ[X] := a.1^2 + ys r * a.2^2

variable {r : ℝ} {w : ℂ}

theorem eval_ys (hw : ‖w‖ = r) : (ys r).eval w.re = w.im^2 := by
  have h := Complex.normSq_eq_norm_sq w
  rw [Complex.normSq_apply, hw] at h
  simp only [ys, eval_sub, eval_pow, eval_X, eval_C]
  nlinarith

theorem value_mul (hw : ‖w‖ = r) (a b : Pair) :
    value w (times r a b) = value w a * value w b := by
  simp only [times, value, eval_sub, eval_mul, eval_add, eval_ys hw]
  apply Complex.ext <;> simp [pow_two, Complex.mul_re, Complex.mul_im] <;> ring

theorem value_s (w : ℂ) (t : ℝ) : value w (scalar t) = t := by simp [scalar, value]

theorem value_pt (w : ℂ) : value w point = w := by simp [point, value]

theorem value_diff (w : ℂ) : value w (point - scalar 1) = w-1 := by
  simp [point, scalar, value, sub_add_eq_add_sub]

theorem value_power (hw : ‖w‖ = r) (a : Pair) (i : ℕ) :
    value w (power r a i) = (value w a)^i := by
  induction i with
  | zero => simp [power, value_s]
  | succ i ih => rw [power, value_mul hw, ih, pow_succ]

theorem value_sum (w : ℂ) (n : ℕ) (f : ℕ → Pair) :
    value w (∑ j ∈ Finset.range n, f j) = ∑ j ∈ Finset.range n, value w (f j) := by
  induction n with
  | zero => simp [value]
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, ← ih]
    simp only [value, Prod.fst_add, Prod.snd_add, eval_add, Complex.ofReal_add, Complex.ofReal_mul]
    ring

theorem square_eval (hw : ‖w‖ = r) (a : Pair) :
    (square r a).eval w.re = ‖value w a‖^2 := by
  rw [← Complex.normSq_eq_norm_sq, value, Complex.normSq_add_mul_I]
  simp only [square, eval_add, eval_pow, eval_mul, eval_ys hw]
  ring

def top (N k : ℕ) (r : ℝ) : ℝ[X] :=
  square r (∑ j ∈ range (k+1), times r (scalar (coeff N k j))
    (times r (power r point j) (power r (point - scalar 1) (k-j))))
def bottom (k : ℕ) (r : ℝ) : ℝ[X] := (C (1+r^2) - C 2 * X)^k
def other (N m : ℕ) (r : ℝ) : ℝ[X] :=
  square r (∑ j ∈ range (m+1), times r (scalar (coeff N m j)) (power r point j))
def cleared (N k : ℕ) (w : ℂ) : ℂ :=
  ∑ j ∈ range (k+1), (coeff N k j : ℂ)*(w^j*(w-1)^(k-j))

theorem top_eval (N k : ℕ) (hw : ‖w‖ = r) :
    (top N k r).eval w.re = ‖cleared N k w‖^2 := by
  rw [top, square_eval hw, value_sum]
  simp only [value_mul hw, value_s, value_power hw, value_pt, value_diff, cleared]

theorem other_eval (N m : ℕ) (hw : ‖w‖ = r) :
    (other N m r).eval w.re = ‖quotient N m w‖^2 := by
  rw [other, square_eval hw, value_sum]
  simp only [value_mul hw, value_s, value_power hw, value_pt, quotient]

theorem bottom_eval (k : ℕ) (hw : ‖w‖ = r) :
    (bottom k r).eval w.re = ‖(w-1)^k‖^2 := by
  have h : ‖w-1‖^2 = 1+r^2-2*w.re := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq, hw]
    simp; ring
  rw [norm_pow, ← pow_mul, mul_comm k, pow_mul, h]
  simp [bottom]

theorem cleared_eval (N k : ℕ) (hw : w ≠ 1) :
    cleared N k w = quotient N k (w/(w-1)) * (w-1)^k := by
  rw [quotient, sum_mul]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hpow : (w-1)^k = (w-1)^j * (w-1)^(k-j) := by rw [← pow_add, Nat.add_sub_of_le hj']
  rw [div_pow, hpow]
  have hn : (w-1)^j ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hw)
  field_simp

theorem pole {N k : ℕ} (h : k ≤ N) : 0 < (top N k 1).eval 1 := by
  have ht := top_eval N k (norm_one (α := ℂ))
  rw [Complex.one_re] at ht
  rw [ht, cleared, Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr (by omega))]
  · have hc : 0 < (N.choose k : ℝ) := by exact_mod_cast Nat.choose_pos h
    simp only [coeff, Nat.choose_self, Nat.cast_one, one_pow, Nat.sub_self, pow_zero, mul_one]
    exact sq_pos_of_pos (norm_pos_iff.mpr (by exact_mod_cast (by positivity : (1:ℝ)/N.choose k ≠ 0)))
  · intro j hj hjk
    have : k-j ≠ 0 := by have := Finset.mem_range.mp hj; omega
    simp [zero_pow this]

def splitValue (N m : ℕ) (w : ℂ) :=
  max ‖quotient N (N-m) (w/(w-1))‖ ‖quotient N m w‖

def score (A D B : ℝ[X]) (x : ℝ) := max (A.eval x / D.eval x) (B.eval x)

theorem squared_score (N m : ℕ) (hw : ‖w‖ = r) (hne : w ≠ 1) :
    score (top N (N-m) r) (bottom (N-m) r) (other N m r) w.re = splitValue N m w ^ 2 := by
  rw [score, top_eval _ _ hw, other_eval _ _ hw, bottom_eval _ hw, cleared_eval _ _ hne,
    norm_mul, mul_pow, mul_div_cancel_right₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr
      (pow_ne_zero _ (sub_ne_zero.mpr hne))))]
  unfold splitValue
  generalize quotient N (N-m) (w/(w-1)) = x
  generalize quotient N m w = y
  rcases le_total ‖x‖ ‖y‖ with h | h
  · rw [max_eq_right h, max_eq_right (pow_le_pow_left₀ (norm_nonneg _) h 2)]
  · rw [max_eq_left h, max_eq_left (pow_le_pow_left₀ (norm_nonneg _) h 2)]

end Lawless
end

noncomputable section
open Finset Set
namespace Lawless
open scoped Real
set_option maxHeartbeats 1000000

open Polynomial Filter Topology
def rat (A D : ℝ[X]) (x : ℝ) := A.eval x / D.eval x
def critical (A D : ℝ[X]) := derivative A * D - A * derivative D

def leftMin (f : ℝ → ℝ) (x : ℝ) :=
  ∀ᶠ y in 𝓝 x, f x ≤ f y ∧ (f y ≤ f x → x ≤ y)

theorem rat_deriv (A D : ℝ[X]) (x : ℝ) (hd : 0 < D.eval x) :
    HasDerivAt (rat A D) ((critical A D).eval x / D.eval x ^ 2) x := by
  simp only [critical, eval_sub, eval_mul]
  exact (A.hasDerivAt x).div (D.hasDerivAt x) hd.ne'

theorem critical_root {A D : ℝ[X]} {x : ℝ} (hd : 0 < D.eval x) (hm : leftMin (rat A D) x) :
    x ∈ (critical A D).roots.toFinset := by
  have hmin : IsLocalMin (rat A D) x := hm.mono fun _ h => h.1
  have h0 := hmin.hasDerivAt_eq_zero (rat_deriv A D x hd)
  have hne : critical A D ≠ 0 := by
    intro he
    have hpos : ∀ᶠ y in 𝓝 x, 0 < D.eval y :=
      D.differentiable.continuous.continuousAt.eventually (lt_mem_nhds hd)
    obtain ⟨a,b,hx,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hpos.and hm)
    have hdiff : DifferentiableOn ℝ (rat A D) (Set.Ioo a b) := fun y hy =>
      (rat_deriv A D y (hs hy).1).differentiableAt.differentiableWithinAt
    have hder : Set.EqOn (deriv (rat A D)) 0 (Set.Ioo a b) := by
      intro y hy
      rw [(rat_deriv A D y (hs hy).1).deriv, he]
      simp
    obtain ⟨y,hy,hlt⟩ := exists_between hx.1
    have hym : y ∈ Set.Ioo a b := ⟨hy,hlt.trans hx.2⟩
    have hxy := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hdiff hder hym hx
    exact (not_le.mpr hlt) ((hs hym).2.2 hxy.le)
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
  exact (div_eq_zero_iff.mp h0).resolve_right (pow_ne_zero _ hd.ne')

theorem leftMin_congr {f g : ℝ → ℝ} {x : ℝ} (h : leftMin f x)
    (he : ∀ᶠ y in 𝓝 x, f y = g y) : leftMin g x := by
  have hx : f x = g x := he.self_of_nhds
  unfold leftMin at *
  filter_upwards [h,he] with y hy hy'
  rwa [← hx, ← hy']

def nodes (A D B : ℝ[X]) (r : ℝ) : Finset ℝ :=
  (({-r,r} ∪ (critical A D).roots.toFinset ∪ B.derivative.roots.toFinset ∪
    (A-B*D).roots.toFinset) : Finset ℝ).filter (fun x => -r ≤ x ∧ x ≤ r ∧ 0 < D.eval x)

theorem node_of_min {A D B : ℝ[X]} {r x : ℝ}
    (hx : x ∈ Set.Icc (-r) r) (hd : 0 < D.eval x)
    (hm : ∀ y ∈ Set.Icc (-r) r, 0 < D.eval y →
      score A D B x ≤ score A D B y ∧ (score A D B y ≤ score A D B x → x ≤ y)) :
    x ∈ nodes A D B r := by
  rw [nodes, Finset.mem_filter]
  refine ⟨?_, hx.1, hx.2, hd⟩
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  rcases hx.1.eq_or_lt with h | hl
  · exact .inl (.inl (.inl (.inl h.symm)))
  rcases hx.2.eq_or_lt with h | hu
  · exact .inl (.inl (.inl (.inr h)))
  have hpos : ∀ᶠ y in 𝓝 x, 0 < D.eval y :=
    D.differentiable.continuous.continuousAt.eventually (lt_mem_nhds hd)
  have hm' : leftMin (score A D B) x := by
    unfold leftMin
    filter_upwards [Ioo_mem_nhds hl hu,hpos] with y hy hdy
    exact hm y (Set.Ioo_subset_Icc_self hy) hdy
  have ha := (rat_deriv A D x hd).continuousAt
  have hb : ContinuousAt (fun y => B.eval y) x := B.differentiable.continuous.continuousAt
  have bcase : (∀ᶠ y in 𝓝 x, rat A D y ≤ B.eval y) → x ∈ B.derivative.roots.toFinset := by
    intro h
    have hmin : leftMin (rat B 1) x := by
      apply leftMin_congr hm'
      filter_upwards [h] with y hy
      change max (rat A D y) (B.eval y) = B.eval y / (1 : ℝ[X]).eval y
      rw [max_eq_right hy, eval_one, div_one]
    simpa [critical] using critical_root (A:=B) (D:=1) (by simp) hmin
  rcases lt_trichotomy (rat A D x) (B.eval x) with h | h | h
  · exact .inl (.inr (bcase ((ha.eventually_lt hb h).mono fun _ hy => hy.le)))
  · by_cases he : A-B*D = 0
    · refine .inl (.inr (bcase ?_))
      filter_upwards [hpos] with y hy
      rw [rat, sub_eq_zero.mp he, eval_mul, mul_div_cancel_right₀ _ hy.ne']
    · right
      rw [Multiset.mem_toFinset, Polynomial.mem_roots he, Polynomial.IsRoot.def, eval_sub, eval_mul]
      exact sub_eq_zero.mpr ((div_eq_iff hd.ne').mp h)
  · refine .inl (.inl (.inr (critical_root hd ?_)))
    apply leftMin_congr hm'
    filter_upwards [hb.eventually_lt ha h] with y hy
    exact max_eq_left hy.le

theorem compact_nodes {A D B : ℝ[X]} {r : ℝ} (hr : 0 ≤ r)
    (hstart : 0 < D.eval (-r)) (hden : ∀ x ∈ Set.Icc (-r) r, 0 ≤ D.eval x)
    (hpole : ∀ x ∈ Set.Icc (-r) r, D.eval x = 0 → 0 < A.eval x) :
    ∃ x ∈ nodes A D B r, ∀ y ∈ Set.Icc (-r) r, 0 < D.eval y →
      score A D B x ≤ score A D B y := by
  let f := score A D B
  let S := Set.Icc (-r) r ∩ {x | A.eval x ≤ f (-r) * D.eval x}
  have hs : -r ∈ S := ⟨⟨le_rfl,by linarith⟩, (div_le_iff₀ hstart).mp (le_max_left _ _)⟩
  have hc : IsCompact S := isCompact_Icc.inter_right (isClosed_le
    A.differentiable.continuous (continuous_const.mul D.differentiable.continuous))
  have hn : ∀ x ∈ S, 0 < D.eval x := by
    intro x hx
    rcases (hden x hx.1).eq_or_lt with h | h
    · have h1 := hpole x hx.1 h.symm
      have h2 : A.eval x ≤ f (-r) * D.eval x := hx.2
      rw [← h, mul_zero] at h2
      linarith
    · exact h
  have hf : ContinuousOn f S := (A.differentiable.continuous.continuousOn.div
    D.differentiable.continuous.continuousOn (fun x hx => (hn x hx).ne')).sup
      B.differentiable.continuous.continuousOn
  obtain ⟨x,hx,hmin⟩ := hc.exists_isMinOn ⟨_,hs⟩ hf
  have hset : IsCompact {y ∈ S | f y = f x} :=
    hc.of_isClosed_subset (hf.preimage_isClosed_of_isClosed hc.isClosed
      (isClosed_singleton (x := f x))) Set.inter_subset_left
  obtain ⟨z,hz⟩ := hset.exists_isLeast ⟨x,hx,rfl⟩
  have he : f z = f x := hz.1.2
  have hu : ∀ y ∈ Set.Icc (-r) r, 0 < D.eval y → f z ≤ f y ∧ (f y ≤ f z → z ≤ y) := by
    intro y hy hd
    by_cases h : f y ≤ f (-r)
    · have hys : y ∈ S := ⟨hy,(div_le_iff₀ hd).mp ((le_max_left _ _).trans h)⟩
      have hle : f x ≤ f y := hmin hys
      rw [he]
      exact ⟨hle, fun h' => hz.2 ⟨hys, h'.antisymm hle⟩⟩
    · have hlt : f z < f y := he.trans_lt ((hmin hs).trans_lt (lt_of_not_ge h))
      exact ⟨hlt.le, fun hh => False.elim (hlt.not_ge hh)⟩
  exact ⟨z,node_of_min hz.1.1.1 (hn z hz.1.1) hu, fun y hy hd => (hu y hy hd).1⟩

end Lawless
end

noncomputable section
open Finset Set
namespace Lawless
open scoped Real
set_option maxHeartbeats 1000000

open Polynomial

def testPoints (N m : ℕ) (r : ℝ) :=
  nodes (top N (N-m) r) (bottom (N-m) r) (other N m r) r

def testValue (N m : ℕ) (r x : ℝ) :=
  Real.sqrt (score (top N (N-m) r) (bottom (N-m) r) (other N m r) x) - 1

def values (N : ℕ) (r : ℝ) : Finset ℝ :=
  (Finset.Ico 1 N).biUnion fun m => (testPoints N m r).image (testValue N m r)

def attained (N : ℕ) (r : ℝ) : Set ℝ :=
  {t | ∃ m : ℕ, 1 ≤ m ∧ m < N ∧ ∃ w : ℂ, ‖w‖ = r ∧ w ≠ 1 ∧ t = splitValue N m w - 1}

variable {r : ℝ} {N m : ℕ} {w : ℂ}

theorem test_eval (N m : ℕ) (hw : ‖w‖ = r) (hne : w ≠ 1) :
    testValue N m r w.re = splitValue N m w - 1 := by
  rw [testValue, squared_score N m hw hne, Real.sqrt_sq (show 0 ≤ splitValue N m w from le_max_of_le_left (norm_nonneg _))]

theorem test_attained (hr : 0 ≤ r) : (↑(values N r) : Set ℝ) ⊆ attained N r := by
  intro t ht
  obtain ⟨m,hm,ht'⟩ := Finset.mem_biUnion.mp (show t ∈ values N r from ht)
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ht'
  have hm' := Finset.mem_Ico.mp hm
  have h := (Finset.mem_filter.mp hx).2
  obtain ⟨z,hz,rfl⟩ := exists_circle hr (x:=x) ⟨h.1,h.2.1⟩
  have hne : z ≠ 1 := by
    have hd := h.2.2
    rw [bottom_eval _ hz] at hd
    intro e
    rw [e, sub_self, zero_pow (show N-m ≠ 0 by omega), norm_zero] at hd
    norm_num at hd
  exact ⟨m,hm'.1,hm'.2,z,hz,hne,test_eval _ _ hz hne⟩

theorem split_optimum (N m : ℕ) (hr : 0 ≤ r) :
    ∃ x ∈ testPoints N m r, ∀ w : ℂ, ‖w‖ = r → w ≠ 1 →
      testValue N m r x ≤ splitValue N m w - 1 := by
  have hs : 0 < (bottom (N-m) r).eval (-r) := by
    simp only [bottom, eval_pow, eval_sub, eval_mul, eval_C, eval_X]
    exact pow_pos (by nlinarith) _
  have hd : ∀ x ∈ Set.Icc (-r) r, 0 ≤ (bottom (N-m) r).eval x := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := exists_circle hr hx
    rw [bottom_eval _ hz]
    positivity
  have hp : ∀ x ∈ Set.Icc (-r) r, (bottom (N-m) r).eval x = 0 → 0 < (top N (N-m) r).eval x := by
    intro x hx h
    obtain ⟨z,hz,rfl⟩ := exists_circle hr hx
    rw [bottom_eval _ hz] at h
    by_cases e : z = 1
    · subst z
      rw [← hz, norm_one, Complex.one_re]
      exact pole (Nat.sub_le _ _)
    exact False.elim ((pow_ne_zero 2 (norm_ne_zero_iff.mpr
      (pow_ne_zero (N-m) (sub_ne_zero.mpr e)))) h)
  obtain ⟨x,hx,hmin⟩ := compact_nodes (B := other N m r) hr hs hd hp
  refine ⟨x,hx,fun w hw he => ?_⟩
  have hwr : w.re ∈ Set.Icc (-r) r := abs_le.mp ((Complex.abs_re_le_norm _).trans_eq hw)
  have hwd : 0 < (bottom (N-m) r).eval w.re := by
    rw [bottom_eval _ hw]
    exact sq_pos_of_pos (norm_pos_iff.mpr (pow_ne_zero _ (sub_ne_zero.mpr he)))
  rw [← test_eval N m hw he]
  exact sub_le_sub (Real.sqrt_le_sqrt (hmin _ hwr hwd)) le_rfl

theorem values_nonempty (hN : 2 ≤ N) (hr : 0 ≤ r) : (values N r).Nonempty := by
  obtain ⟨x,hx,_⟩ := split_optimum N 1 hr
  exact ⟨testValue N 1 r x, Finset.mem_biUnion.mpr
    ⟨1,Finset.mem_Ico.mpr ⟨le_rfl,by omega⟩,Finset.mem_image_of_mem _ hx⟩⟩

theorem extremal_margin (n : ℕ) (hn : 3 ≤ n) (r : ℝ) (hr : 0 ≤ r) :
    IsLeast (attained (n-1) r)
      ((values (n-1) r).min' (values_nonempty (by omega) hr)) := by
  have hne : (values (n-1) r).Nonempty := values_nonempty (by omega) hr
  refine ⟨test_attained hr (Finset.min'_mem _ hne), ?_⟩
  rintro _ ⟨m,hm,hm',w,hw,hw',rfl⟩
  obtain ⟨x,hx,hopt⟩ := split_optimum (n-1) m hr
  exact (Finset.min'_le _ _ (Finset.mem_biUnion.mpr
    ⟨m,Finset.mem_Ico.mpr ⟨hm,hm'⟩,Finset.mem_image_of_mem _ hx⟩)).trans (hopt w hw hw')

end Lawless
end

#print axioms Lawless.F_eq_quotient
#print axioms Lawless.u0
#print axioms Lawless.u1
#print axioms Lawless.u_end
#print axioms Lawless.u_nn
#print axioms Lawless.u_rec
#print axioms Lawless.mass_eq
#print axioms Lawless.mass_nn
#print axioms Lawless.u_le_one
#print axioms Lawless.mass0
#print axioms Lawless.mass1
#print axioms Lawless.total_mass
#print axioms Lawless.abel
#print axioms Lawless.delta_pos
#print axioms Lawless.delta_le
#print axioms Lawless.delta_lower
#print axioms Lawless.u2_eq
#print axioms Lawless.ratio_lower
#print axioms Lawless.ratio_mass
#print axioms Lawless.mass_upper
#print axioms Lawless.early_mass
#print axioms Lawless.mass_tiny
#print axioms Lawless.circle_relation
#print axioms Lawless.zquad
#print axioms Lawless.real_rec
#print axioms Lawless.real_two
#print axioms Lawless.real_three
#print axioms Lawless.real_four
#print axioms Lawless.norm_linear
#print axioms Lawless.low_degree_identity
#print axioms Lawless.low_degree
#print axioms Lawless.geometric_diff
#print axioms Lawless.real_lower
#print axioms Lawless.summation_by_parts
#print axioms Lawless.moment
#print axioms Lawless.small_angle
#print axioms Lawless.gaussian
#print axioms Lawless.first_quadrant
#print axioms Lawless.return_bound
#print axioms Lawless.re_power_angle
#print axioms Lawless.cutoff
#print axioms Lawless.cap_chord
#print axioms Lawless.cap1
#print axioms Lawless.cap2
#print axioms Lawless.cap3
#print axioms Lawless.bern5
#print axioms Lawless.bern6
#print axioms Lawless.bern7
#print axioms Lawless.bern8
#print axioms Lawless.late_real
#print axioms Lawless.abel_bound
#print axioms Lawless.combine_early
#print axioms Lawless.large_angle
#print axioms Lawless.abel_finish
#print axioms Lawless.charge_sum
#print axioms Lawless.tiny_charge
#print axioms Lawless.tiny_bound
#print axioms Lawless.cubic
#print axioms Lawless.pay
#print axioms Lawless.charge_free
#print axioms Lawless.charge_six
#print axioms Lawless.short_two
#print axioms Lawless.short_three
#print axioms Lawless.short_later
#print axioms Lawless.medium1
#print axioms Lawless.medium2
#print axioms Lawless.medium3
#print axioms Lawless.boundary
#print axioms Lawless.exists_circle
#print axioms Lawless.disk_eq
#print axioms Lawless.abelSum_norm
#print axioms Lawless.no_zero
#print axioms Lawless.comp_norm
#print axioms Lawless.sharp_admissible
#print axioms Lawless.sharp_upper
#print axioms Lawless.sharp_constant
#print axioms Lawless.eval_ys
#print axioms Lawless.value_mul
#print axioms Lawless.value_s
#print axioms Lawless.value_pt
#print axioms Lawless.value_diff
#print axioms Lawless.value_power
#print axioms Lawless.value_sum
#print axioms Lawless.square_eval
#print axioms Lawless.top_eval
#print axioms Lawless.other_eval
#print axioms Lawless.bottom_eval
#print axioms Lawless.cleared_eval
#print axioms Lawless.pole
#print axioms Lawless.squared_score
#print axioms Lawless.rat_deriv
#print axioms Lawless.critical_root
#print axioms Lawless.leftMin_congr
#print axioms Lawless.node_of_min
#print axioms Lawless.compact_nodes
#print axioms Lawless.test_eval
#print axioms Lawless.test_attained
#print axioms Lawless.split_optimum
#print axioms Lawless.values_nonempty
#print axioms Lawless.extremal_margin
