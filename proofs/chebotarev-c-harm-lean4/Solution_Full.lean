import Mathlib

/-!
# Chebotarev's paired harmonics

A proof of Conjecture 1 of arXiv:2611.02249v1. The final theorem uses the
finite geometric sum and the complex quotient from the original statement.
-/

noncomputable section
open Real
namespace Chebotarev

set_option maxHeartbeats 2200000

/-! ## A real polynomial certificate -/

private lemma discrim (L k R : ℝ) (hL : 1 / 4 ≤ L) (hu : L ≤ 3 / 4)
    (hk : 2 * (1 + L) * k ≤ 1)
    (hr : (1 - L^2) * (1 - k)^2 ≤ L^2 * R) :
    (1 - 2 * L^2)^2 ≤ 8 / 3 * L^2 * (1 + L)^2 * (R - 1 / 3) := by
  have hpos : 0 < L := by linarith
  have h₁ : (1 + 2 * L)^2 ≤ (2 * (1 + L) * (1 - k))^2 := by
    apply pow_le_pow_left₀ (by positivity) _ 2
    linarith
  have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 1 - L^2 by nlinarith)
  have h₃ := mul_le_mul_of_nonneg_left hr (show 0 ≤ 4 * (1 + L)^2 by positivity)
  have h₄ : 0 ≤ -68 * L^4 - 40 * L^3 + 46 * L^2 + 24 * L - 3 := by
    have ha := mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg L)
    have hb := mul_nonneg (show 0 ≤ 9 / 16 - L^2 by nlinarith) (sq_nonneg L)
    have hc := mul_nonneg (sub_nonneg.mpr hL) (sub_nonneg.mpr hu)
    linarith only [ha, hb, hc, hL]
  linarith only [h₂, h₃, h₄]

private lemma broad_bound (L S k R M g : ℝ)
    (hL : 1 / 4 ≤ L) (hg : 0 ≤ g) (hk : 2 * (1 + L) * k ≤ 1)
    (hr : (1 - L^2) * (1 - k)^2 ≤ L^2 * R)
    (hm : R + 2 * (1 - k) * g + g^2 ≤ M)
    (hcase : L ≤ 3 / 4 ∨ 1 / 2 ≤ S) (hrS : R * (1 - S) = S * (1 - k)^2) :
    0 ≤ L * M - g - L / 3 * ((1 - g)^2 + 2 * (1 - L) * g) := by
  have hpos : 0 < L := by linarith
  have hk' : 0 ≤ 1 - k := by
    by_contra! h
    nlinarith
  have hmain : 0 ≤ L * (R - 1 / 3) + (2 * L * (1 - k) - 1) * g +
      2 / 3 * L * g^2 := by
    by_cases hl : L ≤ 3 / 4
    · have HD := discrim L k R hL hl hk hr
      have hlin : 0 ≤ (1 + L) * (2 * L * (1 - k) - 1) + (1 - 2 * L^2) := by
        linarith only [mul_le_mul_of_nonneg_left hk hpos.le]
      have hh := mul_nonneg hlin (show 0 ≤ 8 / 3 * L * (1 + L) * g by positivity)
      have hq := sq_nonneg (4 / 3 * L * (1 + L) * g - (1 - 2 * L^2))
      apply nonneg_of_mul_nonneg_right _ (show 0 < 8 / 3 * L * (1 + L)^2 by positivity)
      linarith only [hh, hq, HD]
    · have hs := hcase.resolve_left hl
      have hka : 2 / 3 ≤ 1 - k := by
        by_contra! h
        nlinarith
      have hr' : 1 / 3 ≤ R := by
        have hsq : 4 / 9 ≤ (1 - k)^2 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left hsq (show 0 ≤ S by linarith)]
      have hlin : 0 ≤ 2 * L * (1 - k) - 1 := by nlinarith
      exact add_nonneg (add_nonneg (mul_nonneg hpos.le (sub_nonneg.mpr hr'))
        (mul_nonneg hlin hg)) (by positivity)
  linarith only [hmain, mul_le_mul_of_nonneg_left hm hpos.le,
    show 0 ≤ L^2 * g by positivity]

private lemma broad (s S k R M g h : ℝ)
    (hs : 0 ≤ s) (hl : 1 / 4 ≤ 1 - 2 * s) (hg : 0 ≤ g)
    (hk : 2 * (1 + (1 - 2 * s)) * k ≤ 1)
    (hS : 1 - (1 - 2 * s)^2 ≤ S) (hM : g^2 ≤ s * M)
    (hR : R * (1 - S) = S * (1 - k)^2) (hr0 : 0 ≤ R)
    (hm : R + 2 * (1 - k) * g + g^2 ≤ M)
    (hh : 0 ≤ h) (hhL : h * (1 + (1 - 2 * s)) ≤ 1 - 2 * s)
    (hcase : 1 - 2 * s ≤ 3 / 4 ∨ 1 / 2 ≤ S) :
    0 ≤ (1 - h^2) * (M - g - 2 * g^2) - h^2 * ((1 - g)^2 + 4 * s * g) := by
  set L := 1 - 2 * s
  have hpos : 0 < L := by linarith
  have hr : (1 - L^2) * (1 - k)^2 ≤ L^2 * R := by
    linarith only [hR, mul_le_mul_of_nonneg_right hS (sq_nonneg (1 - k)),
      mul_le_mul_of_nonneg_right hS hr0]
  have hb := broad_bound L S k R M g hl hg hk hr hm hcase hR
  have hh' : h ≤ 1 / 2 := by nlinarith
  have hd : 0 ≤ 1 - h^2 := by nlinarith
  have hrat : h^2 ≤ (1 - h^2) * (L / 3) := by
    have he := pow_le_pow_left₀ (show 0 ≤ h * (1 + L) by positivity) hhL 2
    apply le_of_mul_le_mul_left _ (show 0 < 3 * (1 + L)^2 by positivity)
    linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ 3 + L by positivity),
      show 0 ≤ L * (1 - L) by nlinarith]
  have ht : 0 ≤ M - g - 2 * g^2 - L / 3 * ((1 - g)^2 + 4 * s * g) := by
    dsimp [L] at hb ⊢
    linarith only [hb, hM]
  linarith only [mul_nonneg hd ht, mul_le_mul_of_nonneg_right hrat
    (show 0 ≤ (1 - g)^2 + 4 * s * g by positivity)]


private lemma remainder (s S k R M g h y z : ℝ)
    (hs : 0 ≤ s) (hl : 1 / 4 ≤ 1 - 2 * s) (hg : 0 ≤ g)
    (hk : 2 * (1 + (1 - 2 * s)) * k ≤ 1)
    (hS : 1 - (1 - 2 * s)^2 ≤ S) (hM : g^2 ≤ s * M)
    (hR : R * (1 - S) = S * (1 - k)^2) (hr0 : 0 ≤ R)
    (hm : R + 2 * (1 - k) * g + g^2 ≤ M)
    (hh : 0 ≤ h) (hhL : h * (1 + (1 - 2 * s)) ≤ 1 - 2 * s)
    (small : S < 1 / 2 → g ≤ 1 ∧ R + 2 * (1 - k) * g + 2 * g^2 ≤ M)
    (angle : (0 ≤ y * z ∧ 0 ≤ y^2 + ((1 - h^2) * R - h^2) * z^2) ∨
      h^2 ≤ (1 - h^2) * R) :
    0 ≤ (y + h * g * z)^2 +
      ((1 - h^2) * (M - g - 2 * g^2) - h^2 * ((1 - g)^2 + 4 * s * g)) * z^2 := by
  by_cases hcase : 1 - 2 * s ≤ 3 / 4 ∨ 1 / 2 ≤ S
  · exact add_nonneg (sq_nonneg _) (mul_nonneg
      (broad s S k R M g h hs hl hg hk hS hM hR hr0 hm hh hhL hcase) (sq_nonneg _))
  push Not at hcase
  obtain ⟨hg1, hm'⟩ := small hcase.2
  have hh' : h ≤ 1 / 2 := by nlinarith [hcase.1]
  have hd : 0 ≤ 1 - h^2 := by nlinarith
  have hkk : 0 ≤ 1 - 2 * k := by
    by_contra! hhneg
    nlinarith [hcase.1]
  have hbasic : 0 ≤ (1 - h^2) * (M - g - 2 * g^2) -
      h^2 * ((1 - g)^2 + 4 * s * g) - ((1 - h^2) * R - h^2) := by
    linarith only [mul_le_mul_of_nonneg_left hm' hd, mul_nonneg hd (mul_nonneg hkk hg),
      mul_nonneg (sq_nonneg h) (mul_nonneg hg
        (show 0 ≤ 2 * (1 - 2 * s) - g by linarith [hcase.1]))]
  rcases angle with ⟨hyz, he⟩ | he
  · linarith only [he, mul_nonneg hbasic (sq_nonneg z), sq_nonneg (h*g*z),
      mul_nonneg (mul_nonneg hh hg) hyz]
  · exact add_nonneg (sq_nonneg _) (mul_nonneg (by linarith only [he, hbasic]) (sq_nonneg _))

private def q (a t w H z : ℝ) := (t + a * w)^2 + (a * H * z)^2

private def frac (a t w H z : ℝ) := (t + a * z) * a * (t + a * w) / q a t w H z

private lemma pair_sign (s g h H y z : ℝ)
    (hs : 0 < s) (hg : 0 ≤ g) (hM : g^2 ≤ s * (H^2 + g^2))
    (hw : 0 ≤ (y + h * g * z)^2 +
      ((1 - h^2) * (H^2 + g^2 - g - 2 * g^2) - h^2 * ((1 - g)^2 + 4 * s * g)) * z^2)
    (hqp : 0 < q (1+h) (y-h*z) (g*z) H z)
    (hqm : 0 < q (1-h) (y-h*z) (-(g*z)) H (-z)) :
    0 ≤ frac (1+h) (y-h*z) (g*z) H z + frac (1-h) (y-h*z) (-(g*z)) H (-z) := by
  set t := y - h * z
  have hr : 0 ≤ (1-h^2)^2 * (H^2+g^2) * z^2 - 4 * (1-h^2)*h*g*z*t +
      4*h^2*s*t^2 := by
    apply nonneg_of_mul_nonneg_right _ hs
    linarith only [sq_nonneg ((1-h^2)*g*z-2*h*s*t),
      mul_le_mul_of_nonneg_left hM (show 0 ≤ (1-h^2)^2*z^2 by positivity)]
  unfold frac
  rw [div_add_div _ _ hqp.ne' hqm.ne']
  apply div_nonneg _ (mul_pos hqp hqm).le
  have hcert := add_nonneg (mul_nonneg (sq_nonneg t) hw)
    (mul_nonneg (show 0 ≤ g * z^2 by positivity) hr)
  unfold q
  dsimp [t] at hcert ⊢
  linarith only [hcert]

/-! ## Bounds for the two angular regimes -/

private lemma sine_step (n : ℕ) (x : ℝ) :
    sin (((n+2 : ℕ) : ℝ) * x) = sin ((n : ℝ) * x) +
      2 * sin x * cos (((n+1 : ℕ) : ℝ) * x) := by
  have ha := Real.sin_add (((n : ℝ)+1)*x) x
  have hb := Real.sin_sub (((n : ℝ)+1)*x) x
  rw [show ((n : ℝ)+1)*x - x = n*x by ring] at hb
  rw [show ((n : ℝ)+1)*x + x = ((n : ℝ)+2)*x by ring] at ha
  push_cast
  linarith only [ha, hb]

private lemma sine_comparison (j : ℕ) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hb : b < π/2) (hj : (j : ℝ) * b ≤ π/2) :
    sin ((j : ℝ) * b) * sin a ≤ sin ((j : ℝ) * a) * sin b := by
  induction j using Nat.twoStepInduction with
  | zero => simp
  | one => simp [mul_comm]
  | more j ih _ =>
    have hb0 : 0 < b := by linarith
    have ha' := Real.sin_pos_of_pos_of_lt_pi ha (by linarith)
    have hb' := Real.sin_pos_of_pos_of_lt_pi hb0 (by linarith)
    have hj' : (j : ℝ) * b ≤ π/2 := by push_cast at hj; linarith
    have hc := Real.cos_le_cos_of_nonneg_of_le_pi
      (show 0 ≤ ((j+1 : ℕ) : ℝ) * a by positivity)
      (show ((j+1 : ℕ) : ℝ) * b ≤ π by push_cast at hj ⊢; linarith)
      (mul_le_mul_of_nonneg_left hab (by positivity))
    rw [sine_step, sine_step]
    linarith only [ih hj', mul_le_mul_of_nonneg_left hc (mul_pos ha' hb').le]

private lemma tangent_comparison (j : ℕ) (x : ℝ) (hx : 0 < x)
    (hu : (j : ℝ)*x ≤ π/2) :
    (j : ℝ) * sin x * cos ((j : ℝ)*x) ≤ sin ((j : ℝ)*x) * cos x := by
  induction j with
  | zero => simp
  | succ j ih =>
    push_cast at hu ⊢
    have hj : (j : ℝ)*x ≤ π/2 := by linarith
    have hx' : x ≤ π/2 := by nlinarith [(show 0 ≤ (j : ℝ)*x by positivity)]
    have hs := Real.sin_nonneg_of_nonneg_of_le_pi hx.le (by linarith)
    have hc := Real.cos_nonneg_of_mem_Icc (x := x) ⟨by linarith, hx'⟩
    have hsj := Real.sin_nonneg_of_nonneg_of_le_pi
      (show 0 ≤ (j : ℝ) * x by positivity) (by linarith)
    rw [show ((j : ℝ)+1)*x = j*x+x by ring, Real.sin_add, Real.cos_add]
    linarith only [mul_le_mul_of_nonneg_right (ih hj) hc,
      show 0 ≤ ((j : ℝ) + 1) * sin ((j : ℝ)*x) * sin x ^ 2 by positivity]

private lemma first_lobe (s S U V R h y z : ℝ)
    (hs : 0 < s) (hs1 : s < 1) (hsS : s ≤ S)
    (hsU : s ≤ U) (hu : U ≤ 1)
    (hh : h^2 * (1-s) * U = s * (1-U))
    (hr : R * (1-S) * S = (S-s)^2)
    (hy : y^2 = S * (1-V)) (hz : z^2 = (1-S) * V)
    (hcmp : V * s * (1-s) ≤ S * U * (1-U)) :
    0 ≤ y^2 + ((1-h^2) * R - h^2) * z^2 := by
  have hS : 0 < S := hs.trans_le hsS
  have hU : 0 < U := hs.trans_le hsU
  have h₁ := sub_nonneg.mpr hsS
  have h₂ := sub_nonneg.mpr hsU
  have h₃ := sub_nonneg.mpr hu
  have h₄ := sub_pos.mpr hs1
  have ha : 0 ≤ (S*(1-s)+(U-s)*(S-s))*(S*U*(1-U)-V*s*(1-s)) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hcmp)
  have hb : 0 ≤ S*U*(U-s)*(S*(U-s)+s*(1-U)) := by positivity
  rw [hy, hz]
  apply nonneg_of_mul_nonneg_right _ (show 0 < (1-s)^2 * U * S by positivity)
  linarith only [ha, hb, congrArg (fun w : ℝ => w*((1-s)*S*(R+1)*(1-S)*V)) hh,
    congrArg (fun w : ℝ => w*((1-s)*(U-s)*V)) hr]

private lemma sin_half_bound (b : ℝ) (hb : 0 < b) (hb' : b < π/2) :
    b * (1 + cos b) ≤ 2 * sin b := by
  have hc := Real.cos_pos_of_mem_Ioo (x := b/2) ⟨by linarith, by linarith⟩
  have ht := Real.le_tan (x := b/2) (by linarith) (by linarith)
  rw [Real.tan_eq_sin_div_cos] at ht
  have ht' := mul_le_mul_of_nonneg_right ((le_div_iff₀ hc).mp ht) hc.le
  have hcos := Real.cos_two_mul (b/2)
  have hsin := Real.sin_two_mul (b/2)
  rw [show 2*(b/2) = b by ring] at hcos hsin
  rw [hcos, hsin]
  linarith only [ht']

private lemma later_lobes (b k R h J : ℝ)
    (hb : 0 < b) (hb' : b < π/2) (hv : π/2 ≤ J*b)
    (hh : 0 ≤ h) (hh' : h ≤ 1/2) (hhJ : J*h ≤ 1)
    (hk : 2 * (1+cos b) * k ≤ 1)
    (hR : R * cos b ^ 2 = sin b ^ 2 * (1-k)^2) :
    h^2 ≤ (1-h^2) * R := by
  have hc := Real.cos_pos_of_mem_Ioo (x := b) ⟨by linarith, hb'⟩
  have hk' : 0 ≤ 1-k := by by_contra! h'; nlinarith
  have hβ : 3 / 4 * b * cos b ≤ sin b * (1-k) := by
    have hh1 : 3 * cos b ≤ 2 * (1+cos b) * (1-k) := by
      linarith only [hk, Real.cos_le_one b]
    linarith only [mul_le_mul_of_nonneg_right (sin_half_bound b hb hb') hk',
      mul_le_mul_of_nonneg_left hh1 hb.le]
  have hr : 9/16*b^2 ≤ R := by
    apply le_of_mul_le_mul_right _ (show 0 < cos b ^ 2 by positivity)
    linarith only [hR, pow_le_pow_left₀ (by positivity) hβ 2]
  have hhb : 31/10 * h ≤ 2*b := by
    linarith only [mul_le_mul_of_nonneg_left hv hh, mul_le_mul_of_nonneg_right hhJ hb.le,
      mul_le_mul_of_nonneg_right (show 31/10 ≤ π by linarith [Real.pi_gt_d2]) hh]
  have hd : 3/4 ≤ 1-h^2 := by nlinarith
  linarith only [mul_le_mul hd hr (by positivity) (by linarith),
    pow_le_pow_left₀ (by positivity) hhb 2, sq_nonneg b]


/-! ## Passing from the angles to the certificate -/

private def shift (x b τ : ℝ) : ℝ :=
  sin x ^ 2 + (2 * τ - 1) * sin x * cos x * sin b / cos b

private def height (x b τ : ℝ) : ℝ :=
  (cos x ^ 2 * sin b + (2 * τ - 1) * sin x * cos x * cos b) / cos b

private def slope (x u : ℝ) : ℝ := sin x * cos u / (cos x * sin u)

private lemma shift_eq (x b τ : ℝ) (hc : 0 < cos b) :
    shift x b τ * cos b = sin x ^ 2 * cos b + (2*τ-1)*sin x*cos x*sin b := by
  unfold shift
  rw [add_mul, div_mul_cancel₀ _ hc.ne']

private lemma height_eq (x b τ : ℝ) (hc : 0 < cos b) :
    height x b τ * cos b = cos x ^ 2 * sin b + (2*τ-1)*sin x*cos x*cos b := by
  exact div_mul_cancel₀ _ hc.ne'

private lemma shape (x b τ : ℝ)
    (hx : 0 < sin x) (hcx : 0 < cos x) (hb : 0 < sin b) (hcb : 0 < cos b)
    (hs : sin x ^ 2 < sin b ^ 2)
    (ht : sin (b-x) / (2 * cos x * sin b) ≤ τ) (ht' : τ ≤ 1) :
    0 ≤ shift x b τ ∧ 0 < height x b τ ∧
    height x b τ * sin b * cos b = sin b ^ 2 - sin x ^ 2 + cos b ^ 2 * shift x b τ ∧
    shift x b τ ^ 2 ≤ sin x ^ 2 * (height x b τ ^ 2 + shift x b τ ^ 2) ∧
    (sin b ^ 2 < 1/2 → shift x b τ ≤ 1) := by
  have hge := shift_eq x b τ hcb
  have hhe := height_eq x b τ hcb
  rw [Real.sin_sub, div_le_iff₀ (by positivity)] at ht
  have hg : 0 ≤ shift x b τ := by
    apply nonneg_of_mul_nonneg_left _ hcb
    linarith only [hge, mul_le_mul_of_nonneg_left ht hx.le]
  have he : height x b τ * sin b * cos b =
      sin b ^ 2 - sin x ^ 2 + cos b ^ 2 * shift x b τ := by
    linear_combination sin b * hhe - cos b * hge +
      sin b ^ 2 * Real.sin_sq_add_cos_sq x - sin x ^ 2 * Real.sin_sq_add_cos_sq b
  have hH : 0 < height x b τ := by
    apply pos_of_mul_pos_left _ (show 0 ≤ sin b * cos b by positivity)
    rw [← mul_assoc, he]
    exact add_pos_of_pos_of_nonneg (sub_pos.mpr hs) (by positivity)
  refine ⟨hg, hH, he, ?_, ?_⟩
  · have hc : 0 ≤ 1 - (2*τ-1)^2 := by
      have ht0 : 0 ≤ τ := by
        by_contra! hneg
        have hpx : sin x * cos b < sin b * cos x := by
          apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
          nlinarith only [hs, congrArg (fun w : ℝ => sin x ^ 2 * w) (Real.sin_sq_add_cos_sq b),
            congrArg (fun w : ℝ => sin b ^ 2 * w) (Real.sin_sq_add_cos_sq x)]
        linarith only [ht, hpx, mul_neg_of_neg_of_pos hneg
          (show 0 < 2 * cos x * sin b by positivity)]
      nlinarith
    apply le_of_mul_le_mul_right _ (show 0 < cos b ^ 2 by positivity)
    have heq : (sin x ^ 2 * (height x b τ ^ 2 + shift x b τ ^ 2) -
        shift x b τ ^ 2) * cos b ^ 2 =
        sin x ^ 2 * cos x ^ 2 * (sin b ^ 2 - sin x ^ 2) * (1-(2*τ-1)^2) := by
      have id : cos x ^ 2 * sin b ^ 2 - sin x ^ 2 * cos b ^ 2 =
          sin b ^ 2 - sin x ^ 2 := by
        linear_combination sin b ^ 2 * Real.sin_sq_add_cos_sq x -
          sin x ^ 2 * Real.sin_sq_add_cos_sq b
      calc
        _ = sin x ^ 2 * (height x b τ * cos b)^2 -
            cos x ^ 2 * (shift x b τ * cos b)^2 := by
          linear_combination (shift x b τ * cos b)^2 * Real.sin_sq_add_cos_sq x
        _ = _ := by
          rw [hhe, hge, ← id]
          ring
    linarith only [heq, mul_nonneg (mul_nonneg
      (show 0 ≤ sin x ^ 2 * cos x ^ 2 by positivity) (sub_nonneg.mpr hs.le)) hc]
  · intro hsmall
    have hh : sin b ≤ cos b := by
      apply le_of_sq_le_sq _ hcb.le
      linarith [Real.sin_sq_add_cos_sq b]
    have hprod : sin x * cos x ≤ 1/2 := by
      nlinarith [sq_nonneg (sin x - cos x), Real.sin_sq_add_cos_sq x]
    apply le_of_mul_le_mul_right _ hcb
    linarith only [hge, mul_le_mul_of_nonneg_right (show sin x ^ 2 ≤ 1/2 by linarith) hcb.le,
      mul_le_mul_of_nonneg_right hprod hb.le, hh,
      mul_le_mul_of_nonneg_right ht' (show 0 ≤ sin x*cos x*sin b by positivity)]

private lemma magnitude (S k R H g : ℝ) (hs : 0 < S) (hs' : S < 1)
    (hr : R * (1-S) = S * (1-k)^2)
    (he : H^2 * S * (1-S) = ((1-k)*S+(1-S)*g)^2) :
    R + 2*(1-k)*g + g^2 ≤ H^2 + g^2 ∧
    (S < 1/2 → R + 2*(1-k)*g + 2*g^2 ≤ H^2 + g^2) := by
  have heq : (H^2+g^2)*S = (R + 2*(1-k)*g)*S + g^2 := by
    apply mul_right_cancel₀ (sub_pos.mpr hs').ne'
    linear_combination he - S * hr
  constructor
  · apply le_of_mul_le_mul_right _ hs
    linarith only [heq, mul_le_mul_of_nonneg_left hs'.le (sq_nonneg g)]
  · intro h
    apply le_of_mul_le_mul_right _ hs
    linarith only [heq, mul_le_mul_of_nonneg_left h.le (sq_nonneg g)]

private lemma angular_bounds (x b : ℝ) (j : ℕ) (k R : ℝ)
    (hx : 0 < x) (hb : 2*x ≤ b) (hb' : b < π/2)
    (hju : 2*x ≤ (j : ℝ)*x) (hu : (j : ℝ)*x ≤ π/2)
    (hk : 2 * (1 + (1 - 2 * sin x ^ 2)) * k ≤ 1) (hk0 : 0 ≤ k)
    (hkS : k * sin b ^ 2 = sin x ^ 2)
    (hR : R * (1 - sin b ^ 2) = sin b ^ 2 * (1 - k)^2) :
    let u := (j : ℝ) * x
    let v := (j : ℝ) * b
    let h := slope x u
    let y := sin b * cos v
    let z := cos b * sin v
    0 ≤ h ∧ h * (1 + (1 - 2 * sin x ^ 2)) ≤ 1 - 2 * sin x ^ 2 ∧
      ((0 ≤ y*z ∧ 0 ≤ y^2 + ((1-h^2)*R-h^2)*z^2) ∨ h^2 ≤ (1-h^2)*R) := by
  let u := (j : ℝ)*x
  let v := (j : ℝ)*b
  let h := slope x u
  change 0 ≤ h ∧ h * (1 + (1 - 2 * sin x ^ 2)) ≤ 1 - 2 * sin x ^ 2 ∧ _
  have hu0 : 0 < u := by unfold u; linarith
  have hu' : u ≤ π/2 := hu
  have hlu : 2*x ≤ u := hju
  have hb0 : 0 < b := by linarith
  have ha := Real.sin_pos_of_pos_of_lt_pi hx (by linarith)
  have hc := Real.cos_pos_of_mem_Ioo (x := x) ⟨by linarith, by linarith⟩
  have hB := Real.sin_pos_of_pos_of_lt_pi hb0 (by linarith)
  have hD := Real.cos_pos_of_mem_Ioo (x := b) ⟨by linarith, hb'⟩
  have hU := Real.sin_pos_of_pos_of_lt_pi hu0 (by linarith)
  have hW := Real.cos_nonneg_of_mem_Icc (x := u) ⟨by linarith, hu'⟩
  have he : h * (cos x * sin u) = sin x * cos u := div_mul_cancel₀ _ (by positivity)
  have hh : 0 ≤ h := by unfold h slope; positivity
  have hL : cos (2*x) = 1 - 2*sin x^2 := by
    rw [Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq x]
  have hhL : h * (1 + (1 - 2 * sin x ^ 2)) ≤ 1 - 2 * sin x ^ 2 := by
    have hp := Real.sin_nonneg_of_nonneg_of_le_pi (x := u-2*x) (by linarith) (by linarith)
    rw [Real.sin_sub, Real.sin_two_mul, hL] at hp
    apply le_of_mul_le_mul_right _ hU
    linarith only [hp, congrArg (fun w : ℝ => 2*cos x*w) he,
      congrArg (fun w : ℝ => 2*h*sin u*w) (Real.sin_sq_add_cos_sq x)]
  refine ⟨hh, hhL, ?_⟩
  have hcos : cos b ^ 2 = 1 - sin b ^ 2 := by linarith [Real.sin_sq_add_cos_sq b]
  by_cases hv : v ≤ π/2
  · left
    have hv0 : 0 ≤ v := by unfold v; positivity
    have hV := Real.sin_nonneg_of_nonneg_of_le_pi hv0 (by linarith)
    have hZ := Real.cos_nonneg_of_mem_Icc (x := v) ⟨by linarith, hv⟩
    change 0 ≤ sin b * cos v * (cos b * sin v) ∧
      0 ≤ (sin b*cos v)^2 + ((1-h^2)*R-h^2)*(cos b*sin v)^2
    refine ⟨by positivity, ?_⟩
    have hxU := Real.sin_le_sin_of_le_of_le_pi_div_two (x := x) (by linarith) hu' (by linarith)
    have hxB := Real.sin_le_sin_of_le_of_le_pi_div_two (x := x) (by linarith) hb'.le (by linarith)
    apply first_lobe (sin x ^ 2) (sin b ^ 2) (sin u ^ 2) (sin v ^ 2) R h
      _ _ (by positivity) (by nlinarith [Real.sin_sq_add_cos_sq x])
      (pow_le_pow_left₀ ha.le hxB 2) (pow_le_pow_left₀ ha.le hxU 2) (Real.sin_sq_le_one u)
    · rw [show 1-sin x ^ 2 = cos x ^ 2 by linarith [Real.sin_sq_add_cos_sq x],
          show 1-sin u ^ 2 = cos u ^ 2 by linarith [Real.sin_sq_add_cos_sq u]]
      linear_combination (h * (cos x * sin u) + sin x * cos u) * he
    · rw [hR, ← hkS]; ring
    · rw [mul_pow, show 1-sin v ^ 2 = cos v ^ 2 by linarith [Real.sin_sq_add_cos_sq v]]
    · rw [mul_pow, hcos]
    · have hcmp := sine_comparison j (2*x) b (by linarith) hb hb' hv
      rw [show (j : ℝ)*(2*x) = 2*u by unfold u; ring, Real.sin_two_mul, Real.sin_two_mul] at hcmp
      change sin v * (2 * sin x * cos x) ≤ _ at hcmp
      rw [show 1-sin x ^ 2 = cos x ^ 2 by linarith [Real.sin_sq_add_cos_sq x],
          show 1-sin u ^ 2 = cos u ^ 2 by linarith [Real.sin_sq_add_cos_sq u]]
      linarith only [pow_le_pow_left₀ (by positivity) hcmp 2]
  · right
    have hhJ : (j : ℝ) * h ≤ 1 := by
      apply le_of_mul_le_mul_right _ (mul_pos hc hU)
      rw [mul_assoc, he, one_mul]
      dsimp [u]
      linarith only [tangent_comparison j x hx hu]
    have hcb := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) hb
    rw [hL] at hcb
    have hk' : 2 * (1 + cos b) * k ≤ 1 := by
      linarith only [hk, mul_le_mul_of_nonneg_right hcb hk0]
    have hh' : h ≤ 1/2 := by nlinarith [sq_nonneg (sin x)]
    exact later_lobes b k R h j hb0 hb' (le_of_not_ge hv) hh hh' hhJ hk' (by rw [hcos, hR])


/-! ## The real pair, including both nonzero denominators -/

private lemma q_pos {a t w H z : ℝ} (ha : 0 < a) (hH : 0 < H)
    (ht : z = 0 → t ≠ 0) (hw : z = 0 → w = 0) : 0 < q a t w H z := by
  unfold q
  by_cases hz : z = 0
  · rw [hw hz, mul_zero, add_zero]
    exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (ht hz)) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
      (sq_pos_of_ne_zero (mul_ne_zero (mul_pos ha hH).ne' hz))

private lemma real_pair (x b τ : ℝ) (j : ℕ)
    (hx : 0 < x) (hx' : x ≤ π/5) (hb : 2*x ≤ b) (hb' : b < π/2)
    (hj : 2*x ≤ (j : ℝ)*x) (hu : (j : ℝ)*x ≤ π/2)
    (ht : sin (b-x) / (2 * cos x * sin b) ≤ τ) (ht' : τ ≤ 1) :
    let u := (j : ℝ) * x
    let v := (j : ℝ) * b
    let h := slope x u
    let y := sin b * cos v
    let z := cos b * sin v
    let t := y - h*z
    let g := shift x b τ
    let H := height x b τ
    0 < 1+h ∧ 0 < 1-h ∧ 0 < q (1+h) t (g*z) H z ∧ 0 < q (1-h) t (-(g*z)) H (-z) ∧
      0 ≤ frac (1+h) t (g*z) H z + frac (1-h) t (-(g*z)) H (-z) := by
  let u := (j : ℝ)*x
  let v := (j : ℝ)*b
  let h := slope x u
  let y := sin b * cos v
  let z := cos b * sin v
  let t := y-h*z
  let g := shift x b τ
  let H := height x b τ
  let s := sin x ^ 2
  let S := sin b ^ 2
  let k := s/S
  let R := S*(1-k)^2/(1-S)
  have ha := Real.sin_pos_of_pos_of_lt_pi hx (by linarith)
  have hc := Real.cos_pos_of_mem_Ioo (x := x) ⟨by linarith, by linarith⟩
  have hB := Real.sin_pos_of_pos_of_lt_pi (x := b) (by linarith) (by linarith)
  have hD := Real.cos_pos_of_mem_Ioo (x := b) ⟨by linarith, hb'⟩
  have hs : 0 < s := by unfold s; positivity
  have hS : 0 < S := by unfold S; positivity
  have hS1 : S < 1 := by unfold S; nlinarith [Real.sin_sq_add_cos_sq b]
  have hsS : s < S := by
    apply (sq_lt_sq₀ ha.le hB.le).mpr
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) hb'.le (by linarith)
  have hL : cos (2*x) = 1-2*s := by
    unfold s
    rw [Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq x]
  have hL0 : 1/4 ≤ 1 - 2*s := by
    have hcos := Real.cos_le_cos_of_nonneg_of_le_pi hx.le (by linarith : π/5 ≤ π) hx'
    rw [Real.cos_pi_div_five] at hcos
    have hroot : 2 ≤ Real.sqrt 5 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5), Real.sqrt_nonneg 5]
    rw [← hL, Real.cos_two_mul]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
  have hSL : 1 - (1 - 2*s)^2 ≤ S := by
    have hd := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) hb
    rw [hL] at hd
    unfold S
    nlinarith [Real.sin_sq_add_cos_sq b]
  have hk0 : 0 ≤ k := by unfold k; positivity
  have hks : k*S = s := div_mul_cancel₀ _ hS.ne'
  have hk : 2 * (1 + (1 - 2*s)) * k ≤ 1 := by
    apply le_of_mul_le_mul_right _ hS
    rw [mul_assoc, hks]
    linarith only [hSL]
  have hr0 : 0 ≤ R := div_nonneg (by positivity) (sub_nonneg.mpr hS1.le)
  have hr : R*(1-S) = S*(1-k)^2 := div_mul_cancel₀ _ (sub_pos.mpr hS1).ne'
  obtain ⟨hg, hH, he, hM, hsmall⟩ := shape x b τ ha hc hB hD hsS ht ht'
  have hdS : cos b ^ 2 = 1-S := by unfold S; linarith [Real.sin_sq_add_cos_sq b]
  have hmag : H^2 * S * (1-S) = ((1-k)*S+(1-S)*g)^2 := by
    have hident : H * sin b * cos b = (1-k)*S+(1-S)*g := by
      rw [hdS] at he
      change H * sin b * cos b = S-s+(1-S)*g at he
      linarith only [he, hks]
    rw [← hident, ← hdS]
    unfold S; ring
  obtain ⟨hm, hm'⟩ := magnitude S k R H g hS hS1 hr hmag
  obtain ⟨hh, hhL, hangle⟩ := angular_bounds x b j k R hx hb hb' hj hu hk hk0 hks hr
  have hp : 0 < 1+h := by change 0 ≤ h at hh; linarith
  have hn : 0 < 1-h := by
    change h*(1+(1-2*s)) ≤ 1-2*s at hhL
    nlinarith
  have ht0 : z = 0 → t ≠ 0 := by
    intro hz
    unfold t y
    rw [hz, mul_zero, sub_zero]
    have hsin : sin v = 0 := (mul_eq_zero.mp hz).resolve_left hD.ne'
    have hcos : cos v ≠ 0 := by
      intro hbad
      have hv := Real.sin_sq_add_cos_sq v
      rw [hsin, hbad] at hv
      norm_num at hv
    exact mul_ne_zero hB.ne' hcos
  have hqp : 0 < q (1+h) t (g*z) H z := q_pos hp hH ht0 (by intro hz; rw [hz, mul_zero])
  have hqm : 0 < q (1-h) t (-(g*z)) H (-z) :=
    q_pos hn hH (fun hz => ht0 (neg_eq_zero.mp hz))
      (by intro hz; rw [neg_eq_zero.mp hz, mul_zero, neg_zero])
  refine ⟨hp, hn, hqp, hqm, ?_⟩
  have hw := remainder s S k R (H^2+g^2) g h y z hs.le hL0 hg hk hSL hM hr hr0 hm
    hh hhL (fun hsml => ⟨hsmall hsml, hm' hsml⟩) hangle
  exact pair_sign s g h H y z hs hg hM hw hqp hqm


/-! ## Source definitions and complex rotation -/

/-- The negative primitive root used in the paper. -/
def mu (n : ℕ) : ℂ := Complex.exp (-2 * (π : ℂ) * Complex.I / (n : ℂ))

/-- The finite sum in Theorem 7. -/
def F (n m k : ℕ) : ℂ := ∑ r ∈ Finset.range (m + 1), mu n ^ (r * k)

/-- The complex denominator at frequency k, so the harmonic j uses k = j + 1. -/
def denominator (n m k : ℕ) (τ : ℝ) : ℂ :=
  F n m k - F n m 1 + (τ : ℂ) * (mu n ^ ((m+1)*k) - mu n ^ (m+1))

/-- The coefficient of the j-th Fourier mode. -/
def c (n m j : ℕ) (τ : ℝ) : ℝ :=
  2 / (n : ℝ) * sin (π * ((m : ℝ)+1) / (n : ℝ)) *
    ((1 - mu n ^ ((m+1)*(j+1))) / denominator n m (j+1) τ).im

/-- The lower threshold in Theorem 7. -/
def tauStar (n m : ℕ) : ℝ :=
  sin (π * (m : ℝ) / (n : ℝ)) /
    (2 * cos (π / (n : ℝ)) * sin (π * ((m : ℝ)+1) / (n : ℝ)))

private def phase (a : ℝ) : ℂ := Complex.exp ((a : ℂ) * Complex.I)

private lemma phase_add (a b : ℝ) : phase (a+b) = phase a * phase b := by
  unfold phase
  rw [Complex.ofReal_add, add_mul, Complex.exp_add]

private lemma phase_pow (a : ℝ) (k : ℕ) : phase a ^ k = phase ((k : ℝ)*a) := by
  unfold phase
  rw [← Complex.exp_nat_mul]
  push_cast
  ring_nf

private lemma phase_re (a : ℝ) : (phase a).re = cos a := Complex.exp_ofReal_mul_I_re _
private lemma phase_im (a : ℝ) : (phase a).im = sin a := Complex.exp_ofReal_mul_I_im _

private lemma phase_sub (a : ℝ) :
    phase a - phase (-a) = 2 * Complex.I * (sin a : ℂ) := by
  apply Complex.ext <;>
    simp [phase_re, phase_im, Complex.mul_re, Complex.mul_im, -Complex.ofReal_sin]
  ring

private lemma rotate_one (a : ℝ) :
    phase a * (1-phase (-2*a)) = 2 * Complex.I * (sin a : ℂ) := by
  rw [mul_sub, mul_one, ← phase_add, show a + -2*a = -a by ring, phase_sub]

private lemma mu_phase (n : ℕ) : mu n = phase (-2*(π/(n : ℝ))) := by
  unfold mu phase
  push_cast
  congr 1
  ring

private lemma root_power (n k : ℕ) :
    mu n ^ k = phase (-2 * ((k : ℝ) * (π/(n : ℝ)))) := by
  rw [mu_phase, phase_pow]
  congr 1
  ring

private lemma geom_rotate (n m k : ℕ) (a b : ℝ)
    (hk : mu n ^ k = phase (-2*a))
    (hb : b = ((m : ℝ)+1)*a) (ha : sin a ≠ 0) :
    mu n ^ ((m+1)*k) = phase (-2*b) ∧
    phase b * F n m k = phase a * ((sin b / sin a : ℝ) : ℂ) := by
  have hp : mu n ^ ((m+1)*k) = phase (-2*b) := by
    rw [Nat.mul_comm, pow_mul, hk, phase_pow, hb]
    push_cast
    congr 1
    ring
  refine ⟨hp, ?_⟩
  have hsum : F n m k * (1 - mu n ^ k) = 1 - mu n ^ ((m+1)*k) := by
    have hf : F n m k = ∑ r ∈ Finset.range (m+1), (mu n ^ k)^r := by
      unfold F
      apply Finset.sum_congr rfl
      intro r _
      rw [Nat.mul_comm r, pow_mul]
    rw [hf, geom_sum_mul_neg, ← pow_mul, Nat.mul_comm k]
  rw [hk, hp] at hsum
  have hane : (sin a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  apply mul_right_cancel₀ (show 2 * Complex.I * (sin a : ℂ) ≠ 0 by
    exact mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hane)
  calc
    _ = phase a * (phase b * (F n m k * (1 - phase (-2*a)))) := by
      rw [← rotate_one]; ring
    _ = _ := by
      rw [hsum, rotate_one, Complex.ofReal_div]
      field_simp

private lemma rotate_denom (n m k : ℕ) (x b u v τ : ℝ)
    (hk : mu n ^ k = phase (-2*(x+u))) (hx : mu n = phase (-2*x))
    (hb : b = ((m : ℝ)+1)*x) (hv : v = ((m : ℝ)+1)*u)
    (ha : sin x ≠ 0) (hu : sin (x+u) ≠ 0) :
    mu n ^ ((m+1)*k) = phase (-2*(b+v)) ∧
    phase (b+v) * denominator n m k τ =
      phase (x+u) * ((sin (b+v) / sin (x+u) : ℝ) : ℂ) -
      phase (x+v) * ((sin b / sin x : ℝ) : ℂ) -
      (τ : ℂ) * (phase (-b) * (2 * Complex.I * (sin v : ℂ))) := by
  obtain ⟨hp, hf⟩ := geom_rotate n m k (x+u) (b+v) hk (by rw [hb, hv]; ring) hu
  obtain ⟨hp1, hf1⟩ := geom_rotate n m 1 x b (by rw [pow_one, hx]) hb ha
  rw [Nat.mul_one] at hp1
  have h1 : phase (b+v) * F n m 1 = phase (x+v) * ((sin b / sin x : ℝ) : ℂ) := by
    rw [phase_add, phase_add]
    linear_combination phase v * hf1
  have h2 : phase (b+v) * (phase (-2*(b+v)) - phase (-2*b)) =
      -(phase (-b) * (2 * Complex.I * (sin v : ℂ))) := by
    rw [mul_sub, ← phase_add, ← phase_add, ← phase_sub, mul_sub,
      ← phase_add, ← phase_add, show b+v + -2*(b+v) = -b + -v by ring,
      show b+v + -2*b = -b + v by ring]
    ring
  refine ⟨hp, ?_⟩
  unfold denominator
  rw [hp, hp1, mul_add, mul_sub, hf, h1, mul_left_comm (phase (b+v)) (τ : ℂ), h2]
  ring


/-! ## Real and imaginary parts of the rotated expression -/

private lemma real_component (x b u v τ : ℝ) (ha : 0 < sin x)
    (hc : 0 < cos x) (hd : 0 < cos b) (hu : sin u ≠ 0) (hf : sin (x+u) ≠ 0) :
    let h := slope x u
    let y := sin b * cos v
    let z := cos b * sin v
    sin x * cos x * (1+h) * (cos (x+u) * (sin (b+v) / sin (x+u)) -
      cos (x+v) * (sin b / sin x) - 2*τ*sin b*sin v) =
      -(y-h*z + (1+h)*(shift x b τ*z)) := by
  let h := slope x u
  have he : h * (cos x * sin u) = sin x * cos u :=
    div_mul_cancel₀ _ (mul_ne_zero hc.ne' hu)
  have h1 : sin x * cos x * (1+h) * (cos (x+u) * (sin (b+v) / sin (x+u))) =
      (h*cos x ^ 2 - sin x ^ 2) * sin (b+v) := by
    rw [← mul_div_assoc, ← mul_div_assoc, div_eq_iff hf, Real.cos_add, Real.sin_add x u]
    linear_combination -(cos x ^ 2 + sin x ^ 2) * sin (b+v) * he
  have h2 : sin x * cos x * (1+h) * (cos (x+v) * (sin b / sin x)) =
      cos x * (1+h) * cos (x+v) * sin b := by
    field_simp
  dsimp only
  rw [mul_sub, mul_sub, h1, h2, Real.sin_add, Real.cos_add]
  unfold h
  linear_combination (1 + slope x u) * sin v * shift_eq x b τ hd +
    (-sin b * cos v + cos b * sin v * slope x u) * Real.sin_sq_add_cos_sq x

private lemma im_component (x b u v τ : ℝ) (ha : 0 < sin x)
    (hd : 0 < cos b) (hf : sin (x+u) ≠ 0) :
    sin x * cos x * (sin (x+u) * (sin (b+v) / sin (x+u)) -
      sin (x+v) * (sin b / sin x) - 2*τ*cos b*sin v) =
      -(height x b τ * (cos b * sin v)) := by
  have h1 : sin (x+u) * (sin (b+v) / sin (x+u)) = sin (b+v) := by
    rw [mul_div_cancel₀ _ hf]
  have h2 : sin x * cos x * (sin (x+v) * (sin b / sin x)) =
      cos x * sin (x+v) * sin b := by
    field_simp
  rw [h1, mul_sub, mul_sub, h2, Real.sin_add, Real.sin_add]
  linear_combination sin v * height_eq x b τ hd

private lemma quotient (N D : ℂ) (L a t w H z : ℝ)
    (hL : 0 < L) (ha : 0 < a) (hq : 0 < q a t w H z)
    (hnr : N.re = 0) (hni : N.im = 2*(t+a*z))
    (hdr : L*a*D.re = -(t+a*w)) (hdi : L*D.im = -(H*z)) :
    D ≠ 0 ∧ (N/D).im = -(2*L) * frac a t w H z := by
  have he : q a t w H z = (L*a)^2 * Complex.normSq D := by
    unfold q
    rw [Complex.normSq_apply]
    linear_combination (t+a*w - L*a*D.re) * hdr + a^2 * (H*z-L*D.im) * hdi
  constructor
  · intro hzero
    rw [hzero, map_zero, mul_zero] at he
    exact hq.ne' he
  · rw [Complex.div_im, hnr, hni, zero_mul, zero_div, sub_zero]
    unfold frac
    calc
      _ = (2*(t+a*z) * D.re * (L*a)^2) / q a t w H z := by
        rw [he, mul_comm ((L*a)^2), mul_div_mul_right _ _ (by positivity)]
      _ = _ := by
        rw [← mul_div_assoc]
        congr 1
        linear_combination 2 * (t+a*z) * L*a * hdr

private lemma rotated_components (n m k : ℕ) (x b u v τ : ℝ)
    (hk : mu n ^ k = phase (-2*(x+u))) (hx : mu n = phase (-2*x))
    (hb : b = ((m : ℝ)+1)*x) (hv : v = ((m : ℝ)+1)*u)
    (ha : 0 < sin x) (hc : 0 < cos x) (hd : 0 < cos b)
    (hu : sin u ≠ 0) (hf : sin (x+u) ≠ 0)
    (hp : 0 < 1 + slope x u)
    (hq : 0 < q (1+slope x u) (sin b * cos v - slope x u * (cos b * sin v))
      (shift x b τ * (cos b * sin v)) (height x b τ) (cos b * sin v)) :
    denominator n m k τ ≠ 0 ∧
    ((1 - mu n ^ ((m+1)*k)) / denominator n m k τ).im =
      -(2 * (sin x * cos x)) * frac (1+slope x u)
        (sin b * cos v - slope x u * (cos b * sin v))
        (shift x b τ * (cos b * sin v)) (height x b τ) (cos b * sin v) := by
  obtain ⟨hpow, hden⟩ := rotate_denom n m k x b u v τ hk hx hb hv ha.ne' hf
  let N := phase (b+v) * (1 - mu n ^ ((m+1)*k))
  let D := phase (b+v) * denominator n m k τ
  have hnum : N = 2 * Complex.I * (sin (b+v) : ℂ) := by
    unfold N
    rw [hpow, rotate_one]
  have hnr : N.re = 0 := by
    rw [hnum]
    simp [Complex.mul_re, Complex.mul_im, -Complex.ofReal_sin]
  have hni : N.im = 2 * (sin b * cos v - slope x u * (cos b * sin v) +
      (1+slope x u)*(cos b * sin v)) := by
    rw [hnum]
    simp [Complex.mul_re, Complex.mul_im, -Complex.ofReal_sin]
    rw [Real.sin_add]
    ring
  have hdr : D.re = cos (x+u) * (sin (b+v) / sin (x+u)) -
      cos (x+v) * (sin b / sin x) - 2*τ*sin b*sin v := by
    unfold D
    rw [hden]
    simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, phase_re, phase_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Real.cos_neg, Real.sin_neg]
    norm_num
    ring
  have hdi : D.im = sin (x+u) * (sin (b+v) / sin (x+u)) -
      sin (x+v) * (sin b / sin x) - 2*τ*cos b*sin v := by
    unfold D
    rw [hden]
    simp only [Complex.sub_im, Complex.mul_re, Complex.mul_im, phase_re, phase_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Real.cos_neg, Real.sin_neg]
    norm_num
    ring
  obtain ⟨hne, he⟩ := quotient N D (sin x*cos x) (1+slope x u)
    (sin b*cos v-slope x u*(cos b*sin v)) (shift x b τ*(cos b*sin v))
    (height x b τ) (cos b*sin v) (by positivity) hp hq hnr hni
    (by rw [hdr]; exact real_component x b u v τ ha hc hd hu hf)
    (by rw [hdi]; exact im_component x b u v τ ha hd hf)
  constructor
  · intro hzero
    apply hne
    unfold D
    rw [hzero, mul_zero]
  · unfold N D at he
    rw [mul_div_mul_left _ _ (show phase (b+v) ≠ 0 from Complex.exp_ne_zero _)] at he
    exact he


/-! ## Both original harmonics -/

private lemma slope_neg (x u : ℝ) : slope x (-u) = -slope x u := by
  simp [slope, div_neg_eq_neg_div]

private lemma reflect_power (n j : ℕ) (x : ℝ) (hx : x = π/(n : ℝ))
    (hnx : (n : ℝ)*x = π) (hj : j ≤ n) :
    mu n ^ (n-j+1) = phase (-2*(x + -((j : ℝ)*x))) := by
  have hp : phase (-2*π) = 1 := by
    unfold phase
    rw [show ((-2*π : ℝ) : ℂ) * Complex.I = -(2 * (π : ℂ) * Complex.I) by
      push_cast; ring, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
  rw [root_power, ← hx, Nat.cast_add, Nat.cast_sub hj, Nat.cast_one]
  rw [show -2*(((n : ℝ)-j+1)*x) = -2*(x + -((j : ℝ)*x)) + (-2*π) by
    linarith only [hnx], phase_add, hp, mul_one]

/-- The two quotients are defined, and their weighted imaginary parts have
nonpositive sum on the whole closed interval. -/
theorem c_harm_full (n m j : ℕ) (τ : ℝ)
    (hn : 5 ≤ n) (hm : 1 ≤ m) (hp : 2*(m+1) < n)
    (hj : 2 ≤ j) (hj' : j ≤ n/2) (hτ : τ ∈ Set.Icc (tauStar n m) 1) :
    denominator n m (j+1) τ ≠ 0 ∧ denominator n m (n-j+1) τ ≠ 0 ∧
    c n m j τ + c n m (n-j) τ ≤ 0 := by
  let x := π/(n : ℝ)
  let b := ((m : ℝ)+1)*x
  let u := (j : ℝ)*x
  let v := (j : ℝ)*b
  have hn' : 5 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have hx : 0 < x := by unfold x; positivity
  have hnx : (n : ℝ)*x = π := mul_div_cancel₀ _ hn0.ne'
  have hx' : x ≤ π/5 := by linarith only [hnx, mul_le_mul_of_nonneg_right hn' hx.le]
  have hb : 2*x ≤ b := by
    unfold b
    have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast hm
    exact mul_le_mul_of_nonneg_right (by linarith) hx.le
  have hb' : b < π/2 := by
    have hp' : 2*((m : ℝ)+1) < n := by exact_mod_cast hp
    unfold b
    linarith only [hnx, mul_lt_mul_of_pos_right hp' hx]
  have hju : 2*x ≤ u := mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hx.le
  have hu : u ≤ π/2 := by
    have hjn : 2*(j : ℝ) ≤ n := by exact_mod_cast (show 2*j ≤ n by omega)
    unfold u
    linarith only [hnx, mul_le_mul_of_nonneg_right hjn hx.le]
  have hb_eq : π * ((m : ℝ)+1) / (n : ℝ) = b := by unfold b x; ring
  have ht : sin (b-x) / (2*cos x*sin b) ≤ τ := by
    have ht' := hτ.1
    unfold tauStar at ht'
    rw [hb_eq, show π * (m : ℝ) / (n : ℝ) = b-x by unfold b x; ring] at ht'
    exact ht'
  have hv : v = ((m : ℝ)+1)*u := by unfold v b u; ring
  have ha := Real.sin_pos_of_pos_of_lt_pi hx (by linarith)
  have hc := Real.cos_pos_of_mem_Ioo (x := x) ⟨by linarith, by linarith⟩
  have hB := Real.sin_pos_of_pos_of_lt_pi (x := b) (by linarith) (by linarith)
  have hd := Real.cos_pos_of_mem_Ioo (x := b) ⟨by linarith, hb'⟩
  have hsu := Real.sin_pos_of_pos_of_lt_pi (x := u) (by linarith) (by linarith)
  have hf := Real.sin_pos_of_pos_of_lt_pi (x := x+u) (by linarith) (by linarith)
  have he := Real.sin_pos_of_pos_of_lt_pi (x := u-x) (by linarith) (by linarith)
  have hfm : sin (x + -u) ≠ 0 := by
    rw [show x + -u = -(u-x) by ring, Real.sin_neg]
    exact neg_ne_zero.mpr he.ne'
  have hroot : mu n ^ (j+1) = phase (-2*(x+u)) := by
    rw [root_power, Nat.cast_add, Nat.cast_one]
    unfold u x
    congr 1
    ring
  have href : mu n ^ (n-j+1) = phase (-2*(x + -u)) :=
    reflect_power n j x rfl hnx (by omega)
  obtain ⟨hplus, hminus, hqp, hqm, hsign⟩ := real_pair x b τ j hx hx' hb hb' hju hu ht hτ.2
  obtain ⟨hnep, heqp⟩ := rotated_components n m (j+1) x b u v τ hroot (mu_phase n)
    rfl hv ha hc hd hsu.ne' hf.ne' hplus hqp
  have hm' := rotated_components n m (n-j+1) x b (-u) (-v) τ href (mu_phase n)
    rfl (by rw [hv, mul_neg]) ha hc hd (by rw [Real.sin_neg]; exact neg_ne_zero.mpr hsu.ne')
    hfm (by rw [slope_neg, ← sub_eq_add_neg]; exact hminus)
    (by rw [slope_neg, Real.cos_neg, Real.sin_neg, mul_neg, neg_mul_neg, mul_neg,
          ← sub_eq_add_neg]; exact hqm)
  obtain ⟨hnem, heqm⟩ := hm'
  rw [slope_neg, Real.cos_neg, Real.sin_neg, mul_neg, neg_mul_neg, mul_neg,
      ← sub_eq_add_neg] at heqm
  refine ⟨hnep, hnem, ?_⟩
  unfold c
  rw [hb_eq, heqp, heqm, ← mul_add, ← mul_add]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (mul_nonpos_of_nonpos_of_nonneg (by exact neg_nonpos.mpr (by positivity)) hsign)

/-- Chebotarev, arXiv:2611.02249v1, Conjecture 1 (c:harm). -/
theorem c_harm (n m j : ℕ) (τ : ℝ)
    (hn : 5 ≤ n) (hm : 1 ≤ m) (hp : 2*(m+1) < n)
    (hj : 2 ≤ j) (hj' : j ≤ n/2) (hτ : τ ∈ Set.Icc (tauStar n m) 1) :
    c n m j τ + c n m (n-j) τ ≤ 0 :=
  (c_harm_full n m j τ hn hm hp hj hj' hτ).2.2

#print axioms c_harm_full
#print axioms c_harm

end Chebotarev
