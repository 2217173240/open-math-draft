import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The power-law question immediately before Corollary 3 in arXiv:2612.17583v1

Index i in a range sum represents the positive integer k = i + 1.
Only the two hypotheses 0 < d and d < 1 occur in the final disproof.
-/

noncomputable section
open Filter Finset Topology

namespace SavchenkoPower

def weight (d : ℝ) (k : ℕ) : ℝ := (k : ℝ) ^ (-1 - d)

def normalizer (d : ℝ) : ℝ := ∑' i : ℕ, weight d (i + 1)

def coeff (d : ℝ) (k : ℕ) : ℝ := weight d k / normalizer d

def sectionValue (d : ℝ) (n : ℕ) (z : ℝ) : ℝ :=
  ∑ i ∈ range n, coeff d (i + 1) * z ^ (i + 1)

def root (d : ℝ) (n : ℕ) : ℝ := by
  classical
  exact if h : ∃ z, 0 < z ∧ sectionValue d n z = 1 then h.choose else 1

def theta (d : ℝ) (n : ℕ) : ℝ := root d n - 1

def ratio (d : ℝ) (n : ℕ) : ℝ :=
  (1 - ∑ i ∈ range n, coeff d (i + 1)) /
    (∑ i ∈ range n, ((i + 1 : ℕ) : ℝ) * coeff d (i + 1))

def proposed (d : ℝ) : ℝ := (1 - d) / d

private def tail (d : ℝ) (n : ℕ) : ℝ := ∑' i : ℕ, weight d (i + n + 1)

variable {d : ℝ} {n : ℕ}

private lemma weight_pos (d : ℝ) (i : ℕ) : 0 < weight d (i + 1) :=
  Real.rpow_pos_of_pos (by positivity) _

private lemma weight_summable (hd : 0 < d) : Summable (weight d) :=
  Real.summable_nat_rpow.mpr (by linarith)

private lemma shift_summable (hd : 0 < d) :
    Summable (fun i => weight d (i + 1)) :=
  (summable_nat_add_iff 1).mpr (weight_summable hd)

private lemma normalizer_pos (hd : 0 < d) : 0 < normalizer d :=
  (shift_summable hd).tsum_pos (fun i => (weight_pos d i).le) 0 (weight_pos d 0)

theorem normalizer_eq_zeta (hd : 0 < d) :
    (normalizer d : ℂ) = riemannZeta (↑(1 + d : ℝ)) := by
  have hs : 1 < (↑(1 + d : ℝ) : ℂ).re := by simpa using hd
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs, normalizer, Complex.ofReal_tsum]
  refine tsum_congr fun i => ?_
  rw [weight, show -1 - d = -(1 + d) by ring, Real.rpow_neg (by positivity),
    Complex.ofReal_inv, Complex.ofReal_cpow (by positivity), one_div]
  simp

theorem normalization (hd : 0 < d) :
    coeff d 0 = 0 ∧ (∀ k : ℕ, 0 < k → 0 < coeff d k) ∧
    HasSum (fun i => coeff d (i + 1)) 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [coeff, weight, Real.zero_rpow (show -1 - d ≠ 0 by linarith)]
  · intro k hk
    exact div_pos (Real.rpow_pos_of_pos (by positivity) _) (normalizer_pos hd)
  · have ht : HasSum (fun i => weight d (i + 1)) (normalizer d) :=
      (shift_summable hd).hasSum
    simpa only [coeff, div_self (normalizer_pos hd).ne'] using ht.div_const (normalizer d)

private lemma split_mass (hd : 0 < d) (n : ℕ) :
    (∑ i ∈ range n, weight d (i + 1)) + tail d n = normalizer d :=
  (shift_summable hd).sum_add_tsum_nat_add n

private lemma tail_pos (hd : 0 < d) (n : ℕ) : 0 < tail d n :=
  ((summable_nat_add_iff n).mpr (shift_summable hd)).tsum_pos
    (fun i => (weight_pos d (i + n)).le) 0 (weight_pos d (0 + n))

private lemma deficit (hd : 0 < d) (n : ℕ) :
    1 - ∑ i ∈ range n, coeff d (i + 1) = tail d n / normalizer d := by
  simp only [coeff, ← Finset.sum_div]
  have hz := normalizer_pos hd
  field_simp
  linarith [split_mass hd n]

theorem full_series (hd : 0 < d) :
    HasSum (fun k : ℕ => coeff d k * (1 : ℝ) ^ k) 1 := by
  simp only [one_pow, mul_one]
  have h := (hasSum_nat_add_iff (f := coeff d) 1).mp (normalization hd).2.2
  simpa only [sum_range_one, (normalization hd).1, add_zero] using h

theorem ratio_as_tail (hd : 0 < d) (n : ℕ) :
    ratio d n = (∑' i : ℕ, coeff d (i + n + 1)) /
      (∑ i ∈ range n, ((i + 1 : ℕ) : ℝ) * coeff d (i + 1)) := by
  rw [ratio, deficit hd]
  simp only [coeff, tail, tsum_div_const]

private lemma section_strict (hd : 0 < d) (hn : 0 < n) :
    StrictMonoOn (sectionValue d n) (Set.Ici 0) := by
  intro x hx y _ hxy
  refine sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hn.ne') fun i _ => ?_
  exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hxy hx (Nat.succ_ne_zero i))
    ((normalization hd).2.1 _ (Nat.succ_pos i))

private lemma root_exists (hd : 0 < d) (hn : 0 < n) :
    ∃ z, 0 < z ∧ sectionValue d n z = 1 := by
  have h1 := (normalization hd).2.1 1 (by decide)
  let b := (coeff d 1)⁻¹
  have hb : 0 < b := inv_pos.mpr h1
  have hf : Continuous (sectionValue d n) := by
    unfold sectionValue
    fun_prop
  have h0 : sectionValue d n 0 = 0 := by simp [sectionValue]
  have htop : 1 ≤ sectionValue d n b := by
    calc
      1 = coeff d (0 + 1) * b ^ (0 + 1) := by simp [b, h1.ne']
      _ ≤ sectionValue d n b := by
        refine single_le_sum (f := fun i => coeff d (i + 1) * b ^ (i + 1)) ?_ (mem_range.mpr hn)
        intro i _
        exact mul_nonneg ((normalization hd).2.1 _ (Nat.succ_pos i)).le (by positivity)
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc hb.le hf.continuousOn
    (show (1 : ℝ) ∈ Set.Icc (sectionValue d n 0) (sectionValue d n b) from
      ⟨by rw [h0]; norm_num, htop⟩)
  refine ⟨x, lt_of_le_of_ne hx.1 ?_, he⟩
  rintro rfl
  linarith

theorem root_spec (hd : 0 < d) (hn : 0 < n) :
    1 < root d n ∧ sectionValue d n (root d n) = 1 ∧
    ∀ z, 0 < z → sectionValue d n z = 1 → z = root d n := by
  have hex := root_exists hd hn
  have hr : 0 < root d n ∧ sectionValue d n (root d n) = 1 := by
    simpa only [root, dif_pos hex] using hex.choose_spec
  have hm := section_strict hd hn
  refine ⟨?_, hr.2, fun z hz he => hm.injOn hz.le hr.1.le (he.trans hr.2.symm)⟩
  apply (hm.lt_iff_lt (show 1 ∈ Set.Ici (0 : ℝ) by simp) hr.1.le).mp
  rw [hr.2]
  simp only [sectionValue, one_pow, mul_one]
  exact sub_pos.mp ((deficit hd n).symm ▸ div_pos (tail_pos hd n) (normalizer_pos hd))

theorem theta_spec (hd : 0 < d) (hn : 0 < n) :
    0 < theta d n ∧ sectionValue d n (1 + theta d n) = 1 ∧
    ∀ t, 0 ≤ t → sectionValue d n (1 + t) = 1 → t = theta d n := by
  obtain ⟨hp, he, hu⟩ := root_spec hd hn
  refine ⟨sub_pos.mpr hp, by simpa [theta] using he, ?_⟩
  intro t ht ht'
  unfold theta
  linarith [hu (1 + t) (by linarith) ht']

/-! ## Tail and moment estimates -/

private lemma scaled_tail_bounds (hd : 0 < d) (hn : 0 < n) :
    1 / d - 1 / (n : ℝ) ≤ (n : ℝ) ^ d * tail d n ∧
      (n : ℝ) ^ d * tail d n ≤ 1 / d := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have he : -1 - d < -1 := by linarith
  have ha : AntitoneOn (fun x : ℝ => x ^ (-1 - d)) (Set.Ici (n : ℝ)) :=
    fun _ hx _ _ hxy => Real.rpow_le_rpow_of_nonpos (hn'.trans_le hx) hxy (by linarith)
  have hp : ∀ x ∈ Set.Ioi (n : ℝ), 0 ≤ x ^ (-1 - d) :=
    fun _ hx => Real.rpow_nonneg (hn'.le.trans (le_of_lt hx)) _
  have hb := ha.tsum_comp_add_le_integral n (integrableOn_Ioi_rpow_of_lt he hn') hp
  have hl := ha.integral_le_tsum_comp_add n (weight_summable hd) hp
  rw [integral_Ioi_rpow_of_lt he hn'] at hb hl
  change tail d n ≤ _ at hb
  change _ ≤ ∑' i : ℕ, weight d (i + n) at hl
  rw [((summable_nat_add_iff n).mpr (weight_summable hd)).tsum_eq_zero_add] at hl
  simp only [zero_add, show ∀ i : ℕ, i + 1 + n = i + n + 1 from fun i => by omega] at hl
  change _ ≤ weight d n + tail d n at hl
  have hi : (n : ℝ) ^ d * (-(n : ℝ) ^ (-1 - d + 1) / (-1 - d + 1)) = 1 / d := by
    rw [show -1 - d + 1 = -d by ring, Real.rpow_neg hn'.le]
    field_simp
  have hw : (n : ℝ) ^ d * weight d n = 1 / (n : ℝ) := by
    rw [weight, ← Real.rpow_add hn', show d + (-1 - d) = -1 by ring, Real.rpow_neg_one, one_div]
  have hn0 := (Real.rpow_pos_of_pos hn' d).le
  constructor
  · rw [← hi, ← hw, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (by linarith) hn0
  · exact (mul_le_mul_of_nonneg_left hb hn0).trans_eq hi

private lemma scaled_tail_limit (hd : 0 < d) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ d * tail d n) atTop (𝓝 (1 / d)) := by
  have hl := (tendsto_const_nhds (x := 1 / d)).sub (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn using (scaled_tail_bounds hd hn).1
  · filter_upwards [eventually_gt_atTop 0] with n hn using (scaled_tail_bounds hd hn).2

private def powerSum (p : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, ((i + 1 : ℕ) : ℝ) ^ p

private lemma powerSum_bounds {p : ℝ} (hp : -1 < p) (hn : 0 < n) :
    ((n : ℝ) ^ (p + 1) - 1) / (p + 1) ≤ powerSum p n ∧
    powerSum p n ≤ ((n : ℝ) ^ (p + 1) - 1) / (p + 1) + 1 + (n : ℝ) ^ p := by
  have h1 : 1 ≤ n := hn
  have hleft : ∑ i ∈ Ico 1 n, (i : ℝ) ^ p = powerSum p n - (n : ℝ) ^ p := by
    have h := sum_range_succ' (fun i => (i : ℝ) ^ p) n
    rw [sum_range_succ] at h
    rw [sum_Ico_eq_sub _ h1, sum_range_one, powerSum]
    linarith
  have hright : ∑ i ∈ Ico 1 n, ((i + 1 : ℕ) : ℝ) ^ p = powerSum p n - 1 := by
    rw [sum_Ico_eq_sub _ h1, sum_range_one, powerSum]
    simp
  have hi : (∫ x : ℝ in (↑(1 : ℕ) : ℝ)..(n : ℝ), x ^ p) =
      ((n : ℝ) ^ (p + 1) - 1) / (p + 1) := by
    rw [integral_rpow (Or.inl hp), Nat.cast_one, Real.one_rpow]
  have hnn : 0 ≤ (n : ℝ) ^ p := by positivity
  rcases le_total p 0 with h | h
  · have ha : AntitoneOn (fun x : ℝ => x ^ p) (Set.Icc (↑(1 : ℕ)) (n : ℝ)) :=
      fun _ hx _ _ hxy => Real.rpow_le_rpow_of_nonpos
        (lt_of_lt_of_le (by norm_num) hx.1) hxy h
    have hl := ha.integral_le_sum_Ico h1
    have hu := ha.sum_le_integral_Ico h1
    rw [hi, hleft] at hl
    rw [hi, hright] at hu
    constructor <;> linarith
  · have ha : MonotoneOn (fun x : ℝ => x ^ p) (Set.Icc (↑(1 : ℕ)) (n : ℝ)) :=
      fun _ hx _ _ hxy => Real.rpow_le_rpow (le_trans (by norm_num) hx.1) hxy h
    have hl := ha.integral_le_sum_Ico h1
    have hu := ha.sum_le_integral_Ico h1
    rw [hi, hright] at hl
    rw [hi, hleft] at hu
    constructor <;> linarith

private lemma powerSum_limit {p : ℝ} (hp : -1 < p) :
    Tendsto (fun n : ℕ => powerSum p n / (n : ℝ) ^ (p + 1)) atTop (𝓝 (1 / (p + 1))) := by
  have hp' : 0 < p + 1 := by linarith
  have hz : Tendsto (fun n : ℕ => 1 / (n : ℝ) ^ (p + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop hp').comp tendsto_natCast_atTop_atTop)
  have hlow := ((tendsto_const_nhds (x := (1 : ℝ))).sub hz).div_const (p + 1)
  rw [sub_zero] at hlow
  have hupp := (hlow.add hz).add (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  rw [add_zero, add_zero] at hupp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hupp ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have hl := div_le_div_of_nonneg_right (powerSum_bounds hp hn).1
      (Real.rpow_pos_of_pos hn' (p + 1)).le
    convert hl using 1
    field_simp
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have hu := div_le_div_of_nonneg_right (powerSum_bounds hp hn).2
      (Real.rpow_pos_of_pos hn' (p + 1)).le
    convert hu using 1
    rw [Real.rpow_add_one hn'.ne']
    field_simp

/-- Scaled moment of order j+1, before normalization by zeta. -/
private def moment (d : ℝ) (n j : ℕ) : ℝ :=
  ∑ i ∈ range n, (n : ℝ) ^ d * weight d (i + 1) *
    (((i + 1 : ℕ) : ℝ) / n) ^ (j + 1)

private lemma moment_formula (d : ℝ) (hn : 0 < n) (j : ℕ) :
    moment d n j = powerSum ((j : ℝ) - d) n / (n : ℝ) ^ ((j : ℝ) - d + 1) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [moment, powerSum, Finset.sum_div]
  refine sum_congr rfl fun i _ => ?_
  have hi : 0 < ((i + 1 : ℕ) : ℝ) := by positivity
  rw [weight, div_pow, ← Real.rpow_natCast (((i + 1 : ℕ) : ℝ)) (j + 1),
    ← Real.rpow_natCast (n : ℝ) (j + 1), mul_div_assoc',
    mul_assoc ((n : ℝ) ^ d), ← Real.rpow_add hi,
    show -1 - d + ((j + 1 : ℕ) : ℝ) = (j : ℝ) - d by push_cast; ring,
    show ((j + 1 : ℕ) : ℝ) = d + ((j : ℝ) - d + 1) by push_cast; ring,
    Real.rpow_add hn']
  exact mul_div_mul_left _ _ (Real.rpow_pos_of_pos hn' d).ne'

private lemma moment_limit (hd1 : d < 1) (j : ℕ) :
    Tendsto (fun n => moment d n j) atTop (𝓝 (1 / ((j : ℝ) - d + 1))) := by
  have hp : -1 < (j : ℝ) - d := by linarith [Nat.cast_nonneg (α := ℝ) j]
  refine (powerSum_limit hp).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn using (moment_formula d hn j).symm

private lemma moment_nonneg (d : ℝ) (n j : ℕ) : 0 ≤ moment d n j := by
  refine sum_nonneg fun i _ => ?_
  have := weight_pos d i
  positivity

private lemma moment_le (d : ℝ) (hn : 0 < n) (j : ℕ) :
    moment d n j ≤ moment d n 0 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (by positivity) (weight_pos d i).le)
  have h : ((i + 1 : ℕ) : ℝ) / n ≤ 1 := (div_le_one hn').mpr
    (by exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hi))
  exact pow_le_pow_of_le_one (by positivity) h (Nat.succ_le_succ (Nat.zero_le j))

private lemma scaled_ratio (hd : 0 < d) (hn : 0 < n) :
    (n : ℝ) * ratio d n = ((n : ℝ) ^ d * tail d n) / moment d n 0 := by
  have hz := normalizer_pos hd
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let S := ∑ i ∈ range n, ((i + 1 : ℕ) : ℝ) * coeff d (i + 1)
  have hs : 0 < S := by
    refine sum_pos (fun i _ => mul_pos (by positivity) ((normalization hd).2.1 _ (Nat.succ_pos i)))
      (nonempty_range_iff.mpr hn.ne')
  have hm : moment d n 0 = ((n : ℝ) ^ d * normalizer d / n) * S := by
    unfold S moment
    rw [Finset.mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [coeff, zero_add, pow_one]
    field_simp
  rw [ratio, deficit hd, hm]
  change (n : ℝ) * (tail d n / normalizer d / S) = _
  field_simp

theorem ratio_limit (hd : 0 < d) (hd1 : d < 1) :
    Tendsto (fun n : ℕ => (n : ℝ) * ratio d n) atTop (𝓝 (proposed d)) := by
  have hm : Tendsto (fun n => moment d n 0) atTop (𝓝 (1 / (1 - d))) := by
    simpa only [Nat.cast_zero, zero_sub, neg_add_eq_sub] using moment_limit hd1 0
  have hlim := (scaled_tail_limit hd).div hm (by have := sub_pos.mpr hd1; positivity)
  rw [show 1 / d / (1 / (1 - d)) = proposed d by unfold proposed; field_simp] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn using (scaled_ratio hd hn).symm

/-! ## The limiting equation, including existence and uniqueness -/

private def ep (u : ℝ) (j : ℕ) : ℝ := u ^ (j + 1) / ((j + 1).factorial : ℝ)

private lemma exp_sum (u : ℝ) : HasSum (ep u) (Real.exp u - 1) := by
  apply (hasSum_nat_add_iff (f := fun j : ℕ => u ^ j / (j.factorial : ℝ)) 1).mpr
  simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp u

def kernel (d u : ℝ) : ℝ :=
  ∑' j : ℕ, (1 / ((j : ℝ) - d + 1)) * (u ^ (j + 1) / ((j + 1).factorial : ℝ))

private lemma ep_nonneg {u : ℝ} (hu : 0 ≤ u) (j : ℕ) : 0 ≤ ep u j := by
  unfold ep
  positivity

private lemma factor_pos (hd1 : d < 1) (j : ℕ) :
    0 < 1 / ((j : ℝ) - d + 1) := by
  apply one_div_pos.mpr
  linarith [Nat.cast_nonneg (α := ℝ) j]

private lemma term_bound (hd1 : d < 1) {b u : ℝ} (hu : 0 ≤ u) (hb : u ≤ b) (j : ℕ) :
    ‖(1 / ((j : ℝ) - d + 1)) * ep u j‖ ≤ 1 / (1 - d) * ep b j := by
  rw [Real.norm_of_nonneg (mul_nonneg (factor_pos hd1 j).le (ep_nonneg hu j))]
  refine mul_le_mul ?_ ?_ (ep_nonneg hu j) (one_div_pos.mpr (sub_pos.mpr hd1)).le
  · exact one_div_le_one_div_of_le (sub_pos.mpr hd1) (by linarith [Nat.cast_nonneg (α := ℝ) j])
  · unfold ep
    gcongr

private lemma kernel_summable (hd1 : d < 1) {u : ℝ} (hu : 0 ≤ u) :
    Summable (fun j : ℕ => (1 / ((j : ℝ) - d + 1)) * ep u j) :=
  ((exp_sum u).summable.mul_left (1 / (1 - d))).of_norm_bounded
    (fun j => term_bound hd1 hu le_rfl j)

private lemma kernel_cont (hd1 : d < 1) (b : ℝ) :
    ContinuousOn (kernel d) (Set.Icc 0 b) := by
  refine continuousOn_tsum
    (f := fun j : ℕ => fun u => (1 / ((j : ℝ) - d + 1)) * ep u j)
    (fun j => ?_) ((exp_sum b).summable.mul_left (1 / (1 - d)))
    (fun j _ hu => term_bound hd1 hu.1 hu.2 j)
  unfold ep
  fun_prop

private lemma kernel_strict (hd1 : d < 1) :
    StrictMonoOn (kernel d) (Set.Ici 0) := by
  intro x hx y hy hxy
  refine Summable.tsum_lt_tsum (i := 0) ?_ ?_ (kernel_summable hd1 hx) (kernel_summable hd1 hy)
  · intro j
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ hx hxy.le _) (by positivity))
      (factor_pos hd1 j).le
  · apply mul_lt_mul_of_pos_left _ (factor_pos hd1 0)
    simpa [ep] using hxy

private lemma kernel_gt_linear (hd1 : d < 1) {u : ℝ} (hu : 0 < u) :
    u / (1 - d) < kernel d u := by
  have hs := kernel_summable hd1 hu.le
  change _ < ∑' j : ℕ, (1 / ((j : ℝ) - d + 1)) * ep u j
  rw [hs.tsum_eq_zero_add]
  have ht := ((summable_nat_add_iff 1).mpr hs).tsum_pos
    (fun i => mul_nonneg (factor_pos hd1 (i + 1)).le (ep_nonneg hu.le (i + 1))) 0
    (mul_pos (factor_pos hd1 _) (by unfold ep; positivity))
  have h0 : (1 / ((↑(0 : ℕ) : ℝ) - d + 1)) * ep u 0 = u / (1 - d) := by
    simp [ep, neg_add_eq_sub, div_eq_mul_inv, mul_comm]
  rw [h0]
  exact lt_add_of_pos_right _ ht

theorem kernel_root (hd : 0 < d) (hd1 : d < 1) :
    ∃! u : ℝ, 0 < u ∧ kernel d u = 1 / d := by
  have hc : 0 < proposed d := div_pos (sub_pos.mpr hd1) hd
  have hf : kernel d 0 = 0 := by simp [kernel]
  have he : proposed d / (1 - d) = 1 / d := by
    have := sub_pos.mpr hd1
    unfold proposed
    field_simp
  have htop := kernel_gt_linear hd1 hc
  rw [he] at htop
  obtain ⟨u, hu, hu'⟩ := intermediate_value_Icc hc.le (kernel_cont hd1 (proposed d))
    (show 1 / d ∈ Set.Icc (kernel d 0) (kernel d (proposed d)) from
      ⟨by rw [hf]; positivity, htop.le⟩)
  have hu0 : 0 < u := by
    apply lt_of_le_of_ne hu.1
    rintro rfl
    exact (one_div_pos.mpr hd).ne (hf.symm.trans hu')
  exact ⟨u, ⟨hu0, hu'⟩, fun v hv =>
    (kernel_strict hd1).injOn hv.1.le hu0.le (hv.2.trans hu'.symm)⟩

/-! ## Evaluating the finite section at an exponential test point -/

private def rise (d : ℝ) (n : ℕ) (v : ℝ) : ℝ :=
  ∑ i ∈ range n, (n : ℝ) ^ d * weight d (i + 1) *
    (Real.exp (((i + 1 : ℕ) : ℝ) * (v / n)) - 1)

private lemma rise_series (d : ℝ) (n : ℕ) (v : ℝ) :
    rise d n v = ∑' j : ℕ, moment d n j * ep v j := by
  have h : HasSum (fun j : ℕ => ∑ i ∈ range n, (n : ℝ) ^ d * weight d (i + 1) *
      ep (((i + 1 : ℕ) : ℝ) * (v / n)) j) (rise d n v) := by
    exact hasSum_sum (fun i _ =>
      (exp_sum (((i + 1 : ℕ) : ℝ) * (v / n))).mul_left ((n : ℝ) ^ d * weight d (i + 1)))
  rw [← h.tsum_eq]
  refine tsum_congr fun j => ?_
  rw [moment, Finset.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  simp only [ep, mul_pow, div_pow]
  ring

private lemma rise_limit (hd1 : d < 1) {v : ℝ} (hv : 0 ≤ v) :
    Tendsto (fun n => rise d n v) atTop (𝓝 (kernel d v)) := by
  let B := 1 / ((↑(0 : ℕ) : ℝ) - d + 1) + 1
  have hb : ∀ᶠ n in atTop, moment d n 0 < B :=
    (moment_limit hd1 0).eventually_lt_const (lt_add_one _)
  simp_rw [rise_series]
  refine tendsto_tsum_of_dominated_convergence
    (f := fun n j => moment d n j * ep v j)
    (g := fun j : ℕ => 1 / ((j : ℝ) - d + 1) * ep v j)
    ((exp_sum v).summable.mul_left B) (fun j => (moment_limit hd1 j).mul_const _) ?_
  filter_upwards [eventually_gt_atTop 0, hb] with n hn hB
  intro j
  rw [Real.norm_of_nonneg (mul_nonneg (moment_nonneg d n j) (ep_nonneg hv j))]
  exact mul_le_mul_of_nonneg_right ((moment_le d hn j).trans hB.le) (ep_nonneg hv j)

private def scaledLog (d : ℝ) (n : ℕ) := (n : ℝ) * Real.log (root d n)

private lemma rise_strict (d : ℝ) (hn : 0 < n) : StrictMono (rise d n) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  intro u v huv
  refine sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hn.ne') fun i _ =>
    mul_lt_mul_of_pos_left (sub_lt_sub_right ?_ 1) ?_
  · exact Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left (div_lt_div_of_pos_right huv hn')
      (by positivity))
  · exact mul_pos (Real.rpow_pos_of_pos hn' d) (weight_pos d i)

private lemma rise_at_root (hd : 0 < d) (hn : 0 < n) :
    rise d n (scaledLog d n) = (n : ℝ) ^ d * tail d n := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  obtain ⟨hroot, heq, _⟩ := root_spec hd hn
  have hr := zero_lt_one.trans hroot
  have hsec : (∑ i ∈ range n, weight d (i + 1) * root d n ^ (i + 1)) = normalizer d := by
    simp only [sectionValue, coeff, div_mul_eq_mul_div, ← Finset.sum_div] at heq
    exact (div_eq_one_iff_eq (normalizer_pos hd).ne').mp heq
  have hlog : scaledLog d n / (n : ℝ) = Real.log (root d n) :=
    mul_div_cancel_left₀ _ hn'.ne'
  simp only [rise, hlog, Real.exp_nat_mul, Real.exp_log hr, mul_assoc]
  rw [← Finset.mul_sum]
  simp only [mul_sub, mul_one, sum_sub_distrib, hsec]
  rw [← mul_sub]
  congr 1
  linarith [split_mass hd n]

private lemma log_limit (hd : 0 < d) (hd1 : d < 1) {u : ℝ} (hu : 0 < u)
    (he : kernel d u = 1 / d) : Tendsto (scaledLog d) atTop (𝓝 u) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    by_cases ha0 : 0 ≤ a
    · have hlt := kernel_strict hd1 ha0 hu.le ha
      rw [he] at hlt
      filter_upwards [eventually_gt_atTop 0,
        (rise_limit hd1 ha0).eventually_lt (scaled_tail_limit hd) hlt] with n hn hb
      exact (rise_strict d hn).lt_iff_lt.mp (hb.trans_eq (rise_at_root hd hn).symm)
    · filter_upwards [eventually_gt_atTop 0] with n hn
      exact (lt_of_not_ge ha0).trans_le
        (mul_nonneg (Nat.cast_nonneg n) (Real.log_nonneg (root_spec hd hn).1.le))
  · intro b hb
    have hb0 := (hu.trans hb).le
    have hlt := kernel_strict hd1 hu.le hb0 hb
    rw [he] at hlt
    filter_upwards [eventually_gt_atTop 0,
      (scaled_tail_limit hd).eventually_lt (rise_limit hd1 hb0) hlt] with n hn ha
    exact (rise_strict d hn).lt_iff_lt.mp ((rise_at_root hd hn).trans_lt ha)

private lemma root_limit_of_log (hd : 0 < d) {u : ℝ}
    (hl : Tendsto (scaledLog d) atTop (𝓝 u)) :
    Tendsto (root d) atTop (𝓝 1) := by
  have hv : Tendsto (fun n : ℕ => scaledLog d n / (n : ℝ)) atTop (𝓝 0) :=
    hl.div_atTop tendsto_natCast_atTop_atTop
  have ht := hv.rexp
  rw [Real.exp_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [scaledLog, mul_div_cancel_left₀ _ hn'.ne', Real.exp_log (zero_lt_one.trans (root_spec hd hn).1)]

private lemma theta_limit_of_log (hd : 0 < d) {u : ℝ}
    (hl : Tendsto (scaledLog d) atTop (𝓝 u)) :
    Tendsto (fun n : ℕ => (n : ℝ) * theta d n) atTop (𝓝 u) := by
  have ht := hl.mul (root_limit_of_log hd hl)
  rw [mul_one] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl ht ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (zero_lt_one.trans (root_spec hd hn).1)) (Nat.cast_nonneg n)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hr := zero_lt_one.trans (root_spec hd hn).1
    have h := mul_le_mul_of_nonneg_right (Real.one_sub_inv_le_log_of_pos hr) hr.le
    rw [sub_mul, one_mul, inv_mul_cancel₀ hr.ne'] at h
    rw [scaledLog, mul_assoc]
    exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n)

/-! ## Identifying the series with the singular integral -/

open MeasureTheory in
theorem kernel_integral (hd1 : d < 1) {u : ℝ} (hu : 0 ≤ u) :
    kernel d u = ∫ x : ℝ in (0 : ℝ)..1, x ^ (-1 - d) * (Real.exp (u * x) - 1) := by
  let F := fun (j : ℕ) (x : ℝ) => x ^ ((j : ℝ) - d) * ep u j
  have hp (j : ℕ) : -1 < (j : ℝ) - d := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hI (j : ℕ) : IntegrableOn (F j) (Set.Ioc 0 1) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact (intervalIntegral.intervalIntegrable_rpow' (hp j)).mul_const (ep u j)
  have hval (j : ℕ) : (∫ x in Set.Ioc (0 : ℝ) 1, F j x) = 1 / ((j : ℝ) - d + 1) * ep u j := by
    have hne : (j : ℝ) - d + 1 ≠ 0 := by linarith [hp j]
    unfold F
    rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_mul_const,
      integral_rpow (Or.inl (hp j)), Real.one_rpow, Real.zero_rpow hne, sub_zero]
  have hn : Summable (fun j => ∫ x in Set.Ioc (0 : ℝ) 1, ‖F j x‖) := by
    refine (kernel_summable hd1 hu).congr fun j => ?_
    rw [← hval j]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact (Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hx.1.le _) (ep_nonneg hu j))).symm
  have hs := integral_tsum_of_summable_integral_norm (F := F)
    (μ := volume.restrict (Set.Ioc (0 : ℝ) 1)) hI hn
  simp_rw [hval] at hs
  rw [intervalIntegral.integral_of_le zero_le_one]
  refine hs.trans (integral_congr_ae ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  refine (tsum_congr (fun j => ?_)).trans ((exp_sum (u * x)).mul_left (x ^ (-1 - d))).tsum_eq
  unfold F ep
  rw [show (j : ℝ) - d = -1 - d + ((j + 1 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_add hx.1, Real.rpow_natCast, mul_pow]
  ring

/-! ## Consequences for the actual root and the proposed common limit -/

theorem root_limit (hd : 0 < d) (hd1 : d < 1) :
    Tendsto (root d) atTop (𝓝 1) := by
  obtain ⟨u, ⟨hu, he⟩, _⟩ := kernel_root hd hd1
  exact root_limit_of_log hd (log_limit hd hd1 hu he)

theorem corrected_limit (hd : 0 < d) (hd1 : d < 1) :
    ∃ u : ℝ, 0 < u ∧ u < proposed d ∧
      (∫ x : ℝ in (0 : ℝ)..1, x ^ (-1 - d) * (Real.exp (u * x) - 1)) = 1 / d ∧
      (∀ v : ℝ, 0 < v →
        (∫ x : ℝ in (0 : ℝ)..1, x ^ (-1 - d) * (Real.exp (v * x) - 1)) = 1 / d → v = u) ∧
      Tendsto (fun n : ℕ => (n : ℝ) * theta d n) atTop (𝓝 u) := by
  obtain ⟨u, ⟨hu, he⟩, uniq⟩ := kernel_root hd hd1
  have hlt := kernel_gt_linear hd1 hu
  rw [he, div_lt_iff₀ (sub_pos.mpr hd1)] at hlt
  have hstrict : u < proposed d := by
    rw [proposed, ← one_mul (1 - d), mul_div_right_comm]
    exact hlt
  refine ⟨u, hu, hstrict, (kernel_integral hd1 hu.le).symm.trans he, ?_,
    theta_limit_of_log hd (log_limit hd hd1 hu he)⟩
  intro v hv hv'
  exact uniq v ⟨hv, (kernel_integral hd1 hv.le).trans hv'⟩

theorem strict_limsup (hd : 0 < d) (hd1 : d < 1) :
    limsup (fun n : ℕ => (n : ℝ) * theta d n) atTop < (1 - d) / d := by
  obtain ⟨_, _, hlt, _, _, ht⟩ := corrected_limit hd hd1
  exact ht.limsup_eq.trans_lt hlt

theorem not_proposed (hd : 0 < d) (hd1 : d < 1) :
    ¬ Tendsto (fun n : ℕ => (n : ℝ) * theta d n) atTop (𝓝 ((1 - d) / d)) := by
  intro h
  exact (strict_limsup hd hd1).ne h.limsup_eq

theorem disproof (hd : 0 < d) (hd1 : d < 1) :
    ¬ ∃ L : ℝ, Tendsto (fun n : ℕ => (n : ℝ) * theta d n) atTop (𝓝 L) ∧
      Tendsto (fun n : ℕ => (n : ℝ) * ratio d n) atTop (𝓝 L) := by
  rintro ⟨L, ht, hr⟩
  have hL := tendsto_nhds_unique hr (ratio_limit hd hd1)
  rw [hL] at ht
  exact not_proposed hd hd1 ht

#print axioms normalizer_eq_zeta
#print axioms normalization
#print axioms full_series
#print axioms ratio_as_tail
#print axioms root_spec
#print axioms theta_spec
#print axioms ratio_limit
#print axioms kernel_root
#print axioms kernel_integral
#print axioms root_limit
#print axioms corrected_limit
#print axioms strict_limsup
#print axioms not_proposed
#print axioms disproof

end SavchenkoPower
