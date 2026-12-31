import Mathlib.Tactic.LinearCombination
import Mellin
import Obstructions
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
namespace Bouhali
open Filter Finset Set MeasureTheory
open scoped Topology

/-- Real moments on 0 < t < 1. -/
def mm (f : ℝ → ℝ) (x : ℕ) : ℝ := ∫ t in (0:ℝ)..1, t^x * f t

theorem geom_pos {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : 0 ≤ t) : 0 < geom m t := by
  have he := single_le_sum (s := range m) (f := fun i => t^i)
    (fun i _ => pow_nonneg ht i) (mem_range.mpr hm)
  exact (pow_zero t ▸ (show 0 < t^(0:ℕ) by simp) : (0:ℝ) < 1).trans_le
    (by simpa [geom] using he)

theorem geom_cont (m : ℕ) : Continuous (geom m) :=
  continuous_finsetSum _ fun i _ => continuous_id.pow i

def unitWeight (m : ℕ) (t : ℝ) : ℝ := 1 / geom m t

theorem unitWeight_cont {m : ℕ} (hm : 0 < m) :
    ContinuousOn (unitWeight m) (Icc 0 1) :=
  continuousOn_const.div (geom_cont m).continuousOn fun _ ht => (geom_pos hm ht.1).ne'

private theorem mmInt {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1) (x : ℕ) :
    IntervalIntegrable (fun t => t^x*f t) volume 0 1 :=
  hf.continuousOn_mul (continuousOn_id.pow x)

theorem mm_sub {f g : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1)
    (hg : IntervalIntegrable g volume 0 1) (x : ℕ) :
    mm (fun t => f t - g t) x = mm f x - mm g x := by
  unfold mm
  simp_rw [mul_sub]
  rw [intervalIntegral.integral_sub (mmInt hf x) (mmInt hg x)]

theorem mm_power (f : ℝ → ℝ) (x j : ℕ) :
    mm (fun t => t^j * f t) x = mm f (x+j) := by
  unfold mm
  simp_rw [pow_add,mul_assoc]

theorem mm_one (x : ℕ) : mm (fun _ => 1) x = 1/((x:ℝ)+1) := by
  unfold mm
  simp only [mul_one,integral_pow,one_pow,zero_pow (by omega : x+1 ≠ 0),sub_zero]

theorem mm_diff {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1) (x m : ℕ) :
    mm f x - mm f (x+m) = mm (fun t => (1-t^m) * f t) x := by
  rw [← mm_power, ← mm_sub hf (mmInt hf m)]
  simp only [sub_mul, one_mul]

theorem mm_pos {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1)
    (hp : ∀ x ∈ Ioo (0:ℝ) 1, 0 < f x) (n : ℕ) : 0 < mm f n :=
  intervalIntegral.intervalIntegral_pos_of_pos_on (mmInt hf n)
    (fun x hx => mul_pos (pow_pos hx.1 _) (hp x hx)) zero_lt_one

theorem mm_tends {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1) :
    Tendsto (mm f) atTop (𝓝 0) := by
  let μ := volume.restrict (Ioc (0:ℝ) 1)
  have hi : Integrable f μ := hf.1
  have hm : ∀ n : ℕ, AEStronglyMeasurable (fun t => t^n * f t) μ :=
    fun n => (mmInt hf n).1.aestronglyMeasurable
  have hmem : ∀ᵐ t ∂μ, t ∈ Ioo (0:ℝ) 1 := by
    unfold μ
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  have hb : ∀ n : ℕ, ∀ᵐ t ∂μ, ‖t^n * f t‖ ≤ ‖f t‖ := by
    intro n
    filter_upwards [hmem] with t ht
    rw [norm_mul,norm_pow,Real.norm_eq_abs,abs_of_pos ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ ht.1.le ht.2.le)
  have hl : ∀ᵐ t ∂μ, Tendsto (fun n : ℕ => t^n * f t) atTop (𝓝 0) := by
    filter_upwards [hmem] with t ht
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one ht.1.le ht.2).mul_const (f t)
  have h := tendsto_integral_of_dominated_convergence (μ := μ)
    (f := fun _ => (0:ℝ)) _ hm hi.norm hb hl
  rw [integral_zero] at h
  unfold mm
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  exact h

def W (m : ℕ) := mm (unitWeight m)
def J (x : ℕ) : ℝ := 1/((x:ℝ)+1) - 1/((x:ℝ)+2)
def H (m n : ℕ) (x : ℕ) := -∑ i ∈ range n, W m (x+i)

theorem W_integrable {m : ℕ} (hm : 0 < m) :
    IntervalIntegrable (unitWeight m) volume 0 1 :=
  (unitWeight_cont hm).intervalIntegrable_of_Icc zero_le_one

theorem W_tends {m : ℕ} (hm : 0 < m) : Tendsto (W m) atTop (𝓝 0) :=
  mm_tends (W_integrable hm)

theorem W_step {m : ℕ} (hm : 0 < m) (x : ℕ) : W m x - W m (x+m) = J x := by
  have he : (fun t : ℝ => (1-t^m)*unitWeight m t) =ᵐ[volume.restrict (Ioc (0:ℝ) 1)]
      (fun t => 1 - t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hp := geom_pos hm ht.1.le
    have hg : geom m t * (t-1) = t^m - 1 := geom_sum_mul t m
    unfold unitWeight
    field_simp
    linarith
  unfold W
  rw [mm_diff (W_integrable hm)]
  have h1 : mm (fun t : ℝ => (1-t^m)*unitWeight m t) x = mm (fun t => 1-t^1) x := by
    unfold mm
    rw [intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one]
    apply integral_congr_ae
    filter_upwards [he] with t ht
    rw [ht,pow_one]
  rw [h1]
  have h2 := mm_diff (f := fun _ => (1:ℝ)) intervalIntegrable_const x 1
  simp only [mul_one, mm_one, Nat.cast_add, Nat.cast_one] at h2
  rw [← h2]
  unfold J
  ring

theorem W_decreases {m : ℕ} (hm : 0 < m) : StrictAnti (W m) := by
  apply strictAnti_nat_of_succ_lt
  intro x
  rw [← sub_pos]
  unfold W
  rw [mm_diff (W_integrable hm)]
  apply mm_pos
  · exact (W_integrable hm).continuousOn_mul
      (continuousOn_const.sub (continuousOn_id.pow 1))
  · intro t ht
    rw [pow_one]
    exact mul_pos (sub_pos.mpr ht.2) (one_div_pos.mpr (geom_pos hm ht.1.le))

theorem W_convex {m : ℕ} (hm : 0 < m) :
    StrictAnti (fun x => W m x - W m (x+1)) := by
  apply strictAnti_nat_of_succ_lt
  intro x
  have hi : IntervalIntegrable (fun t => (1-t^1)*unitWeight m t) volume 0 1 :=
    (W_integrable hm).continuousOn_mul (continuousOn_const.sub (continuousOn_id.pow 1))
  rw [← sub_pos]
  unfold W
  rw [mm_diff (W_integrable hm) (x+1), mm_diff (W_integrable hm) x 1, mm_diff hi]
  apply mm_pos (hi.continuousOn_mul (continuousOn_const.sub (continuousOn_id.pow 1)))
  intro t ht
  simp only [pow_one]
  exact mul_pos (sub_pos.mpr ht.2)
    (mul_pos (sub_pos.mpr ht.2) (one_div_pos.mpr (geom_pos hm ht.1.le)))

theorem H_step {m : ℕ} (hm : 0 < m) (n x : ℕ) :
    H m n x - H m n (x+m) = 1/((x:ℝ)+n+1) - 1/((x:ℝ)+1) := by
  induction n with
  | zero => simp [H]
  | succ n ih =>
    have hx : H m (n+1) x = H m n x - W m (x+n) := by
      unfold H; rw [sum_range_succ]; ring
    have hy : H m (n+1) (x+m) = H m n (x+m) - W m (x+n+m) := by
      unfold H; rw [sum_range_succ,show x+m+n = x+n+m by omega]; ring
    have hs := W_step hm (x+n)
    unfold J at hs
    push_cast at hs
    rw [hx,hy,Nat.cast_succ]
    rw [show (x:ℝ)+(n+1)+1 = (x:ℝ)+n+2 by ring]
    linarith

theorem H_slope (m n x : ℕ) : H m n (x+1) - H m n x = W m x - W m (x+n) := by
  induction n with
  | zero => simp [H]
  | succ n ih =>
    unfold H at *
    rw [sum_range_succ,sum_range_succ,show x+1+n = x+(n+1) by omega]
    linarith

theorem H_tends {m : ℕ} (hm : 0 < m) (n : ℕ) : Tendsto (H m n) atTop (𝓝 0) := by
  induction n with
  | zero => unfold H; simp
  | succ n ih =>
    have ht := ih.sub ((W_tends hm).comp (tendsto_add_atTop_nat n))
    rw [sub_zero] at ht
    apply ht.congr
    intro x
    change H m n x - W m (x+n) = H m (n+1) x
    unfold H
    rw [sum_range_succ]
    ring

theorem H_moment {m : ℕ} (hm : 0 < m) (n x : ℕ) :
    H m n x = -mm (fun t => geom n t * unitWeight m t) x := by
  induction n with
  | zero => simp [H,mm,geom]
  | succ n ih =>
    have he : H m (n+1) x = H m n x - W m (x+n) := by
      unfold H; rw [sum_range_succ]; ring
    rw [he,ih]
    have hi : IntervalIntegrable (fun t => geom n t * unitWeight m t) volume 0 1 :=
      (W_integrable hm).continuousOn_mul (geom_cont n).continuousOn
    have hj := mmInt (W_integrable hm) n
    have hg : ∀ t, geom (n+1) t = geom n t + t^n := fun t => sum_range_succ _ _
    unfold W
    rw [← mm_power]
    unfold mm
    simp_rw [hg,add_mul,mul_add]
    rw [intervalIntegral.integral_add (mmInt hi x) (mmInt hj x)]
    ring

theorem H_increases {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (x : ℕ) :
    0 < H m n (x+1) - H m n x := by
  rw [H_slope]
  exact sub_pos.mpr (W_decreases hm (by omega))

theorem H_concave {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (x : ℕ) :
    H m n (x+2)-H m n (x+1) < H m n (x+1)-H m n x := by
  rw [H_slope m n (x+1),H_slope]
  have h := W_convex hm (show x < x+n by omega)
  change W m (x+n) - W m (x+n+1) < W m x - W m (x+1) at h
  rw [show x+1+n = x+n+1 by omega]
  linarith

theorem H_small {m n : ℕ} (hm : 0 < m) (hn : n < m) (x : ℕ) :
    H m n (x+1) - H m n x < J x := by
  rw [H_slope,← W_step hm]
  exact sub_lt_sub_left (W_decreases hm (by omega)) _

theorem J_pos (x : ℕ) : 0 < J x :=
  sub_pos.mpr (one_div_lt_one_div_of_lt (by positivity) (by linarith))

def stoch (m x r : ℕ) : ℝ := (W m (x+r) - W m (x+(r+1))) / J x

theorem stoch_pos {m : ℕ} (hm : 0 < m) (x r : ℕ) : 0 < stoch m x r :=
  div_pos (sub_pos.mpr (W_decreases hm (by omega))) (J_pos x)

theorem stoch_sum {m : ℕ} (hm : 0 < m) (x : ℕ) :
    (∑ r ∈ range m, stoch m x r) = 1 := by
  unfold stoch
  rw [← sum_div]
  have he := sum_range_sub' (fun r => W m (x+r)) m
  rw [Nat.add_zero,W_step hm] at he
  rw [he,div_self (J_pos x).ne']

theorem decay_unique {m : ℕ} (hm : 0 < m) {f g : ℕ → ℂ}
    (hf : Tendsto f atTop (𝓝 0)) (hg : Tendsto g atTop (𝓝 0))
    (h : ∀ x, f x - f (x+m) = g x - g (x+m)) : f = g := by
  funext x
  have hseq : ∀ k : ℕ, f (x+k*m) - g (x+k*m) = f x - g x := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul,← Nat.add_assoc]
      have hv : f (x+k*m+m) - g (x+k*m+m) = f (x+k*m) - g (x+k*m) := by
        linear_combination -h (x+k*m)
      rw [hv,ih]
  have ht : Tendsto (fun k : ℕ => x+k*m) atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_id
    intro k
    exact le_trans (Nat.le_mul_of_pos_right k hm) (Nat.le_add_left _ _)
  have hlim := ((hf.sub hg).comp ht).congr hseq
  rw [sub_zero] at hlim
  exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hlim)
