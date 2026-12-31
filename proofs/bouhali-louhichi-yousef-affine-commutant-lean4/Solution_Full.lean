import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.IntervalCases
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Fourier.AddCircle

/-!
# The right-terminating commutant of a biharmonic Bergman symbol

A self-contained proof for disk functions with normalized area.
The end theorem is Bouhali.Disk.affine_equality. The radial matrix theorem
Bouhali.matrix_affine even allows arbitrary conjugate Taylor sequences.
Bouhali.Three.certified_signs verifies all numerical enclosures through
integer reduction in the kernel. The proof does not import project modules.
-/

/-! ## Mellin -/

/-!
An elementary continuation argument for matrix diagonals. A sequence of
polynomially weighted integrable moments is determined by its tail. The
scaled finite differences below use the Bernstein polynomial bound.
-/

noncomputable section
namespace Bouhali.Mellin
open Filter Finset Set MeasureTheory
open scoped Topology

def diff (f : ℕ → ℂ) : ℕ → ℕ → ℂ
  | 0, x => f x
  | k+1, x => diff f k x - diff f k (x+1)

def Regular (f : ℕ → ℂ) : Prop :=
  ∀ x : ℕ, Tendsto (fun k : ℕ => (k.descFactorial x : ℂ) * diff f (k-x) x) atTop (𝓝 0)

private theorem zero_tail {f : ℕ → ℂ} {a : ℕ} (hf : ∀ n ≥ a, f n = 0)
    (k : ℕ) : ∀ n ≥ a, diff f k n = 0 := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    intro n hn
    rw [diff, ih n hn, ih (n+1) (by omega), sub_zero]

/-- Uniqueness from the values on any integer tail. -/
theorem Regular.unique {f : ℕ → ℂ} (hf : Regular f) {a : ℕ} (h : ∀ n ≥ a, f n = 0) :
    ∀ n, f n = 0 := by
  induction a with
  | zero => exact fun n => h n (by omega)
  | succ a ih =>
    have hdiff : ∀ k, diff f k a = f a := by
      intro k
      induction k with
      | zero => rfl
      | succ k hk => rw [diff, hk, zero_tail h k (a+1) le_rfl, sub_zero]
    have hn : ‖f a‖ ≤ ‖(0:ℂ)‖ := by
      apply ge_of_tendsto (hf a).norm
      filter_upwards [eventually_ge_atTop a] with k hk
      rw [hdiff,norm_mul,Complex.norm_natCast]
      exact le_mul_of_one_le_left (norm_nonneg _)
        (by exact_mod_cast (Nat.descFactorial_pos.mpr hk : 1 ≤ k.descFactorial a))
    rw [norm_zero] at hn
    apply ih
    intro n hn'
    rcases eq_or_lt_of_le hn' with he | hl
    · rw [← he]; exact norm_le_zero_iff.mp hn
    · exact h n hl

private theorem diffSub (f g : ℕ → ℂ) (k x : ℕ) :
    diff (fun i => f i - g i) k x = diff f k x - diff g k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [diff,ih,ih,diff.eq_2 f x k,diff.eq_2 g x k]
    ring

private theorem diffMul (a : ℂ) (f : ℕ → ℂ) (k x : ℕ) :
    diff (fun i => a * f i) k x = a * diff f k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [diff,ih,ih,diff.eq_2 f x k,mul_sub]

private theorem diffLinear (a : ℂ) (f : ℕ → ℂ) (k x : ℕ) :
    diff (fun i => ((i:ℂ)+a) * f i) k x =
      ((x:ℂ)+a) * diff f k x - k * diff f (k-1) (x+1) := by
  induction k generalizing x with
  | zero => simp [diff]
  | succ k ih =>
    rw [diff,ih,ih,diff.eq_2 f x k,Nat.add_sub_cancel]
    cases k with
    | zero => simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero]; ring
    | succ k =>
      rw [Nat.succ_sub_one,diff.eq_2 f (x+1) k]
      push_cast
      ring

theorem Regular.sub {f g : ℕ → ℂ} (hf : Regular f) (hg : Regular g) :
    Regular (fun i => f i - g i) := by
  intro x
  simpa only [diffSub, mul_sub, sub_zero] using (hf x).sub (hg x)

theorem Regular.scale {f : ℕ → ℂ} (hf : Regular f) (a : ℂ) :
    Regular (fun i => a * f i) := by
  intro x
  have ht := (hf x).const_mul a
  rw [mul_zero] at ht
  exact ht.congr (fun k => by rw [diffMul]; ring)

theorem Regular.linear {f : ℕ → ℂ} (hf : Regular f) (a : ℂ) :
    Regular (fun i => ((i:ℂ)+a) * f i) := by
  intro x
  have ht := ((hf x).const_mul ((x:ℂ)+a)).sub (hf (x+1))
  rw [mul_zero,sub_zero] at ht
  exact ht.congr (fun k => by
    rw [diffLinear, Nat.descFactorial_succ, Nat.cast_mul, Nat.sub_sub]
    ring)

theorem Regular.constant (a : ℂ) : Regular (fun _ => a) := by
  have hd : ∀ n x : ℕ, diff (fun _ => a) (n+1) x = 0 := by
    intro n
    induction n with
    | zero => intro x; simp [diff]
    | succ n ih => intro x; rw [diff,ih,ih,sub_zero]
  intro x
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (x+1)] with k hk
  obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero (show k-x ≠ 0 by omega)
  rw [hr,hd,mul_zero]

private def bern (k d : ℕ) (z : ℝ) : ℝ :=
  k.descFactorial d * (z^d * (1-z)^(k-d))

private theorem bern_nonneg (k d : ℕ) {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) :
    0 ≤ bern k d z :=
  mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg hz.1.le _)
    (pow_nonneg (sub_nonneg.mpr hz.2.le) _))

private theorem bern_bound (k d : ℕ) {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) :
    bern k d z ≤ (d.factorial:ℝ) := by
  by_cases h : d ≤ k
  · have he : z^d * (1-z)^(k-d) * k.choose d ≤ 1 := by
      have hn := single_le_sum (s := range (k+1))
        (f := fun i => z^i * (1-z)^(k-i) * (k.choose i : ℝ))
        (fun i _ => mul_nonneg (mul_nonneg (pow_nonneg hz.1.le _)
          (pow_nonneg (sub_nonneg.mpr hz.2.le) _)) (Nat.cast_nonneg _))
        (mem_range.mpr (Nat.lt_succ_of_le h))
      rwa [← add_pow, add_sub_cancel, one_pow] at hn
    unfold bern
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
    nlinarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg d.factorial : (0:ℝ) ≤ _)]
  · have he : k.descFactorial d = 0 := Nat.eq_zero_of_not_pos (mt Nat.descFactorial_pos.mp h)
    simp [bern,he]

private theorem bern_tends (d : ℕ) {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun k => bern k d z) atTop (𝓝 0) := by
  have hden : Tendsto (fun k : ℕ => ((k-d : ℕ):ℝ)*z) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp (tendsto_sub_atTop_nat d)).atTop_mul_const hz.1
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := ((d+1).factorial:ℝ))).div_atTop hden)
    (Eventually.of_forall (fun k => bern_nonneg k d hz))
  filter_upwards [eventually_ge_atTop (d+1)] with k hk
  have hk' : 0 < ((k-d : ℕ) : ℝ) := by exact_mod_cast (show 0 < k-d by omega)
  rw [le_div_iff₀ (mul_pos hk' hz.1)]
  apply le_trans _ (bern_bound k (d+1) hz)
  unfold bern
  rw [Nat.descFactorial_succ,Nat.cast_mul,pow_succ]
  have hp := pow_le_pow_of_le_one (sub_nonneg.mpr hz.2.le)
    (show 1-z ≤ 1 by linarith [hz.1]) (show k-(d+1) ≤ k-d by omega)
  have hz0 := hz.1
  nlinarith only [mul_le_mul_of_nonneg_left hp
    (show 0 ≤ (k.descFactorial d:ℝ) * z^d * ((k-d:ℕ):ℝ) * z by positivity)]

def moment (u : ℝ → ℂ) (n : ℕ) := ∫ t in Ioo (0:ℝ) 1, t^n • u t

private theorem weightedInt {u : ℝ → ℂ} (hu : IntegrableOn u (Ioo 0 1))
    (n k : ℕ) : IntegrableOn (fun t => (t^n * (1-t)^k) • u t) (Ioo (0:ℝ) 1) := by
  have hc : Continuous (fun t : ℝ => t^n * (1-t)^k) :=
    (continuous_id.pow n).mul ((continuous_const.sub continuous_id).pow k)
  apply (show Integrable u (volume.restrict (Ioo (0:ℝ) 1)) from hu).bdd_smul 1
    hc.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have h1 : 0 ≤ 1-t := sub_nonneg.mpr ht.2.le
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (pow_nonneg ht.1.le _) (pow_nonneg h1 _))]
  exact mul_le_one₀ (pow_le_one₀ ht.1.le ht.2.le) (pow_nonneg h1 _)
    (pow_le_one₀ h1 (by linarith [ht.1]))

private theorem momentDiff {u : ℝ → ℂ} (hu : IntegrableOn u (Ioo 0 1)) (k n : ℕ) :
    diff (moment u) k n = ∫ t in Ioo (0:ℝ) 1, (t^n * (1-t)^k) • u t := by
  induction k generalizing n with
  | zero => simp [diff,moment]
  | succ k ih =>
    rw [diff,ih,ih,← integral_sub (weightedInt hu n k) (weightedInt hu (n+1) k)]
    apply integral_congr_ae
    filter_upwards with t
    rw [← sub_smul, show t^n * (1-t)^k - t^(n+1)*(1-t)^k =
      t^n * (1-t)^(k+1) by ring]

/-- Every integrable radial moment sequence satisfies the finite difference
bounds needed for continuation. No holomorphic uniqueness theorem is assumed. -/
theorem moment_regular {u : ℝ → ℂ} (hu : IntegrableOn u (Ioo 0 1)) :
    Regular (moment u) := by
  intro d
  let μ := volume.restrict (Ioo (0:ℝ) 1)
  have hi : Integrable u μ := hu
  have hmeas : ∀ k, AEStronglyMeasurable (fun t => bern k d t • u t) μ := by
    intro k
    have hc : Continuous (bern k d) :=
      continuous_const.mul ((continuous_id.pow d).mul
        ((continuous_const.sub continuous_id).pow (k-d)))
    exact hc.aestronglyMeasurable.smul hi.aestronglyMeasurable
  have hb : Integrable (fun t => (d.factorial:ℝ) * ‖u t‖) μ :=
    hi.norm.const_mul _
  have hbound : ∀ k, ∀ᵐ t ∂μ, ‖bern k d t • u t‖ ≤ (d.factorial:ℝ) * ‖u t‖ := by
    intro k
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (bern_nonneg k d ht)]
    exact mul_le_mul_of_nonneg_right (bern_bound k d ht) (norm_nonneg _)
  have hlim : ∀ᵐ t ∂μ, Tendsto (fun k => bern k d t • u t) atTop (𝓝 (0:ℂ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    simpa only [zero_smul] using (bern_tends d ht).smul_const (u t)
  have h := tendsto_integral_of_dominated_convergence (μ := μ) (f := fun _ => (0:ℂ))
    _ hmeas hb hbound hlim
  rw [integral_zero] at h
  apply h.congr
  intro k
  rw [momentDiff hu]
  simp only [bern, mul_smul, μ, Complex.real_smul, Complex.ofReal_natCast]
  rw [integral_const_mul]

/-- A sequence with a polynomial denominator that never vanishes on the
input half-line. The multiplier formulation avoids choosing a polynomial basis. -/
def RationalMoment (f : ℕ → ℂ) : Prop :=
  ∃ p : ℕ → ℂ, (∀ n, p n ≠ 0) ∧
    (∀ g, Regular g → Regular (fun i => p i * g i)) ∧
    Regular (fun i => p i * f i)

theorem Regular.rational {f : ℕ → ℂ} (h : Regular f) : RationalMoment f :=
  ⟨fun _ => 1, fun _ => one_ne_zero, fun _ hg => by simpa using hg, by simpa using h⟩

theorem RationalMoment.sub {f g : ℕ → ℂ} (hf : RationalMoment f)
    (hg : RationalMoment g) : RationalMoment (fun i => f i - g i) := by
  obtain ⟨p,hp,hpm,hpf⟩ := hf
  obtain ⟨q,hq,hqm,hqg⟩ := hg
  refine ⟨fun i => p i * q i, fun i => mul_ne_zero (hp i) (hq i), ?_, ?_⟩
  · intro u hu
    simpa only [mul_assoc] using hpm _ (hqm _ hu)
  · have hh := (hqm _ hpf).sub (hpm _ hqg)
    convert hh using 1
    funext i
    ring

theorem RationalMoment.scale {f : ℕ → ℂ} (hf : RationalMoment f) (a : ℂ) :
    RationalMoment (fun i => a * f i) := by
  obtain ⟨p,hp,hpm,hpf⟩ := hf
  refine ⟨p,hp,hpm,?_⟩
  convert hpf.scale a using 1
  funext i
  ring

theorem RationalMoment.linear {f : ℕ → ℂ} (hf : RationalMoment f) (a : ℂ) :
    RationalMoment (fun i => ((i:ℂ)+a) * f i) := by
  obtain ⟨p,hp,hpm,hpf⟩ := hf
  refine ⟨p,hp,hpm,?_⟩
  convert hpf.linear a using 1
  funext i
  ring

theorem RationalMoment.divLinear {f : ℕ → ℂ} (hf : RationalMoment f) (a : ℂ)
    (ha : ∀ i : ℕ, (i:ℂ) + a ≠ 0) :
    RationalMoment (fun i => f i / ((i:ℂ)+a)) := by
  obtain ⟨p,hp,hpm,hpf⟩ := hf
  refine ⟨fun i => ((i:ℂ)+a)*p i,fun i => mul_ne_zero (ha i) (hp i),?_,?_⟩
  · intro g hg
    simpa only [mul_assoc] using (hpm _ hg).linear a
  · convert hpf using 1
    funext i
    have hi := ha i
    field_simp

theorem RationalMoment.equal {f g : ℕ → ℂ} (hf : RationalMoment f)
    (hg : RationalMoment g) {a : ℕ} (he : ∀ i ≥ a, f i = g i) :
    ∀ i, f i = g i := by
  obtain ⟨p,hp,_,h⟩ := hf.sub hg
  have h0 := h.unique (a := a) (fun i hi => by simp only [he i hi,sub_self,mul_zero])
  exact fun i => sub_eq_zero.mp ((mul_eq_zero.mp (h0 i)).resolve_left (hp i))

/-- Integer uncut radial diagonals. In t=r² coordinates the witness at
a base point x is the Fourier mode times t^(x+n/2-1). -/
def Radial (A : ℤ → ℤ → ℂ) : Prop :=
  ∀ n x : ℤ, 0 < 2*x+n → ∃ u : ℝ → ℂ, IntegrableOn u (Ioo 0 1) ∧
    ∀ k : ℕ, A n (x+k) = ((k:ℂ) + (↑(x+n) : ℂ)) * moment u k

theorem Radial.regular {A : ℤ → ℤ → ℂ} (h : Radial A) {n x : ℤ} (hx : 0 < 2*x+n) :
    Regular (fun k : ℕ => A n (x+k)) := by
  obtain ⟨u,hu,he⟩ := h n x hx
  exact (funext he).symm ▸ (moment_regular hu).linear (↑(x+n))

theorem Radial.boundary {A : ℤ → ℤ → ℂ} (h : Radial A) {n x : ℤ}
    (hx : 0 < x) (hn : x+n = 0) : A n x = 0 := by
  obtain ⟨u,_,he⟩ := h n x (by omega)
  simpa only [Nat.cast_zero,add_zero,hn,Int.cast_zero,zero_add,zero_mul] using he 0

private theorem reflected_limit {u : ℝ → ℂ} (hu : IntegrableOn u (Ioo 0 1))
    (d : ℕ) :
    Tendsto (fun k : ℕ => ∫ t in Ioo (0:ℝ) 1, bern k d (1-t) • u t) atTop (𝓝 0) := by
  let μ := volume.restrict (Ioo (0:ℝ) 1)
  have hi : Integrable u μ := hu
  have hm : ∀ k, AEStronglyMeasurable (fun t => bern k d (1-t) • u t) μ := by
    intro k
    have hc : Continuous (bern k d) :=
      continuous_const.mul ((continuous_id.pow d).mul
        ((continuous_const.sub continuous_id).pow (k-d)))
    exact (hc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.smul
      hi.aestronglyMeasurable
  have hflip : ∀ᵐ t ∂μ, 1-t ∈ Ioo (0:ℝ) 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact ⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩
  have hb : Integrable (fun t => (d.factorial:ℝ) * ‖u t‖) μ := hi.norm.const_mul _
  have hbound : ∀ k, ∀ᵐ t ∂μ, ‖bern k d (1-t) • u t‖ ≤ (d.factorial:ℝ) * ‖u t‖ := by
    intro k
    filter_upwards [hflip] with t ht
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (bern_nonneg k d ht)]
    exact mul_le_mul_of_nonneg_right (bern_bound k d ht) (norm_nonneg _)
  have hlim : ∀ᵐ t ∂μ, Tendsto (fun k => bern k d (1-t) • u t) atTop (𝓝 (0:ℂ)) := by
    filter_upwards [hflip] with t ht
    simpa only [zero_smul] using (bern_tends d ht).smul_const (u t)
  have ht := tendsto_integral_of_dominated_convergence (μ := μ) (f := fun _ => (0:ℂ))
    _ hm hb hbound hlim
  rw [integral_zero] at ht
  exact ht

theorem Radial.smooth {A : ℤ → ℤ → ℂ} (h : Radial A) {n x : ℤ} (hx : 0 < 2*x+n) :
    Tendsto (fun k : ℕ => A n (x+k) - A n (x+(k+1:ℕ))) atTop (𝓝 0) := by
  obtain ⟨u,hu,he⟩ := h n x hx
  have h0 : Tendsto (moment u) atTop (𝓝 0) := by
    unfold moment
    simpa only [bern,Nat.descFactorial_zero,Nat.cast_one,pow_zero,one_mul,
      sub_sub_cancel,Nat.sub_zero] using reflected_limit hu 0
  have h1 : Tendsto (fun k : ℕ =>
      ((k:ℂ)+1) * (moment u k - moment u (k+1))) atTop (𝓝 0) := by
    have hp := (tendsto_add_atTop_iff_nat 1).mpr (reflected_limit hu 1)
    apply hp.congr
    intro k
    rw [← show diff (moment u) 1 k = moment u k - moment u (k+1) by simp [diff],
      momentDiff hu]
    simp only [bern,Nat.descFactorial_succ,Nat.descFactorial_zero,mul_one,
      Nat.sub_zero,Nat.add_sub_cancel,pow_one,sub_sub_cancel]
    simp_rw [show ∀ t : ℝ, (1-t) * t^k = t^k * (1-t) from fun t => mul_comm _ _]
    simp only [mul_smul,Complex.real_smul,Nat.cast_add,Nat.cast_one]
    rw [integral_const_mul,Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_one]
  have hs := ((tendsto_add_atTop_iff_nat 1).mpr h0)
  have ht := (h1.add ((h0.sub hs).const_mul ((↑(x+n):ℂ)-1))).sub hs
  simp only [sub_zero,mul_zero,add_zero] at ht
  apply ht.congr
  intro k
  rw [he,he,Nat.cast_add,Nat.cast_one]
  ring

/-- An input or output index below 1 is missing from the matrix. -/
def part (A : ℤ → ℤ → ℂ) (q x : ℤ) (j : ℕ) : ℂ :=
  (if (j:ℤ) < x then ((↑(x-j):ℂ)/↑(x+1)) * A (q+j) (x-j) else 0) -
    ((↑(x+q):ℂ) / ↑(x+q+j+1)) * A (q+j) x

/-- Shift q of the actual commutator in the unnormalized monomial basis. -/
def MatrixEquation (m N : ℤ) (b : ℕ → ℂ) (A : ℤ → ℤ → ℂ) : Prop :=
  ∀ q x : ℤ, 1 ≤ x → 1 ≤ x+q →
    (if 0 < x+(q-m) then A (q-m) x else 0) - A (q-m) (x+m) =
      ∑ j ∈ range (N-q+1).toNat, b j * part A q x j

private theorem periodicConstant (f : ℕ → ℂ) (m : ℕ) (hm : 0 < m)
    (hs : Tendsto (fun k => f k - f (k+1)) atTop (𝓝 0))
    (hp : ∀ i, f i = f (i+m)) :
    ∀ i, f i = f 0 := by
  have hpm : ∀ k i : ℕ, f (i + k*m) = f i := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro i
      rw [Nat.succ_mul,← Nat.add_assoc,← hp,ih]
  have hadj : ∀ i, f i = f (i+1) := by
    intro i
    have hh : Tendsto (fun k : ℕ => i+k*m) atTop atTop := by
      apply tendsto_atTop_mono _ tendsto_id
      intro k
      exact le_trans (Nat.le_mul_of_pos_right k hm) (Nat.le_add_left _ _)
    have hlim : Tendsto (fun _ : ℕ => f i - f (i+1)) atTop (𝓝 0) := by
      apply (hs.comp hh).congr
      intro k
      change f (i+k*m) - f (i+k*m+1) = _
      rw [show i+k*m+1 = i+1+k*m by omega,hpm,hpm]
    exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hlim)
  intro i
  induction i with
  | zero => rfl
  | succ i ih => exact (hadj i).symm.trans ih

/-- Every unforced high diagonal is constant on every valid input, including
the zero boundary for a negative shift. -/
theorem unforced {m N : ℤ} {b : ℕ → ℂ} {A : ℤ → ℤ → ℂ} (hm : 0 < m)
    (hr : Radial A) (he : MatrixEquation m N b A) {n : ℤ} (hn : N < n+m)
    {a : ℤ} (ha : 1 ≤ a) (han : 0 ≤ a+n) :
    ∀ x ≥ a, A n x = A n a := by
  have hp : ∀ k : ℕ, A n (a+k) = A n (a+↑(k+m.toNat)) := by
    intro k
    have hq := he (n+m) (a+k) (by omega) (by omega)
    rw [show (N-(n+m)+1).toNat = 0 by omega, range_zero, sum_empty,add_sub_cancel_right] at hq
    have hc : (if 0 < a+↑k+n then A n (a+k) else 0) = A n (a+k) := by
      split
      · rfl
      · exact (hr.boundary (by omega) (by omega)).symm
    rw [hc] at hq
    rw [show a+↑(k+m.toNat) = a+↑k+m by omega]
    exact sub_eq_zero.mp hq
  have hv := periodicConstant (fun k : ℕ => A n (a+k)) m.toNat (by omega)
    (hr.smooth (x := a) (n := n) (by omega)) hp
  intro x hx
  have h' := hv (x-a).toNat
  rwa [show a+↑(x-a).toNat = x by omega, Nat.cast_zero,add_zero] at h'

theorem RationalMoment.add {f g : ℕ → ℂ} (hf : RationalMoment f)
    (hg : RationalMoment g) : RationalMoment (fun i => f i + g i) := by
  simpa only [neg_one_mul,sub_neg_eq_add] using hf.sub (hg.scale (-1))

private theorem weight {f : ℕ → ℂ} (hf : RationalMoment f) (a c : ℤ) (hc : 0 < c) :
    RationalMoment (fun i : ℕ => ((↑(a+i):ℂ) / ↑(c+i)) * f i) := by
  have hn : ∀ i : ℕ, (i:ℂ) + ↑c ≠ 0 := by
    intro i
    exact_mod_cast (show (i:ℤ)+c ≠ 0 by omega)
  convert (hf.linear a).divLinear c hn using 1
  funext i
  push_cast
  rw [add_comm (i:ℂ) (c:ℂ),add_comm (i:ℂ) (a:ℂ)]
  ring

private theorem reduceSum {j : ℕ} (hj : 2 ≤ j) (F : ℕ → ℂ)
    (hz : ∀ i, 2 ≤ i → i < j → F i = 0) :
    ∑ i ∈ range (j+1), F i = F 0 + F 1 + F j := by
  have hsum : ∑ i ∈ range j, F i = ∑ i ∈ range 2, F i := by
    symm
    apply sum_subset (range_mono hj)
    intro i hi hi'
    exact hz i (le_of_not_gt (mt mem_range.mpr hi')) (mem_range.mp hi)
  rw [sum_range_succ,hsum,sum_range_succ,sum_range_succ,range_zero,sum_empty,zero_add]

private def raw (A : ℤ → ℤ → ℂ) (q x : ℤ) (j : ℕ) :=
  ((↑(x-j):ℂ)/↑(x+1)) * A (q+j) (x-j) -
    ((↑(x+q):ℂ)/↑(x+q+j+1)) * A (q+j) x

private theorem rawRegular {A : ℤ → ℤ → ℂ} (h : Radial A)
    {x q : ℤ} (hx : 1 ≤ x) (hq : 3 ≤ x+q) {j : ℕ} (hj : j ≤ 1) :
    RationalMoment (fun k : ℕ => raw A q (x+k) j) := by
  have h1 := weight (h.regular (n := q+j) (x := x-j) (by omega)).rational
    (x-j) (x+1) (by omega)
  have h2 := weight (h.regular (n := q+j) (x := x) (by omega)).rational
    (x+q) (x+q+j+1) (by omega)
  convert h1.sub h2 using 1
  funext k
  unfold raw
  rw [show x+↑k-↑j = x-↑j+↑k by omega, show x+↑k+1 = x+1+↑k by omega,
      show x+↑k+q+↑j+1 = x+q+↑j+1+↑k by omega, show x+↑k+q = x+q+↑k by omega]

private theorem rawCut {A : ℤ → ℤ → ℂ} {x q : ℤ} (hx : 1 ≤ x) {j : ℕ} (hj : j ≤ 1) :
    part A q x j = raw A q x j := by
  unfold part raw
  split
  · rfl
  · rw [show x-↑j = 0 by omega, Int.cast_zero, zero_div, zero_mul]

private def leading (N q x : ℤ) (j : ℕ) (C : ℂ) :=
  ((↑(x-j):ℂ)/↑(x+1)) * C - ((↑(x+q):ℂ)/↑(x+N+1)) * C

private theorem leadingRegular {N x q : ℤ} (hN : 0 < N) (hx : 1 ≤ x)
    (j : ℕ) (C : ℂ) :
    RationalMoment (fun k : ℕ => leading N q (x+k) j C) := by
  have hr := (Regular.constant C).rational
  have h1 := weight hr (x-j) (x+1) (by omega)
  have h2 := weight hr (x+q) (x+N+1) (by omega)
  convert h1.sub h2 using 1
  funext k
  unfold leading
  rw [show x+↑k-↑j = x-↑j+↑k by omega, show x+↑k+1 = x+1+↑k by omega,
    show x+↑k+q = x+q+↑k by omega, show x+↑k+N+1 = x+N+1+↑k by omega]

private theorem matrixOn {m N : ℤ} {b : ℕ → ℂ} {A : ℤ → ℤ → ℂ}
    (hm : 0 < m) (hr : Radial A) (he : MatrixEquation m N b A)
    {q x : ℤ} (hx : 1 ≤ x) (hq : m ≤ x+q) :
    A (q-m) x - A (q-m) (x+m) =
      ∑ j ∈ range (N-q+1).toNat, b j * part A q x j := by
  have hh := he q x hx (by omega)
  split at hh
  · exact hh
  · rw [hr.boundary (n := q-m) (x := x) (by omega) (by omega)]
    exact hh

/-- The first radial equation, after multiplication by both denominators,
continues to x = -1 as soon as N-m is at least three. -/
theorem upper_bound {m N : ℤ} {b : ℕ → ℂ} {A : ℤ → ℤ → ℂ}
    (hm : 0 < m) (hr : Radial A) (he : MatrixEquation m N b A)
    (hb : b 0 ≠ 0) (hC : A N 1 ≠ 0) : N ≤ m+2 := by
  by_contra! hn
  have hc := unforced hm hr he (n := N) (by omega) (a := 1) le_rfl (by omega)
  have h1 := hr.regular (n := N-m) (x := -1) (by omega)
  have h2 := hr.regular (n := N-m) (x := -1+m) (by omega)
  have hreg := ((h1.sub h2).linear 0).linear (↑N)
  have hcon := Regular.constant (-((N:ℂ) * b 0 * A N 1))
  have hall := hreg.rational.equal hcon.rational (a := 2) (by
    intro i hi
    have hq := matrixOn hm hr he (q := N) (x := -1+i) (by omega) (by omega)
    have hj : 0 < (-1:ℤ)+i := by omega
    simp only [sub_self,zero_add,Int.toNat_one,Finset.sum_range_one,part,Nat.cast_zero,
      if_pos hj,add_zero,sub_zero,hc _ hj] at hq
    rw [show (-1:ℤ)+m+i = -1+i+m by omega,hq]
    have hi0 : ((-1+(i:ℤ)+1 : ℤ):ℂ) ≠ 0 := by exact_mod_cast (show -1+(i:ℤ)+1 ≠ 0 by omega)
    have hiN : ((-1+(i:ℤ)+N+1 : ℤ):ℂ) ≠ 0 := by
      exact_mod_cast (show -1+(i:ℤ)+N+1 ≠ 0 by omega)
    field_simp
    push_cast
    ring)
  have hn0 : (N:ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hz := hall 0
  simp only [Nat.cast_zero,add_zero,zero_mul,mul_zero,zero_eq_neg] at hz
  exact mul_ne_zero (mul_ne_zero hn0 hb) hC hz

/-- The Taylor series is forced to have degree at most one whenever the
highest shift is strictly above m. The proof compares the actual missing
entry with the uniquely continued equation at x=max(1,m-q). -/
theorem upper_forces_linear {m N : ℤ} {b : ℕ → ℂ} {A : ℤ → ℤ → ℂ}
    (hm : 3 ≤ m) (hn : m < N) (hr : Radial A) (he : MatrixEquation m N b A)
    (hC : A N 1 ≠ 0) : ∀ j : ℕ, 2 ≤ j → b j = 0 := by
  have hm0 : 0 < m := by omega
  have hc := unforced hm0 hr he (n := N) (by omega) (a := 1) le_rfl (by omega)
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    let q := N-(j:ℤ)
    let x := max 1 (m-q)
    have hjq : q+↑j = N := by unfold q; omega
    have hx : 1 ≤ x := le_max_left _ _
    have hxq : m ≤ x+q := by unfold x; omega
    have hxj : x < j := by unfold x q; omega
    have hrec : ∀ y : ℤ, x ≤ y → A (q-m) y - A (q-m) (y+m) =
        b 0 * raw A q y 0 + b 1 * raw A q y 1 + b j * part A q y j := by
      intro y hy
      have hy' := hx.trans hy
      have hq := matrixOn hm0 hr he (q := q) (x := y) hy' (by omega)
      rw [show (N-q+1).toNat = j+1 by omega,
        reduceSum hj _ (fun i hi hij => by rw [ih i hij hi,zero_mul]),
        rawCut hy' (show (0:ℕ) ≤ 1 by omega),rawCut hy' le_rfl] at hq
      exact hq
    have hleft := ((hr.regular (n := q-m) (x := x) (by omega)).sub
      (hr.regular (n := q-m) (x := x+m) (by omega))).rational
    have hright := (((rawRegular hr hx (q := q) (by omega) (j := 0)
      (by omega)).scale (b 0)).add
      ((rawRegular hr hx (q := q) (by omega) (j := 1) le_rfl).scale (b 1))).add
      ((leadingRegular (q := q) (N := N) (by omega) hx j (A N 1)).scale (b j))
    have hext := hleft.equal hright (a := j) (by
      intro i hi
      rw [show x+m+(i:ℤ) = x+i+m by omega, hrec _ (by omega)]
      unfold part leading
      rw [if_pos (show (j:ℤ) < x+i by omega),hjq,
        show x+↑i+q+↑j = x+↑i+N by omega,hc _ (by omega),hc (x+↑i) (by omega)])
    have hzero := hext 0
    simp only [Nat.cast_zero,add_zero] at hzero
    rw [hrec x le_rfl] at hzero
    have hcol := add_left_cancel hzero
    unfold part leading at hcol
    rw [if_neg (not_lt.mpr hxj.le),hjq,show x+q+↑j = x+N by omega,hc _ hx] at hcol
    by_contra hbj
    have hpart := mul_left_cancel₀ hbj hcol
    have hx1 : ((x+1:ℤ):ℂ) ≠ 0 := by exact_mod_cast (show x+1 ≠ 0 by omega)
    have hx2 : ((x-↑j:ℤ):ℂ) ≠ 0 := by exact_mod_cast (show x-↑j ≠ 0 by omega)
    exact mul_ne_zero (div_ne_zero hx2 hx1) hC (sub_left_inj.mp hpart).symm


end Bouhali.Mellin
end

/-! ## Obstructions -/

/-!
Scalar lemmas for the boundary and moment arguments in the accompanying paper.
The matrix-to-scalar passage is distinct from these lemmas.
-/

noncomputable section
namespace Bouhali
open Finset MeasureTheory
open scoped BigOperators

/-- A strict positive average over the whole row cannot realize a nonconstant
maximum. The point at index zero is allowed to have no row equation. -/
theorem positive_average_rigidity (m : ℕ) (hm : 0 < m) (V : ℕ → ℂ)
    (h : ∀ i < m, V i ≠ V 0 → ∃ p : ℕ → ℝ,
      (∀ j < m, 0 < p j) ∧ (∑ j ∈ range m, p j) = 1 ∧
      V i = ∑ j ∈ range m, p j • V j) :
    ∀ i < m, V i = V 0 := by
  obtain ⟨a, ha, hmax⟩ := (range m).exists_max_image (fun i => ‖V i - V 0‖)
    ⟨0, mem_range.mpr hm⟩
  have he : V a = V 0 := by
    by_contra hn
    obtain ⟨p, hp, hsum, hrow⟩ := h a (mem_range.mp ha) hn
    have eqn : V a - V 0 = ∑ j ∈ range m, p j • (V j - V 0) := by
      simp only [smul_sub, sum_sub_distrib, ← sum_smul, hsum, one_smul, ← hrow]
    have strict : ‖V a - V 0‖ < ‖V a - V 0‖ := by
      calc
        ‖V a - V 0‖ = ‖∑ j ∈ range m, p j • (V j - V 0)‖ := congrArg norm eqn
        _ ≤ ∑ j ∈ range m, ‖p j • (V j - V 0)‖ := norm_sum_le _ _
        _ < ∑ j ∈ range m, p j * ‖V a - V 0‖ := by
          apply sum_lt_sum
          · intro j hj
            have hjp := hp j (mem_range.mp hj)
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hjp]
            exact mul_le_mul_of_nonneg_left (hmax j hj) hjp.le
          · refine ⟨0, mem_range.mpr hm, ?_⟩
            rw [sub_self, smul_zero, norm_zero]
            exact mul_pos (hp 0 hm) (norm_pos_iff.mpr (sub_ne_zero.mpr hn))
        _ = ‖V a - V 0‖ := by rw [← sum_mul, hsum, one_mul]
    exact lt_irrefl _ strict
  intro i hi
  have hi' := hmax i (mem_range.mpr hi)
  rw [he, sub_self, norm_zero] at hi'
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hi')

def rowSum (b C : ℕ → ℂ) (q r : ℕ) : ℂ :=
  ∑ j ∈ range (r + 1 - q), ((j : ℂ) + 1) * b j * C (q + j)

/-- The rowSum equations obtained by taking adjacent differences along
each residue class. This is equation (6) in the paper. -/
def PrefixRows (m : ℕ) (b C : ℕ → ℂ) : Prop :=
  ∀ q : ℕ, q + 2 ≤ m → ∀ x : ℕ, 1 ≤ x → q + x < m →
    ∃ p : ℕ → ℝ, (∀ r < m, 0 < p r) ∧ (∑ r ∈ range m, p r) = 1 ∧
      rowSum b C q (q+x) = ∑ r ∈ range m, p r • rowSum b C q r

private theorem prefix_zero (b C : ℕ → ℂ) {q r : ℕ} (hr : r < q) :
    rowSum b C q r = 0 := by
  simp [rowSum, Nat.sub_eq_zero_of_le hr]

private theorem prefix_at (b C : ℕ → ℂ) (q : ℕ) :
    rowSum b C q q = b 0 * C q := by
  simp [rowSum]

private theorem prefix_succ (b C : ℕ → ℂ) (q j : ℕ) :
    rowSum b C q (q+(j+1)) = rowSum b C q (q+j) +
      (((j : ℂ) + 1) + 1) * b (j+1) * C (q+(j+1)) := by
  simp only [rowSum, show q+(j+1)+1-q = (j+1)+1 by omega,
    show q+j+1-q = j+1 by omega, sum_range_succ, Nat.cast_add, Nat.cast_one]

private theorem prefix_flat {m : ℕ} (hm : 3 ≤ m) {b C : ℕ → ℂ}
    (h : PrefixRows m b C) {q : ℕ} (hq : q+2 ≤ m)
    (hprev : q = 0 ∨ b 1 * C q = 0) :
    ∀ r < m, rowSum b C q r = rowSum b C q 0 := by
  apply positive_average_rigidity m (by omega)
  intro i hi hne
  by_cases hqi : q < i
  · have hrow := h q hq (i-q) (by omega) (by omega)
    rw [Nat.add_sub_of_le hqi.le] at hrow
    exact hrow
  have hqpos : 0 < q := by
    by_contra! hn
    have : i = 0 := by omega
    exact hne (by rw [this])
  have hiq : i = q := by
    by_contra hn
    exact hne ((prefix_zero b C (show i < q by omega)).trans
      (prefix_zero b C hqpos).symm)
  subst i
  have hbc := hprev.resolve_left hqpos.ne'
  rcases mul_eq_zero.mp hbc with hb | hc
  · have he : rowSum b C q (q+1) = rowSum b C q q := by
      simpa [hb] using prefix_succ b C q 0
    have hrow := h q hq 1 (by omega) (by omega)
    rw [he] at hrow
    exact hrow
  · exact (hne (by rw [prefix_at, hc, mul_zero, prefix_zero b C hqpos])).elim

private theorem prefix_products {m : ℕ} (hm : 3 ≤ m) {b C : ℕ → ℂ}
    (h : PrefixRows m b C) :
    ∀ q : ℕ, q+2 ≤ m → ∀ j : ℕ, 0 < j → q+j < m → b j * C (q+j) = 0 := by
  intro q
  induction q with
  | zero =>
    intro hq j hj hjm
    have hf := prefix_flat hm h hq (.inl rfl)
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    have he := prefix_succ b C 0 k
    rw [hf _ hjm, hf (0+k) (by omega)] at he
    have hz := (add_eq_left.mp he.symm)
    rw [mul_assoc] at hz
    exact (mul_eq_zero.mp hz).resolve_left (by
      exact_mod_cast (show k + 1 + 1 ≠ 0 by omega))
  | succ q ih =>
    intro hq j hj hjm
    have hprev : b 1 * C (q+1) = 0 := ih (by omega) 1 (by omega) (by omega)
    have hf := prefix_flat hm h hq (.inr hprev)
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    have he := prefix_succ b C (q+1) k
    rw [hf _ hjm, hf (q+1+k) (by omega)] at he
    have hz := (add_eq_left.mp he.symm)
    rw [mul_assoc] at hz
    exact (mul_eq_zero.mp hz).resolve_left (by
      exact_mod_cast (show k + 1 + 1 ≠ 0 by omega))

/-- Uniform elimination below the leading shift, including the constraints
on all Taylor coefficients up to index m−1 when C at that index is nonzero. -/
theorem below_degree {m : ℕ} (hm : 3 ≤ m) {b C : ℕ → ℂ}
    (hb : b 0 ≠ 0) (h : PrefixRows m b C) :
    (∀ q : ℕ, 0 < q → q+2 ≤ m → C q = 0) ∧
    (C (m-1) ≠ 0 → ∀ j : ℕ, 0 < j → j < m → b j = 0) := by
  have hp := prefix_products hm h
  constructor
  · intro q hq hqm
    have prev := hp (q-1) (by omega) 1 (by omega) (by omega)
    rw [show q-1+1 = q by omega] at prev
    have hf := prefix_flat hm h hqm (.inr prev) q (by omega)
    rw [prefix_at, prefix_zero b C hq] at hf
    exact (mul_eq_zero.mp hf).resolve_left hb
  · intro hc j hj hjm
    have hz := hp (m-1-j) (by omega) j hj (by omega)
    rw [show m-1-j+j = m-1 by omega] at hz
    exact (mul_eq_zero.mp hz).resolve_right hc

open Set

/-- A real moment, with integrability explicit to rule out default integrals. -/
def NullMoment (f : ℝ → ℝ) : Prop :=
  IntervalIntegrable f volume 0 1 ∧ (∫ t in (0:ℝ)..1, f t) = 0

private def prim (f : ℝ → ℝ) (x : ℝ) := ∫ t in (0:ℝ)..x, f t

private theorem primFacts {f : ℝ → ℝ} (h : NullMoment f)
    (hf : ContinuousOn f (Ioo 0 1)) :
    ContinuousOn (prim f) (Icc 0 1) ∧ prim f 0 = 0 ∧ prim f 1 = 0 ∧
    ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt (prim f) (f x) x := by
  refine ⟨?_, by simp [prim], h.2, ?_⟩
  · have hc := intervalIntegral.continuousOn_primitive_interval' h.1
      (left_mem_uIcc (a := (0:ℝ)) (b := 1))
    rwa [Set.uIcc_of_le zero_le_one] at hc
  · intro x hx
    have hsub : uIcc 0 x ⊆ uIcc (0:ℝ) 1 := by
      rw [Set.uIcc_of_le hx.1.le, Set.uIcc_of_le zero_le_one]
      exact Icc_subset_Icc le_rfl hx.2.le
    exact intervalIntegral.integral_hasDerivAt_right (h.1.mono_set hsub)
      (hf.stronglyMeasurableAtFilter isOpen_Ioo x hx)
      (hf.continuousAt (isOpen_Ioo.mem_nhds hx))

private theorem rolleSub {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hd : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt f (g x) x)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hfa : f a = 0) (hfb : f b = 0) :
    ∃ x ∈ Ioo a b, g x = 0 :=
  exists_hasDerivAt_eq_zero hab (hf.mono (Icc_subset_Icc ha hb))
    (hfa.trans hfb.symm) (fun x hx => hd x (Ioo_subset_Ioo ha hb hx))

private def prim2 (f : ℝ → ℝ) (x : ℝ) :=
  x * prim f x - prim (fun t => t * f t) x

private theorem prim2Facts {f : ℝ → ℝ} (hf : ContinuousOn f (Ioo 0 1))
    (h0 : NullMoment f) (h1 : NullMoment (fun t => t * f t)) :
    ContinuousOn (prim2 f) (Icc 0 1) ∧ prim2 f 0 = 0 ∧ prim2 f 1 = 0 ∧
    ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt (prim2 f) (prim f x) x := by
  obtain ⟨c0,a0,b0,d0⟩ := primFacts h0 hf
  obtain ⟨c1,a1,b1,d1⟩ := primFacts h1 (continuousOn_id.mul hf)
  refine ⟨(continuousOn_id.mul c0).sub c1, by simp [prim2,a1],
    by simp [prim2,b0,b1], ?_⟩
  intro x hx
  have hd := ((hasDerivAt_id' x).fun_mul (d0 x hx)).sub (d1 x hx)
  simp only [one_mul, add_sub_cancel_right] at hd
  exact hd

/-- A continuous density on the open interval with two vanishing moments
has two distinct interior zeros. No endpoint smoothness is required. -/
theorem two_moment_zeros {f : ℝ → ℝ} (hf : ContinuousOn f (Ioo 0 1))
    (h0 : NullMoment f) (h1 : NullMoment (fun t => t * f t)) :
    ∃ x y : ℝ, 0 < x ∧ x < y ∧ y < 1 ∧ f x = 0 ∧ f y = 0 := by
  obtain ⟨c0,a0,b0,d0⟩ := primFacts h0 hf
  obtain ⟨c1,a1,b1,d1⟩ := prim2Facts hf h0 h1
  obtain ⟨t,ht,ht0⟩ := rolleSub c1 d1 le_rfl zero_lt_one le_rfl a1 b1
  obtain ⟨x,hx,hx0⟩ := rolleSub c0 d0 le_rfl ht.1 ht.2.le a0 ht0
  obtain ⟨y,hy,hy0⟩ := rolleSub c0 d0 ht.1.le ht.2 le_rfl ht0 b0
  exact ⟨x,y,hx.1,hx.2.trans hy.1,hy.2,hx0,hy0⟩

/-- Three vanishing moments force three distinct zeros. The proof uses
a quadratic combination of three primitives and only interior derivatives. -/
theorem three_moment_zeros {f : ℝ → ℝ} (hf : ContinuousOn f (Ioo 0 1))
    (h0 : NullMoment f) (h1 : NullMoment (fun t => t * f t))
    (h2 : NullMoment (fun t => t * (t * f t))) :
    ∃ x y z : ℝ, 0 < x ∧ x < y ∧ y < z ∧ z < 1 ∧ f x = 0 ∧ f y = 0 ∧ f z = 0 := by
  obtain ⟨c0,a0,b0,d0⟩ := primFacts h0 hf
  obtain ⟨c1,a1,b1,d1⟩ := prim2Facts hf h0 h1
  obtain ⟨c2,a2,b2,d2⟩ := prim2Facts (f := fun t => t * f t)
      (continuousOn_id.mul hf) h1 h2
  let F : ℝ → ℝ := fun x => x * prim2 f x - prim2 (fun t => t * f t) x
  have cF : ContinuousOn F (Icc 0 1) := (continuousOn_id.mul c1).sub c2
  have dF : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt F (2 * prim2 f x) x := by
    intro x hx
    have hd := ((hasDerivAt_id' x).fun_mul (d1 x hx)).sub (d2 x hx)
    have he : 1 * prim2 f x + x * prim f x - prim (fun t => t * f t) x = 2 * prim2 f x := by
      unfold prim2
      ring
    rw [he] at hd
    exact hd
  have aF : F 0 = 0 := by simp [F,a2]
  have bF : F 1 = 0 := by simp [F,b1,b2]
  obtain ⟨t,ht,ht0⟩ := rolleSub cF (g := fun t => 2 * prim2 f t) dF
    le_rfl zero_lt_one le_rfl aF bF
  have ht' : prim2 f t = 0 := (mul_eq_zero.mp ht0).resolve_left (by norm_num)
  obtain ⟨a,ha,ha0⟩ := rolleSub c1 d1 le_rfl ht.1 ht.2.le a1 ht'
  obtain ⟨b,hb,hb0⟩ := rolleSub c1 d1 ht.1.le ht.2 le_rfl ht' b1
  obtain ⟨x,hx,hx0⟩ := rolleSub c0 d0 le_rfl ha.1 (ha.2.trans ht.2).le a0 ha0
  obtain ⟨y,hy,hy0⟩ := rolleSub c0 d0 ha.1.le (ha.2.trans hb.1) hb.2.le ha0 hb0
  obtain ⟨z,hz,hz0⟩ := rolleSub c0 d0 (ht.1.trans hb.1).le hb.2 le_rfl hb0 b0
  exact ⟨x,y,z,hx.1,hx.2.trans hy.1,hy.2.trans hz.1,hz.2,hx0,hy0,hz0⟩

/-- The portion of the constant-symbol density involving the Volterra integral.
For the notation in the paper the input to this operator is v(y)/y. -/
def volterra (d : ℕ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  (∫ y in x..1, y^d * u y) - x^d * ∫ y in x..1, u y

private theorem tailDeriv {u : ℝ → ℝ} (hu : ContinuousOn u (Ioc 0 1))
    {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun t => ∫ y in t..1, u y) (-u x) x := by
  have hc : ContinuousOn u (Ioo 0 1) := hu.mono Ioo_subset_Ioc_self
  exact intervalIntegral.integral_hasDerivAt_left
    ((hu.mono (Set.Icc_subset_Ioc hx.1 le_rfl)).intervalIntegrable_of_Icc hx.2.le)
    (hc.stronglyMeasurableAtFilter isOpen_Ioo x hx)
    (hc.continuousAt (isOpen_Ioo.mem_nhds hx))

theorem tailCont {u : ℝ → ℝ} (hu : ContinuousOn u (Ioc 0 1))
    {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    ContinuousOn (fun t => ∫ y in t..1, u y) (Icc a 1) := by
  have hi : IntegrableOn u (uIcc a 1) volume := by
    rw [Set.uIcc_of_le ha']
    exact (hu.mono (Set.Icc_subset_Ioc ha le_rfl)).integrableOn_Icc
  simpa only [Set.uIcc_of_le ha'] using
    (intervalIntegral.continuousOn_primitive_interval_left hi)

private theorem volterraDeriv (d : ℕ) {u : ℝ → ℝ} (hu : ContinuousOn u (Ioc 0 1))
    {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (volterra d u) (-(d * x^(d-1)) * ∫ y in x..1, u y) x := by
  have hv : ContinuousOn (fun y => y^d * u y) (Ioc (0:ℝ) 1) :=
    (continuousOn_id.pow d).mul hu
  have hd := (tailDeriv hv hx).sub ((hasDerivAt_pow d x).fun_mul (tailDeriv hu hx))
  have he : -(x^d * u x) - ((d:ℝ) * x^(d-1) * (∫ y in x..1, u y) +
      x^d * -u x) = -(d * x^(d-1)) * ∫ y in x..1, u y := by ring
  rw [he] at hd
  exact hd

/-- Strict decrease of the first convolution ratio, with no assumptions
at zero. In the paper u(t) is R_N(t)/t^(s+1). -/
theorem convolution_ratio_decreases {s : ℕ} (hs : 0 < s) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Ioc 0 1)) (hp : ∀ t ∈ Ioo (0:ℝ) 1, 0 < u t) :
    StrictAntiOn (fun t => volterra s u t / (1 - t^s)) (Ioo (0:ℝ) 1) := by
  have hpow : ∀ t ∈ Ioo (0:ℝ) 1, 0 < 1-t^s := fun t ht =>
    sub_pos.mpr (pow_lt_one₀ ht.1.le ht.2 hs.ne')
  have hd := fun (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) =>
    (volterraDeriv s hu ht).fun_div ((hasDerivAt_pow s t).const_sub 1)
      (hpow t ht).ne'
  apply strictAntiOn_of_deriv_neg (convex_Ioo 0 1)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
  intro t ht'
  have ht : t ∈ Ioo (0:ℝ) 1 := interior_subset ht'
  have hv : ContinuousOn (fun y => y^s * u y) (Ioc (0:ℝ) 1) :=
    (continuousOn_id.pow s).mul hu
  have hi : IntervalIntegrable u volume t 1 :=
    (hu.mono (Set.Icc_subset_Ioc ht.1 le_rfl)).intervalIntegrable_of_Icc ht.2.le
  have hj : IntervalIntegrable (fun y => y^s * u y) volume t 1 :=
    (hv.mono (Set.Icc_subset_Ioc ht.1 le_rfl)).intervalIntegrable_of_Icc ht.2.le
  have hdif : 0 < ∫ y in t..1, u y - y^s * u y := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on (hi.sub hj) _ ht.2
    intro y hy
    have hy' : y ∈ Ioo (0:ℝ) 1 := ⟨ht.1.trans hy.1,hy.2⟩
    exact sub_pos.mpr (mul_lt_of_lt_one_left (hp y hy') (sub_pos.mp (hpow y hy')))
  rw [intervalIntegral.integral_sub hi hj] at hdif
  rw [(hd t ht).deriv]
  apply div_neg_of_neg_of_pos _ (sq_pos_of_pos (hpow t ht))
  have ht0 := ht.1
  have hs' : 0 < (s:ℝ) * t^(s-1) := by positivity
  unfold volterra
  nlinarith only [mul_pos hs' hdif]

private theorem interiorRolle {F G : ℝ → ℝ}
    (hd : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt F (G x) x)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hfa : F a = 0) (hfb : F b = 0) :
    ∃ x ∈ Ioo a b, G x = 0 := by
  have hc : ContinuousOn F (Ioo 0 1) := fun x hx =>
    (hd x hx).continuousAt.continuousWithinAt
  exact exists_hasDerivAt_eq_zero hab (hc.mono (Set.Icc_subset_Ioo ha hb))
    (hfa.trans hfb.symm) (fun x hx => hd x (Set.Ioo_subset_Ioo ha.le hb.le hx))

/-- The last density in the constant-g calculation. -/
def lastDensity (d : ℕ) (b : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  b * (1 - x^d) + volterra d u x

private theorem lastRolle {d : ℕ} (hd : 0 < d) {b : ℝ} {u : ℝ → ℝ}
    (hu : ContinuousOn u (Ioc 0 1))
    {a c : ℝ} (ha : 0 < a) (hac : a < c) (hc : c ≤ 1)
    (hza : lastDensity d b u a = 0) (hzc : lastDensity d b u c = 0) :
    ∃ x ∈ Ioo a c, b + (∫ y in x..1, u y) = 0 := by
  have hv : ContinuousOn (fun y => y^d * u y) (Ioc (0:ℝ) 1) :=
    (continuousOn_id.pow d).mul hu
  have hcZ : ContinuousOn (lastDensity d b u) (Icc a 1) :=
    (continuousOn_const.mul (continuousOn_const.sub (continuousOn_id.pow d))).add
      ((tailCont hv ha (hac.le.trans hc)).sub
        ((continuousOn_id.pow d).mul (tailCont hu ha (hac.le.trans hc))))
  have hdZ : ∀ x ∈ Ioo a c, HasDerivAt (lastDensity d b u)
      (-(d * x^(d-1)) * (b + ∫ y in x..1, u y)) x := by
    intro x hx
    have he := (((hasDerivAt_pow d x).const_sub 1).const_mul b).add
      (volterraDeriv d hu (x := x) ⟨ha.trans hx.1, hx.2.trans_le hc⟩)
    rw [show b * -((d:ℝ) * x^(d-1)) + -((d:ℝ) * x^(d-1)) * (∫ y in x..1, u y) =
      -((d:ℝ) * x^(d-1)) * (b + ∫ y in x..1, u y) by ring] at he
    exact he
  obtain ⟨x,hx,hx0⟩ := exists_hasDerivAt_eq_zero
    (f' := fun x => -((d:ℝ) * x^(d-1)) * (b + ∫ y in x..1, u y)) hac
    (hcZ.mono (Set.Icc_subset_Icc le_rfl hc)) (hza.trans hzc.symm) hdZ
  have hxpos := ha.trans hx.1
  exact ⟨x, hx, (mul_eq_zero.mp hx0).resolve_left (neg_ne_zero.mpr (by positivity))⟩

/-- No positive weighting of the final density has its first three moments
zero if the input to the Volterra operator has at most one zero. -/
theorem constant_density_obstruction {d : ℕ} (hd : 0 < d) (b : ℝ) {u w : ℝ → ℝ}
    (hu : ContinuousOn u (Ioc 0 1))
    (hone : ∀ x y : ℝ, 0 < x → x < y → y < 1 → u x = 0 → u y = 0 → False)
    (hw : ∀ t ∈ Ioo (0:ℝ) 1, 0 < w t)
    (hf : ContinuousOn (fun t => w t * lastDensity d b u t) (Ioo 0 1))
    (h0 : NullMoment (fun t => w t * lastDensity d b u t))
    (h1 : NullMoment (fun t => t * (w t * lastDensity d b u t)))
    (h2 : NullMoment (fun t => t * (t * (w t * lastDensity d b u t)))) : False := by
  obtain ⟨x,y,z,hx,hxy,hyz,hz,hx0,hy0,hz0⟩ := three_moment_zeros hf h0 h1 h2
  have hy := hx.trans hxy
  have hy' := hyz.trans hz
  have hz' := hy.trans hyz
  have hzx := (mul_eq_zero.mp hx0).resolve_left (hw x ⟨hx,hxy.trans hy'⟩).ne'
  have hzy := (mul_eq_zero.mp hy0).resolve_left (hw y ⟨hy,hy'⟩).ne'
  have hzz := (mul_eq_zero.mp hz0).resolve_left (hw z ⟨hz',hz⟩).ne'
  have hz1 : lastDensity d b u 1 = 0 := by simp [lastDensity,volterra]
  obtain ⟨r,hr,hr0⟩ := lastRolle hd hu hx hxy hy'.le hzx hzy
  obtain ⟨s,hs,hs0⟩ := lastRolle hd hu hy hyz hz.le hzy hzz
  obtain ⟨t,ht,ht0⟩ := lastRolle hd hu hz' hz le_rfl hzz hz1
  have hder : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt
      (fun a => b + ∫ y in a..1, u y) (-u x) x :=
    fun x h => (tailDeriv hu h).const_add b
  obtain ⟨v,hv,hv0⟩ := interiorRolle (G := fun t => -u t) hder
    (hx.trans hr.1) (hr.2.trans hs.1) (hs.2.trans hz) hr0 hs0
  obtain ⟨a,ha,ha0⟩ := interiorRolle (G := fun t => -u t) hder
    (hy.trans hs.1) (hs.2.trans ht.1) ht.2 hs0 ht0
  exact hone v a ((hx.trans hr.1).trans hv.1) (hv.2.trans ha.1)
    (ha.2.trans ht.2) (neg_eq_zero.mp hv0) (neg_eq_zero.mp ha0)

/-- Geometric sum and the extra term t^(m+1)/S_m(t) in the trace. -/
def geom (m : ℕ) (t : ℝ) := ∑ i ∈ range m, t^i
def extra (m : ℕ) (t : ℝ) := t^(m+1) / geom m t

private def gDer (m : ℕ) (t : ℝ) := ∑ i ∈ range m, (i:ℝ) * t^(i-1)
private def numerator (m : ℕ) (t : ℝ) :=
  ∑ i ∈ range m, ((m:ℝ)+1-i) * t^i

private theorem geomDeriv (m : ℕ) (t : ℝ) : HasDerivAt (geom m) (gDer m t) t :=
  HasDerivAt.fun_sum (u := range m) (A := fun i t => t^i)
    (A' := fun i => (i:ℝ)*t^(i-1)) (fun i _ => hasDerivAt_pow i t)

private theorem geomOne {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : 0 < t) :
    1 ≤ geom m t := by
  have he := single_le_sum (s := range m) (f := fun i => t^i)
    (fun i _ => (pow_pos ht i).le) (mem_range.mpr hm)
  simpa [geom] using he

private theorem geomBound (m : ℕ) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    (m:ℝ)*t^m ≤ geom m t := by
  have h : (∑ _i ∈ range m, t^m) ≤ geom m t :=
    sum_le_sum fun i hi => pow_le_pow_of_le_one ht.1.le ht.2.le (mem_range.mp hi).le
  simpa using h

private theorem geomDominates (m : ℕ) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    2*t*gDer m t ≤ ((m:ℝ)-1)*geom m t := by
  induction m with
  | zero => simp [geom,gDer]
  | succ m ih =>
    have he : t * ((m:ℝ) * t^(m-1)) = (m:ℝ) * t^m := by
      cases m with
      | zero => simp
      | succ k => rw [Nat.add_sub_cancel, pow_succ]; ring
    have heg : geom (m+1) t = geom m t + t^m := sum_range_succ _ _
    have hed : gDer (m+1) t = gDer m t + m * t^(m-1) := sum_range_succ _ _
    rw [heg, hed, Nat.cast_add, Nat.cast_one]
    nlinarith only [ih, he, geomBound m ht]

private theorem geomRatioDeriv {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    0 < deriv (fun x => x^m / (geom m x)^2) t ∧
      DifferentiableAt ℝ (fun x => x^m / (geom m x)^2) t := by
  have hg : 0 < geom m t := lt_of_lt_of_le zero_lt_one (geomOne hm ht.1)
  have hd := (hasDerivAt_pow m t).fun_div ((geomDeriv m t).fun_pow 2)
    (pow_ne_zero 2 hg.ne')
  refine ⟨?_,hd.differentiableAt⟩
  rw [hd.deriv]
  apply div_pos _ (by positivity)
  have hpos : 0 < m * geom m t - 2*t*gDer m t := by
    linarith only [geomDominates m ht,hg]
  have ht' := ht.1
  have hm' : 0 < t^(m-1) * geom m t * (m*geom m t - 2*t*gDer m t) := by positivity
  rw [← pow_sub_one_mul hm.ne' t]
  norm_num
  nlinarith only [hm']

private theorem numPositive {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : 0 < t) :
    0 < numerator m t := by
  apply sum_pos _ ⟨0,mem_range.mpr hm⟩
  intro i hi
  have hlt : (i:ℝ) < m := by exact_mod_cast mem_range.mp hi
  exact mul_pos (by linarith) (pow_pos ht i)

private theorem numMono (m : ℕ) : MonotoneOn (numerator m) (Ioo 0 1) := by
  intro x hx y _ hxy
  apply sum_le_sum
  intro i hi
  have hlt : (i:ℝ) < m := by exact_mod_cast mem_range.mp hi
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1.le hxy i) (by linarith)

private theorem numIdentity (m : ℕ) (t : ℝ) :
    numerator m t = ((m:ℝ)+1) * geom m t - t * gDer m t := by
  unfold numerator geom gDer
  rw [mul_sum,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  cases i with
  | zero => simp
  | succ i => rw [Nat.add_sub_cancel, pow_succ]; ring

def extraSlope (m : ℕ) (t : ℝ) := (t^m / geom m t ^ 2) * numerator m t

private theorem extraDeriv {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (extra m) (extraSlope m t) t := by
  have hg : 0 < geom m t := lt_of_lt_of_le zero_lt_one (geomOne hm ht.1)
  have hd := (hasDerivAt_pow (m+1) t).fun_div (geomDeriv m t) hg.ne'
  have he : ((↑(m+1) : ℝ) * t^(m+1-1) * geom m t - t^(m+1)*gDer m t) /
      geom m t ^ 2 = extraSlope m t := by
    rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
    unfold extraSlope
    rw [numIdentity]
    ring
  rw [he] at hd
  exact hd

private theorem slopePositive {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    0 < extraSlope m t := by
  have hg : 0 < geom m t := lt_of_lt_of_le zero_lt_one (geomOne hm ht.1)
  exact mul_pos (div_pos (pow_pos ht.1 m) (sq_pos_of_pos hg)) (numPositive hm ht.1)

private theorem slopeMono {m : ℕ} (hm : 0 < m) : MonotoneOn (extraSlope m) (Ioo 0 1) := by
  have hs : StrictMonoOn (fun x => x^m / (geom m x)^2) (Ioo (0:ℝ) 1) :=
    strictMonoOn_of_deriv_pos (convex_Ioo 0 1)
      (fun t ht => (geomRatioDeriv hm ht).2.continuousAt.continuousWithinAt)
      (fun t ht => (geomRatioDeriv hm (interior_subset ht)).1)
  intro x hx y hy hxy
  exact mul_le_mul (hs.monotoneOn hx hy hxy) (numMono m hx hy hxy)
    (numPositive hm hx.1).le (div_nonneg (pow_pos hy.1 m).le (sq_nonneg _))

/-- Strict monotonicity of (tp)'/(1+p'). The proof factors p' into two
positive increasing factors, avoiding second derivatives. -/
theorem trace_ratio_increases {m : ℕ} (hm : 0 < m) :
    StrictMonoOn (fun t => (extra m t + t * extraSlope m t)/(1 + extraSlope m t))
      (Ioo (0:ℝ) 1) := by
  have hp : StrictMonoOn (extra m) (Ioo 0 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo 0 1)
      (fun x hx => (extraDeriv hm hx).continuousAt.continuousWithinAt)
    intro x hx
    rw [(extraDeriv hm (interior_subset hx)).deriv]
    exact slopePositive hm (interior_subset hx)
  intro x hx y hy hxy
  have hsx := slopePositive hm hx
  have hsy := slopePositive hm hy
  have hsm := slopeMono hm hx hy hxy.le
  have hex : extra m x < x := by
    have hg := geomOne hm hx.1
    unfold extra
    rw [div_lt_iff₀ (by linarith : 0 < geom m x), pow_succ]
    nlinarith only [mul_lt_mul_of_pos_right (pow_lt_one₀ hx.1.le hx.2 hm.ne') hx.1,
      mul_le_mul_of_nonneg_left hg hx.1.le]
  apply lt_of_le_of_lt (b := (extra m x + x*extraSlope m y)/(1+extraSlope m y))
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hex.le) (sub_nonneg.mpr hsm)]
  · exact div_lt_div_of_pos_right
      (add_lt_add (hp hx hy hxy) (mul_lt_mul_of_pos_right hxy hsy)) (by positivity)

/-- t R(t) in the linear case, with a = α + γ, b = γ. -/
def traceNumerator (m : ℕ) (a b t : ℝ) : ℝ :=
  a * (t + extra m t) + b * (t * extra m t)

def traceSlope (m : ℕ) (a b t : ℝ) : ℝ :=
  a * (1 + extraSlope m t) + b * (extra m t + t * extraSlope m t)

/-- The quotient K(t)/t from the trace calculation. -/
def traceQuotient (m : ℕ) (a b c t : ℝ) : ℝ :=
  -2*c - traceNumerator m a b t / t^2 +
    2 * ∫ y in t..1, traceNumerator m a b y / y^3

private theorem traceNumeratorDeriv {m : ℕ} (hm : 0 < m) (a b : ℝ)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (traceNumerator m a b) (traceSlope m a b t) t := by
  have h := (((hasDerivAt_id' t).fun_add (extraDeriv hm ht)).const_mul a).fun_add
    (((hasDerivAt_id' t).fun_mul (extraDeriv hm ht)).const_mul b)
  rw [one_mul] at h
  exact h

theorem traceDeriv {m : ℕ} (hm : 0 < m) (a b c : ℝ)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (traceQuotient m a b c) (-traceSlope m a b t / t^2) t := by
  have hc : ContinuousOn (extra m) (Ioc (0:ℝ) 1) := by
    intro y hy
    have hg : 0 < geom m y := lt_of_lt_of_le zero_lt_one (geomOne hm hy.1)
    exact ((hasDerivAt_pow (m+1) y).fun_div (geomDeriv m y)
      hg.ne').continuousAt.continuousWithinAt
  have hL : ContinuousOn (traceNumerator m a b) (Ioc 0 1) :=
    (continuousOn_const.mul (continuousOn_id.add hc)).add
      (continuousOn_const.mul (continuousOn_id.mul hc))
  have hI : ContinuousOn (fun y => traceNumerator m a b y / y^3) (Ioc (0:ℝ) 1) :=
    hL.div (continuousOn_id.pow 3) (fun y hy => pow_ne_zero 3 hy.1.ne')
  have hT := (((traceNumeratorDeriv hm a b ht).fun_div (hasDerivAt_pow 2 t)
    (pow_ne_zero 2 ht.1.ne')).const_sub (-2*c)).fun_add ((tailDeriv hI ht).const_mul 2)
  have he : -((traceSlope m a b t * t^2 -
      traceNumerator m a b t * ((↑(2:ℕ) : ℝ) * t^(2-1))) / (t^2)^2) +
      2 * -(traceNumerator m a b t / t^3) = -traceSlope m a b t / t^2 := by
    have ht0 := ht.1.ne'
    norm_num
    field_simp
    ring
  rw [he] at hT
  exact hT

private theorem traceRoot {m : ℕ} (hm : 0 < m) {a b c x y : ℝ}
    (hx : 0 < x) (hxy : x < y) (hy : y < 1)
    (hfx : traceQuotient m a b c x = 0) (hfy : traceQuotient m a b c y = 0) :
    ∃ t ∈ Ioo x y, a + b * ((extra m t + t * extraSlope m t)/(1 + extraSlope m t)) = 0 := by
  obtain ⟨t,ht,ht0⟩ := interiorRolle
    (G := fun t => -traceSlope m a b t / t^2) (fun _ h => traceDeriv hm a b c h)
    hx hxy hy hfx hfy
  have ht' : t ∈ Ioo (0:ℝ) 1 := ⟨hx.trans ht.1,ht.2.trans hy⟩
  have hs : traceSlope m a b t = 0 := neg_eq_zero.mp
    ((div_eq_zero_iff.mp ht0).resolve_right (pow_ne_zero 2 ht'.1.ne'))
  have hp := slopePositive hm ht'
  refine ⟨t,ht,?_⟩
  unfold traceSlope at hs
  have hd : 1 + extraSlope m t ≠ 0 := by positivity
  field_simp
  linarith only [hs]

/-- The two normalized trace cases. When b=0 the extra moment is not needed. -/
theorem linear_density_obstruction {m : ℕ} (hm : 0 < m) (a b c : ℝ)
    (hab : a ≠ 0 ∨ b ≠ 0) {w : ℝ → ℝ} (hw : ∀ t ∈ Ioo (0:ℝ) 1, 0 < w t)
    (hf : ContinuousOn (fun t => w t * traceQuotient m a b c t) (Ioo 0 1))
    (h0 : NullMoment (fun t => w t * traceQuotient m a b c t))
    (h1 : NullMoment (fun t => t * (w t * traceQuotient m a b c t)))
    (h2 : b ≠ 0 → NullMoment (fun t => t * (t * (w t * traceQuotient m a b c t)))) :
    False := by
  by_cases hb : b = 0
  · obtain ⟨x,y,hx,hxy,hy,hx0,hy0⟩ := two_moment_zeros hf h0 h1
    have he := (mul_eq_zero.mp hx0).resolve_left (hw x ⟨hx,hxy.trans hy⟩).ne'
    have he' := (mul_eq_zero.mp hy0).resolve_left (hw y ⟨hx.trans hxy,hy⟩).ne'
    obtain ⟨t,_,ht⟩ := traceRoot hm hx hxy hy he he'
    exact (hab.resolve_right (not_not.mpr hb)) (by simpa [hb] using ht)
  obtain ⟨x,y,z,hx,hxy,hyz,hz,hx0,hy0,hz0⟩ := three_moment_zeros hf h0 h1 (h2 hb)
  have hy := hx.trans hxy
  have hx' := (mul_eq_zero.mp hx0).resolve_left (hw x ⟨hx,hxy.trans (hyz.trans hz)⟩).ne'
  have hy' := (mul_eq_zero.mp hy0).resolve_left (hw y ⟨hy,hyz.trans hz⟩).ne'
  have hz' := (mul_eq_zero.mp hz0).resolve_left (hw z ⟨hy.trans hyz,hz⟩).ne'
  obtain ⟨r,hr,hr0⟩ := traceRoot hm hx hxy (hyz.trans hz) hx' hy'
  obtain ⟨s,hs,hs0⟩ := traceRoot hm hy hyz hz hy' hz'
  have he := mul_left_cancel₀ hb (add_left_cancel (hr0.trans hs0.symm))
  have hlt := trace_ratio_increases hm
    (show r ∈ Ioo (0:ℝ) 1 from ⟨hx.trans hr.1,hr.2.trans (hyz.trans hz)⟩)
    (show s ∈ Ioo (0:ℝ) 1 from ⟨hy.trans hs.1,hs.2.trans hz⟩) (hr.2.trans hs.1)
  exact hlt.ne he

/-- A pair of real test columns acting on complex coefficients. -/
theorem real_columns_injective {a b c d : ℝ} {u v : ℂ}
    (hdet : a*d - b*c ≠ 0) (h1 : a*u + b*v = 0) (h2 : c*u + d*v = 0) :
    u = 0 ∧ v = 0 := by
  have hd : (a:ℂ)*d - (b:ℂ)*c ≠ 0 := by
    simpa only [Complex.ofReal_sub, Complex.ofReal_mul] using
      (Complex.ofReal_ne_zero.mpr hdet)
  constructor
  · apply (mul_eq_zero.mp (show ((a:ℂ)*d - (b:ℂ)*c)*u = 0 from ?_)).resolve_left hd
    calc
      _ = d * ((a:ℂ)*u + b*v) - b * ((c:ℂ)*u + d*v) := by ring
      _ = 0 := by rw [h1,h2,mul_zero,mul_zero,sub_zero]
  · apply (mul_eq_zero.mp (show ((a:ℂ)*d - (b:ℂ)*c)*v = 0 from ?_)).resolve_left hd
    calc
      _ = a * ((c:ℂ)*u + d*v) - c * ((a:ℂ)*u + b*v) := by ring
      _ = 0 := by rw [h1,h2,mul_zero,mul_zero,sub_zero]

def lowerG (H : ℕ → ℝ) (x : ℕ) : ℝ := (H x - H 1) / (x * ((x:ℝ)+1))

theorem lowerG_dec (H : ℕ → ℝ)
    (hpos : ∀ n : ℕ, 1 ≤ n → 0 < H (n+1) - H n)
    (hdec : ∀ n : ℕ, 1 ≤ n → H (n+2) - H (n+1) < H (n+1) - H n) :
    ∀ x : ℕ, 2 ≤ x → lowerG H (x+1) < lowerG H x := by
  have hgap : ∀ n : ℕ, 2 ≤ n → ((n:ℝ)-1)*(H (n+1) - H n) < H n - H 1 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num; exact hdec 1 le_rfl
    | succ n hn ih =>
      rw [Nat.cast_add, Nat.cast_one]
      have hl := hdec n (by omega)
      have hp : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
      nlinarith only [ih, mul_lt_mul_of_pos_left hl hp]
  intro x hx
  have hx' : (2:ℝ) ≤ x := by exact_mod_cast hx
  have hn := hpos x (by omega)
  have he : (H (x+1) - H 1) * x < (H x - H 1) * ((x:ℝ)+1+1) := by
    nlinarith only [hgap x hx, mul_nonneg (sub_nonneg.mpr hx') hn.le]
  unfold lowerG
  rw [Nat.cast_add, Nat.cast_one]
  have hp : 0 < (x:ℝ) := by linarith
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_lt_mul_of_pos_right he (by positivity : 0 < (x:ℝ)+1)]

def lowerColumn (m : ℕ) (H : ℕ → ℝ) (x k : ℕ) :=
  lowerG H (x+m*k) - lowerG H (x+m*k+1)

/-- For the last two residue tests at q=-1, the first column is positive
and the second column changes sign. This rules out every complex b_m. -/
theorem lower_residue_obstruction {m : ℕ} (hm : 3 ≤ m) (H : ℕ → ℝ)
    (hpos : ∀ n : ℕ, 1 ≤ n → 0 < H (n+1) - H n)
    (hdec : ∀ n : ℕ, 1 ≤ n → H (n+2) - H (n+1) < H (n+1) - H n)
    (hsmall : H m - H (m-1) < 1 / ((m:ℝ) * (m+1)))
    (hs1 : Summable (lowerColumn m H (m-1))) (hs2 : Summable (lowerColumn m H m))
    {u v : ℂ} (hu : u ≠ 0)
    (he1 : ((∑' k, lowerColumn m H (m-1) k : ℝ) : ℂ)*u +
      ((H (m-1) - H m + 1 / ((m:ℝ)*(m+1)) : ℝ) : ℂ)*v = 0)
    (he2 : ((∑' k, lowerColumn m H m k : ℝ) : ℂ)*u +
      ((H m - H (m+1) : ℝ) : ℂ)*v = 0) : False := by
  have hcol : ∀ x : ℕ, 2 ≤ x → ∀ k, 0 < lowerColumn m H x k := by
    intro x hx k
    exact sub_pos.mpr (lowerG_dec H hpos hdec (x + m*k) (by omega))
  have ha := hs1.tsum_pos (fun k => (hcol _ (by omega) k).le) 0 (hcol _ (by omega) 0)
  have hc := hs2.tsum_pos (fun k => (hcol _ (by omega) k).le) 0 (hcol _ (by omega) 0)
  have hb : 0 < H (m-1) - H m + 1 / ((m:ℝ)*(m+1)) := by linarith
  have hd : H m - H (m+1) < 0 := by linarith [hpos m (by omega)]
  exact hu (real_columns_injective
    (sub_neg.mpr ((mul_neg_of_pos_of_neg ha hd).trans (mul_pos hb hc))).ne he1 he2).1


end Bouhali
end

/-! ## Moments -/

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

end Bouhali
end

/-! ## Below -/

noncomputable section
namespace Bouhali
open Filter Finset Set MeasureTheory Mellin
open scoped Topology

/-- First entry below the boundary that would be present in the continued
equation. Here x and j are natural numbers and j-x is truncated. -/
def cut (j x : ℕ) : ℝ := ((j-x:ℕ):ℝ) / ((x:ℝ)+1)

def pot (m q j x : ℕ) : ℝ := ((j:ℝ)+1) * H m (q+j) x + cut j x

private theorem cut_delta (j x : ℕ) :
    cut j x - cut j (x+1) = if x < j then ((j:ℝ)+1)*J x else 0 := by
  by_cases hx : x < j
  · rw [if_pos hx]
    unfold cut J
    rw [Nat.cast_sub hx.le, Nat.cast_sub (show x+1 ≤ j by omega),Nat.cast_succ]
    rw [show (x:ℝ)+1+1 = x+2 by ring]
    field_simp
    ring
  · simp [cut,Nat.sub_eq_zero_of_le (show j ≤ x by omega),
      Nat.sub_eq_zero_of_le (show j ≤ x+1 by omega),hx]

private theorem pot_delta {m : ℕ} (hm : 0 < m) (q j x : ℕ) :
    pot m q j (x+1) - pot m q j x =
      ((j:ℝ)+1) * ((if j ≤ x then J x else 0) - (W m (x+(q+j))-W m (x+m))) := by
  unfold pot
  have hp := H_slope m (q+j) x
  have hc := cut_delta j x
  have hw := W_step hm x
  by_cases hj : j ≤ x
  · rw [if_pos hj]
    rw [if_neg (not_lt.mpr hj)] at hc
    linear_combination (j+1:ℝ)*hp - hc + (j+1:ℝ)*hw
  · rw [if_neg hj]
    rw [if_pos (lt_of_not_ge hj)] at hc
    linear_combination (j+1:ℝ)*hp - hc + (j+1:ℝ)*hw

private theorem pot_tends {m : ℕ} (hm : 0 < m) (q j : ℕ) :
    Tendsto (pot m q j) atTop (𝓝 0) := by
  have ht := (H_tends hm (q+j)).const_mul ((j:ℝ)+1)
  rw [mul_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop j] with x hx
  simp [pot,cut,Nat.sub_eq_zero_of_le hx]

/-- The boundary potential after summing over the available Taylor indices. -/
def potential (m q : ℕ) (b C : ℕ → ℂ) (x : ℕ) :=
  ∑ j ∈ range (m-q), (pot m q j x : ℂ) * (b j * C (q+j))

private theorem potential_tends {m : ℕ} (hm : 0 < m) (q : ℕ) (b C : ℕ → ℂ) :
    Tendsto (potential m q b C) atTop (𝓝 0) := by
  have hp : ∀ j ∈ range (m-q), Tendsto
      (fun x => (pot m q j x : ℂ) * (b j * C (q+j))) atTop (𝓝 (0:ℂ)) := by
    intro j _
    simpa only [Function.comp_apply,Complex.ofReal_zero,zero_mul] using
      (Complex.continuous_ofReal.continuousAt.tendsto.comp
        (pot_tends hm q j)).mul_const (b j * C (q+j))
  unfold potential
  simpa only [sum_const_zero] using
    (tendsto_finsetSum (range (m-q)) hp)

private theorem pad_sum {a b : ℕ} (h : a ≤ b) (f : ℕ → ℂ) :
    ∑ i ∈ range a, f i = ∑ i ∈ range b, if i < a then f i else 0 := by
  rw [← sum_filter]
  have he : (range b).filter (fun i => i < a) = range a := by
    ext i
    simp only [mem_filter,Finset.mem_range]
    omega
  rw [he]

private theorem prefix_pad {m q r : ℕ} (hr : r < m) (b C : ℕ → ℂ) :
    rowSum b C q r = ∑ j ∈ range (m-q),
      if q+j ≤ r then ((j:ℂ)+1)*b j*C (q+j) else 0 := by
  unfold rowSum
  rw [pad_sum (b := m-q) (by omega)]
  apply sum_congr rfl
  intro j _
  simp only [show j < r+1-q ↔ q+j ≤ r by omega]

private theorem suffix_sum (m x i : ℕ) (hi : i ≤ m) (z : ℂ) :
    (∑ r ∈ range m, ((W m (x+r) - W m (x+(r+1)) : ℝ) : ℂ) *
       (if i ≤ r then z else 0)) =
      ((W m (x+i) - W m (x+m) : ℝ) : ℂ) * z := by
  let F := fun r => ((W m (x+r) : ℂ) - (W m (x+(r+1)):ℂ)) * z
  have hs (n : ℕ) : (∑ r ∈ range n, F r) =
      ((W m x:ℂ) - (W m (x+n):ℂ)) * z := by
    unfold F
    rw [← sum_mul, sum_range_sub' (fun r => (W m (x+r):ℂ)),add_zero]
  have he : (∑ r ∈ range m, ((W m (x+r) - W m (x+(r+1)) : ℝ) : ℂ) *
      (if i ≤ r then z else 0)) = (∑ r ∈ range m, F r) - (∑ r ∈ range i, F r) := by
    rw [pad_sum hi F, ← sum_sub_distrib]
    apply sum_congr rfl
    intro r _
    by_cases hir : i ≤ r
    · simp [hir,not_lt.mpr hir,F]
    · simp [hir,lt_of_not_ge hir,F]
  rw [he,hs,hs,Complex.ofReal_sub]
  ring

private theorem prefix_sum {m q : ℕ} (_hm : 0 < m) (b C : ℕ → ℂ) (x : ℕ) :
    (J x:ℂ) * (∑ r ∈ range m, stoch m x r • rowSum b C q r) =
      ∑ j ∈ range (m-q), ((W m (x+(q+j))-W m (x+m):ℝ):ℂ) *
        (((j:ℂ)+1)*b j*C (q+j)) := by
  have hJ := Complex.ofReal_ne_zero.mpr (J_pos x).ne'
  rw [mul_sum]
  have he : (∑ r ∈ range m, (J x:ℂ) * (stoch m x r • rowSum b C q r)) =
      ∑ r ∈ range m, ∑ j ∈ range (m-q),
        ((W m (x+r) - W m (x+(r+1)) : ℝ) : ℂ) *
          (if q+j ≤ r then ((j:ℂ)+1)*b j*C (q+j) else 0) := by
    apply sum_congr rfl
    intro r hr
    rw [Complex.real_smul,prefix_pad (mem_range.mp hr),← mul_sum]
    unfold stoch
    rw [Complex.ofReal_div]
    field_simp
  rw [he,sum_comm]
  apply sum_congr rfl
  intro j hj
  have := mem_range.mp hj
  exact suffix_sum m x (q+j) (by omega) _

theorem potential_implies_row {m q x : ℕ} (hm : 0 < m) (hx : q+x < m)
    (b C : ℕ → ℂ) (he : potential m q b C (x+1) = potential m q b C x) :
    rowSum b C q (q+x) = ∑ r ∈ range m, stoch m x r • rowSum b C q r := by
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (J_pos x).ne')
  rw [prefix_sum hm, prefix_pad hx, mul_sum]
  apply sub_eq_zero.mp
  rw [← sum_sub_distrib]
  have hp := sub_eq_zero.mpr he
  unfold potential at hp
  rw [← sum_sub_distrib] at hp
  refine Eq.trans (sum_congr rfl ?_) hp
  intro j _
  rw [← sub_mul,← Complex.ofReal_sub,pot_delta hm]
  by_cases hj : j ≤ x
  · rw [if_pos hj, if_pos (show q+j ≤ q+x by omega)]
    push_cast
    ring
  · rw [if_neg hj, if_neg (show ¬ q+j ≤ q+x by omega)]
    push_cast
    ring

/-- The actual (cut) x-th entry of a diagonal n. -/
def realEntry (A : ℤ → ℤ → ℂ) (n : ℤ) (x : ℕ) :=
  if 0 < (x:ℤ)+n then A n x else 0

theorem entry_smooth {A : ℤ → ℤ → ℂ} (hr : Radial A) (n : ℤ) :
    Tendsto (fun x : ℕ => realEntry A n x - realEntry A n (x+1)) atTop (𝓝 0) := by
  let a := (-n).toNat+1
  rw [← tendsto_add_atTop_iff_nat a]
  have ht := hr.smooth (n := n) (x := ↑a) (by unfold a; omega)
  apply ht.congr
  intro k
  unfold realEntry
  have ha : 0 < (a:ℤ)+n := by unfold a; omega
  rw [if_pos (by omega),if_pos (by omega),
    show (↑(k+a):ℤ) = ↑a+↑k by omega, show (↑(k+a+1):ℤ) = ↑a+↑(k+1:ℕ) by omega]

/-- Solving a recurrence by adjacent differences avoids choosing any
residue-dependent integration constant. -/
theorem solve_entry {m : ℕ} (hm : 0 < m) {A : ℤ → ℤ → ℂ} (hr : Radial A)
    {n : ℤ} {p : ℕ → ℂ} (hp : Tendsto p atTop (𝓝 0)) {a : ℕ}
    (h : ∀ x ≥ a, realEntry A n x - realEntry A n (x+m) = p x - p (x+m)) :
    ∀ x ≥ a, realEntry A n x - p x = realEntry A n a - p a := by
  have hf := (entry_smooth hr n).comp (tendsto_add_atTop_nat a)
  have hg := (hp.sub (hp.comp (tendsto_add_atTop_nat 1))).comp (tendsto_add_atTop_nat a)
  rw [sub_zero] at hg
  have hfg : (fun k : ℕ => realEntry A n (k+a) - realEntry A n (k+a+1)) =
      (fun k : ℕ => p (k+a) - p (k+a+1)) := by
    apply decay_unique hm hf hg
    intro k
    simp only [Function.comp_apply]
    rw [show k+m+a = k+a+m by omega,show k+a+m+1 = k+a+1+m by omega]
    linear_combination h (k+a) (by omega) - h (k+a+1) (by omega)
  intro x hx
  induction x, hx using Nat.le_induction with
  | base => rfl
  | succ x hx ih =>
    have ht := congrFun hfg (x-a)
    simp only [Nat.sub_add_cancel hx] at ht
    linear_combination ih - ht

private theorem pot_step {m : ℕ} (hm : 0 < m) (q j x : ℕ) (hj : j < m) :
    pot m q j x - pot m q j (x+m) =
      (if j < x then ((x:ℝ)-j)/(x+1) else 0) - ((x:ℝ)+q)/(x+q+j+1) := by
  have he : cut j x = (if j < x then 0 else ((j:ℝ)-x)/(x+1)) := by
    unfold cut
    split
    · rename_i h
      simp [Nat.sub_eq_zero_of_le h.le]
    · rename_i h
      rw [Nat.cast_sub (not_lt.mp h)]
  have h0 : cut j (x+m) = 0 := by simp [cut,Nat.sub_eq_zero_of_le (by omega : j ≤ x+m)]
  unfold pot
  rw [h0,add_zero,he,add_sub_right_comm,← mul_sub,H_step hm]
  push_cast
  rw [← add_assoc (x:ℝ) (q:ℝ) (j:ℝ)]
  split <;> field_simp <;> ring

private theorem low_term {m N : ℕ} (hm : 0 < m) (hN : N < m) {A : ℤ → ℤ → ℂ}
    {b : ℕ → ℂ} (hr : Radial A) (he : MatrixEquation m N b A) (q j x : ℕ)
    (hx : 1 ≤ x) (hj : j < m) :
    b j * part A q x j = ((pot m q j x : ℂ) - (pot m q j (x+m) : ℂ)) *
      (b j * A (↑(q+j):ℤ) 1) := by
  have h := unforced (m := ↑m) (by omega) hr he (n := ↑q+↑j)
    (by omega) (a := 1) le_rfl (by omega)
  unfold part
  rw [← Complex.ofReal_sub,pot_step hm q j x hj,h _ (show (1:ℤ) ≤ x by omega)]
  by_cases hlt : j < x
  · rw [if_pos hlt,if_pos (show (j:ℤ) < x by omega),h _ (by omega)]
    push_cast
    ring
  · rw [if_neg hlt,if_neg (show ¬(j:ℤ) < x by omega)]
    push_cast
    ring

def topCoords (A : ℤ → ℤ → ℂ) (N n : ℕ) : ℂ := if n ≤ N then A n 1 else 0

theorem matrix_prefix_rows {m N : ℕ} (hm : 3 ≤ m) (hN : N < m)
    {A : ℤ → ℤ → ℂ} {b : ℕ → ℂ} (hr : Radial A) (he : MatrixEquation m N b A) :
    PrefixRows m b (topCoords A N) := by
  have hm0 : 0 < m := by omega
  intro q hq x hx hxm
  let C := topCoords A N
  have hstep : ∀ y : ℕ, 1 ≤ y →
      realEntry A ((q:ℤ)-m) y - realEntry A ((q:ℤ)-m) (y+m) =
      potential m q b C y - potential m q b C (y+m) := by
    intro y hy
    have hrec := he q y (by omega) (by omega)
    unfold realEntry
    rw [if_pos (show (0:ℤ) < ↑(y+m:ℕ)+(↑q-↑m) by omega),Nat.cast_add,hrec]
    unfold potential
    rw [← sum_sub_distrib, pad_sum (b := m-q) (by omega)]
    apply sum_congr rfl
    intro j hj
    have hjm := Finset.mem_range.mp hj
    rw [← sub_mul,low_term hm0 hN hr he q j y hy (by omega)]
    by_cases h : q+j ≤ N
    · rw [if_pos (by omega)]
      simp only [C,topCoords,if_pos h]
    · rw [if_neg (by omega)]
      simp only [C,topCoords,if_neg h,mul_zero]
  have hs := solve_entry hm0 hr (potential_tends hm0 q b C) hstep
  have hf := hs x hx
  have hg := hs (x+1) (by omega)
  have heq : potential m q b C (x+1) = potential m q b C x := by
    have hv := hg.trans hf.symm
    unfold realEntry at hv
    rw [if_neg (show ¬(0:ℤ) < ↑(x+1:ℕ)+(↑q-↑m) by omega),
      if_neg (show ¬(0:ℤ) < ↑x+(↑q-↑m) by omega)] at hv
    exact sub_right_inj.mp hv
  exact ⟨stoch m x, fun r _ => stoch_pos hm0 x r, stoch_sum hm0 x,
    potential_implies_row hm0 hxm b C heq⟩

theorem lower_classification {m N : ℕ} (hm : 3 ≤ m) (hN : N < m) (hpos : 0 < N)
    {A : ℤ → ℤ → ℂ} {b : ℕ → ℂ} (hr : Radial A) (he : MatrixEquation m N b A)
    (hb : b 0 ≠ 0) (hc : A N 1 ≠ 0) :
    N = m-1 ∧ ∀ j, 0 < j → j < m → b j = 0 := by
  obtain ⟨hzero,hbj⟩ := below_degree hm hb (matrix_prefix_rows hm hN hr he)
  have hn : topCoords A N N ≠ 0 := by simpa [topCoords] using hc
  have htop : N = m-1 := by
    by_contra hn'
    exact hn (hzero N hpos (by omega))
  exact ⟨htop, hbj (by rw [← htop]; exact hn)⟩

private theorem lower_first {m : ℕ} (hm : 3 ≤ m)
    {A : ℤ → ℤ → ℂ} {b : ℕ → ℂ} (hr : Radial A)
    (he : MatrixEquation m (↑(m-1:ℕ)) b A) {x : ℕ} (hx : 1 ≤ x) :
    A (-1) x = ((H m (m-1) x - H m (m-1) 1 : ℝ):ℂ) *
      (b 0 * A (↑(m-1:ℕ)) 1) := by
  have hm0 : 0 < m := by omega
  let N := m - 1
  let p := fun k => (H m N k:ℂ) * (b 0 * A N 1)
  have hp : Tendsto p atTop (𝓝 0) := by
    have h := (Complex.continuous_ofReal.continuousAt.tendsto.comp (H_tends hm0 N)).mul_const
      (b 0 * A N 1)
    simp only [Complex.ofReal_zero, zero_mul] at h
    exact h
  have ha : ∀ k : ℕ, 1 ≤ k → realEntry A (-1) k - realEntry A (-1) (k+m) =
      p k - p (k+m) := by
    intro k hk
    have hs := he N k (by omega) (by omega)
    rw [show (↑(m-1:ℕ):ℤ) - ↑N + 1 = 1 by unfold N; omega,Int.toNat_one,
      sum_range_one,show (↑N:ℤ)-m = -1 by unfold N; omega] at hs
    unfold realEntry
    rw [if_pos (show (0:ℤ)<↑(k+m:ℕ)+ -1 by omega),Nat.cast_add,hs]
    rw [low_term hm0 (by omega) hr he N 0 k hk (by omega)]
    simp [pot,cut,p,sub_mul]
  have hs := solve_entry hm0 hr hp ha x hx
  have hA : realEntry A (-1) x = A (-1) x := by
    unfold realEntry
    split
    · rfl
    · exact (hr.boundary (by omega) (by omega)).symm
  have hB : realEntry A (-1) 1 = 0 := by norm_num [realEntry]
  rw [hA,hB] at hs
  rw [Complex.ofReal_sub]
  unfold p N at hs
  linear_combination hs

private def lowPotential (m x : ℕ) :=
  ((m:ℝ)+1)*H m (m-1) x + cut m x

private theorem lowPotential_tends {m : ℕ} (hm : 0 < m) :
    Tendsto (lowPotential m) atTop (𝓝 0) := by
  have ht := (H_tends hm (m-1)).const_mul ((m:ℝ)+1)
  rw [mul_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop m] with x hx
  simp [lowPotential,cut,Nat.sub_eq_zero_of_le hx]

private theorem lowPotential_step {m : ℕ} (hm : 3 ≤ m) (x : ℕ) :
    lowPotential m x - lowPotential m (x+m) =
      (if m < x then ((x:ℝ)-m)/(x+1) else 0) - ((x:ℝ)-1)/(x+m) := by
  have he : cut m x = (if m < x then 0 else ((m:ℝ)-x)/(x+1)) := by
    unfold cut
    split
    · rename_i h
      simp [Nat.sub_eq_zero_of_le h.le]
    · rename_i h
      rw [Nat.cast_sub (not_lt.mp h)]
  have h0 : cut m (x+m) = 0 := by simp [cut,Nat.sub_eq_zero_of_le (by omega : m ≤ x+m)]
  unfold lowPotential
  rw [h0,add_zero,he,add_sub_right_comm,← mul_sub,H_step (by omega),
    Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one,show (x:ℝ)+(m-1)+1 = x+m by ring]
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  split <;> field_simp <;> ring

private theorem low_last_part {m : ℕ} (hm : 3 ≤ m)
    {A : ℤ → ℤ → ℂ} {b : ℕ → ℂ} (hr : Radial A)
    (he : MatrixEquation m (↑(m-1:ℕ)) b A) {x : ℕ} (hx : 2 ≤ x) :
    part A (-1) x m = ((lowPotential m x - lowPotential m (x+m):ℝ):ℂ) * A (↑(m-1:ℕ)) 1 := by
  have h := unforced (m := ↑m) (by omega) hr he (n := ↑(m-1:ℕ))
    (by omega) (a := 1) le_rfl (by omega)
  unfold part
  rw [show (-1:ℤ)+↑m = ↑(m-1:ℕ) by omega,h _ (show (1:ℤ) ≤ x by omega),
    lowPotential_step hm,show (x:ℤ)+ -1+↑m+1 = ↑x+↑m by omega]
  by_cases hlt : m < x
  · rw [if_pos hlt,if_pos (show (m:ℤ) < x by omega),h _ (by omega)]
    push_cast
    ring
  · rw [if_neg hlt,if_neg (show ¬(m:ℤ)<x by omega)]
    push_cast
    ring

private theorem low_last_equation {m : ℕ} (hm : 3 ≤ m)
    {A : ℤ → ℤ → ℂ} {b : ℕ → ℂ} (hr : Radial A)
    (he : MatrixEquation m (↑(m-1:ℕ)) b A)
    (hb : ∀ j, 0 < j → j < m → b j = 0) {x : ℕ} (hx : 2 ≤ x) :
    realEntry A (-1-m) x - realEntry A (-1-m) (x+m) =
      (lowerG (H m (m-1)) x : ℂ) * (b 0 ^ 2 * A (↑(m-1:ℕ)) 1) +
      ((lowPotential m x - lowPotential m (x+m):ℝ):ℂ) * (b m * A (↑(m-1:ℕ)) 1) := by
  have hq := he (-1) x (by omega) (by omega)
  have hs : ∑ j ∈ range m, b j * part A (-1) x j = b 0 * part A (-1) x 0 := by
    apply sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))
    intro j hj hj0
    rw [hb j (Nat.pos_of_ne_zero hj0) (Finset.mem_range.mp hj),zero_mul]
  rw [show (↑(m-1:ℕ)-(-1)+1 : ℤ).toNat = m+1 by omega,
    sum_range_succ,hs,low_last_part hm hr he hx] at hq
  unfold realEntry
  rw [if_pos (show (0:ℤ) < ↑(x+m:ℕ) + (-1-↑m) by omega),Nat.cast_add,hq]
  have hi : (0:ℤ)<↑x := by omega
  have hx0 : (x:ℂ) ≠ 0 := by exact_mod_cast (show x ≠ 0 by omega)
  have hx1 : (x:ℂ)+1 ≠ 0 := by exact_mod_cast (show x+1 ≠ 0 by omega)
  unfold part lowerG
  simp only [Nat.cast_zero,if_pos hi,sub_zero,add_zero,
    show (x:ℤ)+ -1 + 1 = x by omega,lower_first hm hr he (by omega : 1 ≤ x)]
  push_cast
  field_simp
  ring

private theorem decreasing_to_zero {m : ℕ} (hm : 0 < m) {F : ℕ → ℝ}
    (ht : Tendsto F atTop (𝓝 0)) (hd : ∀ x ≥ 2, F (x+m) < F x) :
    ∀ x ≥ 2, 0 < F x := by
  have hn : ∀ x ≥ 2, 0 ≤ F x := by
    intro x hx
    have hdiv : Tendsto (fun k : ℕ => x+k*m) atTop atTop := by
      apply tendsto_atTop_mono _ tendsto_id
      intro k
      exact le_trans (Nat.le_mul_of_pos_right k hm) (Nat.le_add_left _ _)
    apply le_of_tendsto (ht.comp hdiv)
    apply Eventually.of_forall
    intro k
    change F (x+k*m) ≤ F x
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul,← Nat.add_assoc]
      exact (hd _ (by omega)).le.trans ih
  intro x hx
  exact (hn (x+m) (by omega)).trans_lt (hd x hx)

private theorem low_signs {m : ℕ} (hm : 3 ≤ m) :
    lowPotential m (m-1) > lowPotential m m ∧ lowPotential m m < lowPotential m (m+1) := by
  have hm0 : 0 < m := by omega
  have hp : 0 < (m:ℝ)+1 := by positivity
  have step (x : ℕ) : lowPotential m (x+1) - lowPotential m x =
      ((m:ℝ)+1)*(H m (m-1) (x+1)-H m (m-1) x) -
        (if x < m then ((m:ℝ)+1)*J x else 0) := by
    rw [← cut_delta]
    unfold lowPotential
    ring
  constructor
  · have h := step (m-1)
    have hlt := H_small hm0 (by omega : m-1 < m) (m-1)
    have hneg := mul_lt_mul_of_pos_left hlt hp
    rw [if_pos (by omega : m-1 < m),show m-1+1 = m by omega] at h
    rw [show m-1+1 = m by omega] at hneg
    linarith
  · have h := step m
    rw [if_neg (lt_irrefl m)] at h
    linarith only [h,mul_pos hp (H_increases hm0 (by omega : 0 < m-1) m)]

/-- Complete lower-degree exclusion in the radial matrix formulation,
uniform over all complex Taylor sequences and every positive N less than m. -/
theorem no_lower_degree {m N : ℕ} (hm : 3 ≤ m) (hN : N < m) (hpos : 0 < N)
    {A : ℤ → ℤ → ℂ} {b : ℕ → ℂ} (hr : Radial A) (he : MatrixEquation m N b A)
    (hb : b 0 ≠ 0) (hc : A N 1 ≠ 0) : False := by
  obtain ⟨hn,hbj⟩ := lower_classification hm hN hpos hr he hb hc
  subst N
  have hm0 : 0 < m := by omega
  let u := b 0 ^ 2 * A (↑(m-1:ℕ)) 1
  let v := b m * A (↑(m-1:ℕ)) 1
  have hu : u ≠ 0 := mul_ne_zero (pow_ne_zero 2 hb) hc
  let F := fun x => realEntry A (-1-m) x
  let P := lowPotential m
  let R := fun x => (F x - (P x:ℂ)*v) / u
  let D := fun x => (R x - R (x+1)).re
  have ht : Tendsto D atTop (𝓝 0) := by
    have hp : Tendsto (fun x => (P x:ℂ)) atTop (𝓝 0) := by
      have hh := Complex.continuous_ofReal.continuousAt.tendsto.comp (lowPotential_tends hm0)
      rw [Complex.ofReal_zero] at hh
      exact hh
    have ht1 := ((entry_smooth hr (-1-m)).sub
      ((hp.sub (hp.comp (tendsto_add_atTop_nat 1))).mul_const v)).div_const u
    simp only [sub_zero,zero_mul,zero_div] at ht1
    have hr0 : Tendsto (fun x => R x - R (x+1)) atTop (𝓝 0) := by
      apply ht1.congr
      intro x
      simp only [Function.comp_apply,R,F]
      ring
    have ht2 := Complex.continuous_re.continuousAt.tendsto.comp hr0
    rw [Complex.zero_re] at ht2
    exact ht2
  have hstep (x : ℕ) (hx : 2 ≤ x) :
      R x - R (x+m) = (lowerG (H m (m-1)) x : ℂ) := by
    have hh := low_last_equation hm hr he hbj hx
    change F x - F (x+m) = (lowerG (H m (m-1)) x : ℂ)*u +
      ((P x - P (x+m):ℝ):ℂ) * v at hh
    rw [Complex.ofReal_sub] at hh
    unfold R
    field_simp
    linear_combination hh
  have hd : ∀ x ≥ 2, D (x+m) < D x := by
    intro x hx
    have hp := lowerG_dec (H m (m-1))
      (fun y _ => H_increases hm0 (by omega) y)
      (fun y _ => H_concave hm0 (by omega) y) x hx
    have hh := congrArg Complex.re (hstep x hx)
    have hh' := congrArg Complex.re (hstep (x+1) (by omega))
    simp only [Complex.sub_re,Complex.ofReal_re] at hh hh'
    unfold D
    rw [show x+m+1 = x+1+m by omega]
    simp only [Complex.sub_re]
    linarith only [hh,hh',hp]
  have hstrict := decreasing_to_zero hm0 ht hd
  have hinit (x : ℕ) (hx : x ≤ m+1) : R x = -(P x:ℂ)*(v/u) := by
    have hz : F x = 0 := if_neg (by omega : ¬ (0:ℤ)<↑x+(-1-↑m))
    unfold R
    rw [hz]
    ring
  have heq (x : ℕ) (hx : 2 ≤ x) (hx' : x ≤ m) : 0 < (P (x+1)-P x)*(v/u).re := by
    have h := hstrict x hx
    unfold D at h
    rw [hinit x (by omega),hinit (x+1) (by omega),show -(P x:ℂ)*(v/u) -
      -(P (x+1):ℂ)*(v/u) = ↑(P (x+1)-P x)*(v/u) by push_cast; ring,
      Complex.re_ofReal_mul] at h
    exact h
  have h1 := heq (m-1) (by omega) (by omega)
  rw [show m-1+1 = m by omega] at h1
  obtain ⟨ha,hb'⟩ := low_signs hm
  have h2 := heq m (by omega) le_rfl
  have h3 : 0 < (v/u).re := pos_of_mul_pos_right h2 (sub_pos.mpr hb').le
  exact (mul_neg_of_neg_of_pos (sub_neg.mpr ha) h3).not_ge h1.le

end Bouhali
end

/-! ## Convolution -/

noncomputable section
namespace Bouhali
open Filter Set MeasureTheory
open scoped Topology

private abbrev mu : Measure ℝ := volume.restrict (Ioc (0:ℝ) 1)

private def triangle (h : ℝ → ℝ) (n : ℕ) (x y : ℝ) :=
  if x ≤ y then x^n * h y else 0

private theorem triInner (h : ℝ → ℝ) (n : ℕ) {y : ℝ} (hy : y ∈ Ioc (0:ℝ) 1) :
    (∫ x, triangle h n x y ∂mu) = y^(n+1) * h y / ((n:ℝ)+1) := by
  have he : (fun x => triangle h n x y) = (Iic y).indicator (fun x => x^n * h y) :=
    by funext x; simp only [triangle,Set.indicator,mem_Iic]
  rw [he,integral_indicator measurableSet_Iic]
  unfold mu
  rw [Measure.restrict_restrict measurableSet_Iic,inter_comm,Ioc_inter_Iic,inf_eq_right.mpr hy.2,
    integral_mul_const,← intervalIntegral.integral_of_le hy.1.le,integral_pow]
  rw [zero_pow (by omega : n+1 ≠ 0),sub_zero]
  ring

private theorem triOuter (h : ℝ → ℝ) (n : ℕ) {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) :
    (∫ y, triangle h n x y ∂mu) = x^n * ∫ y in x..1, h y := by
  have he : triangle h n x = (Ici x).indicator (fun y => x^n * h y) :=
    by funext y; simp only [triangle,Set.indicator,mem_Ici]
  have hi : Ici x ∩ Ioc 0 1 = Icc x 1 := by
    ext y
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hx.1.trans_le h.1,h.2⟩⟩
  rw [he,integral_indicator measurableSet_Ici]
  unfold mu
  rw [Measure.restrict_restrict measurableSet_Ici,hi,integral_Icc_eq_integral_Ioc,
    integral_const_mul,intervalIntegral.integral_of_le hx.2]

private theorem triIntegrable {h : ℝ → ℝ} (n : ℕ) (hh : AEStronglyMeasurable h mu)
    (hi : IntervalIntegrable (fun y => y^(n+1)*h y) volume 0 1) :
    Integrable (Function.uncurry (triangle h n)) (mu.prod mu) := by
  have hm : AEStronglyMeasurable (Function.uncurry (triangle h n)) (mu.prod mu) := by
    let U := {p : ℝ × ℝ | p.1 ≤ p.2}
    have hU : MeasurableSet U := measurableSet_le measurable_fst measurable_snd
    have he : Function.uncurry (triangle h n) =
        U.indicator (fun p => p.1^n*h p.2) := by
      funext p
      simp only [Function.uncurry,triangle,U,Set.indicator,mem_ofPred_eq]
    rw [he]
    exact ((continuous_fst.pow n).aestronglyMeasurable.mul hh.comp_snd).indicator hU
  rw [integrable_prod_iff' hm]
  constructor
  · apply Eventually.of_forall
    intro y
    have he : (fun x => Function.uncurry (triangle h n) (x,y)) =
        (Iic y).indicator (fun x => x^n * h y) :=
      by funext x; simp only [Function.uncurry,triangle,Set.indicator,mem_Iic]
    rw [he]
    exact (((continuous_id.pow n).mul continuous_const).continuousOn.intervalIntegrable_of_Icc
      (μ := volume) zero_le_one).1.indicator measurableSet_Iic
  · apply (hi.1.norm.div_const ((n:ℝ)+1)).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    change ‖y^(n+1)*h y‖ / ((n:ℝ)+1) = ∫ x, ‖triangle h n x y‖ ∂mu
    rw [norm_mul, Real.norm_eq_abs (y^(n+1)), abs_of_nonneg (pow_nonneg hy.1.le _),
      ← triInner (fun u => ‖h u‖) n hy]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    unfold triangle
    split
    · rw [norm_mul,Real.norm_eq_abs (x^n),abs_of_nonneg (pow_nonneg hx.1.le _)]
    · rw [norm_zero]

/-- The Fubini step with its endpoint integrability condition. The input
itself need not be integrable at zero. -/
theorem tail_moment {h : ℝ → ℝ} (n : ℕ)
    (hh : AEStronglyMeasurable h (volume.restrict (Ioc 0 1)))
    (hi : IntervalIntegrable (fun y => y^(n+1)*h y) volume 0 1) :
    IntervalIntegrable (fun x => x^n * ∫ y in x..1, h y) volume 0 1 ∧
    (∫ x in (0:ℝ)..1, x^n * ∫ y in x..1, h y) =
      (∫ y in (0:ℝ)..1, y^(n+1)*h y) / ((n:ℝ)+1) := by
  have htri := triIntegrable n hh hi
  have he : (fun x => ∫ y, triangle h n x y ∂mu) =ᵐ[mu]
      (fun x => x^n * ∫ y in x..1, h y) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact triOuter h n hx
  have he' : (fun y => ∫ x, triangle h n x y ∂mu) =ᵐ[mu]
      (fun y => y^(n+1)*h y / ((n:ℝ)+1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact triInner h n hy
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact htri.integral_prod_left.congr he
  · rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      ← integral_congr_ae he, integral_integral_swap htri, integral_congr_ae he', integral_div]

/-- Those Volterra terms whose input is divided by a power of y. -/
def block (d : ℕ) (f : ℝ → ℝ) (t : ℝ) :=
  t^d * ∫ y in t..1, f y / y^(d+1)

theorem block_moment {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1) (d n : ℕ) :
    IntervalIntegrable (fun t => t^n*block d f t) volume 0 1 ∧
      mm (block d f) n = mm f n / ((n:ℝ)+d+1) := by
  let h := fun t : ℝ => f t / t^(d+1)
  have hm : AEStronglyMeasurable h mu :=
    (hf.1.aemeasurable.div (continuous_id.pow _).aemeasurable).aestronglyMeasurable
  have he : (fun t => t^(n+d+1)*h t) =ᵐ[mu] (fun t => t^n*f t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht' := ht.1.ne'
    unfold h
    rw [Nat.add_assoc,pow_add]
    field_simp
  have hi : IntervalIntegrable (fun t => t^(n+d+1)*h t) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact (hf.continuousOn_mul (continuousOn_id.pow n)).1.congr he.symm
  have hs := tail_moment (n+d) hm hi
  have hval : (∫ t in (0:ℝ)..1, t^(n+d+1)*h t) = mm f n := by
    unfold mm
    rw [intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one]
    exact integral_congr_ae he
  rw [hval,Nat.cast_add] at hs
  unfold mm block
  simp_rw [← mul_assoc,← pow_add]
  exact hs

theorem block_integrable {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1) (d : ℕ) :
    IntervalIntegrable (block d f) volume 0 1 := by
  simpa only [pow_zero, one_mul] using (block_moment hf d 0).1

theorem mm_zero {f : ℝ → ℝ} : mm f 0 = ∫ t in (0:ℝ)..1, f t := by
  simp [mm]

theorem mm_add {f g : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1)
    (hg : IntervalIntegrable g volume 0 1) (x : ℕ) :
    mm (fun t => f t + g t) x = mm f x + mm g x := by
  unfold mm
  simp_rw [mul_add]
  exact intervalIntegral.integral_add (hf.continuousOn_mul (continuousOn_id.pow x))
    (hg.continuousOn_mul (continuousOn_id.pow x))

theorem mm_scale (a : ℝ) (f : ℝ → ℝ) (x : ℕ) :
    mm (fun t => a*f t) x = a * mm f x := by
  unfold mm
  simp_rw [show ∀ t : ℝ, t^x * (a * f t) = a * (t^x * f t) from fun _ => by ring]
  rw [intervalIntegral.integral_const_mul]

theorem ioc_congr {f g : ℝ → ℝ} (h : ∀ t ∈ Ioc (0:ℝ) 1, f t = g t)
    (hi : IntervalIntegrable f volume 0 1) : IntervalIntegrable g volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  apply hi.1.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact h t ht

theorem mm_congr {f g : ℝ → ℝ} (h : ∀ t ∈ Ioc (0:ℝ) 1, f t = g t)
    (x : ℕ) : mm f x = mm g x := by
  unfold mm
  rw [intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [h t ht]

theorem zero_of_mm {f : ℝ → ℝ} (hi : IntervalIntegrable f volume 0 1)
    (h : mm f 0 = 0) : NullMoment f :=
  ⟨hi,(mm_zero.symm.trans h)⟩

theorem one_of_mm {f : ℝ → ℝ} (hi : IntervalIntegrable f volume 0 1)
    (h : mm f 1 = 0) : NullMoment (fun t => t * f t) := by
  refine ⟨hi.continuousOn_mul continuousOn_id,?_⟩
  simpa only [mm,pow_one] using h

theorem two_of_mm {f : ℝ → ℝ} (hi : IntervalIntegrable f volume 0 1)
    (h : mm f 2 = 0) : NullMoment (fun t => t * (t * f t)) := by
  refine ⟨(hi.continuousOn_mul continuousOn_id).continuousOn_mul continuousOn_id,?_⟩
  simpa only [mm,pow_two,mul_assoc] using h

theorem weight_integrable {m : ℕ} (hm : 0 < m) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) :
    IntervalIntegrable (fun t => unitWeight m t * f t) volume 0 1 :=
  hf.continuousOn_mul (by rw [Set.uIcc_of_le zero_le_one]; exact unitWeight_cont hm)

theorem geom_weight {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : 0 ≤ t) :
    (1 - t^m) * unitWeight m t = 1 - t := by
  have hp := geom_pos hm ht
  have hg : geom m t * (t-1) = t^m - 1 := geom_sum_mul t m
  unfold unitWeight
  field_simp
  linarith

/-- Adjacent residue sums for a moment forcing. Only the adjacent decay
of the unknown diagonal is used. -/
theorem moment_probe {m : ℕ} (hm : 0 < m) {f : ℝ → ℝ}
    (hi : IntervalIntegrable f volume 0 1) (F : ℕ → ℝ)
    (hd : Tendsto (fun n => F n - F (n+1)) atTop (𝓝 0))
    (he : ∀ n, F n - F (n+m) = mm f n) :
    ∀ n, F n - F (n+1) = mm (fun t => unitWeight m t * f t) n := by
  let P := mm (fun t => unitWeight m t * f t)
  have hP := mm_tends (weight_integrable hm hi)
  have hp : ∀ n, P n - P (n+m) = mm f n - mm f (n+1) := by
    intro n
    unfold P
    rw [mm_diff (weight_integrable hm hi), mm_diff hi]
    apply mm_congr
    intro t ht
    rw [← mul_assoc,geom_weight hm ht.1.le,pow_one]
  have h1 : Tendsto (fun n => ((F n - F (n+1):ℝ):ℂ)) atTop (𝓝 0) := by
    have ht := Complex.continuous_ofReal.continuousAt.tendsto.comp hd
    rw [Complex.ofReal_zero] at ht
    exact ht
  have h2 : Tendsto (fun n => (P n:ℂ)) atTop (𝓝 0) := by
    have ht := Complex.continuous_ofReal.continuousAt.tendsto.comp hP
    rw [Complex.ofReal_zero] at ht
    exact ht
  have h := decay_unique hm h1 h2 (by
    intro n
    rw [← Complex.ofReal_sub,← Complex.ofReal_sub,hp]
    apply congrArg Complex.ofReal
    rw [show n+m+1 = n+1+m by omega,← he,← he]
    ring)
  exact fun n => Complex.ofReal_injective (congrFun h n)

def R (m n : ℕ) (t : ℝ) := geom n t * unitWeight m t

theorem R_cont {m : ℕ} (hm : 0 < m) (n : ℕ) :
    ContinuousOn (R m n) (Icc 0 1) :=
  (geom_cont n).continuousOn.mul (unitWeight_cont hm)

theorem R_int {m : ℕ} (hm : 0 < m) (n : ℕ) :
    IntervalIntegrable (R m n) volume 0 1 :=
  (R_cont hm n).intervalIntegrable_of_Icc zero_le_one

theorem R_moment {m : ℕ} (hm : 0 < m) (n x : ℕ) :
    mm (R m n) x = -H m n x := by
  rw [H_moment hm, neg_neg]
  rfl

end Bouhali
end

/-! ## Trace -/

noncomputable section
namespace Bouhali
open Filter Set MeasureTheory Mellin
open scoped Topology

def traceR (m : ℕ) (a b : ℝ) (t : ℝ) :=
  a * R m (m+1) t + b * R m (m+2) t

def traceK (m : ℕ) (a b c : ℝ) (t : ℝ) :=
  (-2*c*t - traceR m a b t) + 2*block 1 (traceR m a b) t

def traceH (m : ℕ) (a b c : ℝ) (x : ℕ) :=
  (x:ℝ) / (x+2) * (c + a*H m (m+1) x + b*H m (m+2) x)

private theorem traceR_int {m : ℕ} (hm : 0 < m) (a b : ℝ) :
    IntervalIntegrable (traceR m a b) volume 0 1 :=
  ((R_int hm (m+1)).const_mul a).add ((R_int hm (m+2)).const_mul b)

private theorem traceK_int {m : ℕ} (hm : 0 < m) (a b c : ℝ) :
    IntervalIntegrable (traceK m a b c) volume 0 1 := by
  have hid : IntervalIntegrable (fun t : ℝ => t) volume 0 1 :=
    continuous_id.intervalIntegrable _ _
  exact ((hid.const_mul (-2*c)).sub (traceR_int hm a b)).add
    ((block_integrable (traceR_int hm a b) 1).const_mul 2)

private theorem trace_h_moment {m : ℕ} (hm : 0 < m) (a b c : ℝ) (x : ℕ) :
    traceH m a b c x = c + mm (traceK m a b c) x := by
  have hid : IntervalIntegrable (fun t : ℝ => t) volume 0 1 :=
    continuous_id.intervalIntegrable _ _
  have hR := traceR_int hm a b
  have hr : mm (traceR m a b) x = a * (-H m (m+1) x) + b * (-H m (m+2) x) := by
    unfold traceR
    rw [mm_add ((R_int hm _).const_mul a) ((R_int hm _).const_mul b),mm_scale,mm_scale,
      R_moment hm,R_moment hm]
  have ht : mm (fun t => t) x = 1 / ((x:ℝ)+2) := by
    have he := mm_power (fun _ => 1) x 1
    rw [mm_one,Nat.cast_add,Nat.cast_one,show (x:ℝ)+1+1 = x+2 by ring] at he
    simpa only [pow_one,mul_one] using he
  unfold traceK traceH
  rw [mm_add ((hid.const_mul (-2*c)).sub hR) ((block_integrable hR 1).const_mul 2),
    mm_sub (hid.const_mul (-2*c)) hR,mm_scale,mm_scale,ht,
    (block_moment hR 1 x).2,hr,Nat.cast_one,show (x:ℝ)+1+1 = x+2 by ring]
  field_simp
  ring

private theorem trace_num {m : ℕ} (hm : 0 < m) (a b : ℝ)
    {t : ℝ} (ht : 0 < t) :
    traceNumerator m (a+b) b t = t * traceR m a b t := by
  have hp := geom_pos hm ht.le
  have h1 : geom (m+1) t = geom m t + t^m := Finset.sum_range_succ _ _
  have h2 : geom (m+2) t = geom (m+1) t + t^(m+1) := Finset.sum_range_succ _ _
  unfold traceNumerator extra traceR R unitWeight
  rw [h2,h1,pow_succ]
  field_simp
  ring

private theorem trace_formula {m : ℕ} (hm : 0 < m) (a b c : ℝ)
    {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) :
    traceK m a b c t = t * traceQuotient m (a+b) b c t := by
  have hint : (∫ y in t..1, traceNumerator m (a+b) b y / y^3) =
      ∫ y in t..1, traceR m a b y / y^(1+1:ℕ) := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le ht.2]
    intro y hy
    have hp := ht.1.trans_le hy.1
    simp only [trace_num hm a b hp]
    field_simp
    ring
  unfold traceK traceQuotient block
  rw [hint,trace_num hm a b ht.1,pow_one]
  have hp := ht.1
  field_simp

/-- Converts the q=0 residue recurrences into vanishing integrals and
excludes the trace combination whenever enough initial entries vanish. -/
theorem trace_obstruction {m : ℕ} (hm : 3 ≤ m) (a b c : ℝ)
    (hab : a ≠ 0 ∨ b ≠ 0) (hcase : b ≠ 0 → 4 ≤ m)
    (F : ℕ → ℝ) (hd : Tendsto (fun x => F x - F (x+1)) atTop (𝓝 0))
    (hz : ∀ x < m, F x = 0)
    (he : ∀ x, F x - F (x+m) = traceH m a b c x - traceH m a b c (x+1)) : False := by
  have hm0 : 0 < m := by omega
  let K := traceK m a b c
  let w := fun t : ℝ => unitWeight m t * (1-t) * t
  let P := fun t => w t * traceQuotient m (a+b) b c t
  let f := fun t => (1-t^1) * K t
  have hi : IntervalIntegrable f volume 0 1 :=
    (traceK_int hm0 a b c).continuousOn_mul (continuousOn_const.sub (continuousOn_id.pow 1))
  have hF : ∀ x, F x - F (x+m) = mm f x := by
    intro x
    rw [he,trace_h_moment hm0,trace_h_moment hm0,add_sub_add_left_eq_sub,
      mm_diff (traceK_int hm0 a b c)]
  have hQ := moment_probe hm0 hi F hd hF
  have hp : ∀ t ∈ Ioc (0:ℝ) 1, unitWeight m t * f t = P t := by
    intro t ht
    unfold f K P w
    rw [pow_one,trace_formula hm0 a b c ht]
    ring
  have hiP := ioc_congr hp (weight_integrable hm0 hi)
  have hzP : ∀ x : ℕ, x+1 < m → mm P x = 0 := by
    intro x hx
    rw [← mm_congr hp,← hQ,hz _ (by omega),hz _ hx,sub_zero]
  have hwp : ∀ t ∈ Ioo (0:ℝ) 1, 0 < w t := fun t ht =>
    mul_pos (mul_pos (one_div_pos.mpr (geom_pos hm0 ht.1.le)) (sub_pos.mpr ht.2)) ht.1
  have hcP : ContinuousOn P (Ioo 0 1) := by
    have hwc : ContinuousOn w (Ioo 0 1) :=
      (((unitWeight_cont hm0).mono Ioo_subset_Icc_self).mul
        (continuousOn_const.sub continuousOn_id)).mul continuousOn_id
    exact hwc.mul (fun t ht => (traceDeriv hm0 (a+b) b c ht).continuousAt.continuousWithinAt)
  have hne : a+b ≠ 0 ∨ b ≠ 0 := by
    by_cases hb : b = 0
    · left
      rw [hb,add_zero]
      exact hab.resolve_right (not_not.mpr hb)
    exact Or.inr hb
  apply linear_density_obstruction hm0 (a+b) b c hne hwp hcP
    (zero_of_mm hiP (hzP 0 (by omega))) (one_of_mm hiP (hzP 1 (by omega)))
  intro hb
  exact two_of_mm hiP (hzP 2 (by have := hcase hb; omega))

def shiftD (q x : ℕ) : ℝ := 1 / ((x:ℝ)+q+1) - 1/((x:ℝ)+1)

theorem part_zero (A : ℤ → ℤ → ℂ) (q x : ℕ) (hx : 1 ≤ x) :
    part A q x 0 = (shiftD q x:ℂ) * A q x := by
  have hx1 : (x:ℂ)+1 ≠ 0 := by exact_mod_cast (show x+1 ≠ 0 by omega)
  have hx2 : (x:ℂ)+q+1 ≠ 0 := by exact_mod_cast (show x+q+1 ≠ 0 by omega)
  unfold part shiftD
  rw [if_pos (show ((0:ℕ):ℤ) < x by omega)]
  simp only [Nat.cast_zero,add_zero,sub_zero]
  push_cast
  field_simp
  ring

theorem part_one (A : ℤ → ℤ → ℂ) (q x : ℕ) (hx : 1 ≤ x) :
    part A q x 1 = (((x:ℂ)-1)/(x+1))*A (↑(q+1:ℕ)) (↑(x-1:ℕ)) -
      (((x:ℂ)+q)/(x+q+2))*A (↑(q+1:ℕ)) x := by
  unfold part
  rw [Nat.cast_sub hx,Nat.cast_add,Nat.cast_one]
  have hi : (if (1:ℤ) < ↑x then ((↑((x:ℤ)-1):ℂ) / ↑((x:ℤ)+1)) *
      A (↑q+1) (↑x-1) else 0) =
      ((↑((x:ℤ)-1):ℂ) / ↑((x:ℤ)+1)) * A (↑q+1) (↑x-1) := by
    split
    · rfl
    · rw [show (x:ℤ)-1 = 0 by omega,Int.cast_zero,zero_div,zero_mul]
  rw [hi]
  push_cast
  rw [show (x:ℂ)+q+1+1 = (x:ℂ)+q+2 by ring]

theorem linear_sum {N : ℤ} {b : ℕ → ℂ} {A : ℤ → ℤ → ℂ}
    (hb : ∀ j, 2 ≤ j → b j = 0) {q : ℤ} (hq : q < N) (x : ℤ) :
    (∑ j ∈ Finset.range (N-q+1).toNat, b j * part A q x j) =
      b 0 * part A q x 0 + b 1 * part A q x 1 := by
  have he : (∑ j ∈ Finset.range (N-q+1).toNat, b j * part A q x j) =
      ∑ j ∈ Finset.range 2, b j * part A q x j := by
    symm
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro j _ hj
    rw [hb j (le_of_not_gt (mt Finset.mem_range.mpr hj)), zero_mul]
  rw [he,Finset.sum_range_succ,Finset.sum_range_one]

theorem H_mul_tends {m : ℕ} (hm : 0 < m) (q : ℕ) (z : ℂ) :
    Tendsto (fun x => (H m q x:ℂ) * z) atTop (𝓝 0) := by
  have ht := (Complex.continuous_ofReal.continuousAt.tendsto.comp (H_tends hm q)).mul_const z
  rw [Complex.ofReal_zero,zero_mul] at ht
  exact ht

theorem top_formula {m N : ℕ} (hm : 3 ≤ m) (hn : m < N)
    {b : ℕ → ℂ} {A : ℤ → ℤ → ℂ} (hr : Radial A) (he : MatrixEquation m N b A) :
    ∃ c : ℂ, ∀ x : ℕ, 1 ≤ x →
      A (↑N-↑m) x = c + (H m N x:ℂ) * (b 0 * A N 1) := by
  have hm0 : 0 < m := by omega
  have hc := unforced (m := ↑m) (by omega) hr he (n := ↑N)
    (by omega) (a := 1) le_rfl (by omega)
  let p := fun x => (H m N x:ℂ) * (b 0 * A N 1)
  have hs : ∀ x : ℕ, 1 ≤ x → realEntry A (↑N-↑m) x - realEntry A (↑N-↑m) (x+m) =
      p x - p (x+m) := by
    intro x hx
    have hh := he N x (by omega) (by omega)
    rw [sub_self,zero_add,Int.toNat_one,Finset.sum_range_one,part_zero A N x hx,
      hc _ (by omega)] at hh
    unfold realEntry p
    rw [if_pos (show (0:ℤ)<↑(x+m:ℕ)+(↑N-↑m) by omega),Nat.cast_add,hh,
      ← sub_mul,← Complex.ofReal_sub,H_step hm0]
    unfold shiftD
    ring
  refine ⟨realEntry A (↑N-↑m) 1 - p 1, fun x hx => ?_⟩
  have hh := solve_entry hm0 hr (H_mul_tends hm0 N (b 0 * A N 1)) hs x hx
  change realEntry A (↑N-↑m) x - p x = _ at hh
  have hxA : realEntry A (↑N-↑m) x = A (↑N-↑m) x := if_pos (by omega)
  rw [hxA] at hh
  exact sub_eq_iff_eq_add.mp hh

theorem first_formula {m N : ℕ} (hm : 3 ≤ m) (hn : m < N) (hu : N ≤ m+2)
    {b : ℕ → ℂ} {A : ℤ → ℤ → ℂ} (hr : Radial A) (he : MatrixEquation m N b A) :
    ∃ c : ℂ, ∀ x : ℕ, 1 ≤ x →
      A 1 x = c + (H m (m+1) x:ℂ) * (b 0 * A (↑m+1) 1) +
        (H m (m+2) x:ℂ) * (if N = m+2 then 2*b 1*A N 1 else 0) := by
  by_cases hN : N = m+2
  swap
  · obtain ⟨c,hc⟩ := top_formula hm hn hr he
    refine ⟨c, fun x hx => ?_⟩
    rw [if_neg hN,mul_zero,add_zero]
    have h := hc x hx
    rw [show (N:ℤ)-m = 1 by omega,show N = m+1 by omega,Nat.cast_add,Nat.cast_one] at h
    exact h
  have hm0 : 0 < m := by omega
  let a := b 0 * A (↑m+1) 1
  let d := 2*b 1*A N 1
  let p := fun x => (H m (m+1) x:ℂ)*a + (H m (m+2) x:ℂ)*d
  have hp : Tendsto p atTop (𝓝 0) := by
    have ht := (H_mul_tends hm0 (m+1) a).add (H_mul_tends hm0 (m+2) d)
    rw [add_zero] at ht
    exact ht
  have hc := unforced (m := ↑m) (by omega) hr he (n := ↑N)
    (by omega) (a := 1) le_rfl (by omega)
  have hc' := unforced (m := ↑m) (by omega) hr he (n := ↑m+1)
    (by omega) (a := 1) le_rfl (by omega)
  have hs : ∀ x : ℕ, 1 ≤ x → realEntry A 1 x - realEntry A 1 (x+m) = p x - p (x+m) := by
    intro x hx
    have hh := he (↑(m+1:ℕ)) x (by omega) (by omega)
    rw [show ((N:ℤ)-↑(m+1:ℕ)+1).toNat = 2 by omega,Finset.sum_range_succ,
      Finset.sum_range_one,part_zero A _ _ hx,part_one A _ _ hx,
      show (↑(m+1:ℕ):ℤ)-↑m = 1 by omega,show m+1+1 = N by omega] at hh
    have h4 : A (↑(m+1:ℕ)) x = A (↑m+1) 1 := by
      rw [Nat.cast_add,Nat.cast_one]
      exact hc' _ (by omega)
    have h5 : (((x:ℂ)-1)/(x+1))*A (↑N) (↑(x-1:ℕ)) = (((x:ℂ)-1)/(x+1))*A N 1 := by
      by_cases h : x = 1
      · simp [h]
      rw [hc _ (by omega)]
    rw [h4,h5,hc (↑x) (by omega)] at hh
    unfold realEntry p
    rw [if_pos (show (0:ℤ) < ↑(x+m:ℕ)+1 by omega),Nat.cast_add,hh,
      add_sub_add_comm,← sub_mul,← sub_mul,← sub_mul,← Complex.ofReal_sub,← Complex.ofReal_sub,
      H_step hm0,H_step hm0]
    unfold a d shiftD
    push_cast
    have hx1 : (x:ℂ)+1 ≠ 0 := by exact_mod_cast (show x+1 ≠ 0 by omega)
    have hx2 : (x:ℂ)+(m+1)+2 ≠ 0 := by exact_mod_cast (show x+(m+1)+2 ≠ 0 by omega)
    rw [show (x:ℂ)+(m+2)+1 = (x:ℂ)+(m+1)+2 by ring]
    have hx3 : (x:ℂ)+(m+1)+1 ≠ 0 := by exact_mod_cast (show x+(m+1)+1 ≠ 0 by omega)
    field_simp
    ring
  refine ⟨realEntry A 1 1 - p 1, fun x hx => ?_⟩
  have hh := solve_entry hm0 hr hp hs x hx
  rw [show realEntry A 1 x = A 1 x by exact if_pos (by omega)] at hh
  rw [if_pos hN,add_assoc (realEntry A 1 1 - p 1)]
  exact sub_eq_iff_eq_add.mp hh

/-- The normalized q=0 recurrence, retained before the small row-count
exception. The scale can be any nonzero complex number. -/
theorem trace_system {m N : ℕ} (hm : 3 ≤ m) (hn : m < N) (hu : N ≤ m+2)
    {b : ℕ → ℂ} {A : ℤ → ℤ → ℂ} (hr : Radial A) (he : MatrixEquation m N b A)
    (hc : A N 1 ≠ 0) (h1 : b 1 ≠ 0) (s : ℂ) :
    ∃ c : ℝ, ∃ F : ℕ → ℝ, Tendsto (fun x => F x - F (x+1)) atTop (𝓝 0) ∧
      (∀ x < m, F x = 0) ∧
      ∀ x, F x - F (x+m) =
        traceH m ((b 0 * A (↑m+1) 1) / s).re
          ((if N = m+2 then 2*b 1*A N 1 else 0) / s).re c x -
        traceH m ((b 0 * A (↑m+1) 1) / s).re
          ((if N = m+2 then 2*b 1*A N 1 else 0) / s).re c (x+1) := by
  have hlin := upper_forces_linear (m := ↑m) (N := ↑N) (by omega) (by omega) hr he hc
  obtain ⟨c,hc'⟩ := first_formula hm hn hu hr he
  let a := b 0 * A (↑m+1) 1
  let d := if N = m+2 then 2*b 1*A N 1 else 0
  let f := fun x : ℕ => realEntry A (-(m:ℤ)) (x+1)
  let h := fun x : ℕ => ((x:ℂ)/(x+2)) * A 1 x
  have hnorm (x : ℕ) : (h x / s).re = traceH m (a/s).re (d/s).re (c/s).re x := by
    by_cases hx : x = 0
    · simp [hx,h,traceH]
    have hx' : 1 ≤ x := by omega
    have hf : h x / s = ((↑((x:ℝ)/(x+2)):ℂ) *
        (c/s + (H m (m+1) x:ℂ)*(a/s) + (H m (m+2) x:ℂ)*(d/s))) := by
      unfold h a d
      rw [hc' x hx']
      push_cast
      ring
    rw [hf,Complex.re_ofReal_mul,Complex.add_re,Complex.add_re,
      Complex.re_ofReal_mul,Complex.re_ofReal_mul]
    unfold traceH
    ring
  have heq (k : ℕ) : f k - f (k+m) = b 1 * (h k - h (k+1)) := by
    have hr0 := he 0 (↑(k+1:ℕ)) (by omega) (by omega)
    rw [linear_sum hlin (by omega : (0:ℤ)<N),zero_sub] at hr0
    have hz : part A 0 (↑(k+1:ℕ)) 0 = 0 := by simp [part]
    rw [hz,mul_zero,zero_add] at hr0
    unfold f realEntry
    rw [if_pos (show (0:ℤ) < ↑(k+m+1:ℕ)+ -↑m by omega),
      show (↑(k+m+1:ℕ):ℤ) = ↑(k+1:ℕ)+↑m by omega,hr0]
    have hp := part_one A 0 (k+1) (by omega)
    simp only [Nat.cast_zero,zero_add,add_zero,Nat.add_sub_cancel] at hp
    rw [hp]
    unfold h
    push_cast
    rw [add_sub_cancel_right, show (k:ℂ)+1+1 = (k:ℂ)+2 by ring]
  let F := fun x => (f x / b 1 / s).re
  refine ⟨(c/s).re, F, ?_, ?_, ?_⟩
  · have ht := (((entry_smooth hr (-(m:ℤ))).comp
      (tendsto_add_atTop_nat 1)).div_const (b 1)).div_const s
    rw [zero_div,zero_div] at ht
    have ht' := Complex.continuous_re.continuousAt.tendsto.comp ht
    rw [Complex.zero_re] at ht'
    apply ht'.congr
    intro k
    simp only [Function.comp_apply,F,f,sub_div,Complex.sub_re]
  · intro x hx
    have hz : f x = 0 := if_neg (show ¬(0:ℤ) < ↑(x+1:ℕ) + -↑m by omega)
    simp [F,hz]
  · intro x
    change (f x / b 1 / s).re - (f (x+m) / b 1 / s).re = _
    rw [← Complex.sub_re,← sub_div,← sub_div,heq x,mul_div_cancel_left₀ _ h1,
      sub_div,Complex.sub_re,hnorm,hnorm]

/-- Exclusion for nonconstant linear g with m−1 available trace moments.
The argument needs just two moments when N=m+1. -/
theorem no_linear_above {m N : ℕ} (hm : 3 ≤ m) (hn : m < N)
    {b : ℕ → ℂ} {A : ℤ → ℤ → ℂ} (hr : Radial A) (he : MatrixEquation m N b A)
    (hc : A N 1 ≠ 0) (h0 : b 0 ≠ 0) (h1 : b 1 ≠ 0)
    (hcase : N = m+2 → 4 ≤ m) : False := by
  have hu : N ≤ m+2 := by
    have h := upper_bound (m := ↑m) (N := ↑N) (by omega) hr he h0 hc
    omega
  by_cases hN : N = m+2
  · let s := 2*b 1*A N 1
    have hs : s ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) h1) hc
    obtain ⟨c,F,hd,hz,hh⟩ := trace_system hm hn hu hr he hc h1 s
    simp only [if_pos hN, show 2*b 1*A N 1 = s by rfl,div_self hs,Complex.one_re] at hh
    exact trace_obstruction hm _ 1 c (.inr one_ne_zero) (fun _ => hcase hN) F hd hz hh
  · have htop : (N:ℤ) = ↑m+1 := by omega
    have hs : b 0 * A (↑m+1) 1 ≠ 0 := by rw [← htop]; exact mul_ne_zero h0 hc
    obtain ⟨c,F,hd,hz,hh⟩ := trace_system hm hn hu hr he hc h1 (b 0 * A (↑m+1) 1)
    simp only [if_neg hN,zero_div,Complex.zero_re,div_self hs,Complex.one_re] at hh
    exact trace_obstruction hm 1 0 c (.inl one_ne_zero)
      (fun h => (h rfl).elim) F hd hz hh

end Bouhali
end

/-! ## Constant -/

noncomputable section
namespace Bouhali
open Filter Set MeasureTheory Mellin
open scoped Topology

def tail (u : ℝ → ℝ) (x : ℝ) := ∫ y in x..1, u y
def ratioU (s : ℕ) (u : ℝ → ℝ) (t : ℝ) := volterra s u t / (1-t^s)

private theorem contTail {u : ℝ → ℝ} (hu : ContinuousOn u (Ioc 0 1)) :
    ContinuousOn (tail u) (Ioc 0 1) := by
  intro x hx
  have h : 0 < x/2 := by linarith [hx.1]
  have h' : x/2 < x := by linarith [hx.1]
  have hc := tailCont hu h (h'.le.trans hx.2) x ⟨h'.le,hx.2⟩
  apply hc.mono_of_mem_nhdsWithin
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h')]
    with y hy hy'
  exact ⟨le_of_lt hy',hy.2⟩

private theorem contVolterra (s : ℕ) {u : ℝ → ℝ} (hu : ContinuousOn u (Ioc 0 1)) :
    ContinuousOn (volterra s u) (Ioc 0 1) :=
  (contTail ((continuousOn_id.pow s).mul hu)).sub
    ((continuousOn_id.pow s).mul (contTail hu))

private theorem boundsU {s : ℕ} (hs : 0 < s) {u : ℝ → ℝ} (hu : ContinuousOn u (Ioc 0 1))
    (hpos : ∀ t ∈ Ioc (0:ℝ) 1, 0 ≤ u t) {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) :
    0 ≤ ratioU s u x ∧ ratioU s u x ≤ tail (fun y => y^s * u y) x := by
  rcases hx.2.eq_or_lt with heq | hlt
  · subst x
    simp [ratioU,tail,volterra]
  have hp := sub_pos.mpr (pow_lt_one₀ hx.1.le hlt hs.ne')
  have hi : IntervalIntegrable u volume x 1 :=
    (hu.mono (Icc_subset_Ioc hx.1 le_rfl)).intervalIntegrable_of_Icc hx.2
  have hj : IntervalIntegrable (fun y => y^s*u y) volume x 1 :=
    hi.continuousOn_mul (continuousOn_id.pow s)
  have h1 : x^s * (∫ y in x..1,u y) ≤ ∫ y in x..1,y^s*u y := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hx.2 (hi.const_mul _) hj
    intro y hy
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx.1.le hy.1 s)
      (hpos y ⟨hx.1.trans_le hy.1,hy.2⟩)
  have h2 : (∫ y in x..1,y^s*u y) ≤ ∫ y in x..1,u y := by
    apply intervalIntegral.integral_mono_on hx.2 hj hi
    intro y hy
    have hy0 := hx.1.trans_le hy.1
    exact mul_le_of_le_one_left (hpos y ⟨hy0,hy.2⟩) (pow_le_one₀ hy0.le hy.2)
  unfold ratioU volterra tail
  refine ⟨div_nonneg (sub_nonneg.mpr h1) hp.le,(div_le_iff₀ hp).mpr ?_⟩
  nlinarith only [mul_le_mul_of_nonneg_left h2 (pow_pos hx.1 s).le]

private theorem contU {s : ℕ} (hs : 0 < s) {u : ℝ → ℝ} (hu : ContinuousOn u (Ioc 0 1))
    (hpos : ∀ t ∈ Ioc (0:ℝ) 1, 0 ≤ u t) : ContinuousOn (ratioU s u) (Ioc 0 1) := by
  intro x hx
  rcases hx.2.eq_or_lt with heq | hlt
  · subst x
    have hc := contTail (u := fun y => y^s * u y) ((continuousOn_id.pow s).mul hu)
      1 (show (1:ℝ) ∈ Ioc (0:ℝ) 1 from ⟨one_pos,le_rfl⟩)
    have ht : Tendsto (tail (fun y => y^s * u y)) (𝓝[Ioc 0 1] (1:ℝ)) (𝓝 0) := by
      simpa only [ContinuousWithinAt, tail, intervalIntegral.integral_same] using hc
    change Tendsto (ratioU s u) _ (𝓝 (ratioU s u 1))
    rw [show ratioU s u 1 = 0 by simp [ratioU]]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    · filter_upwards [self_mem_nhdsWithin] with t ht' using (boundsU hs hu hpos ht').1
    · filter_upwards [self_mem_nhdsWithin] with t ht' using (boundsU hs hu hpos ht').2
  · exact (contVolterra s hu x hx).div
      (continuousWithinAt_const.sub (continuousWithinAt_id.pow s))
      (sub_pos.mpr (pow_lt_one₀ hx.1.le hlt hs.ne')).ne'

private theorem tail_block {s : ℕ} {f : ℝ → ℝ} {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) :
    tail (fun y => y^s*(f y/y^(s+1))) x = block 0 f x := by
  unfold tail block
  rw [pow_zero,one_mul]
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le hx.2]
  intro y hy
  have hy0 := hx.1.trans_le hy.1
  dsimp
  rw [pow_succ]
  field_simp

theorem volterra_block {s : ℕ} {f : ℝ → ℝ} {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) :
    volterra s (fun y => f y/y^(s+1)) x = block 0 f x - block s f x := by
  rw [← tail_block (s := s) hx]
  rfl

private theorem U_integrable {s : ℕ} (hs : 0 < s) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) (hp : ∀ t ∈ Ioc (0:ℝ) 1, 0 < f t) :
    IntervalIntegrable (ratioU s (fun y => f y / y^(s+1))) volume 0 1 := by
  let u := fun y => f y/y^(s+1)
  have hu : ContinuousOn u (Ioc 0 1) :=
    (hf.mono Ioc_subset_Icc_self).div (continuousOn_id.pow _) fun _ ht =>
      pow_ne_zero _ ht.1.ne'
  have hp' : ∀ t ∈ Ioc (0:ℝ) 1, 0 ≤ u t := fun t ht =>
    (div_pos (hp t ht) (pow_pos ht.1 _)).le
  have hi := block_integrable (hf.intervalIntegrable_of_Icc zero_le_one (μ := volume)) 0
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine hi.1.mono' ((contU hs hu hp').aestronglyMeasurable measurableSet_Ioc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  obtain ⟨h0,h1⟩ := boundsU hs hu hp' ht
  rw [Real.norm_eq_abs,abs_of_nonneg h0]
  exact h1.trans_eq (tail_block (s := s) ht)

/-- First normalized radial density in the constant case. -/
def firstV (m s N : ℕ) (a : ℝ) (t : ℝ) :=
  R m s t * (ratioU s (fun y => R m N y / y^(s+1)) t - a)

private theorem Rpos {m N : ℕ} (hm : 0 < m) (hN : 0 < N)
    {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) : 0 < R m N t :=
  mul_pos (geom_pos hN ht.1.le) (one_div_pos.mpr (geom_pos hm ht.1.le))

theorem firstV_int {m s N : ℕ} (hm : 0 < m) (hs : 0 < s) (hN : 0 < N) (a : ℝ) :
    IntervalIntegrable (firstV m s N a) volume 0 1 := by
  have hu := U_integrable hs (R_cont hm N) (fun _ ht => Rpos hm hN ht)
  exact (hu.sub intervalIntegrable_const).continuousOn_mul
    (by rw [Set.uIcc_of_le zero_le_one]; exact R_cont hm s)

theorem firstV_cont {m s N : ℕ} (hm : 0 < m) (hs : 0 < s) (hN : 0 < N) (a : ℝ) :
    ContinuousOn (firstV m s N a) (Ioc 0 1) := by
  have hu : ContinuousOn (fun y => R m N y / y^(s+1)) (Ioc 0 1) :=
    ((R_cont hm N).mono Ioc_subset_Icc_self).div (continuousOn_id.pow _) fun _ ht =>
      pow_ne_zero _ ht.1.ne'
  have hpos := fun t (ht : t ∈ Ioc (0:ℝ) 1) =>
    (div_pos (Rpos hm hN ht) (pow_pos ht.1 (s+1))).le
  exact ((R_cont hm s).mono Ioc_subset_Icc_self).mul
    ((contU hs hu hpos).sub continuousOn_const)

theorem firstV_unique {m s N : ℕ} (hm : 0 < m) (hs : 0 < s) (hN : 0 < N) (a : ℝ)
    {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y < 1)
    (hx0 : firstV m s N a x / x = 0) (hy0 : firstV m s N a y / y = 0) : False := by
  let u := fun t => R m N t / t^(s+1)
  have hu : ContinuousOn u (Ioc 0 1) :=
    ((R_cont hm N).mono Ioc_subset_Icc_self).div (continuousOn_id.pow _) fun _ ht =>
      pow_ne_zero _ ht.1.ne'
  have hdec : StrictAntiOn (ratioU s u) (Ioo 0 1) :=
    convolution_ratio_decreases hs hu
      (fun _ ht => div_pos (Rpos hm hN ⟨ht.1,ht.2.le⟩) (pow_pos ht.1 _))
  have hy0' := hx.trans hxy
  have hxy' := hxy.trans hy
  have he1 : ratioU s u x = a := sub_eq_zero.mp <|
    (mul_eq_zero.mp ((div_eq_zero_iff.mp hx0).resolve_right hx.ne')).resolve_left
      (Rpos hm hs ⟨hx,hxy'.le⟩).ne'
  have he2 : ratioU s u y = a := sub_eq_zero.mp <|
    (mul_eq_zero.mp ((div_eq_zero_iff.mp hy0).resolve_right hy0'.ne')).resolve_left
      (Rpos hm hs ⟨hy0',hy.le⟩).ne'
  exact (hdec ⟨hx,hxy'⟩ ⟨hy0',hy⟩ hxy).ne (he2.trans he1.symm)

private theorem Rprod {m s : ℕ} (hm : 0 < m) {t : ℝ} (ht : 0 < t) :
    (1-t^m)*R m s t = 1-t^s := by
  have hh : geom s t * (t-1) = t^s - 1 := geom_sum_mul t s
  unfold R
  rw [mul_left_comm,geom_weight hm ht.le]
  linarith

private theorem firstV_identity {m s N : ℕ} (hm : 0 < m) (hs : 0 < s) (a : ℝ)
    {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) :
    (1-t^m)*firstV m s N a t =
      (block 0 (R m N) t - block s (R m N) t) - a*(1-t^s) := by
  rcases ht.2.eq_or_lt with h | h
  · subst t
    simp [block]
  have hp := sub_pos.mpr (pow_lt_one₀ ht.1.le h hs.ne')
  unfold firstV ratioU
  rw [← mul_assoc,Rprod hm ht.1,volterra_block ht,mul_sub,mul_div_cancel₀ _ hp.ne',mul_comm a]

private theorem powInt (n : ℕ) :
    IntervalIntegrable (fun t : ℝ => 1 - t^n) volume 0 1 :=
  (continuous_const.sub (continuous_id.pow n)).intervalIntegrable _ _

private theorem powMoment (n x : ℕ) :
    mm (fun t => 1-t^n) x = -shiftD n x := by
  have he := mm_diff (f := fun _ => 1) intervalIntegrable_const x n
  simp only [mm_one,Nat.cast_add,mul_one] at he
  rw [← he]
  unfold shiftD
  ring

theorem firstV_step {m s N : ℕ} (hm : 0 < m) (hs : 0 < s) (hN : 0 < N)
    (a : ℝ) (x : ℕ) :
    mm (firstV m s N a) x - mm (firstV m s N a) (x+m) =
      shiftD s x * (a + H m N x) := by
  have hr := R_int hm N
  rw [mm_diff (firstV_int hm hs hN a),
    mm_congr (f := fun t => (1-t^m)*firstV m s N a t)
      (g := fun t => (block 0 (R m N) t - block s (R m N) t) - a*(1-t^s))
      (fun t ht => firstV_identity hm hs a ht),
    mm_sub ((block_integrable hr 0).sub (block_integrable hr s)) ((powInt s).const_mul a),
    mm_sub (block_integrable hr 0) (block_integrable hr s),mm_scale,
    powMoment,(block_moment hr 0 x).2,(block_moment hr s x).2,R_moment hm,
    Nat.cast_zero,add_zero]
  unfold shiftD
  ring

private theorem last_identity (d : ℕ) (b : ℝ) (v : ℝ → ℝ)
    {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) :
    lastDensity d b (fun y => v y / y) t =
      b*(1-t^d) + (block 0 (fun y => y^d * v y) t - block d (fun y => y^d*v y) t) := by
  rw [← volterra_block ht]
  have he : (fun y : ℝ => y^d * v y / y^(d+1)) = (fun y => v y / y) := by
    funext y
    by_cases hy : y = 0
    · simp [hy]
    rw [pow_succ]
    field_simp
  rw [he]
  rfl

private theorem lastFacts (d : ℕ) (b : ℝ) {v : ℝ → ℝ}
    (hv : IntervalIntegrable v volume 0 1) :
    IntervalIntegrable (lastDensity d b (fun y => v y/y)) volume 0 1 ∧
    ∀ x, mm (lastDensity d b (fun y => v y/y)) x =
      -shiftD d x * (b + mm v (x+d)) := by
  let g := fun y => y^d * v y
  have hi : IntervalIntegrable g volume 0 1 := hv.continuousOn_mul (continuousOn_id.pow d)
  have h0 := block_integrable hi 0
  have hd := block_integrable hi d
  constructor
  · exact ioc_congr (fun _ ht => (last_identity d b v ht).symm)
      (((powInt d).const_mul b).add (h0.sub hd))
  intro x
  rw [mm_congr (fun _ ht => last_identity d b v ht) x,
    mm_add ((powInt d).const_mul b) (h0.sub hd),mm_scale,powMoment,mm_sub h0 hd,
    (block_moment hi 0 x).2,(block_moment hi d x).2,Nat.cast_zero,add_zero]
  unfold g
  rw [mm_power]
  unfold shiftD
  ring

theorem constant_probe {m s N d : ℕ} (hm : 3 ≤ m) (hs : 0 < s) (hN : 0 < N)
    (hd : 0 < d) (a b : ℝ) (F : ℕ → ℝ)
    (hlim : Tendsto (fun k => F k - F (k+1)) atTop (𝓝 0))
    (hzero : ∀ k ≤ m, F k = 0)
    (he : ∀ k, F k - F (k+m) =
      -shiftD d k * (b + mm (firstV m s N a) (k+d))) : False := by
  have hm0 : 0 < m := by omega
  let v := firstV m s N a
  let u := fun t => v t / t
  let Z := lastDensity d b u
  have huc : ContinuousOn u (Ioc 0 1) :=
    (firstV_cont hm0 hs hN a).div continuousOn_id (fun _ ht => ht.1.ne')
  obtain ⟨hzi,hzm⟩ := lastFacts d b (firstV_int hm0 hs hN a)
  have hF : ∀ k, F k - F (k+m) = mm Z k := fun k => (he k).trans (hzm k).symm
  have hP := moment_probe hm0 hzi F hlim hF
  have hwi := weight_integrable hm0 hzi
  have hz : ∀ k < m, mm (fun t => unitWeight m t * Z t) k = 0 := by
    intro k hk
    rw [← hP,hzero k hk.le,hzero (k+1) (by omega),sub_zero]
  have hzc : ContinuousOn Z (Ioc 0 1) :=
    (continuousOn_const.mul (continuousOn_const.sub (continuousOn_id.pow d))).add
      (contVolterra d huc)
  have hwp : ∀ t ∈ Ioo (0:ℝ) 1, 0 < unitWeight m t := fun _ ht =>
    one_div_pos.mpr (geom_pos hm0 ht.1.le)
  exact constant_density_obstruction hd b huc
    (fun _ _ hx hxy hy hx0 hy0 => firstV_unique hm0 hs hN a hx hxy hy hx0 hy0) hwp
    (((unitWeight_cont hm0).mono Ioo_subset_Icc_self).mul (hzc.mono Ioo_subset_Ioc_self))
    (zero_of_mm hwi (hz 0 (by omega))) (one_of_mm hwi (hz 1 (by omega)))
    (two_of_mm hwi (hz 2 (by omega)))

/-- A normalized real entry, used only after choosing a nonzero scale. -/
def proj (A : ℤ → ℤ → ℂ) (n : ℤ) (u : ℂ) (x : ℕ) := (realEntry A n x / u).re

theorem proj_smooth {A : ℤ → ℤ → ℂ} (hr : Radial A) (n : ℤ) (u : ℂ) (a : ℕ) :
    Tendsto (fun k : ℕ => proj A n u (k+a) - proj A n u (k+1+a)) atTop (𝓝 0) := by
  have ht := ((entry_smooth hr n).comp (tendsto_add_atTop_nat a)).div_const u
  rw [zero_div] at ht
  have hv := Complex.continuous_re.continuousAt.tendsto.comp ht
  rw [Complex.zero_re] at hv
  apply hv.congr
  intro k
  simp only [Function.comp_apply,sub_div,Complex.sub_re,proj]
  rw [show k+a+1=k+1+a by omega]

theorem proj_solution {A : ℤ → ℤ → ℂ} (hr : Radial A)
    {m : ℕ} (hm : 0 < m) (n : ℤ) (u : ℂ) (p : ℕ → ℝ) (hp : Tendsto p atTop (𝓝 0))
    (h : ∀ x : ℕ, 1 ≤ x → proj A n u x - proj A n u (x+m) = p x - p (x+m)) :
    ∃ b, ∀ x : ℕ, 1 ≤ x → proj A n u x = b + p x := by
  let f := fun k : ℕ => proj A n u (k+1) - proj A n u (k+1+1)
  let g := fun k : ℕ => p (k+1) - p (k+1+1)
  have hf : Tendsto (fun k => (f k : ℂ)) atTop (𝓝 0) := by
    have ht := Complex.continuous_ofReal.continuousAt.tendsto.comp (proj_smooth hr n u 1)
    rw [Complex.ofReal_zero] at ht
    exact ht
  have hg : Tendsto (fun k => (g k : ℂ)) atTop (𝓝 0) := by
    have ht := Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((hp.sub (hp.comp (tendsto_add_atTop_nat 1))).comp (tendsto_add_atTop_nat 1))
    rw [sub_zero,Complex.ofReal_zero] at ht
    exact ht
  have he := decay_unique hm hf hg (by
    intro k
    rw [← Complex.ofReal_sub,← Complex.ofReal_sub]
    apply congrArg Complex.ofReal
    unfold f g
    rw [show k+m+1=k+1+m by omega,show k+1+m+1=k+1+1+m by omega]
    linarith only [h (k+1) (by omega),h (k+1+1) (by omega)])
  refine ⟨proj A n u 1 - p 1, ?_⟩
  intro x hx
  induction x, hx using Nat.le_induction with
  | base => ring
  | succ x hx ih =>
    have hfg : f (x-1) = g (x-1) := Complex.ofReal_injective (congrFun he (x-1))
    unfold f g at hfg
    rw [Nat.sub_add_cancel hx] at hfg
    linarith

private theorem const_eq {m N : ℕ} {q : ℤ} {x : ℕ}
    {b : ℕ → ℂ} {A : ℤ → ℤ → ℂ} (he : MatrixEquation m N b A)
    (hb : ∀ j, 0 < j → b j = 0) (hq : q ≤ N) (hx : 1 ≤ x) (hxq : 1 ≤ ↑x+q) :
    realEntry A (q-m) x - realEntry A (q-m) (x+m) = b 0 * part A q x 0 := by
  have hh := he q x (by omega) hxq
  unfold realEntry
  rw [if_pos (show (0:ℤ) < ↑(x+m:ℕ)+(q-↑m) by omega),Nat.cast_add,hh]
  apply Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))
  intro j _ hj
  rw [hb j (Nat.pos_of_ne_zero hj),zero_mul]

private theorem const_middle {m s N d : ℕ} (hm : 3 ≤ m) (hs : 0 < s) (_hd : 0 < d)
    (hsN : N = m+s) (hdm : d+s = m)
    {b : ℕ → ℂ} {A : ℤ → ℤ → ℂ} (hr : Radial A) (he : MatrixEquation m N b A)
    (hb : ∀ j, 0 < j → b j = 0) (hb0 : b 0 ≠ 0) (hc : A N 1 ≠ 0) :
    ∃ a β : ℝ, ∀ x : ℕ, 1 ≤ x →
      proj A (-(d:ℤ)) (b 0 * (b 0 * A N 1)) x = β + mm (firstV m s N a) x := by
  have hm0 : 0 < m := by omega
  have hn0 : 0 < N := by omega
  let u := b 0 * A N 1
  have hu : u ≠ 0 := mul_ne_zero hb0 hc
  obtain ⟨c,hc'⟩ := top_formula hm (by omega : m < N) hr he
  let a := (c / u).re
  refine ⟨a, ?_⟩
  apply proj_solution hr hm0 _ _ _ (mm_tends (firstV_int hm0 hs hn0 a))
  intro x hx
  have hh := const_eq (q := ↑s) he hb (by omega) hx (by omega)
  rw [part_zero A s x hx,show (s:ℤ)-m = -↑d by omega,
    ← show (N:ℤ)-m = ↑s by omega,hc' x hx] at hh
  have eq : (realEntry A (-(d:ℤ)) x - realEntry A (-(d:ℤ)) (x+m)) / (b 0*u) =
      (shiftD s x:ℂ) * (c/u + ↑(H m N x)) := by
    rw [hh]
    change b 0 * ((shiftD s x:ℂ)*(c + _ * u)) / (b 0*u) = _
    field_simp
  rw [firstV_step hm0 hs hn0]
  unfold proj
  rw [← Complex.sub_re,← sub_div,eq,Complex.re_ofReal_mul,Complex.add_re,Complex.ofReal_re]

private theorem const_last {m N d : ℕ} (hd : 0 < d)
    {b : ℕ → ℂ} {A : ℤ → ℤ → ℂ} (he : MatrixEquation m N b A)
    (hb : ∀ j, 0 < j → b j = 0) (hb0 : b 0 ≠ 0) (u : ℂ) (k : ℕ) :
    proj A (-↑d-↑m) (b 0*u) (k+d) - proj A (-↑d-↑m) (b 0*u) (k+m+d) =
      -shiftD d k * proj A (-↑d) u (k+d) := by
  by_cases hk : k = 0
  · subst k
    have hv : realEntry A (-↑d) (0+d) = 0 := if_neg (by omega)
    have hw : realEntry A (-↑d-↑m) (0+d) = 0 := if_neg (by omega)
    have ht : realEntry A (-↑d-↑m) (0+m+d) = 0 := if_neg (by omega)
    unfold proj
    rw [hv,hw,ht,zero_div,zero_div,Complex.zero_re,sub_zero,mul_zero]
  have h := const_eq (q := -↑d) (x := k+d) he hb (by omega) (by omega) (by omega)
  have hx : (0:ℤ)<↑(k+d:ℕ) := by omega
  have hpart : part A (-↑d) (↑(k+d:ℕ)) 0 =
      (↑(-shiftD d k):ℂ) * realEntry A (-↑d) (k+d) := by
    unfold part shiftD realEntry
    simp only [Nat.cast_zero,if_pos hx,sub_zero,add_zero,
      if_pos (show (0:ℤ)<↑k by omega),show (↑(k+d:ℕ):ℤ)+ -↑d = ↑k by omega]
    push_cast
    have h1 : (k:ℂ)+d+1 ≠ 0 := by exact_mod_cast (show k+d+1 ≠ 0 by omega)
    have h2 : (k:ℂ)+1 ≠ 0 := by exact_mod_cast (show k+1 ≠ 0 by omega)
    field_simp
    ring
  rw [hpart] at h
  unfold proj
  rw [show k+m+d=k+d+m by omega,← Complex.sub_re,← sub_div,h,
    mul_div_mul_left _ _ hb0,mul_div_assoc,Complex.re_ofReal_mul]

/-- Constant analytic perturbations give no higher shift. -/
theorem no_constant_above {m N : ℕ} (hm : 3 ≤ m) (hn : m < N)
    {b : ℕ → ℂ} {A : ℤ → ℤ → ℂ} (hr : Radial A) (he : MatrixEquation m N b A)
    (hc : A N 1 ≠ 0) (h0 : b 0 ≠ 0) (h1 : b 1 = 0) : False := by
  have hlin := upper_forces_linear (m := ↑m) (N := ↑N) (by omega) (by omega) hr he hc
  have hb : ∀ j, 0 < j → b j = 0 := by
    intro j hj
    by_cases h : j = 1
    · rw [h]; exact h1
    exact hlin j (by omega)
  have hu := upper_bound (m := ↑m) (N := ↑N) (by omega) hr he h0 hc
  let s := N-m
  let d := m-s
  have hs : 0 < s := by unfold s; omega
  have hd : 0 < d := by unfold d s; omega
  obtain ⟨a,β,hmid⟩ := const_middle hm hs hd
    (by unfold s; omega) (by unfold d; omega) hr he hb h0 hc
  let u := b 0 * (b 0 * A N 1)
  apply constant_probe hm hs (by omega : 0 < N) hd a β
    (fun k => proj A (-↑d-↑m) (b 0*u) (k+d))
    (proj_smooth hr _ _ d)
  · intro k hk
    unfold proj realEntry
    rw [if_neg (by omega),zero_div,Complex.zero_re]
  · intro k
    rw [const_last hd he hb h0 u k]
    exact congrArg (fun z => -shiftD d k * z) (hmid (k+d) (by omega))

end Bouhali
end

/-! ## Three -/

noncomputable section
namespace Bouhali.Three
open Filter Finset MeasureTheory Set Mellin
open scoped Topology

/-- A nonnegative nonincreasing kernel on the positive integer inputs. -/
structure Down (f : ℕ → ℝ) : Prop where
  nn : ∀ x, 1 ≤ x → 0 ≤ f x
  dec : ∀ x, 1 ≤ x → f (x+1) ≤ f x

theorem Down.mul {f g : ℕ → ℝ} (hf : Down f) (hg : Down g) :
    Down (fun x => f x * g x) :=
  ⟨fun x hx => mul_nonneg (hf.nn x hx) (hg.nn x hx),
    fun x hx => mul_le_mul (hf.dec x hx) (hg.dec x hx)
      (hg.nn (x+1) (by omega)) (hf.nn x hx)⟩

def seq (f : ℕ → ℝ) (x k : ℕ) := f (x+3*k) - f (x+3*k+1)
def residue (f : ℕ → ℝ) (x : ℕ) := ∑' k, seq f x k

private theorem seq_bound {f : ℕ → ℝ} (hf : Down f) {x : ℕ} (hx : 1 ≤ x) (n : ℕ) :
    ∑ k ∈ range n, seq f x k ≤ f x := by
  have he := sum_range_sub' (fun k => f (x+3*k)) n
  rw [mul_zero,add_zero] at he
  have hn := hf.nn (x+3*n) (by omega)
  apply le_trans _ (sub_le_self (f x) hn)
  rw [← he]
  apply sum_le_sum
  intro i _
  apply sub_le_sub_left
  rw [show x+3*(i+1)=x+3*i+2+1 by omega]
  exact (hf.dec _ (by omega)).trans (hf.dec _ (by omega))

theorem Down.summable {f : ℕ → ℝ} (hf : Down f) {x : ℕ} (hx : 1 ≤ x) :
    Summable (seq f x) :=
  summable_of_sum_range_le (fun _ => sub_nonneg.mpr (hf.dec _ (by omega))) (seq_bound hf hx)

theorem residue_bounds {f : ℕ → ℝ} (hf : Down f) {x : ℕ} (hx : 1 ≤ x) :
    0 ≤ residue f x ∧ residue f x ≤ f x :=
  ⟨tsum_nonneg (fun _ => sub_nonneg.mpr (hf.dec _ (by omega))),
    (hf.summable hx).tsum_le_of_sum_range_le (seq_bound hf hx)⟩

theorem residue_step {f : ℕ → ℝ} (hf : Down f) {x : ℕ} (hx : 1 ≤ x) :
    residue f x = (f x - f (x+1)) + residue f (x+3) := by
  unfold residue
  rw [(hf.summable hx).tsum_eq_zero_add]
  congr 1
  apply tsum_congr
  intro k
  simp only [seq,show x+3*(k+1)=x+3+3*k by omega]

def P (n x : ℕ) := -H 3 n x
def L (n x : ℕ) : ℝ := (n:ℝ)/(((x:ℝ)+1)*(x+n+1))
def G (n x : ℕ) := P n (x-1) - P n x
def V := mm (firstV 3 2 5 0)
def B (x : ℕ) := 2 / ((x:ℝ)+1)
def K (x : ℕ) := 1 / ((x:ℝ)*(x+1))

theorem L_eq (n x : ℕ) : L n x = -shiftD n x := by
  unfold L shiftD
  field_simp
  ring

theorem P_step (n x : ℕ) : P n x = L n x + P n (x+3) := by
  unfold P
  rw [L_eq]
  unfold shiftD
  linarith only [H_step (by decide : 0 < 3) n x]

theorem V_step (x : ℕ) : V x = L 2 x * P 5 x + V (x+3) := by
  have h := firstV_step (m := 3) (s := 2) (N := 5) (by decide) (by decide) (by decide) 0 x
  unfold V P
  rw [L_eq]
  linarith only [h]

theorem P_positive (n x : ℕ) (hn : 0 < n) : 0 < P n x := by
  unfold P
  rw [← R_moment (by decide : 0 < 3)]
  apply mm_pos (R_int (by decide) _)
  intro t ht
  exact mul_pos (geom_pos hn ht.1.le) (one_div_pos.mpr (geom_pos (by decide : 0 < 3) ht.1.le))

theorem P_down (n : ℕ) (hn : 0 < n) : Down (P n) := by
  refine ⟨fun x _ => (P_positive n x hn).le, ?_⟩
  intro x _
  unfold P
  exact neg_le_neg (sub_pos.mp (H_increases (by decide) hn x)).le

theorem L_down (n : ℕ) : Down (L n) := by
  constructor
  · intro x _
    unfold L
    positivity
  intro x _
  unfold L
  push_cast
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity))

theorem G_down (n : ℕ) (hn : 0 < n) : Down (G n) := by
  constructor
  · intro x hx
    unfold G P
    have h := H_increases (m := 3) (by decide) hn (x-1)
    rw [Nat.sub_add_cancel hx] at h
    linarith
  intro x hx
  have h := H_concave (m := 3) (by decide) hn (x-1)
  rw [show x-1+2 = x+1 by omega,Nat.sub_add_cancel hx] at h
  unfold G P
  rw [Nat.add_sub_cancel]
  linarith

private theorem signFromStep {F : ℕ → ℝ} (ht : Tendsto F atTop (𝓝 0))
    (hs : ∀ k, F (k+3) ≤ F k) (x : ℕ) : 0 ≤ F x := by
  have hh : Tendsto (fun k : ℕ => x+3*k) atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_id
    intro k
    change k ≤ x+3*k
    omega
  apply le_of_tendsto (ht.comp hh)
  apply Eventually.of_forall
  intro k
  change F (x+3*k) ≤ F x
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show x+3*(k+1)=x+3*k+3 by omega]
    exact (hs _).trans ih

private theorem V_tends : Tendsto V atTop (𝓝 0) :=
  mm_tends (firstV_int (by decide) (by decide) (by decide) _)

theorem V_bounds (x : ℕ) : 0 ≤ V x ∧ V x ≤ P 2 x * P 5 x := by
  constructor
  · apply signFromStep V_tends
    intro k
    have hl : 0 ≤ L 2 k := by unfold L; positivity
    linarith only [V_step k,mul_nonneg hl (P_positive 5 k (by decide)).le]
  have hp : ∀ n, Tendsto (P n) atTop (𝓝 0) := by
    intro n
    have h := (H_tends (by decide : 0 < 3) n).neg
    rw [neg_zero] at h
    exact h
  have ht := ((hp 2).mul (hp 5)).sub V_tends
  rw [zero_mul,sub_zero] at ht
  apply sub_nonneg.mp (signFromStep ht _ x)
  intro k
  have hl : 0 ≤ L 5 k := by unfold L; positivity
  rw [P_step 2 k,V_step k]
  have h5 : P 5 (k+3) ≤ P 5 k := by linarith only [P_step 5 k,hl]
  nlinarith only [mul_le_mul_of_nonneg_left h5 (P_positive 2 (k+3) (by decide)).le]

theorem V_down : Down V := by
  refine ⟨fun x _ => (V_bounds x).1, ?_⟩
  intro x _
  have ht := V_tends.sub (V_tends.comp (tendsto_add_atTop_nat 1))
  rw [sub_zero] at ht
  apply sub_nonneg.mp (signFromStep ht _ x)
  intro k
  simp only [Function.comp_apply]
  have hl : L 2 (k+1) ≤ L 2 k := by
    unfold L
    push_cast
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity))
  have hp : P 5 (k+1) ≤ P 5 k :=
    neg_le_neg (sub_pos.mp (H_increases (by decide : 0 < 3) (by decide : 0 < 5) k)).le
  have hm := mul_le_mul hl hp (P_positive 5 (k+1) (by decide)).le
    (by unfold L; positivity)
  rw [show k+3+1=k+1+3 by omega]
  linarith only [V_step k,V_step (k+1),hm]

theorem B_down : Down B := by
  constructor
  · intro x _; unfold B; positivity
  intro x _
  unfold B
  push_cast
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)

theorem K_down : Down K := by
  constructor
  · intro x _; unfold K; positivity
  intro x hx
  have hp : 0 < (x:ℝ) := by exact_mod_cast (show 0 < x by omega)
  unfold K
  push_cast
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity))

/-- Twelve decreasing kernels used for a second rational enclosure. -/
def kernel : ℕ → ℕ → ℝ
  | 0 => L 1
  | 1 => L 2
  | 2 => fun x => L 1 x * P 4 x
  | 3 => fun x => L 1 x * P 5 x
  | 4 => fun x => L 2 x * P 5 x
  | 5 => G 4
  | 6 => fun x => B x * G 4 x
  | 7 => G 5
  | 8 => fun x => B x * G 5 x
  | 9 => K
  | 10 => fun x => K x * P 2 x
  | _ => fun x => K x * V x

theorem kernel_down (i : ℕ) : Down (kernel i) := by
  unfold kernel
  split
  · apply L_down
  · apply L_down
  · exact (L_down 1).mul (P_down 4 (by decide))
  · exact (L_down 1).mul (P_down 5 (by decide))
  · exact (L_down 2).mul (P_down 5 (by decide))
  · exact G_down 4 (by decide)
  · exact B_down.mul (G_down 4 (by decide))
  · exact G_down 5 (by decide)
  · exact B_down.mul (G_down 5 (by decide))
  · exact K_down
  · exact K_down.mul (P_down 2 (by decide))
  · exact K_down.mul V_down

def trial (n : ℕ) (e : ℝ) (x : ℕ) : ℝ :=
  (n:ℝ)/(3*(x+1)) + n*(3-(n:ℝ))/(6*(x+1)*(x+2)) +
    e/(((x:ℝ)+1)*(x+2)*(x+3))

private theorem trial_tends (n : ℕ) (e : ℝ) : Tendsto (trial n e) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℕ => (x:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right (by norm_num)) tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun x : ℕ => (x:ℝ)+2) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right (by norm_num)) tendsto_natCast_atTop_atTop
  have h3 : Tendsto (fun x : ℕ => (x:ℝ)+3) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right (by norm_num)) tendsto_natCast_atTop_atTop
  have ha := (tendsto_const_nhds (x := (n:ℝ))).div_atTop
    (h1.const_mul_atTop (by norm_num : (0:ℝ)<3))
  have hb := (tendsto_const_nhds (x := n*(3-(n:ℝ)))).div_atTop
    ((h1.const_mul_atTop (by norm_num : (0:ℝ)<6)).atTop_mul_atTop₀ h2)
  have hc := (tendsto_const_nhds (x := e)).div_atTop
    ((h1.atTop_mul_atTop₀ h2).atTop_mul_atTop₀ h3)
  have hh := (ha.add hb).add hc
  rw [add_zero,add_zero] at hh
  exact hh

private theorem trial_step {n : ℕ} (hn : n = 2 ∨ n = 4 ∨ n = 5) (x : ℕ) :
    trial n (-20) x - trial n (-20) (x+3) ≤ L n x ∧
    L n x ≤ trial n 20 x - trial n 20 (x+3) := by
  rcases hn with rfl | rfl | rfl <;> constructor <;> unfold trial L <;>
    push_cast <;> norm_num <;> rw [← sub_nonneg] <;>
    field_simp <;> ring_nf <;> positivity

theorem trial_bounds {n : ℕ} (hn : n = 2 ∨ n = 4 ∨ n = 5) (x : ℕ) :
    trial n (-20) x ≤ P n x ∧ P n x ≤ trial n 20 x := by
  have hp : Tendsto (P n) atTop (𝓝 0) := by
    have h := (H_tends (by decide : 0 < 3) n).neg
    rw [neg_zero] at h
    exact h
  have hl := hp.sub (trial_tends n (-20))
  have hu := (trial_tends n 20).sub hp
  rw [sub_zero] at hl hu
  constructor
  · apply sub_nonneg.mp (signFromStep hl _ x)
    intro k
    linarith only [P_step n k,(trial_step hn k).1]
  · apply sub_nonneg.mp (signFromStep hu _ x)
    intro k
    linarith only [P_step n k,(trial_step hn k).2]

end Bouhali.Three
end

/-! ## Bounds -/

noncomputable section
namespace Bouhali.Three
open Filter Set MeasureTheory
open scoped Topology

/-- Outward integer enclosures, with 15 places after the decimal point. -/
def S : ℕ := 1000000000000000

structure Box where
  lo : ℕ
  hi : ℕ

def Box.Holds (I : Box) (x : ℝ) : Prop := I.lo ≤ (S:ℝ)*x ∧ (S:ℝ)*x ≤ I.hi

def Box.frac (a b : ℕ) : Box := ⟨S*a/b,S*a/b+1⟩
def Box.plus (I J : Box) : Box := ⟨I.lo+J.lo,I.hi+J.hi⟩
def Box.times (I J : Box) : Box := ⟨I.lo*J.lo/S,I.hi*J.hi/S+1⟩
def Box.minus (I J : Box) : Box := ⟨I.lo-J.hi,I.hi-J.lo⟩
def Box.contains (I J : Box) : Bool := decide (I.lo ≤ J.lo) && decide (J.hi ≤ I.hi)

private theorem Spos : 0 < (S:ℝ) := by norm_num [S]
private theorem divBound (a b : ℕ) (hb : 0 < b) :
    ((a/b:ℕ):ℝ) ≤ (a:ℝ)/b ∧ (a:ℝ)/b ≤ ((a/b+1:ℕ):ℝ) := by
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  rw [le_div_iff₀ hb',div_le_iff₀ hb',mul_comm _ (b:ℝ),mul_comm _ (b:ℝ)]
  constructor
  · exact_mod_cast Nat.mul_div_le a b
  · exact_mod_cast (Nat.lt_mul_div_succ a hb).le

theorem Box.enclose (a b : ℕ) (hb : 0 < b) : (Box.frac a b).Holds ((a:ℝ)/b) := by
  unfold Box.Holds Box.frac
  have h := divBound (S*a) b hb
  rw [Nat.cast_mul,mul_div_assoc] at h
  exact h

theorem Box.Holds.mono {I J : Box} {x : ℝ} (h : I.Holds x) (hs : J.contains I = true) :
    J.Holds x := by
  simp only [Box.contains,Bool.and_eq_true,decide_eq_true_eq] at hs
  exact ⟨(Nat.cast_le.mpr hs.1).trans h.1, h.2.trans (Nat.cast_le.mpr hs.2)⟩

theorem Box.Holds.nonneg {I : Box} {x : ℝ} (h : I.Holds x) : 0 ≤ x :=
  nonneg_of_mul_nonneg_right ((Nat.cast_nonneg _).trans h.1) Spos

theorem Box.Holds.add {I J : Box} {x y : ℝ} (h : I.Holds x) (g : J.Holds y) :
    (I.plus J).Holds (x+y) := by
  unfold Box.Holds Box.plus
  simp only [Nat.cast_add,mul_add]
  exact ⟨add_le_add h.1 g.1, add_le_add h.2 g.2⟩

theorem Box.Holds.mul {I J : Box} {x y : ℝ} (h : I.Holds x) (g : J.Holds y) :
    (I.times J).Holds (x*y) := by
  have h1 := (divBound (I.lo*J.lo) S (by decide)).1
  have h2 := (divBound (I.hi*J.hi) S (by decide)).2
  rw [Nat.cast_mul] at h1 h2
  have hs : ((S:ℝ)*x)*((S:ℝ)*y)/(S:ℝ) = (S:ℝ)*(x*y) := by
    have hp := Spos
    field_simp
  unfold Box.Holds Box.times
  rw [← hs]
  exact ⟨h1.trans (div_le_div_of_nonneg_right
      (mul_le_mul h.1 g.1 (Nat.cast_nonneg _) (mul_nonneg Spos.le h.nonneg)) Spos.le),
    (div_le_div_of_nonneg_right
      (mul_le_mul h.2 g.2 (mul_nonneg Spos.le g.nonneg) (Nat.cast_nonneg _)) Spos.le).trans h2⟩

theorem Box.Holds.sub {I J : Box} {x y : ℝ} (h : I.Holds x) (g : J.Holds y)
    (he : y ≤ x) : (I.minus J).Holds (x-y) := by
  unfold Box.Holds Box.minus
  simp only [mul_sub]
  constructor
  · rcases le_total J.hi I.lo with hji | hij
    · rw [Nat.cast_sub hji]
      exact sub_le_sub h.1 g.2
    · rw [Nat.sub_eq_zero_of_le hij,Nat.cast_zero]
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left he Spos.le)
  · have hji : J.lo ≤ I.hi := Nat.cast_le (α := ℝ) |>.mp
      (g.1.trans ((mul_le_mul_of_nonneg_left he Spos.le).trans h.2))
    rw [Nat.cast_sub hji]
    exact sub_le_sub h.2 g.1

def boxL (n x : ℕ) := Box.frac n ((x+1)*(x+n+1))
def boxB (x : ℕ) := Box.frac 2 (x+1)
def boxK (x : ℕ) := Box.frac 1 (x*(x+1))

theorem L_box (n x : ℕ) : (boxL n x).Holds (L n x) := by
  unfold boxL L
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_one] using
    Box.enclose n ((x+1)*(x+n+1)) (by positivity)

theorem B_box (x : ℕ) : (boxB x).Holds (B x) := by
  unfold boxB B
  simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] using
    Box.enclose 2 (x+1) (by positivity)

theorem K_box (x : ℕ) (hx : 1 ≤ x) : (boxK x).Holds (K x) := by
  unfold boxK K
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_one] using
    Box.enclose 1 (x*(x+1)) (by positivity)

/-- One simultaneous row of the backward recurrence. -/
structure Pack where
  a : Box
  b : Box
  c : Box
  j : Box

def Pack.Valid (r : Pack) (x : ℕ) : Prop :=
  r.a.Holds (P 2 x) ∧ r.b.Holds (P 4 x) ∧ r.c.Holds (P 5 x) ∧ r.j.Holds (V x)

def Pack.step (x : ℕ) (p : Pack) : Pack :=
  let a := p.a.plus (boxL 2 x)
  let b := p.b.plus (boxL 4 x)
  let c := p.c.plus (boxL 5 x)
  ⟨a,b,c,p.j.plus ((boxL 2 x).times c)⟩

def Pack.test (x : ℕ) (r p : Pack) : Bool :=
  let s := Pack.step x p
  r.a.contains s.a && r.b.contains s.b && r.c.contains s.c && r.j.contains s.j

theorem Pack.step_valid {x : ℕ} {p r : Pack} (h : p.Valid (x+3)) (ht : Pack.test x r p) :
    r.Valid x := by
  simp only [Pack.test,Bool.and_eq_true] at ht
  have hp (n : ℕ) := (P_step n x).trans (add_comm _ _)
  obtain ⟨ha,hb,hc,hj⟩ := h
  have h5 : (Pack.step x p).c.Holds (P 5 x) := by rw [hp 5]; exact hc.add (L_box _ _)
  refine ⟨?_,?_,h5.mono ht.1.2,?_⟩
  · rw [hp 2]; exact (ha.add (L_box _ _)).mono ht.1.1.1
  · rw [hp 4]; exact (hb.add (L_box _ _)).mono ht.1.1.2
  · rw [V_step,add_comm]; exact (hj.add ((L_box _ _).mul h5)).mono ht.2

def Pack.init (x : ℕ) (p : Pack) : Prop :=
  ((p.a.lo:ℝ) ≤ S * trial 2 (-20) x ∧ S * trial 2 20 x ≤ p.a.hi) ∧
  ((p.b.lo:ℝ) ≤ S * trial 4 (-20) x ∧ S * trial 4 20 x ≤ p.b.hi) ∧
  ((p.c.lo:ℝ) ≤ S * trial 5 (-20) x ∧ S * trial 5 20 x ≤ p.c.hi) ∧
  p.j.lo = 0 ∧ (p.a.times p.c).hi ≤ p.j.hi

private theorem init_hold {x n : ℕ} {I : Box} (hn : n = 2 ∨ n = 4 ∨ n = 5)
    (hi : (I.lo:ℝ) ≤ S*trial n (-20) x ∧ S*trial n 20 x ≤ I.hi) :
    I.Holds (P n x) := by
  have h := trial_bounds hn x
  exact ⟨hi.1.trans (mul_le_mul_of_nonneg_left h.1 Spos.le),
    (mul_le_mul_of_nonneg_left h.2 Spos.le).trans hi.2⟩

theorem Pack.init_valid {x : ℕ} {p : Pack} (h : Pack.init x p) : p.Valid x := by
  obtain ⟨ha,hb,hc,hj,hJ⟩ := h
  have h2 := init_hold (I := p.a) (by decide) ha
  have h4 := init_hold (I := p.b) (by decide) hb
  have h5 := init_hold (I := p.c) (by decide) hc
  refine ⟨h2,h4,h5,?_,?_⟩
  · rw [hj,Nat.cast_zero]
    exact mul_nonneg Spos.le (V_bounds x).1
  exact (mul_le_mul_of_nonneg_left (V_bounds x).2 Spos.le).trans
    ((h2.mul h5).2.trans (Nat.cast_le.mpr hJ))

def band (table : ℕ → Pack) (i x : ℕ) : Box :=
  let a := table x
  let b := table (x-1)
  match i with
  | 0 => boxL 1 x
  | 1 => boxL 2 x
  | 2 => (boxL 1 x).times a.b
  | 3 => (boxL 1 x).times a.c
  | 4 => (boxL 2 x).times a.c
  | 5 => b.b.minus a.b
  | 6 => (boxB x).times (b.b.minus a.b)
  | 7 => b.c.minus a.c
  | 8 => (boxB x).times (b.c.minus a.c)
  | 9 => boxK x
  | 10 => (boxK x).times a.a
  | _ => (boxK x).times a.j

theorem band_holds {table : ℕ → Pack} {x : ℕ} (hx : 1 ≤ x)
    (h : (table x).Valid x) (g : (table (x-1)).Valid (x-1)) (i : ℕ) :
    (band table i x).Holds (kernel i x) := by
  obtain ⟨ha,hb,hc,hj⟩ := h
  obtain ⟨_,hb',hc',_⟩ := g
  have h4 := hb'.sub hb (sub_nonneg.mp ((G_down 4 (by decide)).nn x hx))
  have h5 := hc'.sub hc (sub_nonneg.mp ((G_down 5 (by decide)).nn x hx))
  by_cases hi : i ≤ 10
  swap
  · obtain ⟨k,rfl⟩ : ∃ k : ℕ, i = k+11 := ⟨i-11,by omega⟩
    exact (K_box x hx).mul hj
  interval_cases i
  · exact L_box 1 x
  · exact L_box 2 x
  · exact (L_box 1 x).mul hb
  · exact (L_box 1 x).mul hc
  · exact (L_box 2 x).mul hc
  · exact h4
  · exact (B_box x).mul h4
  · exact h5
  · exact (B_box x).mul h5
  · exact K_box x hx
  · exact (K_box x hx).mul ha

/-- An enclosure for the entire infinite difference sum, with the final
nonnegative tail bounded by the kernel at the first omitted point. -/
def runBand (table : ℕ → Pack) (i : ℕ) : ℕ → ℕ → Box
  | 0,x => ⟨0,(band table i x).hi⟩
  | k+1,x => ((band table i x).minus (band table i (x+1))).plus (runBand table i k (x+3))

theorem runBand_holds {table : ℕ → Pack} {M : ℕ}
    (hc : ∀ j ≤ M, (table j).Valid j) (i k x : ℕ)
    (hx : 1 ≤ x) (hM : x+3*k ≤ M) :
    (runBand table i k x).Holds (residue (kernel i) x) := by
  have hh (j : ℕ) (hj : 1 ≤ j) (hjm : j ≤ M) :=
    band_holds (table := table) hj (hc j hjm) (hc (j-1) (by omega)) i
  have hg := kernel_down i
  induction k generalizing x with
  | zero =>
    rw [runBand]
    have hb := residue_bounds hg hx
    refine ⟨?_,(mul_le_mul_of_nonneg_left hb.2 Spos.le).trans (hh x hx (by omega)).2⟩
    simpa only [Nat.cast_zero] using mul_nonneg Spos.le hb.1
  | succ k ih =>
    rw [runBand,residue_step hg hx]
    exact ((hh x hx (by omega)).sub (hh (x+1) (by omega) (by omega)) (hg.dec x hx)).add
      (ih _ (by omega) (by omega))

def allBefore (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => allBefore p n && p n

private theorem all_before {p : ℕ → Bool} {n : ℕ} (h : allBefore p n = true) :
    ∀ i < n, p i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    rw [allBefore,Bool.and_eq_true] at h
    intro i hi
    rcases Nat.eq_or_lt_of_le (show i ≤ n by omega) with rfl | hlt
    · exact h.2
    · exact ih h.1 i hlt

theorem validated {table : ℕ → Pack} {M : ℕ}
    (hi : ∀ x, M ≤ x → x ≤ M+2 → Pack.init x (table x))
    (ht : allBefore (fun x => Pack.test x (table x) (table (x+3))) M = true) :
    ∀ j ≤ M+2, (table j).Valid j := by
  intro j hj
  induction h : M+2-j using Nat.strong_induction_on generalizing j with
  | h k ih =>
    by_cases hm : M ≤ j
    · exact Pack.init_valid (hi j hm hj)
    exact Pack.step_valid (ih (M+2-(j+3)) (by omega) (j+3) (by omega) rfl)
      (all_before ht j (by omega))

end Bouhali.Three
end

/-! ## Grid -/

/- Integer witnesses generated by generate_grid.py. All numerical comparisons
are verified by kernel reduction and all error bounds are proved upstream. -/
namespace Bouhali.Three
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

private def slab0 (x : ℕ) : Pack :=
  if x < 4 then
    if x < 2 then
      if x < 1 then
        ⟨⟨851604712565199,851607335044229⟩,⟨1104598447524145,1104601070003175⟩,⟨1184937914774583,1184940537253613⟩,⟨832087323596458,832107737565950⟩⟩
      else
        ⟨⟨395398902023721,395401493033005⟩,⟨580338259161766,580340850171050⟩,⟨645398772473262,645401363482546⟩,⟨187509822855683,187528881775073⟩⟩
    else
      if x < 3 then
        ⟨⟨252992407728711,252995062189190⟩,⟨398392604724044,398395259184523⟩,⟨452992275005688,452994929466167⟩,⟨78163257450478,78182257665247⟩⟩
      else
        ⟨⟨184938045898533,184940668377562⟩,⟨304598447524145,304601070003174⟩,⟨351604581441250,351607203920279⟩,⟨42128713746737,42147379396874⟩⟩
  else
    if x < 6 then
      if x < 5 then
        ⟨⟨145398902023721,145401493033004⟩,⟨247004925828433,247007516837716⟩,⟨288255915330405,288258506339688⟩,⟨26160129737368,26178540904435⟩⟩
      else
        ⟨⟨119659074395378,119661728855856⟩,⟨207916414247854,207919068708332⟩,⟨244658941672355,244661596132833⟩,⟨17764287449720,17782933736424⟩⟩
    else
      if x < 7 then
        ⟨⟨101604712565200,101607335044228⟩,⟨179598447524145,179601070003173⟩,⟨212715692552362,212718315031390⟩,⟨12828331959967,12846779070183⟩⟩
      else
        ⟨⟨88256044880864,88258635890146⟩,⟨158116036939545,158118627948827⟩,⟨188255915330405,188258506339687⟩,⟨9688363147060,9706626256452⟩⟩

private def slab1 (x : ℕ) : Pack :=
  if x < 12 then
    if x < 10 then
      if x < 9 then
        ⟨⟨77992407728712,77995062189189⟩,⟨141249747581188,141252402041665⟩,⟨168901365914780,168904020375257⟩,⟨7570164880039,7588700564222⟩⟩
      else
        ⟨⟨69858680819169,69861303298196⟩,⟨127650395576094,127653018055121⟩,⟨153191883028553,153194505507580⟩,⟨6075452831321,6093816688234⟩⟩
    else
      if x < 11 then
        ⟨⟨63256044880864,63258635890145⟩,⟨116449370272879,116451961282160⟩,⟨140178992253482,140181583262763⟩,⟨4981965263800,5000163597959⟩⟩
      else
        ⟨⟨57790387526692,57793041987168⟩,⟨107061713393154,107064367853630⟩,⟨129218826232241,129221480692717⟩,⟨4158016073680,4176498132398⟩⟩
  else
    if x < 14 then
      if x < 13 then
        ⟨⟨53192014152503,53194636631529⟩,⟨99078967004666,99081589483692⟩,⟨119858549695220,119861172174246⟩,⟨3522254780846,3540574929774⟩⟩
      else
        ⟨⟨49270030894851,49272621904131⟩,⟨92206946030455,92209537039735⟩,⟨111769901344392,111772492353672⟩,⟨3021419917598,3039582013864⟩⟩
    else
      if x < 15 then
        ⟨⟨45885625621931,45888280082406⟩,⟨86228380059821,86231034520296⟩,⟨104709022310673,104711676771148⟩,⟨2619696713773,2638147171770⟩⟩
      else
        ⟨⟨42935603896093,42938226375118⟩,⟨80979419493354,80982041972379⟩,⟨98491028327699,98493650806724⟩,⟨2292936322434,2311229574140⟩⟩

private def slab2 (x : ℕ) : Pack :=
  if x < 20 then
    if x < 18 then
      if x < 17 then
        ⟨⟨40341459466280,40344050475559⟩,⟨76333930157440,76336521166719⟩,⟨92972908863189,92975499872468⟩,⟨2023474369881,2041613332134⟩⟩
      else
        ⟨⟨38042488367030,38045142827504⟩,⟨72193292340523,72195946800997⟩,⟨88042355644007,88045010104481⟩,⟨1798449479964,1816879118662⟩⟩
    else
      if x < 19 then
        ⟨⟨35991159451649,35993781930673⟩,⟨68479419493354,68482041972378⟩,⟨83610075946747,83612698425771⟩,⟨1608970847937,1627245887982⟩⟩
      else
        ⟨⟨34149509001884,34152100011162⟩,⟨65129448364723,65132039374001⟩,⟨79603924905970,79606515915248⟩,⟨1447790723670,1465913642521⟩⟩
  else
    if x < 22 then
      if x < 21 then
        ⟨⟨32486932811475,32489587271948⟩,⟨62092282239513,62094936699986⟩,⟨75965060958017,75967715418490⟩,⟨1309325281942,1327740173637⟩⟩
      else
        ⟨⟨30978628123329,30981250602352⟩,⟨59326101415551,59328723894574⟩,⟨72645163666046,72647786145069⟩,⟨1189872722891,1208134617677⟩⟩
    else
      if x < 23 then
        ⟨⟨29604054456430,29606645465707⟩,⟨56796115031390,56798706040667⟩,⟨69603924905970,69606515915247⟩,⟨1085954701371,1104065842906⟩⟩
      else
        ⟨⟨28346146061993,28348800522465⟩,⟨54473234620466,54475889080938⟩,⟨66807551800508,66810206260980⟩,⟨994770164104,1013174064243⟩⟩

private def slab3 (x : ℕ) : Pack :=
  if x < 28 then
    if x < 26 then
      if x < 25 then
        ⟨⟨27190749335451,27193371814473⟩,⟨52333094422545,52335716901567⟩,⟨64227655248538,64230277727560⟩,⟨914701648399,932953609551⟩⟩
      else
        ⟨⟨26125793586865,26128384596141⟩,⟨50354891198862,50357482208138⟩,⟨61839949750691,61842540759967⟩,⟨843854093003,861956222331⟩⟩
    else
      if x < 27 then
        ⟨⟨25141017856865,25143672317336⟩,⟨48520853668086,48523508128557⟩,⟨59623643754531,59626298215002⟩,⟨780643395513,799038787765⟩⟩
      else
        ⟨⟨24227786372489,24230408851510⟩,⟨46815853043235,46818475522256⟩,⟨57560988581872,57563611060893⟩,⟨724397484700,742641675543⟩⟩
  else
    if x < 30 then
      if x < 29 then
        ⟨⟨23378540839613,23381131848888⟩,⟨45226686070657,45229277079932⟩,⟨55636475805282,55639066814557⟩,⟨673964121161,692059132331⟩⟩
      else
        ⟨⟨22586739440518,22589393900988⟩,⟨43741881147178,43744535607648⟩,⟨53836606717494,53839261177964⟩,⟨628348009167,646736621187⟩⟩
    else
      if x < 31 then
        ⟨⟨21846833991537,21849456470557⟩,⟨42351567328950,42354189807970⟩,⟨52149733170617,52152355649637⟩,⟨587347511887,605585458731⟩⟩
      else
        ⟨⟨21153846735053,21156437744327⟩,⟨41046957752998,41049548762272⟩,⟨50565481890475,50568072899749⟩,⟨550189981439,568279228405⟩⟩

private def slab4 (x : ℕ) : Pack :=
  if x < 36 then
    if x < 34 then
      if x < 33 then
        ⟨⟨20503406107185,20506060567654⟩,⟨39820312519728,39822966980197⟩,⟨49074701955590,49077356416059⟩,⟨516188411839,534571493732⟩⟩
      else
        ⟨⟨19891799778439,19894422257458⟩,⟨38664931384250,38667553863269⟩,⟨47669446432266,47672068911285⟩,⟨485392999335,503625819142⟩⟩
    else
      if x < 35 then
        ⟨⟨19315611440936,19318202450209⟩,⟨37574735530776,37577326540049⟩,⟨46342508917503,46345099926776⟩,⟨457238727964,475323212045⟩⟩
      else
        ⟨⟨18771804375584,18774458836052⟩,⟨36544309243725,36546963704193⟩,⟨45087461126244,45090115586712⟩,⟨431210572955,449589058379⟩⟩
  else
    if x < 38 then
      if x < 37 then
        ⟨⟨18257812850335,18260435329353⟩,⟨35568956152052,35571578631070⟩,⟨43898707367410,43901329846428⟩,⟨407501746995,425730281705⟩⟩
      else
        ⟨⟨17771209896535,17773800905807⟩,⟨34644332600374,34646923609646⟩,⟨42771080346075,42773671355347⟩,⟨385667285621,403747768142⟩⟩
    else
      if x < 39 then
        ⟨⟨17309816071491,17312470531958⟩,⟨33766531465948,33769185926415⟩,⟨41699927250906,41702581711373⟩,⟨365293232128,383667836760⟩⟩
      else
        ⟨⟨16871811464334,16874433943351⟩,⟨32932173027464,32934795506481⟩,⟨40681204149907,40683826628924⟩,⟨346658077741,364882977690⟩⟩

private def slab5 (x : ℕ) : Pack :=
  if x < 44 then
    if x < 42 then
      if x < 41 then
        ⟨⟨16455420422851,16458011432122⟩,⟨32138066936214,32140657945485⟩,⟨39711104825880,39713695835151⟩,⟨329389548324,347466621621⟩⟩
      else
        ⟨⟨16059034332905,16061688793371⟩,⟨31381319778411,31383974238877⟩,⟨38786174337154,38788828797620⟩,⟨313135724623,331507009103⟩⟩
    else
      if x < 43 then
        ⟨⟨15681335273858,15683957752874⟩,⟨30659445754737,30662068233753⟩,⟨37903426372130,37906048851146⟩,⟨298228072801,316449850750⟩⟩
      else
        ⟨⟨15320990473901,15323581483171⟩,⟨29970045255998,29972636265268⟩,⟨37059991358224,37062582367494⟩,⟨284340081704,302414215682⟩⟩
  else
    if x < 46 then
      if x < 45 then
        ⟨⟨14976783250654,14979437711119⟩,⟨29310926403670,29313580864135⟩,⟨36253246272312,36255900732777⟩,⟨271159345471,289527757157⟩⟩
      else
        ⟨⟨14647743542592,14650366021607⟩,⟨28680227545930,28682850024945⟩,⟨35480945751975,35483568230990⟩,⟨259051404717,277270472092⟩⟩
    else
      if x < 47 then
        ⟨⟨14332848181411,14335439190680⟩,⟨28076105862059,28078696871328⟩,⟨34740881896258,34743472905527⟩,⟨247719536884,265791110575⟩⟩
      else
        ⟨⟨14031156773113,14033811233577⟩,⟨27496867446754,27499521907218⟩,⟨34031024050090,34033678510554⟩,⟨236877315900,255243217456⟩⟩

private def slab6 (x : ℕ) : Pack :=
  if x < 52 then
    if x < 50 then
      if x < 49 then
        ⟨⟨13741946441143,13744568920157⟩,⟨26941097111148,26943719590162⟩,⟨33349658454448,33352280933462⟩,⟨226912866899,245129558839⟩⟩
      else
        ⟨⟨13464415702037,13467006711305⟩,⟨26407353254634,26409944263902⟩,⟨32695055382347,32697646391615⟩,⟨217549426684,235618750257⟩⟩
    else
      if x < 51 then
        ⟨⟨13197823439780,13200477900243⟩,⟨25894303344190,25896957804653⟩,⟨32065615245059,32068269705522⟩,⟨208518129192,226881818697⟩⟩
      else
        ⟨⟨12941626313092,12944248792105⟩,⟨25400858374144,25403480853157⟩,⟨31460013707661,31462636186674⟩,⟨200222463975,218437057091⟩⟩
  else
    if x < 54 then
      if x < 53 then
        ⟨⟨12695184932807,12697775942074⟩,⟨24925871773153,24928462782420⟩,⟨30876873564166,30879464573433⟩,⟨192399384083,210466714571⟩⟩
      else
        ⟨⟨12457904830827,12460559291289⟩,⟨24468278388754,24470932849216⟩,⟨30314914964947,30317569425409⟩,⟨184792183765,203153909184⟩⟩
    else
      if x < 55 then
        ⟨⟨12229375600842,12231998079854⟩,⟨24027232000518,24029854479530⟩,⟨29773104126015,29775726605027⟩,⟨177815046805,196027772057⟩⟩
      else
        ⟨⟨12009078586324,12011669595590⟩,⟨23601806893974,23604397903240⟩,⟨29250328346209,29252919355475⟩,⟨171214565172,189280117951⟩⟩

private def slab7 (x : ℕ) : Pack :=
  if x < 60 then
    if x < 58 then
      if x < 57 then
        ⟨⟨11796529169452,11799183629913⟩,⟨23191139180581,23193793641042⟩,⟨28745548988802,28748203449263⟩,⟨164742636831,183102606653⟩⟩
      else
        ⟨⟨11591417068147,11594039547158⟩,⟨22794566361073,22797188840084⟩,⟨28257952610864,28260575089875⟩,⟨158821040983,177032093202⟩⟩
    else
      if x < 59 then
        ⟨⟨11393315039526,11395906048791⟩,⟨22411330703498,22413921712763⟩,⟨27786628112017,27789219121282⟩,⟨153203279245,171267236574⟩⟩
      else
        ⟨⟨11201822062703,11204476523163⟩,⟨22040722154410,22043376614870⟩,⟨27330721597744,27333376058204⟩,⟨147647454560,166005845755⟩⟩
  else
    if x < 62 then
      if x < 61 then
        ⟨⟨11016704424469,11019326903479⟩,⟨21682219308793,21684841787803⟩,⟨26889589173536,26892211652546⟩,⟨142580838334,160790383380⟩⟩
      else
        ⟨⟨10837605120104,10840196129368⟩,⟨21335194034141,21337785043405⟩,⟨26462475569645,26465066578909⟩,⟨137761974376,155824491855⟩⟩
    else
      if x < 63 then
        ⟨⟨10664187654101,10666842114560⟩,⟨20999055487744,21001709948203⟩,⟨26048670315693,26051324776152⟩,⟨132953518218,151310482282⟩⟩
      else
        ⟨⟨10496277674535,10498900153544⟩,⟨20673392070458,20676014549467⟩,⟨25647661702101,25650284181110⟩,⟨128586776834,146794957071⟩⟩

private def slab8 (x : ℕ) : Pack :=
  if x < 68 then
    if x < 66 then
      if x < 65 then
        ⟨⟨10333572862040,10336163871303⟩,⟨20357676927592,20360267936855⟩,⟨25258816445909,25261407455172⟩,⟨124424033061,142485244587⟩⟩
      else
        ⟨⟨10175787165701,10178441626159⟩,⟨20051412749057,20054067209515⟩,⟨24881536795619,24884191256077⟩,⟨120231334914,138587002537⟩⟩
    else
      if x < 67 then
        ⟨⟨10022792826051,10025415305059⟩,⟨19754274423400,19756896902408⟩,⟨24515415325290,24518037804298⟩,⟨116442997620,134649936151⟩⟩
      else
        ⟨⟨9874330611753,9876921621015⟩,⟨19465815166166,19468406175428⟩,⟨24159915347008,24162506356270⟩,⟨112824117357,130884138981⟩⟩
  else
    if x < 70 then
      if x < 69 then
        ⟨⟨9730154367128,9732808827585⟩,⟨19185611883257,19188266343714⟩,⟨23814528686358,23817183146815⟩,⟨109143306039,127497790747⟩⟩
      else
        ⟨⟨9590173314912,9592795793919⟩,⟨18913408331326,18916030810333⟩,⟨23478931079851,23481553558858⟩,⟨105837150627,124042954621⟩⟩
    else
      if x < 71 then
        ⟨⟨9454162544527,9456753553788⟩,⟨18648821702114,18651412711375⟩,⟨23152663131054,23155254140315⟩,⟨102672892422,120731825385⟩⟩
      else
        ⟨⟨9321907786194,9324562246650⟩,⟨18391488397055,18394142857511⟩,⟨22835288576684,22837943037140⟩,⟨99421106127,117774507159⟩⟩

private def slab9 (x : ℕ) : Pack :=
  if x < 76 then
    if x < 74 then
      if x < 73 then
        ⟨⟨9193347918087,9195970397093⟩,⟨18141207559126,18143830038132⟩,⟨22526550127471,22529172606477⟩,⟨96520114485,114724877811⟩⟩
      else
        ⟨⟨9068285639260,9070876648520⟩,⟨17897647993194,17900239002454⟩,⟨22226050825643,22228641834903⟩,⟨93738814425,111796747576⟩⟩
    else
      if x < 75 then
        ⟨⟨8946532410819,8949186871274⟩,⟨17660494245009,17663148705464⟩,⟨21933412674809,21936067135264⟩,⟨90849301106,109201705718⟩⟩
      else
        ⟨⟨8828051114435,8830673593440⟩,⟨17429590409153,17432212888158⟩,⟨21648432810998,21651055290003⟩,⟨88291237727,106495043068⟩⟩
  else
    if x < 78 then
      if x < 77 then
        ⟨⟨8712666862589,8715257871848⟩,⟨17204647300194,17207238309453⟩,⟨21370765160231,21373356169490⟩,⟨85834813421,103891825159⟩⟩
      else
        ⟨⟨8600212064499,8602866524953⟩,⟨16985388759777,16988043220231⟩,⟨21100079341476,21102733801930⟩,⟨83253314033,101604799350⟩⟩
    else
      if x < 79 then
        ⟨⟨8490669198106,8493291677110⟩,⟨16771695672311,16774318151315⟩,⟨20836217086502,20838839565506⟩,⟨80987447980,99190368543⟩⟩
      else
        ⟨⟨8383881723678,8386472732936⟩,⟨16563313325527,16565904334785⟩,⟨20578874124438,20581465133696⟩,⟨78808423430,96864583281⟩⟩

private def slab10 (x : ℕ) : Pack :=
  if x < 84 then
    if x < 82 then
      if x < 81 then
        ⟨⟨8279699243987,8282353704440⟩,⟨16359997890484,16362652350937⟩,⟨20327759292048,20330413752501⟩,⟨76490468091,94841102618⟩⟩
      else
        ⟨⟨8178120362351,8180742841354⟩,⟨16161660595295,16164283074298⟩,⟨20082751143163,20085373622166⟩,⟨74475112589,92677213498⟩⟩
    else
      if x < 83 then
        ⟨⟨8079003674898,8081594684155⟩,⟨15968075230289,15970666239546⟩,⟨19843580006791,19846171016048⟩,⟨72534376441,90589746349⟩⟩
      else
        ⟨⟨7982213002726,7984867463178⟩,⟨15779024760492,15781679220944⟩,⟨19609987256447,19612641716899⟩,⟨70443239386,88793084247⟩⟩
  else
    if x < 86 then
      if x < 85 then
        ⟨⟨7887760315894,7890382794896⟩,⟨15594445620820,15597068099822⟩,⟨19381882065507,19384504544509⟩,⟨68643884035,86845223479⟩⟩
      else
        ⟨⟨7795516786167,7798107795423⟩,⟨15414135332768,15416726342024⟩,⟨19159023599344,19161614608600⟩,⟨66908981684,84963617074⟩⟩
    else
      if x < 87 then
        ⟨⟨7705358074709,7708012535160⟩,⟨15237899219367,15240553679818⟩,⟨18941180407865,18943834868316⟩,⟨65014117776,83363227736⟩⟩
      else
        ⟨⟨7617307307105,7619929786106⟩,⟨15065694794647,15068317273648⟩,⟨18728287294266,18730909773267⟩,⟨63401995715,81602625901⟩⟩

private def slab11 (x : ℕ) : Pack :=
  if x < 92 then
    if x < 90 then
      if x < 89 then
        ⟨⟨7531246173060,7533837182315⟩,⟨14897339467135,14899930476390⟩,⟨18520127611611,18522718620866⟩,⟨61845814771,79899765433⟩⟩
      else
        ⟨⟨7447060257326,7449714717776⟩,⟨14732657334815,14735311795265⟩,⟨18316492751694,18319147212144⟩,⟨60121652218,78470076536⟩⟩
    else
      if x < 91 then
        ⟨⟨7364782054580,7367404533580⟩,⟨14571623648402,14574246127402⟩,⟨18117339102673,18119961581673⟩,⟨58672630237,76872598180⟩⟩
      else
        ⟨⟨7284302105892,7286893115146⟩,⟨14414072582999,14416663592253⟩,⟨17922470427772,17925061437026⟩,⟨57272379135,75325689961⟩⟩
  else
    if x < 94 then
      if x < 93 then
        ⟨⟨7205514363607,7208168824056⟩,⟨14259844096045,14262498556494⟩,⟨17731697430057,17734351890506⟩,⟨55697378607,74045161750⟩⟩
      else
        ⟨⟨7128459237613,7131081716612⟩,⟨14108928448865,14111550927864⟩,⟨17544994780329,17547617259328⟩,⟨54391089625,72590437815⟩⟩
    else
      if x < 95 then
        ⟨⟨7053034760842,7055625770095⟩,⟨13961174032275,13963765041528⟩,⟨17362183560897,17364774570150⟩,⟨53127496983,71180208592⟩⟩
      else
        ⟨⟨6979141981038,6981796441486⟩,⟨13816434274518,13819088734966⟩,⟨17183090890668,17185745351116⟩,⟨51683412013,70030594259⟩⟩

private def slab12 (x : ℕ) : Pack :=
  if x < 100 then
    if x < 98 then
      if x < 97 then
        ⟨⟨6906828031940,6909450510938⟩,⟨13674712209178,13677334688176⟩,⟨17007707008999,17010329487997⟩,⟨50502571279,68701338245⟩⟩
      else
        ⟨⟨6835997321884,6838588331136⟩,⟨13535868343812,13538459353064⟩,⟨16835867771424,16838458780676⟩,⟨49359253129,67411402391⟩⟩
    else
      if x < 99 then
        ⟨⟨6766556947025,6769211407472⟩,⟨13399767607852,13402422068299⟩,⟨16667414323012,16670068783459⟩,⟨48030544052,66377161998⟩⟩
      else
        ⟨⟨6698559782435,6701182261432⟩,⟨13266423957673,13269046436670⟩,⟨16502350227111,16504972706108⟩,⟨46960405913,65158626699⟩⟩
  else
    if x < 102 then
      if x < 101 then
        ⟨⟨6631915689231,6634506698482⟩,⟨13135708279787,13138299289038⟩,⟨16340524002849,16343115012100⟩,⟨45923361748,63974982231⟩⟩
      else
        ⟨⟨6566536945025,6569191405471⟩,⟨13007495370920,13010149831366⟩,⟨16181788837387,16184443297833⟩,⟨44696727806,63042814806⟩⟩
    else
      if x < 103 then
        ⟨⟨6502481351063,6505103830059⟩,⟨12881808573058,12884431052054⟩,⟨16026159750921,16028782229917⟩,⟨43724650967,61922357540⟩⟩
      else
        ⟨⟨6439663454299,6442254463549⟩,⟨12758527704587,12761118713837⟩,⟨15873496167991,15876087177241⟩,⟨42781859489,60832981844⟩⟩

private def slab13 (x : ℕ) : Pack :=
  if x < 108 then
    if x < 106 then
      if x < 105 then
        ⟨⟨6377999991783,6380654452228⟩,⟨12637536066444,12640190526889⟩,⟨15723661661283,15726316121728⟩,⟨41645862641,59991449176⟩⟩
      else
        ⟨⟨6317553010795,6320175489790⟩,⟨12518865101504,12521487580499⟩,⟨15576681146103,15579303625098⟩,⟨40760959844,58958181445⟩⟩
    else
      if x < 107 then
        ⟨⟨6258241103066,6260832112315⟩,⟨12402402348462,12404993357711⟩,⟨15432423479212,15435014488461⟩,⟨39902052492,57952704779⟩⟩
      else
        ⟨⟨6199984860497,6202639320941⟩,⟨12288038469240,12290692929684⟩,⟨15290761228383,15293415688827⟩,⟨38846812947,57191926946⟩⟩
  else
    if x < 110 then
      if x < 109 then
        ⟨⟨6142850005904,6145472484898⟩,⟨12175811928263,12178434407257⟩,⟨15151727890962,15154350369956⟩,⟨38039666842,56236430287⟩⟩
      else
        ⟨⟨6086758637149,6089349646397⟩,⟨12065616964948,12068207974196⟩,⟨15015200515261,15017791524509⟩,⟨37255662459,55305870433⟩⟩
    else
      if x < 111 then
        ⟨⟨6031634692147,6034289152590⟩,⟨11957350638553,11960005098996⟩,⟨14881059491248,14883713951691⟩,⟨36272610721,54617277840⟩⟩
      else
        ⟨⟨5977547088308,5980169567301⟩,⟨11851057523782,11853680002775⟩,⟨14749345788918,14751968267911⟩,⟨35535042016,53731371956⟩⟩

private def slab14 (x : ℕ) : Pack :=
  if x < 116 then
    if x < 114 then
      if x < 113 then
        ⟨⟨5924420974812,5927011984059⟩,⟨11746637698601,11749228707848⟩,⟨14619943598265,14622534607512⟩,⟨34818129908,52867917263⟩⟩
      else
        ⟨⟨5872183205262,5874837665704⟩,⟨11643993803458,11646648263900⟩,⟨14492740137412,14495394597854⟩,⟨33899803659,52244047520⟩⟩
    else
      if x < 115 then
        ⟨⟨5820905484298,5823527963290⟩,⟨11543175750383,11545798229375⟩,⟨14367782907356,14370405386348⟩,⟨33224680834,51420599984⟩⟩
      else
        ⟨⟨5770515626602,5773106635848⟩,⟨11444088723486,11446679732732⟩,⟨14244962347328,14247553356574⟩,⟨32568042398,50617430982⟩⟩
  else
    if x < 118 then
      if x < 117 then
        ⟨⟨5720943035874,5723597496315⟩,⟨11346640250084,11349294710525⟩,⟨14124171657389,14126826117830⟩,⟨31707919186,50051761585⟩⟩
      else
        ⟨⟨5672261857394,5674884336385⟩,⟨11250884921008,11253507399999⟩,⟨14005464066777,14008086545768⟩,⟨31089001473,49284530807⟩⟩
    else
      if x < 119 then
        ⟨⟨5624402242617,5626993251862⟩,⟨11156732401647,11159323410892⟩,⟨13888735502073,13891326511318⟩,⟨30486662745,48535672747⟩⟩
      else
        ⟨⟨5577295833404,5579950293844⟩,⟨11064094512993,11066748973433⟩,⟨13773884421856,13776538882296⟩,⟨29679021441,48022482533⟩⟩

private def slab15 (x : ℕ) : Pack :=
  if x < 124 then
    if x < 122 then
      if x < 121 then
        ⟨⟨5531018919541,5533641398531⟩,⟨10973029961297,10975652440287⟩,⟨13660969096404,13663591575394⟩,⟨29110828583,47305987509⟩⟩
      else
        ⟨⟨5485503707997,5488094717241⟩,⟨10883452357923,10886043367167⟩,⟨13549890286568,13552481295812⟩,⟨28557537737,46606187850⟩⟩
    else
      if x < 123 then
        ⟨⟨5440683811547,5443338271986⟩,⟨10795277308692,10797931769131⟩,⟨13440551088523,13443205548962⟩,⟨27797343242,46140441702⟩⟩
      else
        ⟨⟨5396637410437,5399259889426⟩,⟨10708567151380,10711189630369⟩,⟨13333014222995,13335636701984⟩,⟨27275046941,45469853453⟩⟩
  else
    if x < 126 then
      if x < 125 then
        ⟨⟨5353298525554,5355889534797⟩,⟨10623238982956,10625829992199⟩,⟨13227184723125,13229775732368⟩,⟨26766172020,44814479587⟩⟩
      else
        ⟨⟨5310602510734,5313256971172⟩,⟨10539211755911,10541866216349⟩,⟨13122969787710,13125624248148⟩,⟨26048978873,44391732037⟩⟩
    else
      if x < 127 then
        ⟨⟨5268629217913,5271251696901⟩,⟨10456551022348,10459173501336⟩,⟨13020436078459,13023058557447⟩,⟨25568311890,43762782702⟩⟩
      else
        ⟨⟨5227314273586,5229905282828⟩,⟨10375176967453,10377767976695⟩,⟨12919492415433,12922083424675⟩,⟨25099755048,43147736187⟩⟩

private def slab16 (x : ℕ) : Pack :=
  if x < 132 then
    if x < 130 then
      if x < 129 then
        ⟨⟨5186594574227,5189249034664⟩,⟨10295011511711,10297665972148⟩,⟨12820049637462,12822704097899⟩,⟨24421626469,42764050458⟩⟩
      else
        ⟨⟨5146551454378,5149173933365⟩,⟨10216123060577,10218745539564⟩,⟨12722177906186,12724800385173⟩,⟨23978806174,42172956838⟩⟩
    else
      if x < 131 then
        ⟨⟨5107121965894,5109712975135⟩,⟨10138434543211,10141025552452⟩,⟨12625789407915,12628380417156⟩,⟨23546931441,41594601159⟩⟩
      else
        ⟨⟨5068244375991,5070898836427⟩,⟨10061870519697,10064524980133⟩,⟨12530798220131,12533452680567⟩,⟨22904371054,41246480886⟩⟩
  else
    if x < 134 then
      if x < 133 then
        ⟨⟨5030001337828,5032623816814⟩,⟨9986501935434,9989124414420⟩,⟨12437277621286,12439900100272⟩,⟨22496034857,40689879870⟩⟩
      else
        ⟨⟨4992331172116,4994922181356⟩,⟨9912254164359,9914845173599⟩,⟨12345142798127,12347733807367⟩,⟨22097607053,40144979346⟩⟩
    else
      if x < 135 then
        ⟨⟨4955173367398,4957827827833⟩,⟨9839054120411,9841708580846⟩,⟨12254310717367,12256965177802⟩,⟨21487501061,39829310750⟩⟩
      else
        ⟨⟨4918611752755,4921234231740⟩,⟨9766975015946,9769597494931⟩,⟨12164857440399,12167479919384⟩,⟨21110651664,39304204559⟩⟩

private def slab17 (x : ℕ) : Pack :=
  if x < 140 then
    if x < 138 then
      if x < 137 then
        ⟨⟨4882585781423,4885176790662⟩,⟨9695944408790,9698535418029⟩,⟨12076700835280,12079291844519⟩,⟨20742784534,38789872475⟩⟩
      else
        ⟨⟨4847036032984,4849690493418⟩,⟨9625891317321,9628545777755⟩,⟨11989760452817,11992414913251⟩,⟨20162352565,38503875207⟩⟩
    else
      if x < 139 then
        ⟨⟨4812047387879,4814669866863⟩,⟨9556890982333,9559513461317⟩,⟨11904114845489,11906737324473⟩,⟨19814311358,38007584789⟩⟩
      else
        ⟨⟨4777560312747,4780151321985⟩,⟨9488872917358,9491463926596⟩,⟨11819684283415,11822275292653⟩,⟨19474423369,37521239187⟩⟩
  else
    if x < 142 then
      if x < 141 then
        ⟨⟨4743516364247,4746170824680⟩,⟨9421768026854,9424422487287⟩,⟨11736390634230,11739045094663⟩,⟨18921176535,37262424387⟩⟩
      else
        ⟨⟨4710001365123,4712623844106⟩,⟨9355653371024,9358275850007⟩,⟨11654314685617,11656937164600⟩,⟨18599543784,36792549601⟩⟩
    else
      if x < 143 then
        ⟨⟨4676956691017,4679547700254⟩,⟨9290460218946,9293051228183⟩,⟨11573378864696,11575969873933⟩,⟨18285320323,36331875475⟩⟩
      else
        ⟨⟨4644324775694,4646979236126⟩,⟨9226121169432,9228775629864⟩,⟨11493507121163,11496161581595⟩,⟨17757025305,36098009855⟩⟩

private def slab18 (x : ℕ) : Pack :=
  if x < 148 then
    if x < 146 then
      if x < 145 then
        ⟨⟨4612192288441,4614814767423⟩,⟨9162714918391,9165337397373⟩,⟨11414782252926,11417404731908⟩,⟨17459646026,35652395339⟩⟩
      else
        ⟨⟨4580501422148,4583092431384⟩,⟨9100174314375,9102765323611⟩,⟨11337128628446,11339719637682⟩,⟨17169006953,35215312188⟩⟩
    else
      if x < 147 then
        ⟨⟨4549195399743,4551849860174⟩,⟨9038433481745,9041087942176⟩,⟨11260472072692,11263126533123⟩,⟨16663655146,35004387177⟩⟩
      else
        ⟨⟨4518361652739,4520984131720⟩,⟨8977572590227,8980195069208⟩,⟨11184897195455,11187519674436⟩,⟨16388589751,34581092994⟩⟩
  else
    if x < 150 then
      if x < 149 then
        ⟨⟨4487943110412,4490534119647⟩,⟨8917525912549,8920116921784⟩,⟨11110330116245,11112921125480⟩,⟨16119661468,34165726882⟩⟩
      else
        ⟨⟨4457883707281,4460538167711⟩,⟨8858228949602,8860883410032⟩,⟨11036698352678,11039352813108⟩,⟨15635442384,33975932030⟩⟩
    else
      if x < 151 then
        ⟨⟨4428271562649,4430894041629⟩,⟨8799763201892,8802385680872⟩,⟨10964088151117,10966710630097⟩,⟨15380941356,33573208338⟩⟩
      else
        ⟨⟨4399050270731,4401641279965⟩,⟨8742064228995,8744655238229⟩,⟨10892427213779,10895018223013⟩,⟨15132032675,33177867765⟩⟩

private def slab19 (x : ℕ) : Pack :=
  if x < 156 then
    if x < 154 then
      if x < 153 then
        ⟨⟨4370164409036,4372818869465⟩,⟨8685068776442,8687723236871⟩,⟨10821644589238,10824299049667⟩,⟨14667310950,33007567748⟩⟩
      else
        ⟨⟨4341702718776,4344325197755⟩,⟨8628859548827,8631482027806⟩,⟨10751828005083,10754450484062⟩,⟨14431792921,32623832877⟩⟩
    else
      if x < 155 then
        ⟨⟨4313609395817,4316200405050⟩,⟨8573373270831,8575964280064⟩,⟨10682906596951,10685497606184⟩,⟨14201374164,32246987875⟩⟩
      else
        ⟨⟨4285829599844,4288484060272⟩,⟨8518547815617,8521202276045⟩,⟨10614810800871,10617465261299⟩,⟨13754669619,32094702552⟩⟩
  else
    if x < 158 then
      if x < 157 then
        ⟨⟨4258452635526,4261075114504⟩,⟨8464466979372,8467089458350⟩,⟨10547629687678,10550252166656⟩,⟨13536702345,31728523978⟩⟩
      else
        ⟨⟨4231423244184,4234014253416⟩,⟨8411068543706,8413659552938⟩,⟨10481293693726,10483884702958⟩,⟨13323387183,31368787948⟩⟩
    else
      if x < 159 then
        ⟨⟨4204687113639,4207341574066⟩,⟨8358291405361,8360945865788⟩,⟨10415734514839,10418388975266⟩,⟨12893357481,31233175023⟩⟩
      else
        ⟨⟨4178334060035,4180956539012⟩,⟨8306220352004,8308842830981⟩,⟨10351042442259,10353664921236⟩,⟨12691641280,30883252803⟩⟩

private def slab20 (x : ℕ) : Pack :=
  if x < 164 then
    if x < 162 then
      if x < 161 then
        ⟨⟨4152309320134,4154900329365⟩,⟨8254794125829,8257385135060⟩,⟨10287149094829,10289740104060⟩,⟨12494170910,30539366689⟩⟩
      else
        ⟨⟨4126559061762,4129213522188⟩,⟨8203952554414,8206607014840⟩,⟨10223987314349,10226641774775⟩,⟨12079596435,30419206588⟩⟩
    else
      if x < 163 then
        ⟨⟨4101173566208,4103796045184⟩,⟨8153781327614,8156403806590⟩,⟨10161648502866,10164270981842⟩,⟨11892949734,30084358904⟩⟩
      else
        ⟨⟨4076098521064,4078689530294⟩,⟨8104220062212,8106811071442⟩,⟨10100065356148,10102656365378⟩,⟨11710179058,29755177373⟩⟩
  else
    if x < 166 then
      if x < 165 then
        ⟨⟨4051280531199,4053934991624⟩,⟨8055209433784,8057863894209⟩,⟨10039171760272,10041826220697⟩,⟨11309949694,29649360022⟩⟩
      else
        ⟨⟨4026810301661,4029432780636⟩,⟨8006835954557,8009458433532⟩,⟨9979060130094,9981682609069⟩,⟨11137296379,29328510532⟩⟩
    else
      if x < 167 then
        ⟨⟨4002633930997,4005224940226⟩,⟨7959040038984,7961631048213⟩,⟨9919664143852,9922255153081⟩,⟨10968181897,29012989864⟩⟩
      else
        ⟨⟨3978698422689,3981352883113⟩,⟨7911763136492,7914417596916⟩,⟨9860918640843,9863573101267⟩,⟨10581285440,28920503101⟩⟩

private def slab21 (x : ℕ) : Pack :=
  if x < 172 then
    if x < 170 then
      if x < 169 then
        ⟨⟨3955094868500,3957717347474⟩,⟨7865092510192,7867714989166⟩,⟨9802916960927,9805539439901⟩,⟨10421643760,28612669840⟩⟩
      else
        ⟨⟨3931769742215,3934360751443⟩,⟨7818969303263,7821560312491⟩,⟨9745593680129,9748184689357⟩,⟨10265232945,28309857301⟩⟩
    else
      if x < 171 then
        ⟨⟨3908670411485,3911324871908⟩,⟨7773335672484,7775990132907⟩,⟨9688884509272,9691538969695⟩,⟨9890744919,28229776693⟩⟩
      else
        ⟨⟨3885888321561,3888510800534⟩,⟨7728279567688,7730902046661⟩,⟨9632883634395,9635506113368⟩,⟨9743217728,27934062314⟩⟩
  else
    if x < 174 then
      if x < 173 then
        ⟨⟨3863370289411,3865961298638⟩,⟨7683742798869,7686333808096⟩,⟨9577526453239,9580117462466⟩,⟨9598639671,27643086802⟩⟩
      else
        ⟨⟨3841064015920,3843718476342⟩,⟨7639668170396,7642322630818⟩,⟨9522749474716,9525403935138⟩,⟨9235714361,27574566675⟩⟩
    else
      if x < 175 then
        ⟨⟨3819061269971,3821683748943⟩,⟨7596144261135,7598766740107⟩,⟨9468647660148,9471270139120⟩,⟨9099480517,27290149849⟩⟩
      else
        ⟨⟨3797309182888,3799900192114⟩,⟨7553113492185,7555704501411⟩,⟨9415157160520,9417748169746⟩,⟨8965937676,27010213641⟩⟩

private def slab22 (x : ℕ) : Pack :=
  if x < 180 then
    if x < 178 then
      if x < 177 then
        ⟨⟨3775755760957,3778410221378⟩,⟨7510519261705,7513173722126⟩,⟨9362215216706,9364869677127⟩,⟨8613800211,26952479166⟩⟩
      else
        ⟨⟨3754493069810,3757115548781⟩,⟨7468450725621,7471073204592⟩,⟨9309917501418,9312539980389⟩,⟨8488106980,26678606982⟩⟩
    else
      if x < 179 then
        ⟨⟨3733468529160,3736059538385⟩,⟨7426850865923,7429441875148⟩,⟨9258200857155,9260791866380⟩,⟨8364867888,26408978441⟩⟩
      else
        ⟨⟨3712630425604,3715284886024⟩,⟨7385663626034,7388318086454⟩,⟨9207003197088,9209657657508⟩,⟨8022807236,26361318627⟩⟩
  else
    if x < 182 then
      if x < 181 then
        ⟨⟨3692071097276,3694693576246⟩,⟨7344978692037,7347601171007⟩,⟨9156420847646,9159043326616⟩,⟨7906963566,26097299867⟩⟩
      else
        ⟨⟨3671738228843,3674329238067⟩,⟨7304739561469,7307330570693⟩,⟨9106391287080,9108982296304⟩,⟨7793356369,25837306977⟩⟩
    else
      if x < 183 then
        ⟨⟨3651580364554,3654234824973⟩,⟨7264890679175,7267545139594⟩,⟨9056853046938,9059507507357⟩,⟨7460719129,25799068464⟩⟩
      else
        ⟨⟨3631690093140,3634312572109⟩,⟨7225522218990,7228144697959⟩,⟨9007903055215,9010525534184⟩,⟨7354089681,25544267634⟩⟩

private def slab23 (x : ℕ) : Pack :=
  if x < 188 then
    if x < 186 then
      if x < 185 then
        ⟨⟨3612015343034,3614606352257⟩,⟨7186578152986,7189169162209⟩,⟨8959479375463,8962070384686⟩,⟨7249496403,25293292267⟩⟩
      else
        ⟨⟨3592504895643,3595159356061⟩,⟨7148003387746,7150657848164⟩,⟨8911521108792,8914175569210⟩,⟨6925681289,25263873809⟩⟩
    else
      if x < 187 then
        ⟨⟨3573251570466,3575874049434⟩,⟨7109888546465,7112511025433⟩,⟨8864125737525,8866748216493⟩,⟨6827681135,25017705833⟩⟩
      else
        ⟨⟨3554203520517,3556794529739⟩,⟨7072178038586,7074769047808⟩,⟨8817231864795,8819822874017⟩,⟨6731532572,24775178644⟩⟩
  else
    if x < 190 then
      if x < 189 then
        ⟨⟨3535309745792,3537964206209⟩,⟨7034817196462,7037471656879⟩,⟨8770779117012,8773433577429⟩,⟨6415985504,24754026201⟩⟩
      else
        ⟨⟨3516663278584,3519285757551⟩,⟨6997897057819,7000519536786⟩,⟨8724865487971,8727487966938⟩,⟨6326075401,24515951696⟩⟩
    else
      if x < 191 then
        ⟨⟨3498212479084,3500803488305⟩,⟨6961362435750,6963953444971⟩,⟨8679430078884,8682021088105⟩,⟨6237846578,24281347576⟩⟩
      else
        ⟨⟨3479906549028,3482561009444⟩,⟨6925159055716,6927813516132⟩,⟨8634413001265,8637067461681⟩,⟨5930056303,24267949934⟩⟩

private def slab24 (x : ℕ) : Pack :=
  if x < 196 then
    if x < 194 then
      if x < 193 then
        ⟨⟨3461838717181,3464461196147⟩,⟨6889378338340,6892000817306⟩,⟨8589912721440,8592535200406⟩,⟨5847738478,24037470996⟩⟩
      else
        ⟨⟨3443957535103,3446548544323⟩,⟨6853965469715,6856556478935⟩,⟨8545868800970,8548459810190⟩,⟨5766944586,23810305008⟩⟩
    else
      if x < 195 then
        ⟨⟨3426212390953,3428866851368⟩,⟨6818866538710,6821520999125⟩,⟨8502221799912,8504876260327⟩,⟨5466438767,23804189868⟩⟩
      else
        ⟨⟨3408696695128,3411319174093⟩,⟨6784173320061,6786795799026⟩,⟨8459070621686,8461693100651⟩,⟨5391253147,23580846300⟩⟩
  else
    if x < 198 then
      if x < 197 then
        ⟨⟨3391359176172,3393950185391⟩,⟨6749831344963,6752422354182⟩,⟨8416355253853,8418946263072⟩,⟨5317445912,23360670050⟩⟩
      else
        ⟨⟨3374149394728,3376803855142⟩,⟨6715787038646,6718441499060⟩,⟨8374016671707,8376671132121⟩,⟨5023787626,23361400527⟩⟩
    else
      if x < 199 then
        ⟨⟨3357160929307,3359783408271⟩,⟨6682132503735,6684754982699⟩,⟨8332154183469,8334776662433⟩,⟨4955308465,23144766465⟩⟩
      else
        ⟨⟨3340342672334,3342933681552⟩,⟨6648813591093,6651404600311⟩,⟨8290708171379,8293299180597⟩,⟨4888072892,22931164845⟩⟩

private def slab25 (x : ℕ) : Pack :=
  if x < 204 then
    if x < 202 then
      if x < 201 then
        ⟨⟨3323644344223,3326298804636⟩,⟨6615777037646,6618431498059⟩,⟨8249619995587,8252274456000⟩,⟨4600857492,22938336328⟩⟩
      else
        ⟨⟨3307159679276,3309782158239⟩,⟨6583115249979,6585737728942⟩,⟨8208989339643,8211611818606⟩,⟨4538690341,22728017213⟩⟩
    else
      if x < 203 then
        ⟨⟨3290837721839,3293428731056⟩,⟨6550774375407,6553365384624⟩,⟨8168756951867,8171347961084⟩,⟨4477641795,22520605479⟩⟩
      else
        ⟨⟨3274628340498,3277282800910⟩,⟨6518701440025,6521355900437⟩,⟨8128864549517,8131519009929⟩,⟨4196494088,22533842812⟩⟩
  else
    if x < 206 then
      if x < 205 then
        ⟨⟨3258625414085,3261247893047⟩,⟨6486989132513,6489611611475⟩,⟨8089412164535,8092034643497⟩,⟨4140273076,22329472667⟩⟩
      else
        ⟨⟨3242778127943,3245369137159⟩,⟨6455583875419,6458174884635⟩,⟨8050340885176,8052931894392⟩,⟨4085054654,22127893814⟩⟩
    else
      if x < 207 then
        ⟨⟨3227036488224,3229690948635⟩,⟨6424432963404,6427087423815⟩,⟨8011592760419,8014247220830⟩,⟨3809626368,22146848760⟩⟩
      else
        ⟨⟨3211494507994,3214116986955⟩,⟨6393629347241,6396251826202⟩,⟨7973268145952,7975890624913⟩,⟨3759011751,21948087742⟩⟩

private def slab26 (x : ℕ) : Pack :=
  if x < 212 then
    if x < 210 then
      if x < 209 then
        ⟨⟨3196101503597,3198692512812⟩,⟨6363119705285,6365710714500⟩,⟨7935308446029,7937899455244⟩,⟨3709291917,21752010137⟩⟩
      else
        ⟨⟨3180807609044,3183462069454⟩,⟨6332851581899,6335506042309⟩,⟨7897656018099,7900310478509⟩,⟨3439259415,21776359093⟩⟩
    else
      if x < 211 then
        ⟨⟨3165706962207,3168329441167⟩,⟨6302918171625,6305540650585⟩,⟨7860411519011,7863033997971⟩,⟨3393935371,21582891284⟩⟩
      else
        ⟨⟨3150749001273,3153340010487⟩,⟨6273266390821,6275857400035⟩,⟨7823516647076,7826107656290⟩,⟨3349405823,21392006533⟩⟩
  else
    if x < 214 then
      if x < 213 then
        ⟨⟨3135883979215,3138538439624⟩,⟨6243844016256,6246498476665⟩,⟨7786914046892,7789568507301⟩,⟨3084468040,21421448469⟩⟩
      else
        ⟨⟨3121206150068,3123828629027⟩,⟨6214744469432,6217366948391⟩,⟨7750704655750,7753327134709⟩,⟨3044140675,21232979885⟩⟩
    else
      if x < 215 then
        ⟨⟨3106665065460,3109256074673⟩,⟨6185914888376,6188505897589⟩,⟨7714830445877,7717421455090⟩,⟨3004514418,21047000905⟩⟩
      else
        ⟨⟨3092211089162,3094865549570⟩,⟨6157303266381,6159957726789⟩,⟨7679234329444,7681888789852⟩,⟨2744390999,21081255500⟩⟩

private def slab27 (x : ℕ) : Pack :=
  if x < 220 then
    if x < 218 then
      if x < 217 then
        ⟨⟨3077938583436,3080561062394⟩,⟨6129003236474,6131625715432⟩,⟨7644017505151,7646639984109⟩,⟨2708786545,20897512286⟩⟩
      else
        ⟨⟨3063797205638,3066388214850⟩,⟨6100962143341,6103553152553⟩,⟨7609122200634,7611713209846⟩,⟨2673796148,20716171563⟩⟩
    else
      if x < 219 then
        ⟨⟨3049737422836,3052391883243⟩,⟨6073128182206,6075782642613⟩,⟨7574491577643,7577146038050⟩,⟨2418225763,20754977518⟩⟩
      else
        ⟨⟨3035853698223,3038476177180⟩,⟨6045595183427,6048217662384⟩,⟨7540227078780,7542849557737⟩,⟨2387088946,20575704319⟩⟩
  else
    if x < 222 then
      if x < 221 then
        ⟨⟨3022095787790,3024686797001⟩,⟨6018310684543,6020901693754⟩,⟨7506271170067,7508862179278⟩,⟨2356484964,20398752329⟩⟩
      else
        ⟨⟨3008414255002,3011068715408⟩,⟨5991223069280,5993877529686⟩,⟨7472567246267,7475221706673⟩,⟨2105223777,20441865840⟩⟩
    else
      if x < 223 then
        ⟨⟨2994903657273,2997526136229⟩,⟨5964426352259,5967048831215⟩,⟨7439216977770,7441839456726⟩,⟨2078316339,20266824320⟩⟩
      else
        ⟨⟨2981513842698,2984104851908⟩,⟨5937868251160,5940459260370⟩,⟨7406163053301,7408754062511⟩,⟨2051865880,20094028096⟩⟩

private def slab28 (x : ℕ) : Pack :=
  if x < 228 then
    if x < 226 then
      if x < 225 then
        ⟨⟨2968195464784,2970849925189⟩,⟨5911497325838,5914151786243⟩,⟨7373349085375,7376003545780⟩,⟨1804686163,20141221466⟩⟩
      else
        ⟨⟨2955043168983,2957665647938⟩,⟨5885407763136,5888030242091⟩,⟨7340876957316,7343499436271⟩,⟨1781785518,19970188965⟩⟩
    else
      if x < 227 then
        ⟨⟨2942006889475,2944597898684⟩,⟨5859547449155,5862138458364⟩,⟨7308689566090,7311280575299⟩,⟨1759270943,19801330795⟩⟩
      else
        ⟨⟨2929037363952,2931691824356⟩,⟨5833865108468,5836519568872⟩,⟨7276730727888,7279385188292⟩,⟨1515959817,19852391175⟩⟩
  else
    if x < 230 then
      if x < 229 then
        ⟨⟨2916229320202,2918851799156⟩,⟨5808455089031,5811077567985⟩,⟨7245102525259,7247725004213⟩,⟨1496857830,19685159488⟩⟩
      else
        ⟨⟨2903532772937,2906123782145⟩,⟨5783265434547,5785856443755⟩,⟨7213748050064,7216339059272⟩,⟨1478075569,19520035734⟩⟩
    else
      if x < 231 then
        ⟨⟨2890898538628,2893552999031⟩,⟨5758245023774,5760899484177⟩,⟨7182611309170,7185265769573⟩,⟨1238433855,19574763974⟩⟩
      else
        ⟨⟨2878421422133,2881043901086⟩,⟨5733488355519,5736110834472⟩,⟨7151794571690,7154417050643⟩,⟨1222935733,19411138239⟩⟩

private def slab29 (x : ℕ) : Pack :=
  if x < 236 then
    if x < 234 then
      if x < 233 then
        ⟨⟨2866051513567,2868642522774⟩,⟨5708943621095,5711534630302⟩,⟨7121241112044,7123832121251⟩,⟨1207695208,19249558258⟩⟩
      else
        ⟨⟨2853739703186,2856394163588⟩,⟨5684559843706,5687214304108⟩,⟨7090895115759,7093549576161⟩,⟨971536384,19307767865⟩⟩
    else
      if x < 235 then
        ⟨⟨2841580868052,2844203347004⟩,⟨5660431663527,5663054142479⟩,⟨7060859026805,7063481505757⟩,⟨959459659,19147565550⟩⟩
      else
        ⟨⟨2829525168941,2832116178147⟩,⟨5636507410234,5639098419440⟩,⟨7031076290751,7033667299957⟩,⟨947582301,18989350710⟩⟩
  else
    if x < 238 then
      if x < 237 then
        ⟨⟨2817523565275,2820178025676⟩,⟨5612736242471,5615390702872⟩,⟨7001491260665,7004145721066⟩,⟨714731549,19050866895⟩⟩
      else
        ⟨⟨2805671001817,2808293480768⟩,⟨5589212933001,5591835411952⟩,⟨6972206544536,6974829023487⟩,⟨705905156,18893916873⟩⟩
    else
      if x < 239 then
        ⟨⟨2793917705617,2796508714822⟩,⟨5565885941308,5568476950513⟩,⟨6943165748519,6945756757724⟩,⟨697223510,18738899659⟩⟩
      else
        ⟨⟨2782214700985,2784869161385⟩,⟨5542704553132,5545359013532⟩,⟨6914313382924,6916967843324⟩,⟨467516845,18803558464⟩⟩

private def slab30 (x : ℕ) : Pack :=
  if x < 244 then
    if x < 242 then
      if x < 241 then
        ⟨⟨2770656996215,2773279475165⟩,⟨5519763665691,5522386144641⟩,⟨6885752209716,6888374688666⟩,⟨461780277,18649700170⟩⟩
      else
        ⟨⟨2759194880568,2761785889772⟩,⟨5497011860347,5499602869551⟩,⟨6857425985847,6860016995051⟩,⟨456137181,18497723362⟩⟩
    else
      if x < 243 then
        ⟨⟨2747779439278,2750433899677⟩,⟨5474398542204,5477053002603⟩,⟨6829279369319,6831933829718⟩,⟨229420655,18565370866⟩⟩
      else
        ⟨⟨2736505740303,2739128219252⟩,⟨5452018725392,5454641204341⟩,⟨6801415266762,6804037745711⟩,⟨226623192,18414453523⟩⟩
  else
    if x < 246 then
      if x < 245 then
        ⟨⟨2725324131348,2727915140551⟩,⟨5429821105795,5432412114998⟩,⟨6773777576840,6776368586043⟩,⟨223871026,18265369446⟩⟩
      else
        ⟨⟨2714185754891,2716840215289⟩,⟨5407755200707,5410409661105⟩,⟨6746311096387,6748965556785⟩,⟨0,18335861037⟩⟩
    else
      if x < 247 then
        ⟨⟨2703185734972,2705808213920⟩,⟨5385916134171,5388538613119⟩,⟨6719118868053,6721741347001⟩,⟨0,18187742949⟩⟩
      else
        ⟨⟨2692274474239,2694865483441⟩,⟨5364252709762,5366843718964⟩,⟨6692144923779,6694735932981⟩,⟨0,18041412787⟩⟩

def table (x : ℕ) : Pack :=
  if x < 120 then
    if x < 56 then
      if x < 24 then
        if x < 8 then
          slab0 x
        else
          if x < 16 then
            slab1 x
          else
            slab2 x
      else
        if x < 40 then
          if x < 32 then
            slab3 x
          else
            slab4 x
        else
          if x < 48 then
            slab5 x
          else
            slab6 x
    else
      if x < 88 then
        if x < 72 then
          if x < 64 then
            slab7 x
          else
            slab8 x
        else
          if x < 80 then
            slab9 x
          else
            slab10 x
      else
        if x < 104 then
          if x < 96 then
            slab11 x
          else
            slab12 x
        else
          if x < 112 then
            slab13 x
          else
            slab14 x
  else
    if x < 184 then
      if x < 152 then
        if x < 136 then
          if x < 128 then
            slab15 x
          else
            slab16 x
        else
          if x < 144 then
            slab17 x
          else
            slab18 x
      else
        if x < 168 then
          if x < 160 then
            slab19 x
          else
            slab20 x
        else
          if x < 176 then
            slab21 x
          else
            slab22 x
    else
      if x < 216 then
        if x < 200 then
          if x < 192 then
            slab23 x
          else
            slab24 x
        else
          if x < 208 then
            slab25 x
          else
            slab26 x
      else
        if x < 232 then
          if x < 224 then
            slab27 x
          else
            slab28 x
        else
          if x < 240 then
            slab29 x
          else
            slab30 x

private theorem init_table (x : ℕ) (hx : 245 ≤ x) (hx' : x ≤ 245+2) :
    Pack.init x (table x) := by
  interval_cases x
  · change Pack.init 245 ⟨⟨2714185754891,2716840215289⟩,⟨5407755200707,5410409661105⟩,⟨6746311096387,6748965556785⟩,⟨0,18335861037⟩⟩
    norm_num [Pack.init,trial,S,Box.times]
  · change Pack.init 246 ⟨⟨2703185734972,2705808213920⟩,⟨5385916134171,5388538613119⟩,⟨6719118868053,6721741347001⟩,⟨0,18187742949⟩⟩
    norm_num [Pack.init,trial,S,Box.times]
  · change Pack.init 247 ⟨⟨2692274474239,2694865483441⟩,⟨5364252709762,5366843718964⟩,⟨6692144923779,6694735932981⟩,⟨0,18041412787⟩⟩
    norm_num [Pack.init,trial,S,Box.times]

theorem table_valid : ∀ j ≤ 245+2, (table j).Valid j := by
  apply validated init_table
  decide +kernel

theorem row_1_0 : (Box.mk 98606573467874 98623578535545).Holds (residue (kernel 0) 1) := by
  apply (runBand_holds table_valid 0 80 1 (by decide) (by decide)).mono
  decide +kernel

theorem row_1_1 : (Box.mk 142395078853640 142428949603021).Holds (residue (kernel 1) 1) := by
  apply (runBand_holds table_valid 1 80 1 (by decide) (by decide)).mono
  decide +kernel

theorem row_1_2 : (Box.mk 67806467899488 67807588082277).Holds (residue (kernel 2) 1) := by
  apply (runBand_holds table_valid 2 80 1 (by decide) (by decide)).mono
  decide +kernel

theorem row_1_3 : (Box.mk 74786556978868 74787700295602).Holds (residue (kernel 3) 1) := by
  apply (runBand_holds table_valid 3 80 1 (by decide) (by decide)).mono
  decide +kernel

theorem row_1_4 : (Box.mk 109345674424121 109347588375804).Holds (residue (kernel 4) 1) := by
  apply (runBand_holds table_valid 4 80 1 (by decide) (by decide)).mono
  decide +kernel

theorem row_1_5 : (Box.mk 369671535665077 370314738813273).Holds (residue (kernel 5) 1) := by
  apply (runBand_holds table_valid 5 80 1 (by decide) (by decide)).mono
  decide +kernel

theorem row_1_6 : (Box.mk 415449095095396 415484208163356).Holds (residue (kernel 6) 1) := by
  apply (runBand_holds table_valid 6 80 1 (by decide) (by decide)).mono
  decide +kernel

theorem row_1_7 : (Box.mk 376904913648361 377566866048449).Holds (residue (kernel 7) 1) := by
  apply (runBand_holds table_valid 7 80 1 (by decide) (by decide)).mono
  decide +kernel

theorem row_1_8 : (Box.mk 424881242265809 424916631654013).Holds (residue (kernel 8) 1) := by
  apply (runBand_holds table_valid 8 80 1 (by decide) (by decide)).mono
  decide +kernel

theorem row_2_0 : (Box.mk 43788505385687 43805371067558).Holds (residue (kernel 0) 2) := by
  apply (runBand_holds table_valid 0 80 2 (by decide) (by decide)).mono
  decide +kernel

theorem row_2_2 : (Box.mk 20406975627937 20407728965428).Holds (residue (kernel 2) 2) := by
  apply (runBand_holds table_valid 2 80 2 (by decide) (by decide)).mono
  decide +kernel

theorem row_2_3 : (Box.mk 23023514832127 23024291020616).Holds (residue (kernel 3) 2) := by
  apply (runBand_holds table_valid 3 80 2 (by decide) (by decide)).mono
  decide +kernel

theorem row_2_5 : (Box.mk 105654844171099 106299649302134).Holds (residue (kernel 5) 2) := by
  apply (runBand_holds table_valid 5 80 2 (by decide) (by decide)).mono
  decide +kernel

theorem row_2_6 : (Box.mk 81009627753344 81040803240068).Holds (residue (kernel 6) 2) := by
  apply (runBand_holds table_valid 6 80 2 (by decide) (by decide)).mono
  decide +kernel

theorem row_2_7 : (Box.mk 110365850096300 111029898037834).Holds (residue (kernel 7) 2) := by
  apply (runBand_holds table_valid 7 80 2 (by decide) (by decide)).mono
  decide +kernel

theorem row_2_8 : (Box.mk 84891628588270 84923085706214).Holds (residue (kernel 8) 2) := by
  apply (runBand_holds table_valid 8 80 2 (by decide) (by decide)).mono
  decide +kernel

theorem row_2_9 : (Box.mk 98606573467874 98623578535545).Holds (residue (kernel 9) 2) := by
  apply (runBand_holds table_valid 9 80 2 (by decide) (by decide)).mono
  decide +kernel

theorem row_2_10 : (Box.mk 28815159668388 28816243984650).Holds (residue (kernel 10) 2) := by
  apply (runBand_holds table_valid 10 80 2 (by decide) (by decide)).mono
  decide +kernel

theorem row_2_11 : (Box.mk 9852431245303 9859718641024).Holds (residue (kernel 11) 2) := by
  apply (runBand_holds table_valid 11 80 2 (by decide) (by decide)).mono
  decide +kernel

theorem row_3_5 : (Box.mk 48316292844185 48957533118240).Holds (residue (kernel 5) 3) := by
  apply (runBand_holds table_valid 5 80 3 (by decide) (by decide)).mono
  decide +kernel

theorem row_3_6 : (Box.mk 27757687180936 27786142038932).Holds (residue (kernel 6) 3) := by
  apply (runBand_holds table_valid 6 80 3 (by decide) (by decide)).mono
  decide +kernel

theorem row_3_9 : (Box.mk 43788505385687 43805371067558).Holds (residue (kernel 9) 3) := by
  apply (runBand_holds table_valid 9 80 3 (by decide) (by decide)).mono
  decide +kernel

theorem row_3_10 : (Box.mk 9327343684569 9328042894728).Holds (residue (kernel 10) 3) := by
  apply (runBand_holds table_valid 10 80 3 (by decide) (by decide)).mono
  decide +kernel

theorem row_3_11 : (Box.mk 2365551075333 2370097032783).Holds (residue (kernel 11) 3) := by
  apply (runBand_holds table_valid 11 80 3 (by decide) (by decide)).mono
  decide +kernel

theorem seed_0 : (Box.mk 395398902023721 395401493033005).Holds (P 2 1) := by
  exact (table_valid 1 (by decide)).1

theorem seed_3 : (Box.mk 187509822855683 187528881775073).Holds (V 1) := by
  exact (table_valid 1 (by decide)).2.2.2

end
end Bouhali.Three

/-! ## Numeric -/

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

end Bouhali.Three
end

/-! ## Matrix -/

noncomputable section
namespace Bouhali
open Filter MeasureTheory Mellin Finset
open scoped Topology

abbrev Diags := ℤ → ℤ → ℂ

/-- The index x represents z^(x-1). Unused rows and columns are zero. -/
def matrix (A : Diags) (x y : ℤ) :=
  if 0 < x ∧ 0 < y then A (y-x) x else 0

def upper (A : Diags) (N : ℤ) : Prop :=
  ∀ n > N, ∀ x : ℤ, 1 ≤ x → 1 ≤ x+n → A n x = 0

/-- Actual matrix multiplication. All sums that occur below have finite support. -/
def product (A B : Diags) (x y : ℤ) :=
  ∑' k : ℤ, matrix A x k * matrix B k y

def commutes (A B : Diags) : Prop :=
  ∀ x y : ℤ, 1 ≤ x → 1 ≤ y → product A B x y = product B A x y

def phi (m : ℤ) (b : ℕ → ℂ) (n x : ℤ) : ℂ :=
  if n = m then 1 else if n ≤ 0 then b (-n).toNat * (↑(x+n) / (↑(x+1):ℂ)) else 0

def ident (n _x : ℤ) : ℂ := if n = 0 then 1 else 0

def minus (A B : Diags) (c : ℂ) (n x : ℤ) := A n x - c*B n x

theorem upper_phi {m N : ℤ} (hm : 0 < m) (hn : m ≤ N) (b : ℕ → ℂ) : upper (phi m b) N := by
  intro n h _ _ _
  simp only [phi, if_neg (show n ≠ m by omega), if_neg (show ¬n ≤ 0 by omega)]

private theorem matrix_low (A : Diags) {N : ℤ} (hu : upper A N) {x y : ℤ}
    (h : N < y-x) : matrix A x y = 0 := by
  unfold matrix
  split
  · rename_i hh
    exact hu _ h _ (by omega) (by omega)
  · rfl

private theorem reindex (m q N : ℤ) (hm : 0 < m) (f : ℤ → ℂ)
    (hs : ∀ j : ℤ, j ≠ -m → (j < 0 ∨ N-q < j) → f j = 0) :
    ∑' j : ℤ, f j = f (-m) + ∑ j ∈ range (N-q+1).toNat, f j := by
  let I := (range (N-q+1).toNat).image (fun i : ℕ => (i:ℤ))
  have hn : -m ∉ I := by
    simp only [I,mem_image,mem_range]
    rintro ⟨i,_,hi⟩
    omega
  rw [tsum_eq_sum (s := insert (-m) I),sum_insert hn]
  · unfold I
    rw [sum_image (by exact (show Function.Injective (fun i : ℕ => (i:ℤ)) from
      fun i j ij => by dsimp at ij; omega).injOn)]
  · intro j hj
    have hj₀ : j ≠ -m := fun h => hj (by rw [h]; exact mem_insert_self _ _)
    apply hs j hj₀
    by_contra! h
    apply hj
    exact mem_insert_of_mem (mem_image.mpr ⟨j.toNat,mem_range.mpr (by omega),by omega⟩)

private theorem product_left {m N : ℤ} (hm : 0 < m) {b : ℕ → ℂ} {A : Diags}
    (hu : upper A N) {x q : ℤ} (hx : 1 ≤ x) (hy : 1 ≤ x+q) :
    product (phi m b) A x (x+q) = A (q-m) (x+m) +
    ∑ j ∈ range (N-q+1).toNat, b j *
      (if (j:ℤ) < x then ((↑(x-j):ℂ)/↑(x+1))*A (q+j) (x-j) else 0) := by
  let f := fun j : ℤ => matrix (phi m b) x (x-j) * matrix A (x-j) (x+q)
  have hs : ∀ j : ℤ, j ≠ -m → (j < 0 ∨ N-q < j) → f j = 0 := by
    intro j hj h
    unfold f
    rcases h with h | h
    · have h0 : matrix (phi m b) x (x-j) = 0 := by
        simp only [matrix,phi,if_neg (show x-j-x ≠ m by omega),
          if_neg (show ¬x-j-x ≤ 0 by omega),ite_self]
      rw [h0,zero_mul]
    rw [matrix_low A hu (by omega : N < x+q-(x-j)),mul_zero]
  have hi : product (phi m b) A x (x+q) = ∑' j : ℤ, f j :=
    ((Equiv.subLeft x).tsum_eq (fun k => matrix (phi m b) x k * matrix A k (x+q))).symm
  have h0 : f (-m) = A (q-m) (x+m) := by
    simp only [f,matrix,sub_neg_eq_add,if_pos (show 0<x ∧ 0<x+m by omega),
      if_pos (show 0<x+m ∧ 0<x+q by omega), show x+m-x=m by omega,phi,
      if_true,one_mul,show x+q-(x+m)=q-m by omega]
  rw [hi,reindex m q N hm f hs,h0]
  congr 1
  apply sum_congr rfl
  intro j _
  by_cases hj : (j:ℤ)<x
  · simp only [f,matrix,if_pos (show 0<x ∧ 0<x-↑j by omega),
      if_pos (show 0<x-↑j ∧ 0<x+q by omega),phi,show x-↑j-x = -↑j by omega,
      if_neg (show -(j:ℤ) ≠ m by omega),if_pos (show -(j:ℤ) ≤ 0 by omega),
      neg_neg, Int.toNat_natCast, show x+q-(x-↑j)=q+↑j by omega,if_pos hj,
      show x+ -↑j = x-↑j by omega, mul_assoc]
  · simp only [f,matrix,if_neg (show ¬(0<x ∧ 0<x-↑j) by omega),zero_mul,if_neg hj,mul_zero]

private theorem product_right {m N : ℤ} (hm : 0 < m) {b : ℕ → ℂ} {A : Diags}
    (hu : upper A N) {x q : ℤ} (hx : 1 ≤ x) (hy : 1 ≤ x+q) :
    product A (phi m b) x (x+q) = (if 0 < x+(q-m) then A (q-m) x else 0) +
      ∑ j ∈ range (N-q+1).toNat, b j *
        (((↑(x+q):ℂ)/↑(x+q+j+1))*A (q+j) x) := by
  let f := fun j : ℤ => matrix A x (x+q+j) * matrix (phi m b) (x+q+j) (x+q)
  have hs : ∀ j : ℤ, j ≠ -m → (j < 0 ∨ N-q < j) → f j = 0 := by
    intro j hj h
    unfold f
    rcases h with h | h
    · have h0 : matrix (phi m b) (x+q+j) (x+q) = 0 := by
        simp only [matrix,phi,if_neg (show x+q-(x+q+j) ≠ m by omega),
          if_neg (show ¬x+q-(x+q+j) ≤ 0 by omega),ite_self]
      rw [h0,mul_zero]
    rw [matrix_low A hu (by omega : N < x+q+j-x),zero_mul]
  have hi : product A (phi m b) x (x+q) = ∑' j : ℤ, f j :=
    ((Equiv.addLeft (x+q)).tsum_eq (fun k => matrix A x k * matrix (phi m b) k (x+q))).symm
  have h0 : f (-m) = if 0 < x+(q-m) then A (q-m) x else 0 := by
    by_cases h : 0 < x+(q-m)
    · simp only [f,matrix,if_pos (show 0<x ∧ 0<x+q+ -m by omega),
        if_pos (show 0<x+q+ -m ∧ 0<x+q by omega),phi,
        show x+q-(x+q+ -m)=m by omega,if_true,mul_one,
        show x+q+ -m-x=q-m by omega,if_pos h]
    simp only [f,matrix,if_neg (show ¬(0<x ∧ 0<x+q+ -m) by omega),zero_mul,if_neg h]
  rw [hi,reindex m q N hm f hs,h0]
  congr 1
  apply sum_congr rfl
  intro j _
  simp only [f,matrix,if_pos (show 0<x ∧ 0<x+q+↑j by omega),
    if_pos (show 0<x+q+↑j ∧ 0<x+q by omega),phi,show x+q-(x+q+↑j) = -↑j by omega,
    if_neg (show -(j:ℤ) ≠ m by omega),if_pos (show -(j:ℤ) ≤ 0 by omega),
    neg_neg,Int.toNat_natCast,show x+q+↑j-x=q+↑j by omega,add_neg_cancel_right]
  ring

/-- The entrywise recurrence is equivalent to commutation on all monomials. -/
theorem matrix_iff {m N : ℤ} (hm : 0 < m) (b : ℕ → ℂ) {A : Diags} (hu : upper A N) :
    commutes A (phi m b) ↔ MatrixEquation m N b A := by
  have eq (x q : ℤ) (hx : 1 ≤ x) (hy : 1 ≤ x+q) :
      product A (phi m b) x (x+q) - product (phi m b) A x (x+q) =
        ((if 0 < x+(q-m) then A (q-m) x else 0) - A (q-m) (x+m)) -
          ∑ j ∈ range (N-q+1).toNat, b j * part A q x j := by
    rw [product_left hm hu hx hy,product_right hm hu hx hy]
    simp only [part,mul_sub,sum_sub_distrib]
    ring
  constructor
  · intro h q x hx hy
    apply sub_eq_zero.mp
    rw [← eq x q hx hy,h x _ hx hy,sub_self]
  · intro h x y hx hy
    apply sub_eq_zero.mp
    have e := eq x (y-x) hx (by omega)
    rw [h (y-x) x hx (by omega),sub_self,add_sub_cancel] at e
    exact e

theorem equation_minus {m N : ℤ} {b : ℕ → ℂ} {A B : Diags}
    (ha : MatrixEquation m N b A) (hb : MatrixEquation m N b B) (c : ℂ) :
    MatrixEquation m N b (minus A B c) := by
  intro q x hx hy
  have hs : ∀ j, b j * part (minus A B c) q x j =
      b j * part A q x j - c * (b j * part B q x j) := by
    intro j
    unfold part minus
    split <;> ring
  simp_rw [hs]
  rw [sum_sub_distrib,← mul_sum,← ha q x hx hy,← hb q x hx hy]
  unfold minus
  split <;> ring

theorem upper_minus {N : ℤ} {A B : Diags} (ha : upper A N) (hb : upper B N) (c : ℂ) :
    upper (minus A B c) N := by
  intro n hn x hx h
  simp [minus,ha n hn x hx h,hb n hn x hx h]

theorem phi_eqn {m N : ℤ} (hm : 0 < m) (hn : m ≤ N) (b : ℕ → ℂ) :
    MatrixEquation m N b (phi m b) :=
  (matrix_iff hm b (upper_phi hm hn b)).mp (fun _ _ _ _ => rfl)

theorem ident_eqn {m N : ℤ} (_hm : 0 < m) (b : ℕ → ℂ) : MatrixEquation m N b ident := by
  intro q x hx hy
  have hpart (j : ℕ) : part ident q x j = 0 := by
    unfold part ident
    by_cases h : q+(j:ℤ)=0
    · have he : (j:ℤ)<x := by omega
      rw [if_pos he,if_pos h,show x+q=x-j by omega,show x-↑j+↑j+1=x+1 by omega]
      ring
    simp [h]
  simp only [hpart,mul_zero,sum_const_zero,ident]
  by_cases h : q-m=0
  · rw [if_pos h,if_pos (by omega : 0 < x+(q-m)),sub_self]
  simp [h]

private theorem moment_monomial (n : ℕ) (c : ℂ) :
    IntegrableOn (fun t : ℝ => t^n • c) (Set.Ioo 0 1) ∧
    ∀ k : ℕ, moment (fun t : ℝ => t^n • c) k = (1 / ((k:ℂ)+n+1)) * c := by
  constructor
  · exact ((continuous_id.pow n).smul continuous_const).continuousOn.integrableOn_Icc.mono_set
      Set.Ioo_subset_Icc_self
  intro k
  unfold moment
  simp_rw [← mul_smul,← pow_add,Complex.real_smul]
  rw [integral_mul_const,integral_complex_ofReal,← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one,integral_pow,
    zero_pow (by omega : k+n+1 ≠ 0),one_pow,sub_zero]
  push_cast
  rfl

private theorem radial_const {n x : ℤ} (hx : 0 < x+n) (c : ℂ) :
    ∃ u : ℝ → ℂ, IntegrableOn u (Set.Ioo 0 1) ∧
      ∀ k : ℕ, c = ((k:ℂ)+↑(x+n))*moment u k := by
  let r := (x+n-1).toNat
  obtain ⟨hi,hv⟩ := moment_monomial r c
  refine ⟨_,hi,fun k => ?_⟩
  have hr : ((x+n:ℤ):ℂ) = r+1 := by
    exact_mod_cast (show x+n = (r:ℤ)+1 by unfold r; omega)
  have hn : (k:ℂ)+r+1 ≠ 0 := by exact_mod_cast (show k+r+1 ≠ 0 by omega)
  rw [hv,hr,← add_assoc]
  field_simp

theorem phi_radial {m : ℤ} (hm : 0 < m) (b : ℕ → ℂ) : Radial (phi m b) := by
  intro n x hx
  by_cases h : n = m
  · simp only [phi,if_pos h]
    exact radial_const (by omega) 1
  by_cases hn : n ≤ 0
  · obtain ⟨hi,hv⟩ := moment_monomial x.toNat (b (-n).toNat)
    refine ⟨_,hi,fun k => ?_⟩
    unfold phi
    rw [if_neg h,if_pos hn,hv,show ((x.toNat:ℕ):ℂ) = (x:ℂ) by
      exact_mod_cast (show (x.toNat:ℤ) = x by omega)]
    push_cast
    rw [add_comm (k:ℂ) (x:ℂ)]
    ring
  simp only [phi,if_neg h,if_neg hn]
  exact radial_const (by omega) 0

theorem ident_radial : Radial ident := by
  intro n x hx
  by_cases h : 0 < x+n
  · exact radial_const h (if n=0 then 1 else 0)
  refine ⟨fun _ => 0,integrableOn_zero,fun k => ?_⟩
  simp [ident,show n ≠ 0 by omega,moment]

theorem minus_radial {A B : Diags} (ha : Radial A) (hb : Radial B) (c : ℂ) :
    Radial (minus A B c) := by
  intro n x hx
  obtain ⟨u,hu,hU⟩ := ha n x hx
  obtain ⟨v,hv,hV⟩ := hb n x hx
  have hi : IntegrableOn (fun t => u t - c*v t) (Set.Ioo (0:ℝ) 1) :=
    hu.sub (hv.const_mul c)
  refine ⟨_,hi,fun k => ?_⟩
  have int (w : ℝ → ℂ) (hw : IntegrableOn w (Set.Ioo 0 1)) :
      IntegrableOn (fun t => t^k • w t) (Set.Ioo (0:ℝ) 1) := by
    apply (show Integrable w (volume.restrict (Set.Ioo 0 1)) from hw).bdd_smul 1
      (continuous_id.pow k).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    simpa [norm_pow,Real.norm_eq_abs,abs_of_pos ht.1] using pow_le_one₀ ht.1.le ht.2.le (n := k)
  have hdiff : moment (fun t => u t - c*v t) k = moment u k - c*moment v k := by
    unfold moment
    simp_rw [smul_sub,show ∀ t : ℝ, t^k • (c*v t) = c*(t^k • v t) from
      fun t => by rw [Complex.real_smul,Complex.real_smul];ring]
    rw [integral_sub (int u hu) ((int v hv).const_mul c),integral_const_mul]
  rw [minus,hU,hV,hdiff]
  ring

end Bouhali
end

/-! ## Responses -/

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

end Bouhali.Three
end

/-! ## Exceptional -/

noncomputable section
namespace Bouhali.Three
open Filter Mellin MeasureTheory
open scoped Topology

structure Case (A : Diags) (b : ℕ → ℂ) : Prop where
  hr : Radial A
  he : MatrixEquation 3 5 b A
  hb : b 0 ≠ 0
  hb1 : b 1 ≠ 0
  hc : A 5 1 ≠ 0
  h3 : A 3 1 = 0

private theorem Case.linear {A : Diags} {b : ℕ → ℂ} (h : Case A b) :
    ∀ j, 2 ≤ j → b j = 0 := upper_forces_linear (by decide) (by decide) h.hr h.he h.hc

private theorem Case.hi {A : Diags} {b : ℕ → ℂ} (h : Case A b) {n : ℤ} (hn : 3 ≤ n)
    {x : ℤ} (hx : 1 ≤ x) : A n x = A n 1 :=
  unforced (by decide) h.hr h.he (by omega) le_rfl (by omega) x hx

private theorem Case.eqn {A : Diags} {b : ℕ → ℂ} (h : Case A b)
    (q : ℤ) (hq : q < 5) (x : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ (x:ℤ)+q) :
    realEntry A (q-3) x - realEntry A (q-3) (x+3) =
      b 0*part A q x 0 + b 1*part A q x 1 := by
  have e := h.he q x (by omega) hy
  rw [linear_sum h.linear hq] at e
  unfold realEntry
  rw [if_pos (show (0:ℤ) < ↑(x+3:ℕ)+(q-3) by omega),
      show (↑(x+3:ℕ):ℤ) = ↑x+3 by omega]
  exact e

private theorem Case.initial {A : Diags} {b : ℕ → ℂ} (h : Case A b) :
    ∃ u v c : ℝ, (∀ x : ℕ, 1 ≤ x → (A 1 x / (b 1*A 5 1)).re = specialA u v x) ∧
      (∀ x : ℕ, 1 ≤ x → (A 2 x / (b 0*A 5 1)).re = c + H 3 5 x) := by
  obtain ⟨a,ha⟩ := first_formula (m := 3) (N := 5) (by decide) (by decide) (by decide) h.hr h.he
  obtain ⟨d,hd⟩ := top_formula (m := 3) (N := 5) (by decide) (by decide) h.hr h.he
  norm_num at ha hd
  let s := b 1 * A 5 1
  let r := b 0 * A 5 1
  have hs : s ≠ 0 := mul_ne_zero h.hb1 h.hc
  have hr : r ≠ 0 := mul_ne_zero h.hb h.hc
  refine ⟨(a/s).re, (b 0*A 4 1/s).re, (d/r).re, ?_, ?_⟩
  · intro x hx
    have e : A 1 x / s = a/s + (H 3 4 x:ℂ) * (b 0*A 4 1 / s) +
        (H 3 5 x:ℂ)*2 := by
      rw [ha x hx,show 2*b 1*A 5 1 = 2*s by unfold s; ring]
      field_simp
    change (A 1 x/s).re = _
    rw [e,Complex.add_re,Complex.add_re,Complex.re_ofReal_mul,Complex.re_ofReal_mul]
    unfold specialA P
    norm_num
    ring
  · intro x hx
    change (A 2 x/r).re = _
    have e : A 2 x / r = d/r + (H 3 5 x:ℂ) := by
      rw [hd x hx]
      change (d + _ * r)/r = _
      field_simp
    rw [e,Complex.add_re,Complex.ofReal_re]

private theorem Case.diagonal {A : Diags} {b : ℕ → ℂ} (h : Case A b) :
    ∃ a : ℂ, ∀ x : ℕ, 1 ≤ x → A 0 x = a + (H 3 4 x:ℂ) * (2*b 1 * A 4 1) := by
  let p := fun x => (H 3 4 x:ℂ) * (2*b 1 * A 4 1)
  have hs : ∀ x : ℕ, 1 ≤ x → realEntry A 0 x - realEntry A 0 (x+3) = p x - p (x+3) := by
    intro x hx
    have he := h.eqn 3 (by decide) x hx (by omega)
    have hp := part_one A 3 x hx
    have hz := part_zero A 3 x hx
    norm_num at hp hz he
    rw [hz,hp,h.hi (by norm_num : (3:ℤ) ≤ 3) (show (1:ℤ) ≤ ↑x by omega),h.h3,
      h.hi (by norm_num : (3:ℤ) ≤ 4) (show (1:ℤ) ≤ ↑x by omega)] at he
    have hfront : ((x:ℂ)-1)/(x+1)*A 4 (↑(x-1:ℕ)) = ((x:ℂ)-1)/(x+1)*A 4 1 := by
      by_cases ht : x = 1
      · simp [ht]
      rw [h.hi (by norm_num) (by omega)]
    rw [hfront] at he
    rw [he]
    unfold p
    rw [← sub_mul,← sub_mul,← Complex.ofReal_sub,H_step (by decide)]
    push_cast
    rw [show (x:ℂ)+3+2 = x+4+1 by ring]
    have hn : (x:ℂ)+4+1 ≠ 0 := by exact_mod_cast (show x+4+1 ≠ 0 by omega)
    have hx1 : (x:ℂ)+1 ≠ 0 := by exact_mod_cast (show x+1 ≠ 0 by omega)
    field_simp
    ring
  refine ⟨realEntry A 0 1 - p 1, fun x hx => ?_⟩
  have hh := solve_entry (m := 3) (by decide) h.hr (H_mul_tends (by decide) 4 _) hs x hx
  rw [show realEntry A 0 x = A 0 x by exact if_pos (by omega)] at hh
  exact sub_eq_iff_eq_add.mp hh

private theorem Case.negOne {A : Diags} {b : ℕ → ℂ} (h : Case A b) (c : ℝ)
    (hc : ∀ x : ℕ, 1 ≤ x → (A 2 x / (b 0*A 5 1)).re = c + H 3 5 x) :
    ∀ x : ℕ, 1 ≤ x → (A (-1) x / (b 0*(b 0*A 5 1))).re =
      c*(H 3 2 x-H 3 2 1) + V x - V 1 := by
  let p := fun x => c * H 3 2 x + V x
  have hp : Tendsto p atTop (𝓝 0) := by
    have ht := ((H_tends (by decide : 0<3) 2).const_mul c).add
      (mm_tends (firstV_int (m := 3) (s := 2) (N := 5) (by decide) (by decide) (by decide) 0))
    rw [mul_zero,add_zero] at ht
    exact ht
  let t := b 0 * A 5 1
  have hstep (x : ℕ) (hx : 1 ≤ x) :
      proj A (-1) (b 0*t) x - proj A (-1) (b 0*t) (x+3) = p x - p (x+3) := by
    have he := h.eqn 2 (by decide) x hx (by omega)
    have hp1 : part A 2 x 1 = 0 := by
      unfold part
      norm_num
      have hz : A 3 x = 0 := (h.hi (by decide) (by omega)).trans h.h3
      rw [hz,mul_zero,sub_zero]
      split
      · rw [h.hi (by decide) (by omega),h.h3,mul_zero]
      rfl
    have hz := part_zero A 2 x hx
    norm_num at hz he
    rw [hz,hp1,mul_zero,add_zero] at he
    unfold proj
    rw [← Complex.sub_re,← sub_div,he,mul_div_mul_left _ _ h.hb,
      mul_div_assoc,Complex.re_ofReal_mul,hc x hx]
    unfold p
    have h2 := H_step (m := 3) (by decide) 2 x
    have h5 := V_step x
    rw [L_eq] at h5
    unfold P shiftD at *
    linear_combination -c*h2 - h5
  obtain ⟨β,hp'⟩ := proj_solution h.hr (m := 3) (by decide) (-1) (b 0*t) p hp hstep
  have hbase := hp' 1 le_rfl
  have hz : proj A (-1) (b 0*t) 1 = 0 := by norm_num [proj,realEntry]
  rw [hz] at hbase
  intro x hx
  have hv : realEntry A (-1) x = A (-1) x := by
    unfold realEntry
    split
    · rfl
    · exact (h.hr.boundary (by omega) (by omega)).symm
  have hval := hp' x hx
  unfold proj at hval
  rw [hv] at hval
  unfold p at hbase hval
  change (A (-1) x / (b 0*t)).re = _
  linarith only [hbase,hval]

private theorem pairReal (r s : ℝ) (z w v : ℂ) :
    (((r:ℂ)*z - (s:ℂ)*w) / v).re = r*(z/v).re - s*(w/v).re := by
  rw [sub_div,mul_div_assoc,mul_div_assoc (s:ℂ),Complex.sub_re,
    Complex.re_ofReal_mul,Complex.re_ofReal_mul]

private theorem front_value (k : ℕ) (hk : 1 ≤ k) (f g : ℕ → ℝ)
    (h : ∀ n, 1 ≤ n → f n = g n) :
    (((k:ℝ)-1)/(k+1))*f (k-1) = (((k:ℝ)-1)/(k+1))*g (k-1) := by
  by_cases he : k = 1
  · simp [he]
  rw [h _ (by omega)]

private theorem Case.testT {A : Diags} {b : ℕ → ℂ} (h : Case A b)
    (u v : ℝ) (ha : ∀ x : ℕ, 1 ≤ x → (A 1 x / (b 1*A 5 1)).re = specialA u v x)
    {x : ℕ} (hx : 1 ≤ x) (hx' : x ≤ 2) :
    -(A0 x)*u + A4 x*v + 2*A5 x = 0 := by
  let s := b 1 * A 5 1
  let F := proj A (-3) (b 1*s)
  have hz (k : ℕ) (hk : k ≤ 3) : F k = 0 := by
    unfold F proj realEntry
    rw [if_neg (by omega),zero_div,Complex.zero_re]
  apply response_zero (rowT_response hx u v) F
    (by simpa only [Nat.add_zero] using proj_smooth h.hr (-3) (b 1*s) 0)
    _ (hz x (by omega)) (hz (x+1) (by omega))
  intro y hy
  have hy' := hx.trans hy
  have he := h.eqn 0 (by decide) y hy' (by omega)
  have h0 : part A 0 y 0 = 0 := by simp [part,show 0 < y by omega]
  have hp := part_one A 0 y hy'
  norm_num at he hp
  rw [h0,mul_zero,zero_add,hp] at he
  have hp' : (((y:ℂ)-1)/(y+1)) = ↑(((y:ℝ)-1)/(y+1)) := by push_cast; rfl
  have hq' : ((y:ℂ)/(y+2)) = ↑((y:ℝ)/(y+2)) := by push_cast; rfl
  unfold F proj
  rw [← Complex.sub_re,← sub_div,he,mul_div_mul_left _ _ h.hb1,hp',hq',pairReal]
  rw [front_value y hy' (fun n => (A 1 n/s).re) (specialA u v) ha,ha y hy']
  rw [← rowT_identity u v y hy',Nat.cast_sub hy',Nat.cast_one,
    show (y:ℝ)-1+2=y+1 by ring]

private theorem Case.testM {A : Diags} {b : ℕ → ℂ} (h : Case A b)
    (u v c : ℝ) (ha : ∀ x : ℕ, 1 ≤ x → (A 1 x / (b 1*A 5 1)).re = specialA u v x)
    (hc : ∀ x : ℕ, 1 ≤ x → (A 2 x / (b 0*A 5 1)).re = c + H 3 5 x) :
    -(r 1 0)*u + r 1 2*v + C0 - 2*r 1 1*c = 0 := by
  let s := b 1 * A 5 1
  let t := b 0 * A 5 1
  let F := proj A (-2) (b 0*s)
  have hz (k : ℕ) (hk : k ≤ 2) : F k = 0 := by
    unfold F proj realEntry
    rw [if_neg (by omega),zero_div,Complex.zero_re]
  apply response_zero (rowM_response u v c) F
    (by simpa only [Nat.add_zero] using proj_smooth h.hr (-2) (b 0*s) 0)
    _ (hz 1 (by omega)) (hz 2 (by omega))
  intro y hy
  have he := h.eqn 1 (by decide) y hy (by omega)
  have hp := part_one A 1 y hy
  have h0 := part_zero A 1 y hy
  norm_num at he hp h0
  rw [h0,hp] at he
  have hp' : (((y:ℂ)-1)/(y+1)) = ↑(((y:ℝ)-1)/(y+1)) := by push_cast; rfl
  have hq' : (((y:ℂ)+1)/(y+1+2)) = ↑(((y:ℝ)+1)/(y+3)) := by push_cast; ring
  have heq : b 0*s = b 1*t := by unfold s t; ring
  unfold F proj
  rw [← Complex.sub_re,← sub_div,he,add_div,mul_div_mul_left _ _ h.hb,heq,
    mul_div_mul_left _ _ h.hb1, Complex.add_re,mul_div_assoc (shiftD 1 y:ℂ),
    Complex.re_ofReal_mul,hp',hq',pairReal]
  rw [front_value y hy (fun n => (A 2 n/t).re) (fun n => c+H 3 5 n) hc]
  change shiftD 1 y * (A 1 y/(b 1*A 5 1)).re +
    (_ - _ * (A 2 y/(b 0*A 5 1)).re) = _
  rw [ha y hy,hc y hy]
  exact rowM_identity u v c y hy

private theorem minus_part (A : Diags) (x : ℕ) (hx : 2 ≤ x) :
    part A (-1) x 0 = (K x:ℂ)*A (-1) x ∧
    part A (-1) x 1 = ↑(((x:ℝ)-1)/(x+1))*(A 0 (↑(x-1:ℕ))-A 0 x) := by
  have hx0 : (x:ℂ) ≠ 0 := by exact_mod_cast (show x ≠ 0 by omega)
  have hx1 : (x:ℂ)+1 ≠ 0 := by exact_mod_cast (show x+1 ≠ 0 by omega)
  constructor
  · unfold part K
    simp only [Nat.cast_zero,sub_zero,add_zero,if_pos (show (0:ℤ)<x by omega),
      show (x:ℤ)+ -1+1=x by omega]
    push_cast
    field_simp
    ring
  unfold part
  rw [if_pos (by omega),Nat.cast_one,Nat.cast_sub (show 1 ≤ x by omega),Nat.cast_one,
    show (x:ℤ)+ -1+1=x by omega,show (-1:ℤ)+1=0 by omega]
  push_cast
  ring

private theorem Case.testF {A : Diags} {b : ℕ → ℂ} (h : Case A b)
    (c : ℝ) (hc : ∀ x : ℕ, 1 ≤ x → (A 2 x / (b 0*A 5 1)).re = c + H 3 5 x)
    {x : ℕ} (hx : 2 ≤ x) (hx' : x ≤ 3) :
    X x*c - Z x - Y x*((b 1 * (2*b 1*A 4 1))/(b 0*(b 0*(b 0*A 5 1)))).re = 0 := by
  let s := b 0*(b 0*A 5 1)
  let w := (b 1 * (2*b 1*A 4 1))/(b 0*s)
  let F := proj A (-4) (b 0*s)
  have hz (k : ℕ) (hk : k ≤ 4) : F k = 0 := by
    unfold F proj realEntry
    rw [if_neg (by omega),zero_div,Complex.zero_re]
  apply response_zero (rowF_response (by omega : 1 ≤ x) c w.re) F
    (by simpa only [Nat.add_zero] using proj_smooth h.hr (-4) (b 0*s) 0)
    _ (hz x (by omega)) (hz (x+1) (by omega))
  intro y hy
  have hy' := hx.trans hy
  have he := h.eqn (-1) (by decide) y (by omega) (by omega)
  norm_num at he
  obtain ⟨a,ha⟩ := h.diagonal
  obtain ⟨h0,h1⟩ := minus_part A y hy'
  rw [h0,h1,ha (y-1) (by omega),ha y (by omega),add_sub_add_left_eq_sub,← sub_mul,
    ← Complex.ofReal_sub] at he
  have hmul : b 1 * (↑(((y:ℝ)-1)/(y+1)) *
      (↑(H 3 4 (y-1) - H 3 4 y) * (2*b 1*A 4 1))) / (b 0*s) =
      ↑(((y:ℝ)-1)/(y+1)) * (↑(H 3 4 (y-1) - H 3 4 y)*w) := by
    unfold w
    ring
  unfold F proj
  rw [← Complex.sub_re,← sub_div,he,add_div,mul_div_mul_left _ _ h.hb,hmul,
    Complex.add_re,mul_div_assoc,Complex.re_ofReal_mul,Complex.re_ofReal_mul,Complex.re_ofReal_mul]
  have hneg := h.negOne c hc y (by omega)
  change (A (-1) y / s).re = _ at hneg
  rw [hneg,← rowF_identity c w.re y]
  ring

theorem Case.impossible {A : Diags} {b : ℕ → ℂ} (h : Case A b) : False := by
  obtain ⟨u,v,c,ha,hc⟩ := h.initial
  exact exceptional_system u v c _ (h.testT u v ha (x := 1) (by decide) (by decide))
    (h.testT u v ha (x := 2) (by decide) (by decide)) (h.testM u v c ha hc)
    (h.testF c hc (x := 2) (by decide) (by decide))
    (h.testF c hc (x := 3) (by decide) (by decide))

theorem no_exception {A : Diags} {b : ℕ → ℂ} (hr : Radial A)
    (he : MatrixEquation 3 5 b A) (hb : b 0 ≠ 0) (hb1 : b 1 ≠ 0)
    (hc : A 5 1 ≠ 0) : False := by
  have hm := minus_radial hr (phi_radial (by decide : (0:ℤ)<3) b) (A 3 1)
  have he' := equation_minus he (phi_eqn (by decide) (by decide) b) (A 3 1)
  apply Case.impossible (A := minus A (phi 3 b) (A 3 1)) (b := b)
  exact ⟨hm,he',hb,hb1,by simpa [minus,phi] using hc,by simp [minus,phi]⟩

end Bouhali.Three
end

/-! ## Affine -/

noncomputable section
namespace Bouhali
open Mellin

/-- Only the m-th upper diagonal can be highest above zero. This uses
all cases, including the rational certificate at m = 3. -/
theorem positive_highest {m : ℕ} (hm : 3 ≤ m) {N : ℤ} (hn : 0 < N)
    {b : ℕ → ℂ} (hb : b 0 ≠ 0) {A : Diags}
    (hr : Radial A) (he : MatrixEquation m N b A) (hc : A N 1 ≠ 0) :
    N = m := by
  lift N to ℕ using hn.le
  rcases lt_trichotomy N m with h | h | h
  · exact (no_lower_degree hm h (by omega) hr he hb hc).elim
  · exact_mod_cast h
  by_cases h1 : b 1 = 0
  · exact (no_constant_above hm h hr he hc hb h1).elim
  by_cases hexc : m = 3 ∧ N = 5
  · obtain ⟨rfl,rfl⟩ := hexc
    exact (Three.no_exception hr he hb h1 hc).elim
  exact (no_linear_above hm h hr he hc hb h1 (by omega)).elim

def IdentityOnEntries (A B : Diags) : Prop :=
  ∀ n x : ℤ, 1 ≤ x → 1 ≤ x+n → A n x = B n x

theorem entry_invariance {A B : Diags} (h : IdentityOnEntries A B) :
    matrix A = matrix B := by
  funext x y
  unfold matrix
  split
  · rename_i hs
    exact h _ _ (by omega) (by omega)
  rfl

theorem commutes_congr {A B C D : Diags} (h : IdentityOnEntries A B)
    (h' : IdentityOnEntries C D) : commutes A C ↔ commutes B D := by
  unfold commutes product
  rw [entry_invariance h,entry_invariance h']

theorem commutes_minus {m : ℕ} (hm : 3 ≤ m) {b : ℕ → ℂ}
    {A B : Diags} {N : ℤ} (hu : upper A N) (hv : upper B N)
    (hA : commutes A (phi m b)) (hB : commutes B (phi m b)) (c : ℂ) :
    commutes (minus A B c) (phi m b) := by
  have hm0 : (0:ℤ) < m := by omega
  exact (matrix_iff hm0 b (upper_minus hu hv c)).mpr
    (equation_minus ((matrix_iff hm0 b hu).mp hA) ((matrix_iff hm0 b hv).mp hB) c)

theorem upper_ident {N : ℤ} (hn : 0 ≤ N) : upper ident N := by
  intro n h _ _ _
  exact if_neg (by omega)

theorem commutes_ident {m : ℕ} (hm : 3 ≤ m) (b : ℕ → ℂ) :
    commutes ident (phi m b) :=
  (matrix_iff (by omega : (0:ℤ)<m) b (upper_ident (N := 0) le_rfl)).mpr
    (ident_eqn (by omega) b)

private theorem residual_zero {m : ℕ} (hm : 3 ≤ m) {b : ℕ → ℂ} (hb : b 0 ≠ 0)
    {A : Diags} (hr : Radial A) (hu : ∃ N, upper A N) (hc : commutes A (phi m b))
    (hz : A 0 1 = 0) (hmz : A m 1 = 0) :
    ∀ n x : ℤ, 1 ≤ x → 1 ≤ x+n → A n x = 0 := by
  let hit := fun n : ℤ => ∃ x : ℤ, 1 ≤ x ∧ 1 ≤ x+n ∧ A n x ≠ 0
  intro n x hx hx' 
  by_contra hne
  obtain ⟨J,hJ⟩ := hu
  have hbd : ∃ z, ∀ i, hit i → i ≤ z := by
    refine ⟨J,?_⟩
    rintro i ⟨k,hk,hki,hik⟩
    by_contra! h
    exact hik (hJ i h k hk hki)
  obtain ⟨N,⟨k,hk,hkN,hkn⟩,hmax⟩ := Int.exists_greatest_of_bdd hbd
    (show ∃ i, hit i from ⟨n,x,hx,hx',hne⟩)
  have hupper : upper A N := by
    intro i hi y hy hyi
    by_contra h
    exact hi.not_ge (hmax i ⟨y,hy,hyi,h⟩)
  have hm0 : (0:ℤ) < m := by omega
  have he := (matrix_iff hm0 b hupper).mp hc
  by_cases hN : N < 0
  · have hval := unforced hm0 hr he (n := N) (by omega)
      (a := -N) (by omega) (by omega) k (by omega)
    exact hkn (hval.trans (hr.boundary (by omega) (by omega)))
  have hval := unforced hm0 hr he (n := N) (by omega) (a := 1)
    le_rfl (by omega) k hk
  have hc' : A N 1 ≠ 0 := fun h => hkn (hval.trans h)
  have hn0 : 0 < N := by
    by_contra! h
    exact hc' (by rw [show N = 0 by omega]; exact hz)
  exact hc' (by rw [positive_highest hm hn0 hb hr he hc']; exact hmz)

def affine (m : ℕ) (b : ℕ → ℂ) (α β : ℂ) (n x : ℤ) : ℂ :=
  α * phi m b n x + β * ident n x

theorem affine_commutes {m : ℕ} (hm : 3 ≤ m) (b : ℕ → ℂ) (α β : ℂ) :
    commutes (affine m b α β) (phi m b) := by
  have hp := upper_phi (by omega : (0:ℤ)<m) (by omega : (m:ℤ) ≤ m) b
  have hi := upper_ident (by omega : (0:ℤ) ≤ m)
  have hc : commutes (phi m b) (phi m b) := fun _ _ _ _ => rfl
  have ha := commutes_minus hm hp hp hc hc (1-α)
  have hh := commutes_minus hm (upper_minus hp hp (1-α)) hi ha
    (commutes_ident hm b) (-β)
  have he : minus (minus (phi m b) (phi m b) (1-α)) ident (-β) = affine m b α β := by
    funext n x
    unfold minus affine
    ring
  rwa [he] at hh

/-- Entrywise affine commutant theorem for every integrable radial
moment representation. The sequence b need not be finitely supported. -/
theorem matrix_affine {m : ℕ} (hm : 3 ≤ m) {b : ℕ → ℂ} (hb : b 0 ≠ 0)
    {A : Diags} (hr : Radial A) (hu : ∃ N, upper A N) :
    commutes A (phi m b) ↔ ∃ α β, IdentityOnEntries A (affine m b α β) := by
  constructor
  · intro hc
    obtain ⟨J,hJ⟩ := hu
    let N := max J (m:ℤ)
    have ha : upper A N := fun i hi => hJ i ((le_max_left _ _).trans_lt hi)
    have hm0 : (0:ℤ)<m := by omega
    have hp := upper_phi hm0 (le_max_right J m) b
    have hφ : commutes (phi m b) (phi m b) := fun _ _ _ _ => rfl
    let α := A m 1
    let B := minus A (phi m b) α
    let β := B 0 1
    let D := minus B ident β
    have hB := upper_minus ha hp α
    have hI := upper_ident (N := N) (hm0.le.trans (le_max_right _ _))
    have hD : Radial D := minus_radial (minus_radial hr (phi_radial hm0 b) α) ident_radial β
    have hdc : commutes D (phi m b) :=
      commutes_minus hm hB hI (commutes_minus hm ha hp hc hφ α) (commutes_ident hm b) β
    have hz : D 0 1 = 0 := by simp [D,minus,ident,β]
    have hzm : D m 1 = 0 := by simp [D,B,minus,ident,phi,α,show m ≠ 0 by omega]
    have hzero := residual_zero hm hb hD ⟨N, upper_minus hB hI β⟩ hdc hz hzm
    refine ⟨α,β,?_⟩
    intro n x hx hy
    have hh := hzero n x hx hy
    change A n x - α*phi m b n x - β*ident n x = 0 at hh
    unfold affine
    linear_combination hh
  · rintro ⟨α,β,he⟩
    exact (commutes_congr he (C := phi m b) (D := phi m b)
      (fun _ _ _ _ => rfl)).mpr (affine_commutes hm b α β)

end Bouhali
end

/-! ## Symbols -/

/-!
The polar Fourier model. The coordinate is t = r², so normalized area
is dt times probability Haar measure on the circle. Equality of symbols
is equality almost everywhere of every angular Fourier mode. The theorem
allows arbitrary individually bounded modes, a larger class than the modes
of a single bounded disk function. It uses actual products of the monomial
coefficient matrices, and proves their injectivity on these modes.
-/

noncomputable section
namespace Bouhali
open MeasureTheory Filter Set Mellin
open scoped Topology ComplexConjugate

abbrev Modes := ℤ → ℝ → ℂ
abbrev radialMeasure : Measure ℝ := volume.restrict (Ioo (0:ℝ) 1)

def ModeBound (u : ℝ → ℂ) : Prop :=
  AEStronglyMeasurable u radialMeasure ∧ ∃ M : ℝ, ∀ᵐ t ∂radialMeasure, ‖u t‖ ≤ M

def RightTerminating (f : Modes) : Prop :=
  ∃ N : ℤ, ∀ n > N, ∀ᵐ t ∂radialMeasure, f n t = 0

def ModesEq (f g : Modes) : Prop :=
  ∀ n, f n =ᵐ[radialMeasure] g n

def exponent (n x : ℤ) : ℝ := (x:ℝ) + (n:ℝ)/2 - 1
def weighted (u : ℝ → ℂ) (n x : ℤ) (t : ℝ) := t^(exponent n x) • u t

/-- Uncut Toeplitz entries. The actual projection uses only x and x+n
positive, as encoded by matrix. -/
def toeplitz (f : Modes) : Diags :=
  fun n x => (↑(x+n) : ℂ) * ∫ t, weighted (f n) n x t ∂radialMeasure

private theorem moment_unique {u : ℝ → ℂ} (hu : Integrable u radialMeasure)
    (hz : ∀ k, moment u k = 0) : ∀ᵐ t ∂radialMeasure, u t = 0 := by
  have htest {g : ℝ → ℝ} (hg : Continuous g) :
      Integrable (fun t => g t • u t) radialMeasure := by
    obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hg.continuousOn (s := Icc 0 1))
    apply hu.bdd_smul M hg.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hM t (Ioo_subset_Icc_self ht)
  have hpoly : ∀ p : Polynomial ℝ, (∫ t, p.eval t • u t ∂radialMeasure) = 0 := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simp_rw [Polynomial.eval_add,add_smul]
      rw [integral_add (htest p.continuous) (htest q.continuous),hp,hq,add_zero]
    | monomial n a =>
      simp_rw [Polynomial.eval_monomial,mul_smul,integral_smul]
      change a • moment u n = 0
      rw [hz,smul_zero]
  apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hu.locallyIntegrable
  intro g hg _
  let B := ∫ t, ‖u t‖ ∂radialMeasure
  have hB : 0 ≤ B := integral_nonneg (fun _ => norm_nonneg _)
  let y := ∫ t, g t • u t ∂radialMeasure
  change y = 0
  by_contra hy
  have hn := norm_pos_iff.mpr hy
  let ε := ‖y‖/(B+1)
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn 0 1 g
    hg.continuous.continuousOn ε hε
  have hdiff : ‖(∫ t, (p.eval t • u t - g t • u t) ∂radialMeasure)‖ ≤
      ∫ t, ε * ‖u t‖ ∂radialMeasure := by
    apply norm_integral_le_of_norm_le (hu.norm.const_mul ε)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [← sub_smul,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hp t (Ioo_subset_Icc_self ht)).le (norm_nonneg _)
  rw [integral_sub (htest p.continuous) (htest hg.continuous),hpoly,zero_sub,
    norm_neg,integral_const_mul] at hdiff
  change ‖y‖ ≤ ε * B at hdiff
  have he : ε * (B + 1) = ‖y‖ := div_mul_cancel₀ _ (by positivity)
  linarith

private theorem weight_int {u : ℝ → ℂ} (hu : ModeBound u) {n x : ℤ} (hx : 0 < 2*x+n) :
    Integrable (weighted u n x) radialMeasure := by
  have hr : -1 < exponent n x := by
    have ht : (0:ℝ) < 2*x+n := by exact_mod_cast hx
    unfold exponent
    linarith
  have hi : Integrable (fun t : ℝ => t^exponent n x) radialMeasure :=
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) hr).1.mono_set
      Ioo_subset_Ioc_self
  obtain ⟨hm,M,hM⟩ := hu
  exact hi.smul_bdd M hm hM

private theorem weight_shift (u : ℝ → ℂ) (n x : ℤ) (k : ℕ) :
    (∫ t, weighted u n (x+k) t ∂radialMeasure) = moment (weighted u n x) k := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  unfold weighted
  rw [show exponent n (x+k) = (k:ℝ) + exponent n x by unfold exponent; push_cast; ring,
    Real.rpow_add ht.1,Real.rpow_natCast,mul_smul]

theorem toeplitz_radial {f : Modes} (h : ∀ n, ModeBound (f n)) : Radial (toeplitz f) := by
  intro n x hx
  refine ⟨weighted (f n) n x,weight_int (h n) hx,fun k => ?_⟩
  unfold toeplitz
  rw [weight_shift]
  push_cast
  ring

theorem toeplitz_upper {f : Modes} (h : RightTerminating f) : ∃ N, upper (toeplitz f) N := by
  obtain ⟨N,hN⟩ := h
  refine ⟨N,fun n hn x _ _ => ?_⟩
  unfold toeplitz
  have hz : ∀ᵐ t ∂radialMeasure, weighted (f n) n x t = 0 := by
    filter_upwards [hN n hn] with t ht
    simp [weighted,ht]
  rw [integral_eq_zero_of_ae hz,mul_zero]

theorem toeplitz_congr {f g : Modes} (h : ModesEq f g) :
    IdentityOnEntries (toeplitz f) (toeplitz g) := by
  intro n x _ _
  unfold toeplitz
  congr 1
  apply integral_congr_ae
  filter_upwards [h n] with t ht
  rw [weighted,weighted,ht]

theorem toeplitz_injective {f g : Modes}
    (hf : ∀ n, ModeBound (f n)) (hg : ∀ n, ModeBound (g n))
    (he : IdentityOnEntries (toeplitz f) (toeplitz g)) : ModesEq f g := by
  intro n
  let a := max 1 (1-n)
  have ha : 1 ≤ a := le_max_left _ _
  have ha' : 1 ≤ a+n := by unfold a; omega
  let u := weighted (f n) n a
  let v := weighted (g n) n a
  have hu : Integrable u radialMeasure := weight_int (hf n) (by omega)
  have hv : Integrable v radialMeasure := weight_int (hg n) (by omega)
  have hz : ∀ k, moment (fun t => u t - v t) k = 0 := by
    intro k
    have hm := he n (a+k) (by omega) (by omega)
    have hn : (↑(a+↑k+n):ℂ) ≠ 0 := by exact_mod_cast (show a+↑k+n ≠ 0 by omega)
    unfold toeplitz at hm
    rw [weight_shift,weight_shift] at hm
    have hi (w : ℝ → ℂ) (hw : Integrable w radialMeasure) :
        Integrable (fun t => t^k • w t) radialMeasure := by
      apply hw.bdd_smul 1 (continuous_id.pow k).aestronglyMeasurable
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      change ‖t^k‖ ≤ 1
      rw [norm_pow,Real.norm_eq_abs,abs_of_pos ht.1]
      exact pow_le_one₀ ht.1.le ht.2.le
    unfold moment
    simp_rw [smul_sub]
    rw [integral_sub (hi u hu) (hi v hv)]
    exact sub_eq_zero.mpr (mul_left_cancel₀ hn hm)
  have hh := moment_unique (hu.sub hv) hz
  filter_upwards [hh,ae_restrict_mem measurableSet_Ioo] with t ht hpos
  have hp := (Real.rpow_pos_of_pos hpos.1 (exponent n a)).ne'
  exact smul_right_injective ℂ hp (sub_eq_zero.mp ht)

/-- Angular Fourier coefficients of z^m + |z|² conjugate(g(z)), expressed
at squared radius t. The input b contains the conjugated Taylor coefficients. -/
def symbol (m : ℕ) (b : ℕ → ℂ) : Modes := fun n t =>
  if n = (m:ℤ) then t^((m:ℝ)/2) • (1:ℂ)
  else if n ≤ 0 then t^(1 - (n:ℝ)/2) • b (-n).toNat else 0

def oneModes : Modes := fun n _ => if n = 0 then 1 else 0

def affineModes (m : ℕ) (b : ℕ → ℂ) (α β : ℂ) : Modes :=
  fun n t => α*symbol m b n t + β*oneModes n t

theorem modeBound_const (c : ℂ) : ModeBound (fun _ => c) :=
  ⟨aestronglyMeasurable_const,‖c‖,Eventually.of_forall fun _ => le_rfl⟩

theorem modeBound_pow {p : ℝ} (hp : 0 ≤ p) (c : ℂ) :
    ModeBound (fun t : ℝ => t^p • c) := by
  refine ⟨(measurable_id.pow_const p).aestronglyMeasurable.smul aestronglyMeasurable_const,
    ‖c‖, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg ht.1.le _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.rpow_le_one ht.1.le ht.2.le hp)

theorem symbol_bounded (m : ℕ) (b : ℕ → ℂ) (n : ℤ) : ModeBound (symbol m b n) := by
  unfold symbol
  by_cases h : n = (m:ℤ)
  · simp only [if_pos h]
    exact modeBound_pow (by positivity) _
  by_cases hn : n ≤ 0
  · simp only [if_neg h,if_pos hn]
    have hn' : (n:ℝ) ≤ 0 := by exact_mod_cast hn
    exact modeBound_pow (by linarith) _
  simp only [if_neg h,if_neg hn]
  exact modeBound_const _

theorem affine_bounded (m : ℕ) (b : ℕ → ℂ) (α β : ℂ) (n : ℤ) :
    ModeBound (affineModes m b α β n) := by
  obtain ⟨hh,M,hM⟩ := symbol_bounded m b n
  have hc : AEStronglyMeasurable (fun t => β * oneModes n t) radialMeasure := by
    simp only [oneModes]
    exact aestronglyMeasurable_const
  refine ⟨(aestronglyMeasurable_const.mul hh).add hc,
    ‖α‖*M + ‖β*oneModes n 0‖,?_⟩
  filter_upwards [hM] with t ht
  exact (norm_add_le _ _).trans
    (add_le_add (by rw [norm_mul];exact mul_le_mul_of_nonneg_left ht (norm_nonneg _)) le_rfl)

private theorem int_pow_mode {p : ℝ} {n x : ℤ} (hp : -1 < exponent n x + p) (c : ℂ) :
    (∫ t, weighted (fun r : ℝ => r^p • c) n x t ∂radialMeasure) =
      (↑(1 / (exponent n x + p + 1)) : ℂ) * c := by
  have he : (∫ t, weighted (fun r : ℝ => r^p • c) n x t ∂radialMeasure) =
      ∫ t in Ioo (0:ℝ) 1, ↑(t^(exponent n x+p)) * c := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [weighted,← mul_smul,← Real.rpow_add ht.1,Complex.real_smul]
  rw [he,integral_mul_const,integral_complex_ofReal,← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one,integral_rpow (.inl hp),
    Real.one_rpow,Real.zero_rpow (by linarith),sub_zero]

theorem symbol_matrix {m : ℕ} (_hm : 3 ≤ m) (b : ℕ → ℂ) :
    IdentityOnEntries (toeplitz (symbol m b)) (phi m b) := by
  intro n x hx hn
  have hx1 : (1:ℝ) ≤ x := by exact_mod_cast hx
  have hxn : (1:ℝ) ≤ x+n := by exact_mod_cast hn
  have hnz : ((x:ℂ)+n) ≠ 0 := by exact_mod_cast (show x+n ≠ 0 by omega)
  unfold toeplitz symbol phi
  by_cases h : n = (m:ℤ)
  · subst n
    simp only [if_true,eq_self]
    rw [int_pow_mode (by unfold exponent;push_cast;linarith [Nat.cast_nonneg (α := ℝ) m] : -1 < exponent (↑m) x + (m:ℝ)/2)]
    rw [show exponent (↑m) x + (m:ℝ)/2 + 1 = (x:ℝ)+↑(m:ℤ) by
      unfold exponent;push_cast;ring]
    push_cast at hnz ⊢
    field_simp
  by_cases h' : n ≤ 0
  · simp only [if_neg h,if_pos h']
    rw [int_pow_mode (by unfold exponent;linarith : -1 < exponent n x + (1-(n:ℝ)/2))]
    rw [show exponent n x + (1-(n:ℝ)/2) + 1 = (x:ℝ)+1 by unfold exponent;ring]
    push_cast
    ring
  simp [h,h',weighted]

theorem one_matrix : IdentityOnEntries (toeplitz oneModes) ident := by
  intro n x hx hn
  unfold toeplitz oneModes ident
  by_cases h : n = 0
  · subst n
    simp only [if_true,eq_self,add_zero]
    have hx1 : (1:ℝ) ≤ x := by exact_mod_cast hx
    have hpow : (fun _ : ℝ => (1:ℂ)) = fun t : ℝ => t^(0:ℝ) • (1:ℂ) := by
      funext t; simp
    rw [hpow,int_pow_mode (by unfold exponent;norm_num;linarith : -1 < exponent 0 x + 0)]
    rw [show exponent 0 x + 0 + 1 = (x:ℝ) by unfold exponent;push_cast;ring]
    have hp : (x:ℂ) ≠ 0 := by exact_mod_cast (show x ≠ 0 by omega)
    push_cast
    field_simp
  simp [h,weighted]

theorem affine_matrix {m : ℕ} (hm : 3 ≤ m) (b : ℕ → ℂ) (α β : ℂ) :
    IdentityOnEntries (toeplitz (affineModes m b α β)) (affine m b α β) := by
  intro n x hx hn
  have hdom : 0 < 2*x+n := by omega
  have hi := weight_int (symbol_bounded m b n) hdom
  have hj := weight_int (u := oneModes n) (modeBound_const _) hdom
  have hh : weighted (affineModes m b α β n) n x = fun t =>
      α*weighted (symbol m b n) n x t + β*weighted (oneModes n) n x t := by
    funext t
    simp only [weighted,affineModes,Complex.real_smul]
    ring
  unfold affine
  rw [← symbol_matrix hm b n x hx hn,← one_matrix n x hx hn]
  unfold toeplitz
  rw [hh,integral_add (hi.const_mul α) (hj.const_mul β),integral_const_mul,integral_const_mul]
  ring

/-- The commutant equality for general polar arrays. -/
theorem polar_affine {m : ℕ} (hm : 3 ≤ m) {b : ℕ → ℂ} (hb : b 0 ≠ 0)
    {f : Modes} (hf : ∀ n, ModeBound (f n)) (hrt : RightTerminating f) :
    commutes (toeplitz f) (toeplitz (symbol m b)) ↔
      ∃ α β : ℂ, ModesEq f (affineModes m b α β) := by
  rw [commutes_congr (A := toeplitz f) (B := toeplitz f) (fun _ _ _ _ => rfl)
    (symbol_matrix hm b),matrix_affine hm hb (toeplitz_radial hf) (toeplitz_upper hrt)]
  constructor
  · rintro ⟨α,β,he⟩
    exact ⟨α,β,toeplitz_injective hf (affine_bounded m b α β)
      (fun n x hx hy => (he n x hx hy).trans (affine_matrix hm b α β n x hx hy).symm)⟩
  · rintro ⟨α,β,he⟩
    exact ⟨α,β,fun n x hx hy => (toeplitz_congr he n x hx hy).trans
      (affine_matrix hm b α β n x hx hy)⟩

def HInfinity (g : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ g (Metric.ball (0:ℂ) 1) ∧
    ∃ C : ℝ, ∀ z ∈ Metric.ball (0:ℂ) 1, ‖g z‖ ≤ C

def conjugateTaylor (g : ℂ → ℂ) (j : ℕ) : ℂ :=
  conj ((j.factorial:ℂ)⁻¹ * iteratedDeriv j g 0)

theorem taylor_recovers {g : ℂ → ℂ} (hg : HInfinity g) {z : ℂ}
    (hz : z ∈ Metric.ball (0:ℂ) 1) :
    ∑' j, conj (conjugateTaylor g j) * z^j = g z := by
  simpa only [conjugateTaylor,starRingEnd_self_apply,sub_zero] using
    (Complex.taylorSeries_eq_on_ball' hz hg.1)

/-- The affine commutant conjecture in squared-radius Fourier coordinates.
The input g is a function on the disk, and the coefficients are computed
from its complex derivatives at the origin. -/
theorem affine_conjecture {m : ℕ} (hm : 3 ≤ m) {g : ℂ → ℂ} (hg : HInfinity g)
    (h0 : g 0 ≠ 0) {f : Modes} (hf : ∀ n, ModeBound (f n)) (hrt : RightTerminating f) :
    commutes (toeplitz f) (toeplitz (symbol m (conjugateTaylor g))) ↔
      ∃ α β : ℂ, ModesEq f (affineModes m (conjugateTaylor g) α β) := by
  have hval := taylor_recovers hg (z := 0) (Metric.mem_ball_self one_pos)
  rw [tsum_eq_single 0] at hval
  · have hb : conjugateTaylor g 0 ≠ 0 := by
      intro h
      rw [h,map_zero,zero_mul] at hval
      exact h0 hval.symm
    exact polar_affine hm hb hf hrt
  · intro j hj
    rw [zero_pow hj,mul_zero]

end Bouhali
end

/-! ## Disk -/

/-! ## Disk functions and normalized area measure

Use one turn for the angular period. Squared radius t and normalized Haar
measure dθ on the circle give normalized area dt dθ on the disk.
-/

noncomputable section
namespace Bouhali.Disk
open MeasureTheory Filter Set AddCircle
open scoped Topology ComplexConjugate

abbrev Angle := AddCircle (1:ℝ)
abbrev angleMeasure : Measure Angle := haarAddCircle
abbrev area := radialMeasure.prod angleMeasure

def point (t : ℝ) (θ : Angle) : ℂ := ↑(Real.sqrt t) * fourier 1 θ
def slice (f : ℂ → ℂ) (t : ℝ) (θ : Angle) := f (point t θ)
def pull (f : ℂ → ℂ) (p : ℝ × Angle) := slice f p.1 p.2

def BoundedDisk (f : ℂ → ℂ) : Prop :=
  AEStronglyMeasurable (pull f) area ∧ ∃ M : ℝ, ∀ᵐ p ∂area, ‖pull f p‖ ≤ M

def angular (f : ℂ → ℂ) : Modes := fun n t => fourierCoeff (slice f t) n

/-- Equality under normalized area in polar coordinates, by Fubini. -/
def EqualAE (f g : ℂ → ℂ) : Prop :=
  ∀ᵐ t ∂radialMeasure, slice f t =ᵐ[angleMeasure] slice g t

def operator (f : ℂ → ℂ) := toeplitz (angular f)
def target (m : ℕ) (g : ℂ → ℂ) (z : ℂ) := z^m + ↑(‖z‖^2) * conj (g z)

theorem bounded_angular {f : ℂ → ℂ} (hf : BoundedDisk f) (n : ℤ) :
    ModeBound (angular f n) := by
  obtain ⟨hm,M,hM⟩ := hf
  have hχ : AEStronglyMeasurable (fun p : ℝ × Angle => fourier (-n) p.2) area :=
    (map_continuous (fourier (-n) : C(Angle,ℂ))).aestronglyMeasurable.comp_snd
  refine ⟨(hχ.smul hm).integral_prod_right', M, ?_⟩
  filter_upwards [Measure.ae_ae_of_ae_prod hM] with t ht
  have he : (∫ _θ : Angle, M ∂angleMeasure) = M := by simp
  rw [← he]
  unfold angular fourierCoeff
  apply norm_integral_le_of_norm_le (integrable_const _)
  filter_upwards [ht] with θ hθ
  rw [norm_smul,fourier_apply,Circle.norm_coe,one_mul]
  exact hθ

private theorem sliceLp {f : ℂ → ℂ} (hf : BoundedDisk f) :
    ∀ᵐ t ∂radialMeasure, MemLp (slice f t) 2 angleMeasure := by
  obtain ⟨hm,M,hM⟩ := hf
  filter_upwards [hm.prodMk_left,Measure.ae_ae_of_ae_prod hM] with t ht hb
  exact MemLp.of_bound ht M hb

private theorem circle_unique {F G : Angle → ℂ}
    (hf : MemLp F 2 angleMeasure) (hg : MemLp G 2 angleMeasure)
    (h : ∀ n, fourierCoeff F n = fourierCoeff G n) :
    F =ᵐ[angleMeasure] G := by
  have he : hf.toLp F = hg.toLp G := by
    have h1 := hasSum_fourier_series_L2 (hf.toLp F)
    have h2 := hasSum_fourier_series_L2 (hg.toLp G)
    simp_rw [fourierCoeff_congr_ae hf.coeFn_toLp, h] at h1
    simp_rw [fourierCoeff_congr_ae hg.coeFn_toLp] at h2
    exact h1.unique h2
  exact hf.coeFn_toLp.symm.trans (he ▸ hg.coeFn_toLp)

theorem angular_injective {f g : ℂ → ℂ} (hf : BoundedDisk f)
    (hg : ∀ t ∈ Ioo (0:ℝ) 1, Continuous (slice g t))
    (h : ModesEq (angular f) (angular g)) : EqualAE f g := by
  have ha : ∀ᵐ t ∂radialMeasure, ∀ n, angular f n t = angular g n t := ae_all_iff.mpr h
  filter_upwards [sliceLp hf, ha, ae_restrict_mem measurableSet_Ioo] with t ht he hmem
  exact circle_unique ht ((hg t hmem).memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) he

theorem angular_congr {f g : ℂ → ℂ} (h : EqualAE f g) : ModesEq (angular f) (angular g) := by
  intro n
  filter_upwards [h] with t ht
  exact congrFun (fourierCoeff_congr_ae ht) n

private theorem point_cont (t : ℝ) : Continuous (point t) :=
  continuous_const.mul (map_continuous (fourier 1))

private theorem point_norm (t : ℝ) (θ : Angle) : ‖point t θ‖ = Real.sqrt t := by
  rw [point,norm_mul,fourier_apply,Circle.norm_coe,mul_one,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg t)]

private theorem point_disk {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (θ : Angle) :
    point t θ ∈ Metric.ball (0:ℂ) 1 := by
  rw [Metric.mem_ball,dist_zero_right,point_norm,Real.sqrt_lt ht.1.le zero_le_one,one_pow]
  exact ht.2

private theorem point_pow (t : ℝ) (θ : Angle) (j : ℕ) :
    point t θ ^ j = (↑(Real.sqrt t):ℂ)^j * fourier (j:ℤ) θ := by
  unfold point
  rw [mul_pow]
  congr 1
  induction j with
  | zero => rw [pow_zero,Nat.cast_zero,fourier_zero]
  | succ j ih => rw [pow_succ,ih,Nat.cast_succ,fourier_add]

private theorem sqrt_power {t : ℝ} (ht : 0 < t) (j : ℕ) :
    (Real.sqrt t)^j = t^((j:ℝ)/2) := by
  rw [Real.sqrt_eq_rpow,← Real.rpow_mul_natCast ht.le,one_div,div_eq_mul_inv,mul_comm]

private def coeff (g : ℂ → ℂ) (j : ℕ) :=
  (j.factorial:ℂ)⁻¹ * iteratedDeriv j g 0

private theorem expansion {g : ℂ → ℂ} (hg : HInfinity g) {z : ℂ}
    (hz : z ∈ Metric.ball (0:ℂ) 1) : HasSum (fun j => coeff g j * z^j) (g z) := by
  apply (Complex.hasSum_taylorSeries_on_ball hg.1 hz).congr_fun
  intro j
  simp only [coeff,smul_eq_mul,sub_zero]
  ring

private theorem analytic_coeff {g : ℂ → ℂ} (hg : HInfinity g) {t : ℝ}
    (ht : t ∈ Ioo (0:ℝ) 1) (n : ℤ) :
    fourierCoeff (slice g t) n =
      if 0 ≤ n then coeff g n.toNat * (↑(Real.sqrt t):ℂ)^n.toNat else 0 := by
  let a := fun j => coeff g j * (↑(Real.sqrt t):ℂ)^j
  let F := fun (j : ℕ) (θ : Angle) => fourier (-n) θ * (a j * fourier (j:ℤ) θ)
  have hs : Summable (fun j => ‖a j‖) := by
    have hr : (↑(Real.sqrt t):ℂ) ∈ Metric.ball (0:ℂ) 1 := by
      rw [Metric.mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _),Real.sqrt_lt ht.1.le zero_le_one,one_pow]
      exact ht.2
    exact (expansion hg hr).summable.norm
  have hi : ∀ j, Integrable (F j) angleMeasure := by
    intro j
    have hc : Continuous (F j) := (map_continuous (fourier (-n))).mul
      (continuous_const.mul (map_continuous (fourier (j:ℤ))))
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsum : Summable (fun j => ∫ θ, ‖F j θ‖ ∂angleMeasure) := by
    have he (j : ℕ) (θ : Angle) : ‖F j θ‖ = ‖a j‖ := by
      simp only [F,norm_mul,fourier_apply,Circle.norm_coe,mul_one,one_mul]
    simp_rw [he]
    simpa using hs
  have hpoint (θ : Angle) : fourier (-n) θ • slice g t θ = ∑' j, F j θ := by
    have h := (expansion hg (point_disk ht θ)).mul_left (fourier (-n) θ)
    rw [smul_eq_mul]
    apply Eq.trans h.tsum_eq.symm
    apply tsum_congr
    intro j
    rw [point_pow]
    unfold F a
    ring
  have hval (j : ℕ) : (∫ θ, F j θ ∂angleMeasure) = if n=(j:ℤ) then a j else 0 := by
    change fourierCoeff (fun θ : Angle => a j * fourier (j:ℤ) θ) n = _
    rw [fourierCoeff.const_mul,fourierCoeff_fourier,Pi.single_apply]
    split <;> simp
  unfold fourierCoeff
  simp_rw [hpoint]
  rw [← integral_tsum_of_summable_integral_norm hi hsum]
  simp_rw [hval]
  by_cases hn : 0 ≤ n
  · rw [if_pos hn,tsum_eq_single n.toNat,if_pos (by omega)]
    intro j hj
    exact if_neg (by omega)
  · rw [if_neg hn]
    have e : ∀ j : ℕ, (if n=(j:ℤ) then a j else 0) = 0 := fun j => if_neg (by omega)
    simp only [e,tsum_zero]

private theorem conjugate_coeff (F : Angle → ℂ) (n : ℤ) :
    fourierCoeff (fun θ => conj (F θ)) n = conj (fourierCoeff F (-n)) := by
  unfold fourierCoeff
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards with θ
  rw [neg_neg,smul_eq_mul,smul_eq_mul,map_mul,fourier_neg]

private theorem antiholomorphic_coeff {g : ℂ → ℂ} (hg : HInfinity g)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (n : ℤ) :
    fourierCoeff (fun θ => (t:ℂ) * conj (slice g t θ)) n =
      if n ≤ 0 then t^(1-(n:ℝ)/2) • conjugateTaylor g (-n).toNat else 0 := by
  rw [fourierCoeff.const_mul,conjugate_coeff,analytic_coeff hg ht]
  by_cases hn : n ≤ 0
  · rw [if_pos hn,if_pos (show 0 ≤ -n by omega),map_mul,map_pow,Complex.conj_ofReal,
      ← Complex.ofReal_pow,sqrt_power ht.1,Complex.real_smul]
    have he : 1-(n:ℝ)/2 = 1+(((-n).toNat:ℝ)/2) := by
      rw [show ((-n).toNat:ℝ) = -(n:ℝ) by exact_mod_cast
        (show ((-n).toNat:ℤ) = -n by omega)]
      ring
    rw [he,Real.rpow_add ht.1,Real.rpow_one,Complex.ofReal_mul]
    unfold conjugateTaylor coeff
    ring
  rw [if_neg hn,if_neg (show ¬0 ≤ -n by omega),map_zero,mul_zero]

private theorem continuous_slice_target {g : ℂ → ℂ} (hg : HInfinity g)
    (m : ℕ) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : Continuous (slice (target m g) t) := by
  have hc := hg.1.continuousOn.comp_continuous (point_cont t) (point_disk ht)
  exact ((point_cont t).pow m).add
    ((Complex.continuous_ofReal.comp ((point_cont t).norm.pow 2)).mul
      (Complex.continuous_conj.comp hc))

theorem target_modes {m : ℕ} (hm : 3 ≤ m) {g : ℂ → ℂ} (hg : HInfinity g) :
    ModesEq (angular (target m g)) (symbol m (conjugateTaylor g)) := by
  intro n
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  let F := fun θ : Angle => (↑(Real.sqrt t):ℂ)^m * fourier (m:ℤ) θ
  let G := fun θ : Angle => (t:ℂ) * conj (slice g t θ)
  have hf : Continuous F := continuous_const.mul (map_continuous (fourier (m:ℤ)))
  have hc := hg.1.continuousOn.comp_continuous (point_cont t) (point_disk ht)
  have hG : Continuous G := continuous_const.mul (Complex.continuous_conj.comp hc)
  have he : slice (target m g) t = F + G := by
    funext θ
    unfold F G slice target
    rw [Pi.add_apply,point_pow,point_norm,Real.sq_sqrt ht.1.le]
  have hFval : fourierCoeff F n =
      if n=(m:ℤ) then (↑(Real.sqrt t):ℂ)^m else 0 := by
    unfold F
    rw [fourierCoeff.const_mul,fourierCoeff_fourier,Pi.single_apply]
    split <;> simp
  unfold angular symbol
  rw [he,fourierCoeff.add (hf.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (hG.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)),Pi.add_apply,hFval,
      show fourierCoeff G n = _ from antiholomorphic_coeff hg ht n]
  split
  · rename_i hn
    rw [if_neg (show ¬n ≤ 0 by omega),add_zero,← Complex.ofReal_pow,sqrt_power ht.1,
      Complex.real_smul,mul_one]
  · rw [zero_add]

def spanFunction (m : ℕ) (g : ℂ → ℂ) (α β : ℂ) (z : ℂ) := α * target m g z + β

private theorem span_modes {m : ℕ} (hm : 3 ≤ m) {g : ℂ → ℂ} (hg : HInfinity g) (α β : ℂ) :
    ModesEq (angular (spanFunction m g α β)) (affineModes m (conjugateTaylor g) α β) := by
  intro n
  filter_upwards [ae_restrict_mem measurableSet_Ioo,target_modes hm hg n] with t ht hp
  let F := fun θ => α * slice (target m g) t θ
  let G := fun θ : Angle => β * fourier 0 θ
  have he : slice (spanFunction m g α β) t = F + G := by
    funext θ
    simp only [F,G,slice,spanFunction,Pi.add_apply,fourier_zero,mul_one]
  have hf : Continuous F := continuous_const.mul (continuous_slice_target hg m ht)
  have hG : Continuous G := continuous_const.mul (map_continuous (fourier 0))
  unfold angular
  rw [he,fourierCoeff.add (hf.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) (hG.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)),Pi.add_apply]
  unfold F G
  rw [fourierCoeff.const_mul,fourierCoeff.const_mul,fourierCoeff_fourier,Pi.single_apply]
  unfold angular at hp
  rw [hp]
  rfl

/-- Bouhali–Louhichi–Yousef, affine commutant conjecture. The two symbols
are actual complex functions. The operator is the Bergman monomial matrix,
and both the boundedness hypothesis and the conclusion use normalized area. -/
theorem affine_disk {m : ℕ} (hm : 3 ≤ m) {g : ℂ → ℂ} (hg : HInfinity g)
    (h0 : g 0 ≠ 0) {f : ℂ → ℂ} (hf : BoundedDisk f)
    (hrt : RightTerminating (angular f)) :
    commutes (operator f) (operator (fun z => z^m + ↑(‖z‖^2) * conj (g z))) ↔
    ∃ α β : ℂ, EqualAE f (fun z => α * (z^m + ↑(‖z‖^2) * conj (g z)) + β) := by
  change commutes (operator f) (operator (target m g)) ↔ ∃ α β, EqualAE f (spanFunction m g α β)
  unfold operator
  rw [commutes_congr (A := toeplitz (angular f)) (B := toeplitz (angular f))
    (fun _ _ _ _ => rfl) (toeplitz_congr (target_modes hm hg)),
    affine_conjecture hm hg h0 (bounded_angular hf) hrt]
  constructor
  · rintro ⟨α,β,h⟩
    refine ⟨α,β,angular_injective hf (fun t ht => ?_) ?_⟩
    · exact (continuous_const.mul (continuous_slice_target hg m ht)).add continuous_const
    · intro n
      exact (h n).trans (span_modes hm hg α β n).symm
  · rintro ⟨α,β,h⟩
    exact ⟨α,β,fun n => (angular_congr h n).trans (span_modes hm hg α β n)⟩

private theorem inside : ∀ᵐ p ∂area, p.1 ∈ Ioo (0:ℝ) 1 :=
  Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)

private theorem point_joint : Continuous (fun p : ℝ × Angle => point p.1 p.2) :=
  (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp continuous_fst)).mul
    ((map_continuous (fourier 1)).comp continuous_snd)

theorem target_bounded {g : ℂ → ℂ} (hg : HInfinity g) (m : ℕ) :
    BoundedDisk (target m g) := by
  obtain ⟨hd,M,hM⟩ := hg
  let U := {p : ℝ × Angle | p.1 ∈ Ioo (0:ℝ) 1}
  have hh : ContinuousOn (fun p : ℝ × Angle => g (point p.1 p.2)) U :=
    hd.continuousOn.comp point_joint.continuousOn (fun p hp => point_disk hp p.2)
  have hc : ContinuousOn (pull (target m g)) U :=
    (point_joint.pow m).continuousOn.add
      ((Complex.continuous_ofReal.comp (point_joint.norm.pow 2)).continuousOn.mul
        (Complex.continuous_conj.comp_continuousOn hh))
  have hmeas : MeasurableSet U := measurable_fst measurableSet_Ioo
  have hme := hc.aestronglyMeasurable (μ := area) hmeas
  rw [Measure.restrict_eq_self_of_ae_mem (show ∀ᵐ p ∂area, p ∈ U from inside)] at hme
  refine ⟨hme,1+M,?_⟩
  filter_upwards [inside] with p hp
  have hpt := point_disk hp p.2
  have hg' := hM _ hpt
  rw [Metric.mem_ball,dist_zero_right] at hpt
  unfold pull slice target
  apply le_trans (norm_add_le _ _)
  rw [norm_pow,norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _)]
  exact add_le_add (pow_le_one₀ (norm_nonneg _) hpt.le)
    ((mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hpt.le)).trans hg')

theorem span_bounded {g : ℂ → ℂ} (hg : HInfinity g) (m : ℕ) (α β : ℂ) :
    BoundedDisk (spanFunction m g α β) := by
  obtain ⟨h,M,hM⟩ := target_bounded hg m
  refine ⟨(aestronglyMeasurable_const.mul h).add aestronglyMeasurable_const,
    ‖α‖ * M + ‖β‖,?_⟩
  filter_upwards [hM] with p hp
  exact (norm_add_le _ _).trans (add_le_add
    (by rw [norm_mul]; exact mul_le_mul_of_nonneg_left hp (norm_nonneg _)) le_rfl)

/-- The coefficient of z^(y-1) in the projection of f z^(x-1), computed
by the normalized Bergman inner product. -/
def bergman (f : ℂ → ℂ) (x y : ℤ) : ℂ :=
  if 0 < x ∧ 0 < y then (y:ℂ) *
    ∫ p, pull f p * (point p.1 p.2 ^ (x-1).toNat * conj (point p.1 p.2 ^ (y-1).toNat)) ∂area
  else 0

private theorem mprod {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (θ : Angle) (k l : ℕ) :
    point t θ ^ k * conj (point t θ ^ l) =
    ↑(t^(((k:ℝ)+l)/2)) * fourier (-((l:ℤ)-k)) θ := by
  rw [point_pow,point_pow,map_mul,map_pow,Complex.conj_ofReal,← fourier_neg,
    show -((l:ℤ)-k)=↑k+ -↑l by omega,fourier_add]
  rw [show ((k:ℝ)+l)/2=(k:ℝ)/2+(l:ℝ)/2 by ring,Real.rpow_add ht.1,
    ← sqrt_power ht.1 k,← sqrt_power ht.1 l,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.ofReal_pow]
  ring

theorem projection_entries {f : ℂ → ℂ} (hf : BoundedDisk f) :
    bergman f = matrix (operator f) := by
  obtain ⟨hm,M,hM⟩ := hf
  have hi : Integrable (pull f) area :=
    (MemLp.of_bound (p := 1) hm M hM).integrable le_rfl
  funext x y
  unfold bergman matrix
  split
  swap
  · rfl
  rename_i h
  let k := (x-1).toNat
  let l := (y-1).toNat
  let L := fun p : ℝ × Angle => point p.1 p.2 ^ k * conj (point p.1 p.2 ^ l)
  have hL : Continuous L :=
    (point_joint.pow k).mul (Complex.continuous_conj.comp (point_joint.pow l))
  have hbd : ∀ᵐ p ∂area, ‖L p‖ ≤ 1 := by
    filter_upwards [inside] with p hp
    have hpt := point_disk hp p.2
    rw [Metric.mem_ball,dist_zero_right] at hpt
    unfold L
    rw [norm_mul,Complex.norm_conj,norm_pow,norm_pow]
    exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) hpt.le) (pow_nonneg (norm_nonneg _) _)
      (pow_le_one₀ (norm_nonneg _) hpt.le)
  have hi' := hi.mul_bdd hL.aestronglyMeasurable hbd
  have hx : x = (k:ℤ)+1 := by unfold k; omega
  have hy : y = (l:ℤ)+1 := by unfold l; omega
  have he : exponent (y-x) x = ((k:ℝ)+l)/2 := by
    unfold exponent
    rw [hx,hy]
    push_cast
    ring
  unfold operator toeplitz
  rw [show x+(y-x) = y by omega]
  congr 1
  rw [integral_prod _ hi']
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  unfold weighted angular fourierCoeff
  rw [he,Complex.real_smul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with θ
  change slice f t θ * (point t θ ^ k * conj (point t θ ^ l)) =
    ↑(t^(((k:ℝ)+l)/2)) * (fourier (-(y-x)) θ • slice f t θ)
  rw [mprod ht,show y-x = (l:ℤ)-k by omega,smul_eq_mul]
  ring

def BergmanCommute (f g : ℂ → ℂ) : Prop :=
  ∀ x y : ℤ, 1 ≤ x → 1 ≤ y →
    (∑' k : ℤ, bergman f x k * bergman g k y) =
    (∑' k : ℤ, bergman g x k * bergman f k y)

theorem bergman_iff {f g : ℂ → ℂ} (hf : BoundedDisk f) (hg : BoundedDisk g) :
    BergmanCommute f g ↔ commutes (operator f) (operator g) := by
  unfold BergmanCommute commutes product
  rw [projection_entries hf,projection_entries hg]

def Crt (φ : ℂ → ℂ) : Set (ℂ → ℂ) :=
  {f | BoundedDisk f ∧ RightTerminating (angular f) ∧ BergmanCommute f φ}

/-- Span in the space of essentially bounded symbols modulo almost-everywhere
equality, represented as the set of its bounded measurable representatives. -/
def affineSpan (φ : ℂ → ℂ) : Set (ℂ → ℂ) :=
  {f | BoundedDisk f ∧ ∃ α β : ℂ, EqualAE f (fun z => α*φ z + β)}

/-- The universal disk-function formulation of the conjecture. -/
theorem affine_equality {m : ℕ} (hm : 3 ≤ m) {g : ℂ → ℂ} (hg : HInfinity g)
    (h0 : g 0 ≠ 0) :
    Crt (fun z => z^m + ↑(‖z‖^2) * conj (g z)) =
      affineSpan (fun z => z^m + ↑(‖z‖^2) * conj (g z)) := by
  change Crt (target m g) = affineSpan (target m g)
  ext f
  constructor
  · rintro ⟨hf,hrt,hc⟩
    exact ⟨hf,(affine_disk hm hg h0 hf hrt).mp
      ((bergman_iff hf (target_bounded hg m)).mp hc)⟩
  · rintro ⟨hf,α,β,h⟩
    have he : ModesEq (angular f) (affineModes m (conjugateTaylor g) α β) :=
      fun n => (angular_congr h n).trans (span_modes hm hg α β n)
    have hrt : RightTerminating (angular f) := by
      refine ⟨m,fun n hn => ?_⟩
      filter_upwards [he n] with t ht
      rw [ht]
      simp [affineModes,symbol,oneModes,show n ≠ ↑m by omega,show ¬ n ≤ 0 by omega,
        show n ≠ 0 by omega]
    exact ⟨hf,hrt,(bergman_iff hf (target_bounded hg m)).mpr
      ((affine_disk hm hg h0 hf hrt).mpr ⟨α,β,h⟩)⟩

end Bouhali.Disk
end

/-! ## Dependency audit -/
#print axioms Bouhali.Mellin.Regular.unique
#print axioms Bouhali.Mellin.Regular.sub
#print axioms Bouhali.Mellin.Regular.scale
#print axioms Bouhali.Mellin.Regular.linear
#print axioms Bouhali.Mellin.Regular.constant
#print axioms Bouhali.Mellin.moment_regular
#print axioms Bouhali.Mellin.Regular.rational
#print axioms Bouhali.Mellin.RationalMoment.sub
#print axioms Bouhali.Mellin.RationalMoment.scale
#print axioms Bouhali.Mellin.RationalMoment.linear
#print axioms Bouhali.Mellin.RationalMoment.divLinear
#print axioms Bouhali.Mellin.RationalMoment.equal
#print axioms Bouhali.Mellin.Radial.regular
#print axioms Bouhali.Mellin.Radial.boundary
#print axioms Bouhali.Mellin.Radial.smooth
#print axioms Bouhali.Mellin.unforced
#print axioms Bouhali.Mellin.RationalMoment.add
#print axioms Bouhali.Mellin.upper_bound
#print axioms Bouhali.Mellin.upper_forces_linear
#print axioms Bouhali.positive_average_rigidity
#print axioms Bouhali.below_degree
#print axioms Bouhali.two_moment_zeros
#print axioms Bouhali.three_moment_zeros
#print axioms Bouhali.tailCont
#print axioms Bouhali.convolution_ratio_decreases
#print axioms Bouhali.constant_density_obstruction
#print axioms Bouhali.trace_ratio_increases
#print axioms Bouhali.traceDeriv
#print axioms Bouhali.linear_density_obstruction
#print axioms Bouhali.real_columns_injective
#print axioms Bouhali.lowerG_dec
#print axioms Bouhali.lower_residue_obstruction
#print axioms Bouhali.geom_pos
#print axioms Bouhali.geom_cont
#print axioms Bouhali.unitWeight_cont
#print axioms Bouhali.mm_sub
#print axioms Bouhali.mm_power
#print axioms Bouhali.mm_one
#print axioms Bouhali.mm_diff
#print axioms Bouhali.mm_pos
#print axioms Bouhali.mm_tends
#print axioms Bouhali.W_integrable
#print axioms Bouhali.W_tends
#print axioms Bouhali.W_step
#print axioms Bouhali.W_decreases
#print axioms Bouhali.W_convex
#print axioms Bouhali.H_step
#print axioms Bouhali.H_slope
#print axioms Bouhali.H_tends
#print axioms Bouhali.H_moment
#print axioms Bouhali.H_increases
#print axioms Bouhali.H_concave
#print axioms Bouhali.H_small
#print axioms Bouhali.J_pos
#print axioms Bouhali.stoch_pos
#print axioms Bouhali.stoch_sum
#print axioms Bouhali.decay_unique
#print axioms Bouhali.potential_implies_row
#print axioms Bouhali.entry_smooth
#print axioms Bouhali.solve_entry
#print axioms Bouhali.matrix_prefix_rows
#print axioms Bouhali.lower_classification
#print axioms Bouhali.no_lower_degree
#print axioms Bouhali.tail_moment
#print axioms Bouhali.block_moment
#print axioms Bouhali.block_integrable
#print axioms Bouhali.mm_zero
#print axioms Bouhali.mm_add
#print axioms Bouhali.mm_scale
#print axioms Bouhali.ioc_congr
#print axioms Bouhali.mm_congr
#print axioms Bouhali.zero_of_mm
#print axioms Bouhali.one_of_mm
#print axioms Bouhali.two_of_mm
#print axioms Bouhali.weight_integrable
#print axioms Bouhali.geom_weight
#print axioms Bouhali.moment_probe
#print axioms Bouhali.R_cont
#print axioms Bouhali.R_int
#print axioms Bouhali.R_moment
#print axioms Bouhali.trace_obstruction
#print axioms Bouhali.part_zero
#print axioms Bouhali.part_one
#print axioms Bouhali.linear_sum
#print axioms Bouhali.H_mul_tends
#print axioms Bouhali.top_formula
#print axioms Bouhali.first_formula
#print axioms Bouhali.trace_system
#print axioms Bouhali.no_linear_above
#print axioms Bouhali.volterra_block
#print axioms Bouhali.firstV_int
#print axioms Bouhali.firstV_cont
#print axioms Bouhali.firstV_unique
#print axioms Bouhali.firstV_step
#print axioms Bouhali.constant_probe
#print axioms Bouhali.proj_smooth
#print axioms Bouhali.proj_solution
#print axioms Bouhali.no_constant_above
#print axioms Bouhali.Three.Down.mul
#print axioms Bouhali.Three.Down.summable
#print axioms Bouhali.Three.residue_bounds
#print axioms Bouhali.Three.residue_step
#print axioms Bouhali.Three.L_eq
#print axioms Bouhali.Three.P_step
#print axioms Bouhali.Three.V_step
#print axioms Bouhali.Three.P_positive
#print axioms Bouhali.Three.P_down
#print axioms Bouhali.Three.L_down
#print axioms Bouhali.Three.G_down
#print axioms Bouhali.Three.V_bounds
#print axioms Bouhali.Three.V_down
#print axioms Bouhali.Three.B_down
#print axioms Bouhali.Three.K_down
#print axioms Bouhali.Three.kernel_down
#print axioms Bouhali.Three.trial_bounds
#print axioms Bouhali.Three.Box.enclose
#print axioms Bouhali.Three.Box.Holds.mono
#print axioms Bouhali.Three.Box.Holds.nonneg
#print axioms Bouhali.Three.Box.Holds.add
#print axioms Bouhali.Three.Box.Holds.mul
#print axioms Bouhali.Three.Box.Holds.sub
#print axioms Bouhali.Three.L_box
#print axioms Bouhali.Three.B_box
#print axioms Bouhali.Three.K_box
#print axioms Bouhali.Three.Pack.step_valid
#print axioms Bouhali.Three.Pack.init_valid
#print axioms Bouhali.Three.band_holds
#print axioms Bouhali.Three.runBand_holds
#print axioms Bouhali.Three.validated
#print axioms Bouhali.Three.table_valid
#print axioms Bouhali.Three.row_1_0
#print axioms Bouhali.Three.row_1_1
#print axioms Bouhali.Three.row_1_2
#print axioms Bouhali.Three.row_1_3
#print axioms Bouhali.Three.row_1_4
#print axioms Bouhali.Three.row_1_5
#print axioms Bouhali.Three.row_1_6
#print axioms Bouhali.Three.row_1_7
#print axioms Bouhali.Three.row_1_8
#print axioms Bouhali.Three.row_2_0
#print axioms Bouhali.Three.row_2_2
#print axioms Bouhali.Three.row_2_3
#print axioms Bouhali.Three.row_2_5
#print axioms Bouhali.Three.row_2_6
#print axioms Bouhali.Three.row_2_7
#print axioms Bouhali.Three.row_2_8
#print axioms Bouhali.Three.row_2_9
#print axioms Bouhali.Three.row_2_10
#print axioms Bouhali.Three.row_2_11
#print axioms Bouhali.Three.row_3_5
#print axioms Bouhali.Three.row_3_6
#print axioms Bouhali.Three.row_3_9
#print axioms Bouhali.Three.row_3_10
#print axioms Bouhali.Three.row_3_11
#print axioms Bouhali.Three.seed_0
#print axioms Bouhali.Three.seed_3
#print axioms Bouhali.Three.certified_signs
#print axioms Bouhali.Three.exceptional_system
#print axioms Bouhali.upper_phi
#print axioms Bouhali.matrix_iff
#print axioms Bouhali.equation_minus
#print axioms Bouhali.upper_minus
#print axioms Bouhali.phi_eqn
#print axioms Bouhali.ident_eqn
#print axioms Bouhali.phi_radial
#print axioms Bouhali.ident_radial
#print axioms Bouhali.minus_radial
#print axioms Bouhali.Three.response_zero
#print axioms Bouhali.Three.rowT_response
#print axioms Bouhali.Three.rowM_response
#print axioms Bouhali.Three.rowF_response
#print axioms Bouhali.Three.rowT_identity
#print axioms Bouhali.Three.rowM_identity
#print axioms Bouhali.Three.rowF_identity
#print axioms Bouhali.Three.Case.impossible
#print axioms Bouhali.Three.no_exception
#print axioms Bouhali.positive_highest
#print axioms Bouhali.entry_invariance
#print axioms Bouhali.commutes_congr
#print axioms Bouhali.commutes_minus
#print axioms Bouhali.upper_ident
#print axioms Bouhali.commutes_ident
#print axioms Bouhali.affine_commutes
#print axioms Bouhali.matrix_affine
#print axioms Bouhali.toeplitz_radial
#print axioms Bouhali.toeplitz_upper
#print axioms Bouhali.toeplitz_congr
#print axioms Bouhali.toeplitz_injective
#print axioms Bouhali.modeBound_const
#print axioms Bouhali.modeBound_pow
#print axioms Bouhali.symbol_bounded
#print axioms Bouhali.affine_bounded
#print axioms Bouhali.symbol_matrix
#print axioms Bouhali.one_matrix
#print axioms Bouhali.affine_matrix
#print axioms Bouhali.polar_affine
#print axioms Bouhali.taylor_recovers
#print axioms Bouhali.affine_conjecture
#print axioms Bouhali.Disk.bounded_angular
#print axioms Bouhali.Disk.angular_injective
#print axioms Bouhali.Disk.angular_congr
#print axioms Bouhali.Disk.target_modes
#print axioms Bouhali.Disk.affine_disk
#print axioms Bouhali.Disk.target_bounded
#print axioms Bouhali.Disk.span_bounded
#print axioms Bouhali.Disk.projection_entries
#print axioms Bouhali.Disk.bergman_iff
#print axioms Bouhali.Disk.affine_equality
