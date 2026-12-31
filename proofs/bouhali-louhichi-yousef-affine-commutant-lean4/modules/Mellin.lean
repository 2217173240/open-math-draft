import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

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

#print axioms Regular.unique
#print axioms Regular.sub
#print axioms Regular.scale
#print axioms Regular.linear
#print axioms Regular.constant
#print axioms moment_regular
#print axioms Regular.rational
#print axioms RationalMoment.sub
#print axioms RationalMoment.scale
#print axioms RationalMoment.linear
#print axioms RationalMoment.divLinear
#print axioms RationalMoment.equal
#print axioms Radial.regular
#print axioms Radial.boundary
#print axioms Radial.smooth
#print axioms unforced
#print axioms RationalMoment.add
#print axioms upper_bound
#print axioms upper_forces_linear

end Bouhali.Mellin
