import Affine
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.Complex.TaylorSeries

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
