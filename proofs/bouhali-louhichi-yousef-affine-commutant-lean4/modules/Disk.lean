import Symbols
import Mathlib.Analysis.Fourier.AddCircle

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
