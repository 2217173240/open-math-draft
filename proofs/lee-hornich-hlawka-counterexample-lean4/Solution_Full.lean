import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Pi

/-!
# A counterexample to Lee's Conjecture 6.6 (arXiv:2610.23785v2)

LeeTransfer.lee is the source implication. LeeSolution.disproof refutes it.
LeeChecks.witness uses distinct rational powers on the two half intervals.
LeeSolution.band_hlawka proves a stronger assertion for the full closed band.

The five namespaces before LeeSolution contain the parent finite lemmas,
the measurable transfer, the tilted-ray Fourier estimate, logarithmic scalar
inversion and finite-measure argument. Each part is scoped separately.
All imports are from Mathlib. All public declarations are reported in order.
-/

section
open MeasureTheory
open scoped Real
namespace LeeChecks

/-- The scalar Hornich–Hlawka inequality, with no sign assumptions. -/
theorem scalarHH (a b c : ℝ) :
    |a + b| + |b + c| + |c + a| ≤ |a| + |b| + |c| + |a + b + c| := by
  have ha := le_abs_self a
  have hb := le_abs_self b
  have hc := le_abs_self c
  have hd := le_abs_self (a + b + c)
  have na := neg_le_abs a
  have nb := neg_le_abs b
  have nc := neg_le_abs c
  have nd := neg_le_abs (a + b + c)
  rcases le_total 0 (a + b) with x | x <;>
    rcases le_total 0 (b + c) with y | y <;>
    rcases le_total 0 (c + a) with z | z <;>
    first | rw [abs_of_nonneg x] | rw [abs_of_nonpos x]
  all_goals first | rw [abs_of_nonneg y] | rw [abs_of_nonpos y]
  all_goals first | rw [abs_of_nonneg z] | rw [abs_of_nonpos z]
  all_goals linarith

/-- One common positive measure suffices. The coordinates need only be integrable. -/
theorem integralHH {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g h : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ) :
    (∫ t, |f t + g t| ∂μ) + (∫ t, |g t + h t| ∂μ) + (∫ t, |h t + f t| ∂μ) ≤
    (∫ t, |f t| ∂μ) + (∫ t, |g t| ∂μ) + (∫ t, |h t| ∂μ) +
      (∫ t, |f t + g t + h t| ∂μ) := by
  have hfg := (hf.add hg).abs
  have hgh := (hg.add hh).abs
  have hhf := (hh.add hf).abs
  have htot := ((hf.add hg).add hh).abs
  have hp := hf.abs.add hg.abs
  have hmain := integral_mono ((hfg.add hgh).add hhf) ((hp.add hh.abs).add htot)
    (fun t => scalarHH (f t) (g t) (h t))
  rw [integral_add' (hfg.add hgh) hhf, integral_add' hfg hgh,
      integral_add' (hp.add hh.abs) htot, integral_add' hp hh.abs,
      integral_add' hf.abs hg.abs] at hmain
  exact hmain

/-- A normalized column lies in the sum-one hyperplane. Its use saves one atom. -/
theorem sevenColumns {S : Set (Fin 7 → ℝ)} {x : Fin 7 → ℝ}
    (hn : ∀ y ∈ S, ∑ i, y i = 1) (hx : x ∈ convexHull ℝ S) :
    ∃ (ι : Type) (_ : Fintype ι) (v : ι → Fin 7 → ℝ) (w : ι → ℝ),
      Fintype.card ι ≤ 7 ∧ Set.range v ⊆ S ∧ (∀ i, 0 < w i) ∧
      ∑ i, w i = 1 ∧ ∑ i, w i • v i = x := by
  obtain ⟨ι, inst, v, w, hS, ha, hw, hsum, eq⟩ := eq_pos_convex_span_of_mem_convexHull hx
  have hind : LinearIndependent ℝ v := by
    apply linearIndependent_iff'.mpr
    intro s a ha0
    have hmass : ∑ i ∈ s, a i = 0 := by
      have h := congrArg (fun u : Fin 7 → ℝ => ∑ j, u j) ha0
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Finset.sum_const_zero] at h
      rw [Finset.sum_comm] at h
      simpa only [← Finset.mul_sum, fun i => hn (v i) (hS ⟨i, rfl⟩), mul_one] using h
    exact ha.eq_zero_of_sum_eq_zero hmass ha0
  refine ⟨ι, inst, v, w, ?_, hS, hw, hsum, eq⟩
  simpa only [Module.finrank_pi, Fintype.card_fin] using hind.fintype_card_le_finrank

/-- An exact barycentre formula for a probability measure on normalized columns. -/
theorem sevenMoments {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : Set (Fin 7 → ℝ)} (hS : IsCompact S) (hn : ∀ y ∈ S, ∑ i, y i = 1)
    (f : Ω → Fin 7 → ℝ) (hm : ∀ᵐ t ∂μ, f t ∈ S) (hi : Integrable f μ) :
    ∃ (ι : Type) (_ : Fintype ι) (v : ι → Fin 7 → ℝ) (w : ι → ℝ),
      Fintype.card ι ≤ 7 ∧ Set.range v ⊆ S ∧ (∀ i, 0 < w i) ∧
      ∑ i, w i = 1 ∧ ∑ i, w i • v i = ∫ t, f t ∂μ := by
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let C (k : Fin 8) := Set.range (fun a : (stdSimplex ℝ (Fin k.val)) × (Fin k.val → S) =>
    ∑ i, a.1.val i • (a.2 i).val)
  have hc (k : Fin 8) : IsCompact (C k) := by
    apply isCompact_range
    apply continuous_finsetSum _ (fun i _ => ?_)
    exact (((continuous_apply i).comp continuous_subtype_val).comp continuous_fst).smul
      (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd))
  have he : convexHull ℝ S = ⋃ k, C k := by
    ext x
    constructor
    · intro hx
      obtain ⟨ι, inst, v, w, hcard, hv, hw, hsum, hvec⟩ := sevenColumns hn hx
      let k : Fin 8 := ⟨Fintype.card ι, Nat.lt_succ_of_le hcard⟩
      let e : Fin k.val ≃ ι := (Fintype.equivFin ι).symm
      have hew : ∑ i, w (e i) = 1 := (e.sum_comp w).trans hsum
      refine Set.mem_iUnion.mpr ⟨k, ⟨⟨fun i => w (e i), fun i => (hw (e i)).le,
        hew⟩, fun i => ⟨v (e i), hv ⟨e i, rfl⟩⟩⟩, ?_⟩
      exact (e.sum_comp (fun j => w j • v j)).trans hvec
    · intro hx
      obtain ⟨k, a, rfl⟩ := Set.mem_iUnion.mp hx
      exact (convex_convexHull ℝ S).sum_mem (fun i _ => a.1.property.1 i)
        a.1.property.2 (fun i _ => subset_convexHull ℝ S (a.2 i).property)
  have hcl : IsClosed (convexHull ℝ S) := he.symm ▸ (isCompact_iUnion hc).isClosed
  exact sevenColumns hn ((convex_convexHull ℝ S).integral_mem hcl
    (hm.mono fun _ ht => subset_convexHull ℝ S ht) hi)

/-- The same change of scale works for each observation and each modular level. -/
theorem absorbWeight (u b w p : ℝ) (hw : 0 ≤ w) (hp : 0 < p) :
    |(w ^ p⁻¹ * u) / b| ^ p = w * |u / b| ^ p := by
  have hw' := Real.rpow_nonneg hw p⁻¹
  rw [mul_div_assoc, abs_mul, abs_of_nonneg hw', Real.mul_rpow hw' (abs_nonneg _),
      Real.rpow_inv_rpow hw hp.ne']

/-- Strict decrease makes a unit-level calibration exact for the Luxemburg infimum. -/
theorem gaugeLevel (A : ℝ → ℝ) (b : ℝ) (hb : 0 < b)
    (hm : StrictAntiOn A (Set.Ioi 0)) (h : A b = 1) :
    sInf {r : ℝ | 0 < r ∧ A r ≤ 1} = b := by
  have hmin : IsLeast {r : ℝ | 0 < r ∧ A r ≤ 1} b := by
    refine ⟨⟨hb, h.le⟩, ?_⟩
    intro r hr
    by_contra! hlt
    exact (hm hr.1 hb hlt).not_ge (hr.2.trans_eq h.symm)
  exact hmin.csInf_eq

/-- Finite Luxemburg gauge with its literal infimum. -/
noncomputable def finiteGauge {ι : Type} [Fintype ι] (p x : ι → ℝ) : ℝ :=
  sInf {b : ℝ | 0 < b ∧ ∑ j, |x j / b| ^ p j ≤ 1}

theorem zeroGauge {ι : Type} [Fintype ι] {p x : ι → ℝ}
    (hp : ∀ j, 0 < p j) (hx : ∀ j, x j = 0) : finiteGauge p x = 0 := by
  have he : {b : ℝ | 0 < b ∧ ∑ j, |x j / b| ^ p j ≤ 1} = Set.Ioi 0 := by
    ext b
    simp only [hx, zero_div, abs_zero, Set.mem_ofPred_eq, Set.mem_Ioi]
    simp [fun j => Real.zero_rpow (hp j).ne']
  rw [finiteGauge, he, csInf_Ioi]

theorem calibratedGauge {ι : Type} [Fintype ι] {p x : ι → ℝ} {b : ℝ}
    (hp : ∀ j, 0 < p j) (hb : 0 < b)
    (h : ∑ j, |x j / b| ^ p j = 1) : finiteGauge p x = b := by
  have hne : ∃ j, x j ≠ 0 := by
    by_contra! hzero
    simp [hzero, fun j => Real.zero_rpow (hp j).ne'] at h
  obtain ⟨j, hj⟩ := hne
  apply gaugeLevel (fun t => ∑ i, |x i / t| ^ p i) b hb _ h
  intro t ht u hu htu
  change 0 < t at ht
  change 0 < u at hu
  refine Finset.sum_lt_sum (fun i _ => ?_) ⟨j, Finset.mem_univ _, ?_⟩
  · rw [abs_div, abs_div, abs_of_pos ht, abs_of_pos hu]
    exact Real.rpow_le_rpow (div_nonneg (abs_nonneg _) hu.le)
      (div_le_div_of_nonneg_left (abs_nonneg _) ht htu.le) (hp i).le
  · rw [abs_div, abs_div, abs_of_pos ht, abs_of_pos hu]
    exact Real.rpow_lt_rpow (div_nonneg (abs_nonneg _) hu.le)
      (div_lt_div_of_pos_left (abs_pos.mpr hj) ht htu) (hp j)

/-- Reconstruct all seven infima from a normalized observation distribution.
    The representation of each column is required only on positive rows.
    Vanishing linear forms are carried along as equations. -/
theorem reconstruct {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (L : Fin 7 → (Fin 3 → ℝ) →ₗ[ℝ] ℝ) (b : Fin 7 → ℝ) (hb : ∀ i, 0 ≤ b i)
    (k : ℝ) (hk : 0 < k) {S : Set (Fin 7 → ℝ)} (hS : IsCompact S)
    (hn : ∀ y ∈ S, ∑ i, y i = 1)
    (hr : ∀ y ∈ S, ∃ (p : ℝ) (u : Fin 3 → ℝ),
      p ∈ Set.Icc (1 + 1 / 10^8 : ℝ) (1 + 1 / 10^8 + 1 / 10^18) ∧
      ∀ i, (b i = 0 → L i u = 0) ∧ (0 < b i → |L i u / b i| ^ p = y i))
    (f : Ω → Fin 7 → ℝ) (hm : ∀ᵐ t ∂μ, f t ∈ S) (hi : Integrable f μ)
    (he : ∀ i, 0 < b i → k * (∫ t, f t ∂μ) i = 1) :
    ∃ (ι : Type) (_ : Fintype ι) (p : ι → ℝ) (u : ι → Fin 3 → ℝ),
      Fintype.card ι ≤ 7 ∧
      (∀ j, p j ∈ Set.Icc (1 + 1 / 10^8 : ℝ) (1 + 1 / 10^8 + 1 / 10^18)) ∧
      ∀ i, finiteGauge p (fun j => L i (u j)) = b i := by
  obtain ⟨ι, inst, v, w, hcard, hv, hw, _, hvec⟩ := sevenMoments hS hn f hm hi
  choose p u hu using fun j => hr (v j) (hv ⟨j, rfl⟩)
  have hp : ∀ j, 0 < p j := by
    intro j
    linarith [(hu j).1.1]
  refine ⟨ι, inst, p, fun j => (k * w j) ^ (p j)⁻¹ • u j, hcard, fun j => (hu j).1, ?_⟩
  intro i
  rcases (hb i).eq_or_lt with hi0 | hip
  · rw [← hi0]
    apply zeroGauge hp
    intro j
    rw [map_smul, (hu j).2 i |>.1 hi0.symm, smul_zero]
  · apply calibratedGauge hp hip
    have hc := he i hip
    rw [← hvec, Finset.sum_apply, Finset.mul_sum] at hc
    refine Eq.trans (Finset.sum_congr rfl (fun j _ => ?_)) hc
    rw [map_smul, smul_eq_mul, absorbWeight _ _ _ _ (mul_pos hk (hw j)).le (hp j),
      (hu j).2 i |>.2 hip, Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- Exact two-level exponent used in the note, extended to the real line. -/
noncomputable def witness (t : ℝ) : ℝ :=
  if t < 1 / 2 then 1 + 1 / 10^8 else 1 + 1 / 10^8 + 1 / 10^18

theorem witnessProperties :
    Measurable witness ∧
    (∀ t, witness t ∈ Set.Icc (1 + 1 / 10^8 : ℝ) (1 + 1 / 10^8 + 1 / 10^18)) ∧
    (∀ t, 1 ≤ witness t ∧ witness t ≤ 2) ∧
    ¬ ∃ c : ℝ, ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1), witness t = c := by
  refine ⟨Measurable.ite measurableSet_Iio measurable_const measurable_const, ?_, ?_, ?_⟩
  · intro t
    unfold witness
    split <;> constructor <;> norm_num
  · intro t
    unfold witness
    split <;> constructor <;> norm_num
  · rintro ⟨c, hc⟩
    have hleft : Set.Ioo (0 : ℝ) (1/2) ⊆ Set.Ioo 0 1 :=
      fun _ hx => ⟨hx.1, hx.2.trans (by norm_num)⟩
    have hright : Set.Ioo (1/2 : ℝ) 1 ⊆ Set.Ioo 0 1 :=
      fun _ hx => ⟨lt_trans (by norm_num) hx.1, hx.2⟩
    have hl : volume (Set.Ioo (0 : ℝ) (1/2)) ≠ 0 := by
      rw [Real.volume_Ioo, Ne, ENNReal.ofReal_eq_zero]
      norm_num
    have hr : volume (Set.Ioo (1/2 : ℝ) 1) ≠ 0 := by
      rw [Real.volume_Ioo, Ne, ENNReal.ofReal_eq_zero]
      norm_num
    obtain ⟨l, hlt, eql⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hl
      (ae_mono (Measure.restrict_mono_set volume hleft) hc)
    obtain ⟨r, hrt, eqr⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hr
      (ae_mono (Measure.restrict_mono_set volume hright) hc)
    rw [witness, if_pos hlt.2] at eql
    rw [witness, if_neg (not_lt.mpr hrt.1.le)] at eqr
    linarith

/-- The power spread on the closed band is small enough even at the cut. -/
theorem spread (p : ℝ) (hlo : 1 + 1 / 10^8 ≤ p)
    (hhi : p ≤ 1 + 1 / 10^8 + 1 / 10^18) :
    π * |1 - (1 / (1 + 1 / 10^8)) * p| < 4 / 10^18 := by
  have hd : 1 - (1 / (1 + 1 / 10^8)) * p ≤ 0 := by linarith
  have h : |1 - (1 / (1 + 1 / 10^8)) * p| ≤ 1 / 10^18 := by
    rw [abs_of_nonpos hd]
    linarith
  calc
    _ ≤ π * (1 / 10^18) := mul_le_mul_of_nonneg_left h Real.pi_pos.le
    _ < 4 / 10^18 := by linarith [Real.pi_lt_four]

/-- A relative error of at most 7 parts in 10^12 bounds the angle uniformly in the scale. -/
theorem sector {z : ℂ} {r : ℝ} (hr : 0 < r)
    (hz : ‖z - (r : ℂ)‖ ≤ (7 / 10^12 : ℝ) * r) :
    0 < z.re ∧ |z.arg| ≤ 2 / 10^11 := by
  have hx := (Complex.abs_re_le_norm (z - r)).trans hz
  have hy := (Complex.abs_im_le_norm (z - r)).trans hz
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero] at hx hy
  have hre : 99 / 100 * r ≤ z.re := by linarith [(abs_le.mp hx).1]
  have pos : 0 < z.re := by linarith
  have hn := hre.trans (Complex.re_le_norm z)
  have hnpos : 0 < ‖z‖ := pos.trans_le (Complex.re_le_norm z)
  have hs : |Real.sin z.arg| ≤ 1 / 10^11 := by
    rw [Complex.sin_arg, abs_div, abs_of_pos hnpos]
    apply (div_le_iff₀ hnpos).mpr
    linarith
  have hpi : (1 : ℝ) / 2 ≤ 2 / π := by
    rw [le_div_iff₀ Real.pi_pos]
    linarith [Real.pi_lt_four]
  have ha := Real.mul_abs_le_abs_sin (Complex.abs_arg_le_pi_div_two_iff.mpr pos.le)
  exact ⟨pos, by linarith [mul_le_mul_of_nonneg_right hpi (abs_nonneg z.arg)]⟩

/-- The sign at the upper bank, with the reference exponent fixed exactly. -/
theorem upperBank {ι : Type} [Fintype ι] (hc : Fintype.card ι ≤ 7) (z : ι → ℂ)
    (ha : ∀ i, |(z i).arg| ≤ 2 / 10^11) :
    0 ≤ -(Complex.exp (((-(π * (1 - 1 / (1 + 1 / 10^8))) : ℝ) : ℂ) * Complex.I) *
      ∏ i, z i).im := by
  let θ : ℝ := π * (1 - 1 / (1 + 1 / 10^8))
  let φ : ℝ := ∑ i, (z i).arg
  have hcard : (Fintype.card ι : ℝ) ≤ 7 := by exact_mod_cast hc
  have hp : |φ| ≤ 14 / 10^11 := by
    calc
      |φ| ≤ ∑ i, |(z i).arg| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : ι, (2 / 10^11 : ℝ) := Finset.sum_le_sum (fun i _ => ha i)
      _ = (Fintype.card ι : ℝ) * (2 / 10^11) := by simp
      _ ≤ 14 / 10^11 := by linarith
  have hsin : Real.sin (-θ + φ) ≤ 0 := by
    have hb := abs_le.mp hp
    unfold θ
    apply Real.sin_nonpos_of_nonpos_of_neg_pi_le <;> linarith [Real.pi_gt_three]
  have hprod : (∏ i, z i) = ((∏ i, ‖z i‖ : ℝ) : ℂ) *
      Complex.exp ((φ : ℂ) * Complex.I) := by
    unfold φ
    rw [Complex.ofReal_prod, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum,
        ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun i _ => (Complex.norm_mul_exp_arg_mul_I (z i)).symm)
  have hrot : Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) * (∏ i, z i) =
      ((∏ i, ‖z i‖ : ℝ) : ℂ) * Complex.exp (((-θ + φ : ℝ) : ℂ) * Complex.I) := by
    rw [hprod, Complex.ofReal_add, add_mul, Complex.exp_add, mul_left_comm]
  change 0 ≤ -(Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) * (∏ i, z i)).im
  rw [hrot, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, Complex.exp_ofReal_mul_I_im]
  exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
    (Finset.prod_nonneg (fun i _ => norm_nonneg (z i))) hsin)

/-- Combine the two frequency comparisons directly into positivity of the
    signed imaginary part. The positive auxiliary scale includes any dilation. -/
theorem weightFromComparisons {ι : Type} [Fintype ι] (hc : Fintype.card ι ≤ 7)
    (z : ι → ℂ)
    (h : ∀ i, ∃ R B : ℝ, 0 < B ∧
      ((1 / 65537 - 14 / 10^8) * B ≤ R ∧ ‖z i - (R : ℂ)‖ ≤ 17 * (4 / 10^18) * B ∨
       (1 / 6 - 18 / 256) * B ≤ R ∧ ‖z i - (R : ℂ)‖ ≤ 11 * (4 / 10^18) * B)) :
    0 ≤ -(Complex.exp (((-(π * (1 - 1 / (1 + 1 / 10^8))) : ℝ) : ℂ) * Complex.I) *
      ∏ i, z i).im := by
  apply upperBank hc
  intro i
  obtain ⟨R, B, hB, hcomp⟩ := h i
  have hR : 0 < R := by rcases hcomp with a | a <;> linarith [a.1]
  have hrel : ‖z i - (R : ℂ)‖ ≤ (7 / 10^12 : ℝ) * R := by
    rcases hcomp with a | a <;> linarith [a.1, a.2]
  exact (sector hR hrel).2

/-- Reconstruct all seven infima from a normalized observation distribution.
    The representation of each column is required only on positive rows.
    Vanishing linear forms are carried along as equations. -/
theorem reconstructOn {K : Set ℝ} (hpos : ∀ r ∈ K, 0 < r)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (L : Fin 7 → (Fin 3 → ℝ) →ₗ[ℝ] ℝ) (b : Fin 7 → ℝ) (hb : ∀ i, 0 ≤ b i)
    (k : ℝ) (hk : 0 < k) {S : Set (Fin 7 → ℝ)} (hS : IsCompact S)
    (hn : ∀ y ∈ S, ∑ i, y i = 1)
    (hr : ∀ y ∈ S, ∃ (p : ℝ) (u : Fin 3 → ℝ),
      p ∈ K ∧
      ∀ i, (b i = 0 → L i u = 0) ∧ (0 < b i → |L i u / b i| ^ p = y i))
    (f : Ω → Fin 7 → ℝ) (hm : ∀ᵐ t ∂μ, f t ∈ S) (hi : Integrable f μ)
    (he : ∀ i, 0 < b i → k * (∫ t, f t ∂μ) i = 1) :
    ∃ (ι : Type) (_ : Fintype ι) (p : ι → ℝ) (u : ι → Fin 3 → ℝ),
      Fintype.card ι ≤ 7 ∧
      (∀ j, p j ∈ K) ∧
      ∀ i, finiteGauge p (fun j => L i (u j)) = b i := by
  obtain ⟨ι, inst, v, w, hcard, hv, hw, _, hvec⟩ := sevenMoments hS hn f hm hi
  choose p u hu using fun j => hr (v j) (hv ⟨j, rfl⟩)
  have hp : ∀ j, 0 < p j := by
    intro j
    exact hpos (p j) (hu j).1
  refine ⟨ι, inst, p, fun j => (k * w j) ^ (p j)⁻¹ • u j, hcard, fun j => (hu j).1, ?_⟩
  intro i
  rcases (hb i).eq_or_lt with hi0 | hip
  · rw [← hi0]
    apply zeroGauge hp
    intro j
    rw [map_smul, (hu j).2 i |>.1 hi0.symm, smul_zero]
  · apply calibratedGauge hp hip
    have hc := he i hip
    rw [← hvec, Finset.sum_apply, Finset.mul_sum] at hc
    refine Eq.trans (Finset.sum_congr rfl (fun j _ => ?_)) hc
    rw [map_smul, smul_eq_mul, absorbWeight _ _ _ _ (mul_pos hk (hw j)).le (hp j),
      (hu j).2 i |>.2 hip, Pi.smul_apply, smul_eq_mul, mul_assoc]

end LeeChecks
end

section
/-!
Measurable transfer. All measure-space statements use actual
nonnegative lower integrals, including before integrability is known.
-/
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace LeeTransfer
open LeeChecks

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p x y : Ω → ℝ}

private def row (p x : Ω → ℝ) (a : ℝ) (t : Ω) := |x t / a| ^ p t

/-- The extended-valued modular evaluated at scale a. -/
def modular (μ : Measure Ω) (p x : Ω → ℝ) (a : ℝ) : ℝ≥0∞ :=
  ∫⁻ t, ENNReal.ofReal (|x t / a| ^ p t) ∂μ

/-- Almost everywhere measurable, with finite modular at some positive scale. -/
def Member (μ : Measure Ω) (p x : Ω → ℝ) : Prop :=
  AEMeasurable x μ ∧ ∃ a : ℝ, 0 < a ∧ modular μ p x a < ∞

/-- Lee's literal Luxemburg infimum. -/
def lux (μ : Measure Ω) (p x : Ω → ℝ) : ℝ :=
  sInf {a : ℝ | 0 < a ∧ modular μ p x a ≤ 1}

omit [MeasurableSpace Ω] in
private theorem row_nn (p x : Ω → ℝ) (a : ℝ) : 0 ≤ row p x a :=
  fun _ => Real.rpow_nonneg (abs_nonneg _) _

private theorem row_meas (hm : AEMeasurable p μ) (hx : AEMeasurable x μ) (a : ℝ) :
    AEStronglyMeasurable (row p x a) μ := by
  unfold row
  simpa only [Real.norm_eq_abs] using
    (((hx.div_const a).norm.pow hm).aestronglyMeasurable)

private theorem mem_at (hm : AEMeasurable p μ) (hx : AEMeasurable x μ) (a : ℝ) :
    modular μ p x a < ∞ ↔ Integrable (row p x a) μ := by
  change (∫⁻ t, ENNReal.ofReal (row p x a t) ∂μ) < ∞ ↔ _
  rw [← hasFiniteIntegral_iff_ofReal (Eventually.of_forall (row_nn p x a))]
  exact ⟨fun h => ⟨row_meas hm hx a, h⟩, fun h => h.2⟩

/-- The infimum and membership are independent of null-set representatives. -/
theorem ae_congr {q : Ω → ℝ} (hp : p =ᵐ[μ] q) (hx : x =ᵐ[μ] y) :
    (Member μ p x ↔ Member μ q y) ∧ lux μ p x = lux μ q y := by
  have hmod : modular μ p x = modular μ q y := by
    funext a
    apply lintegral_congr_ae
    filter_upwards [hp, hx] with t ht h
    rw [ht, h]
  simp only [Member, lux, hmod, aemeasurable_congr hx, iff_self, and_self]

private theorem scale_row (x a b r : ℝ) (ha : 0 < a) :
    |x / b| ^ r = |a / b| ^ r * |x / a| ^ r := by
  rw [← Real.mul_rpow (abs_nonneg _) (abs_nonneg _), ← abs_mul,
    div_mul_div_cancel₀' ha.ne']

private theorem int_row (hm : AEMeasurable p μ) (hp : ∀ᵐ t ∂μ, 1 ≤ p t ∧ p t ≤ 2)
    (hx : Member μ p x) (b : ℝ) : Integrable (row p x b) μ := by
  obtain ⟨hx, a, ha, h⟩ := hx
  have hi := (mem_at hm hx a).mp h
  apply (hi.const_mul ((max 1 |a / b|) ^ (2 : ℝ))).mono_nonneg (row_meas hm hx b)
    (Eventually.of_forall (row_nn p x b))
  filter_upwards [hp] with t ht
  unfold row
  rw [scale_row _ _ _ _ ha]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (abs_nonneg _) _)
  exact (Real.rpow_le_rpow (abs_nonneg _) (le_max_right 1 _) (by linarith [ht.1])).trans
    (Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) ht.2)

private theorem add_bound (s t r : ℝ) (hr : 1 ≤ r ∧ r ≤ 2) :
    |s + t| ^ r ≤ 4 * (|s| ^ r + |t| ^ r) := by
  have hr0 : 0 ≤ r := by linarith [hr.1]
  have hmax : 0 ≤ max |s| |t| := (abs_nonneg _).trans (le_max_left _ _)
  have h : |s + t| ≤ 2 * max |s| |t| :=
    (abs_add_le s t).trans (by rw [two_mul]; exact add_le_add (le_max_left _ _) (le_max_right _ _))
  refine (Real.rpow_le_rpow (abs_nonneg _) h hr0).trans ?_
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hmax]
  refine mul_le_mul ?_ ?_ (Real.rpow_nonneg hmax _) (by norm_num)
  · exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hr.2).trans
      (by rw [Real.rpow_two]; norm_num)
  · rcases le_total |s| |t| with hst | hts
    · rw [max_eq_right hst]
      exact le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) _)
    · rw [max_eq_left hts]
      exact le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _)

/-- Closure under addition, also for representatives measurable only almost everywhere. -/
theorem member_add (hm : AEMeasurable p μ) (hp : ∀ᵐ t ∂μ, 1 ≤ p t ∧ p t ≤ 2)
    (hx : Member μ p x) (hy : Member μ p y) : Member μ p (x + y) := by
  have hxy : AEMeasurable (x + y) μ := hx.1.add hy.1
  refine ⟨hxy, 1, one_pos, (mem_at hm hxy 1).mpr ?_⟩
  apply (((int_row hm hp hx 1).add (int_row hm hp hy 1)).const_mul 4).mono_nonneg
    (row_meas hm hxy 1) (Eventually.of_forall (row_nn p (x + y) 1))
  filter_upwards [hp] with t ht
  simpa only [row, Pi.add_apply, div_one] using add_bound (x t) (y t) (p t) ht

private def energy (μ : Measure Ω) (p x : Ω → ℝ) (a : ℝ) :=
  ∫ t, row p x a t ∂μ

private theorem energy_test (hm : AEMeasurable p μ) (hp : ∀ᵐ t ∂μ, 1 ≤ p t ∧ p t ≤ 2)
    (hx : Member μ p x) (a : ℝ) :
    modular μ p x a ≤ 1 ↔ energy μ p x a ≤ 1 := by
  have h := ofReal_integral_eq_lintegral_ofReal (int_row hm hp hx a)
    (Eventually.of_forall (row_nn p x a))
  change (∫⁻ t, ENNReal.ofReal (row p x a t) ∂μ) ≤ 1 ↔ _
  rw [← h, ENNReal.ofReal_le_one]
  rfl

/-- The monotonicity needed here is that of a times the modular at a. -/
private theorem scale_mono (hm : AEMeasurable p μ) (hp : ∀ᵐ t ∂μ, 1 ≤ p t ∧ p t ≤ 2)
    (hx : Member μ p x) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    b * energy μ p x b ≤ a * energy μ p x a := by
  have hb := ha.trans_le hab
  unfold energy
  rw [← integral_const_mul, ← integral_const_mul]
  apply integral_mono_ae ((int_row hm hp hx b).const_mul b) ((int_row hm hp hx a).const_mul a)
  filter_upwards [hp] with t ht
  unfold row
  rw [scale_row _ _ _ _ ha, abs_of_pos (div_pos ha hb), ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (abs_nonneg _) _)
  exact (mul_le_mul_of_nonneg_left
    (Real.rpow_le_self_of_le_one (div_pos ha hb).le ((div_le_one hb).mpr hab) ht.1)
    hb.le).trans_eq (mul_div_cancel₀ a hb.ne')

private theorem energy_cont (hm : AEMeasurable p μ) (hp : ∀ᵐ t ∂μ, 1 ≤ p t ∧ p t ≤ 2)
    (hx : Member μ p x) {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (energy μ p x) (Set.Icc a b) := by
  refine continuousOn_of_dominated (F := row p x) (fun s _ => row_meas hm hx.1 s)
    ?_ (int_row hm hp hx a) ?_
  · intro s hs
    filter_upwards [hp] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (row_nn p x s t)]
    unfold row
    rw [abs_div, abs_div, abs_of_pos ha, abs_of_pos (ha.trans_le hs.1)]
    exact Real.rpow_le_rpow (div_nonneg (abs_nonneg _) (ha.le.trans hs.1))
      (div_le_div_of_nonneg_left (abs_nonneg _) ha hs.1) (by linarith [ht.1])
  · filter_upwards [hp] with t ht
    have hc : ContinuousOn (fun s : ℝ => x t / s) (Set.Icc a b) :=
      continuousOn_const.div continuousOn_id (fun s hs => (ha.trans_le hs.1).ne')
    exact hc.abs.rpow continuousOn_const (fun _ _ => Or.inr (by linarith [ht.1]))

/-- Every member has a nonnegative gauge. A zero gauge forces an a.e. zero
representative, and a positive gauge is an exact unit level. -/
theorem calibration (hm : AEMeasurable p μ) (hp : ∀ᵐ t ∂μ, 1 ≤ p t ∧ p t ≤ 2)
    (hx : Member μ p x) :
    0 ≤ lux μ p x ∧ (lux μ p x = 0 → x =ᵐ[μ] 0) ∧
    (0 < lux μ p x → (∫ t, |x t / lux μ p x| ^ p t ∂μ) = 1) := by
  let A := energy μ p x
  have hE : lux μ p x = sInf {a : ℝ | 0 < a ∧ A a ≤ 1} := by
    simp only [lux, A, energy_test hm hp hx]
  have hn : 0 ≤ A 1 := integral_nonneg (row_nn p x 1)
  rcases hn.eq_or_lt with hz | hpos
  · have hrow : row p x 1 =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (row_nn p x 1) (int_row hm hp hx 1)).mp hz.symm
    have hz' : x =ᵐ[μ] 0 := by
      filter_upwards [hrow] with t ht
      exact abs_eq_zero.mp (by simpa only [div_one] using
        ((Real.rpow_eq_zero_iff_of_nonneg (abs_nonneg (x t / 1))).mp ht).1)
    have hAz (a : ℝ) : A a = 0 := by
      refine (integral_eq_zero_iff_of_nonneg (row_nn p x a) (int_row hm hp hx a)).mpr ?_
      filter_upwards [hz', hp] with t ht hpt
      simp only [row, ht, Pi.zero_apply, zero_div, abs_zero, Real.zero_rpow (by linarith [hpt.1] : p t ≠ 0)]
    have h0 : lux μ p x = 0 := by
      rw [hE, show {a : ℝ | 0 < a ∧ A a ≤ 1} = Set.Ioi 0 by ext a; simp [hAz], csInf_Ioi]
    rw [h0]
    exact ⟨le_rfl, fun _ => hz', fun h => (lt_irrefl _ h).elim⟩
  · let a := min 1 (A 1)
    let b := max 1 (A 1)
    have ha : 0 < a := lt_min one_pos hpos
    have ha1 : a ≤ 1 := min_le_left _ _
    have hb1 : 1 ≤ b := le_max_left _ _
    have hb := one_pos.trans_le hb1
    have hleft : 1 ≤ A a := by
      apply le_of_mul_le_mul_left _ ha
      calc
        a * 1 = a := mul_one _
        _ ≤ A 1 := min_le_right _ _
        _ = 1 * A 1 := (one_mul _).symm
        _ ≤ a * A a := scale_mono hm hp hx ha ha1
    have hright : A b ≤ 1 := by
      apply le_of_mul_le_mul_left _ hb
      calc
        b * A b ≤ 1 * A 1 := scale_mono hm hp hx one_pos hb1
        _ = A 1 := one_mul _
        _ ≤ b := le_max_right _ _
        _ = b * 1 := (mul_one _).symm
    obtain ⟨c, hc, hc1⟩ := intermediate_value_Icc' (ha1.trans hb1)
      (energy_cont hm hp hx ha) (show (1 : ℝ) ∈ Set.Icc (A b) (A a) from ⟨hright, hleft⟩)
    have hc0 := ha.trans_le hc.1
    have hcmin : IsLeast {a : ℝ | 0 < a ∧ A a ≤ 1} c := by
      refine ⟨⟨hc0, hc1.le⟩, ?_⟩
      intro d hd
      by_contra! hdc
      have h : c * A c ≤ d * A d := scale_mono hm hp hx hd.1 hdc.le
      change A c = 1 at hc1
      rw [hc1, mul_one] at h
      exact hdc.not_ge (h.trans (mul_le_of_le_one_right hd.1.le hd.2))
    have hlux := hE.trans hcmin.csInf_eq
    rw [hlux]
    exact ⟨hc0.le, fun h => (hc0.ne' h).elim, fun _ => hc1⟩

/-- The closed interval of powers in the proposed disproof. -/
def band : Set ℝ := Set.Icc (1 + 1 / 10^8 : ℝ) (1 + 1 / 10^8 + 1 / 10^18)

private theorem band_bounds {r : ℝ} (hr : r ∈ band) : 1 ≤ r ∧ r ≤ 2 := by
  unfold band at hr
  constructor <;> linarith [hr.1, hr.2]

variable {K : Set ℝ}

private theorem allowed_pos (hK : K ⊆ Set.Icc (1 : ℝ) 2) {r : ℝ} (hr : r ∈ K) : 0 < r :=
  one_pos.trans_le (hK hr).1

private abbrev V := Fin 3 → ℝ
private abbrev Y := Fin 7 → ℝ
private abbrev Forms := Fin 7 → V →ₗ[ℝ] ℝ

/- Instead of choosing a measurable unit direction, take the signed vector of
all seven forms, constrained to their linear image and the box [-b,b]. The
positive exponent makes the power map continuous at zero. For b i = 0 the box
itself enforces that the corresponding signed form vanishes. -/
private def coords (b : Y) (z : ↥K × Y) (i : Fin 7) :=
  |z.2 i / b i| ^ (z.1 : ℝ)

private def params (K : Set ℝ) (L : Forms) (b : Y) : Set (↥K × Y) :=
  (Set.univ ×ˢ (Set.Icc (-b) b ∩ (LinearMap.range (LinearMap.pi L) : Set Y))) ∩
    {z | ∑ i, coords b z i = 1}

private def columns (K : Set ℝ) (L : Forms) (b : Y) : Set Y := coords b '' params K L b

private theorem compact_columns (L : Forms) (b : Y) (hcpt : IsCompact K)
    (hK : K ⊆ Set.Icc (1 : ℝ) 2) : IsCompact (columns K L b) := by
  let _ : CompactSpace ↥K := isCompact_iff_compactSpace.mp hcpt
  have hc (i : Fin 7) : Continuous (fun z : ↥K × Y => coords b z i) := by
    have hw : Continuous (fun z : ↥K × Y => z.2 i) := (continuous_apply i).comp continuous_snd
    have hr : Continuous (fun z : ↥K × Y => (z.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    unfold coords
    exact (hw.div_const (b i)).abs.rpow hr (fun z => Or.inr (allowed_pos hK z.1.property))
  have hsum : Continuous (fun z : ↥K × Y => ∑ i, coords b z i) :=
    continuous_finsetSum _ (fun i _ => hc i)
  have hclosed := (LinearMap.range (LinearMap.pi L)).closed_of_finiteDimensional
  have hparams : IsCompact (params K L b) :=
    (isCompact_univ.prod (isCompact_Icc.inter_right hclosed)).inter_right
      (isClosed_eq hsum continuous_const)
  exact hparams.image (continuous_pi hc)

private theorem columns_sum {L : Forms} {b v : Y} (hv : v ∈ columns K L b) :
    ∑ i, v i = 1 := by
  obtain ⟨z, hz, rfl⟩ := hv
  exact hz.2

private theorem columns_rep {L : Forms} {b v : Y} (hv : v ∈ columns K L b) :
    ∃ (r : ℝ) (u : V), r ∈ K ∧
      ∀ i, (b i = 0 → L i u = 0) ∧ (0 < b i → |L i u / b i| ^ r = v i) := by
  obtain ⟨⟨r, w⟩, ⟨⟨_, hbox, u, hu⟩, _⟩, rfl⟩ := hv
  change LinearMap.pi L u = w at hu
  subst w
  refine ⟨r, u, r.property, fun i => ⟨fun h => ?_, fun _ => rfl⟩⟩
  have h₁ : -b i ≤ L i u := hbox.1 i
  have h₂ : L i u ≤ b i := hbox.2 i
  linarith

private theorem column_of_unit {L : Forms} {b : Y} {r : ℝ} {u : V}
    (hK : K ⊆ Set.Icc (1 : ℝ) 2) (hb : ∀ i, 0 ≤ b i) (hr : r ∈ K)
    (hz : ∀ i, b i = 0 → L i u = 0)
    (hs : ∑ i, |L i u / b i| ^ r = 1) :
    (fun i => |L i u / b i| ^ r) ∈ columns K L b := by
  have hbound (i : Fin 7) : |L i u| ≤ b i := by
    rcases (hb i).eq_or_lt with h0 | hpos
    · rw [hz i h0.symm, abs_zero, h0]
    have hle : |L i u / b i| ^ r ≤ 1 :=
      (Finset.single_le_sum (s := Finset.univ) (f := fun j => |L j u / b j| ^ r)
        (fun j _ => Real.rpow_nonneg (abs_nonneg _) _) (Finset.mem_univ i)).trans_eq hs
    rw [abs_div, abs_of_pos hpos] at hle
    by_contra! hlt
    exact hle.not_gt (Real.one_lt_rpow ((one_lt_div hpos).mpr hlt) (allowed_pos hK hr))
  refine ⟨(⟨r, hr⟩, LinearMap.pi L u), ⟨⟨Set.mem_univ _, ?_, ⟨u, rfl⟩⟩, hs⟩, rfl⟩
  exact ⟨fun i => (abs_le.mp (hbound i)).1, fun i => (abs_le.mp (hbound i)).2⟩

private theorem normalized_column {L : Forms} {b : Y} {r : ℝ} {u : V}
    (hK : K ⊆ Set.Icc (1 : ℝ) 2) (hb : ∀ i, 0 ≤ b i) (hr : r ∈ K) (hz : ∀ i, b i = 0 → L i u = 0)
    {m : ℝ} (hm : 0 < m) (hs : ∑ i, |L i u / b i| ^ r = m) :
    (fun i => |L i u / b i| ^ r / m) ∈ columns K L b := by
  let v := (m⁻¹ ^ r⁻¹) • u
  have hv (i : Fin 7) : |L i v / b i| ^ r = |L i u / b i| ^ r / m := by
    dsimp only [v]
    rw [map_smul, smul_eq_mul, absorbWeight _ _ _ _ (inv_nonneg.mpr hm.le) (allowed_pos hK hr),
      div_eq_mul_inv (|L i u / b i| ^ r), mul_comm]
  have hv0 (i : Fin 7) (hi : b i = 0) : L i v = 0 := by
    dsimp only [v]
    rw [map_smul, hz i hi, smul_zero]
  have hsum : ∑ i, |L i v / b i| ^ r = 1 := by
    simp only [hv, ← Finset.sum_div, hs, div_self hm.ne']
  simpa only [hv] using column_of_unit hK hb hr hv0 hsum

/- The actual density argument. The equality of weighted observations includes
points of zero total mass, where all seven nonnegative observations vanish. -/
private theorem normalize_measure (g : Fin 7 → Ω → ℝ)
    (hg : ∀ i, Integrable (g i) μ) (hn : ∀ i t, 0 ≤ g i t)
    (ha : ∃ i, 0 < ∫ t, g i t ∂μ) {S : Set Y}
    (hs : ∀ᵐ t ∂μ, 0 < ∑ i, g i t → (fun i => g i t / ∑ j, g j t) ∈ S) :
    ∃ (ν : Measure Ω) (k : ℝ) (f : Ω → Y), IsProbabilityMeasure ν ∧ 0 < k ∧
      (∀ᵐ t ∂ν, f t ∈ S) ∧ Integrable f ν ∧
      ∀ i, k * (∫ t, f t ∂ν) i = ∫ t, g i t ∂μ := by
  let M := fun t => ∑ i, g i t
  let k := ∫ t, M t ∂μ
  have hM : Integrable M μ := integrable_finsetSum _ (fun i _ => hg i)
  have hM0 (t : Ω) : 0 ≤ M t := Finset.sum_nonneg (fun j _ => hn j t)
  have hle (i : Fin 7) (t : Ω) : g i t ≤ M t :=
    Finset.single_le_sum (f := fun j => g j t) (fun j _ => hn j t) (Finset.mem_univ i)
  obtain ⟨a, ha⟩ := ha
  have hk : 0 < k := ha.trans_le (integral_mono (hg a) hM (hle a))
  let d := fun t => ENNReal.ofReal (M t / k)
  have hdk (t : Ω) : 0 ≤ M t / k := div_nonneg (hM0 t) hk.le
  have hd : AEMeasurable d μ := (hM.div_const k).aemeasurable.ennreal_ofReal
  have hfin : ∀ᵐ t ∂μ, d t < ∞ := Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)
  let ν := μ.withDensity d
  have hp : IsProbabilityMeasure ν := by
    constructor
    change μ.withDensity d Set.univ = 1
    rw [withDensity_apply d MeasurableSet.univ, Measure.restrict_univ]
    unfold d
    rw [← ofReal_integral_eq_lintegral_ofReal (hM.div_const k) (Eventually.of_forall hdk),
        integral_div, show (∫ t, M t ∂μ) = k from rfl, div_self hk.ne', ENNReal.ofReal_one]
  let f := fun t i => g i t / M t
  have hmem : ∀ᵐ t ∂ν, f t ∈ S := by
    apply (ae_withDensity_iff' hd).mpr
    filter_upwards [hs] with t ht
    intro hdt
    apply ht
    exact (hM0 t).lt_of_ne (fun he => hdt (by simp [d, ← he]))
  have hw (i : Fin 7) : (fun t => (d t).toReal • f t i) = fun t => g i t / k := by
    funext t
    dsimp only [d, f]
    rw [ENNReal.toReal_ofReal (hdk t), smul_eq_mul]
    rcases (hM0 t).eq_or_lt with he | hpos
    · have hzero : g i t = 0 := le_antisymm ((hle i t).trans_eq he.symm) (hn i t)
      simp [hzero]
    · exact div_mul_div_cancel₀' hpos.ne' _ _
  have hfi (i : Fin 7) : Integrable (fun t => f t i) ν := by
    apply (integrable_withDensity_iff_integrable_smul₀' hd hfin).mpr
    rw [hw]
    exact (hg i).div_const k
  refine ⟨ν, k, f, hp, hk, hmem, Integrable.of_eval hfi, ?_⟩
  intro i
  rw [eval_integral (f := f) hfi i]
  change k * (∫ t, f t i ∂μ.withDensity d) = _
  rw [integral_withDensity_eq_integral_toReal_smul₀ hd hfin, hw, integral_div,
    mul_div_cancel₀ _ hk.ne']

private theorem transfer_forms (L : Forms) (X : Ω → V)
    (hcpt : IsCompact K) (hK : K ⊆ Set.Icc (1 : ℝ) 2)
    (hm : AEMeasurable p μ) (hp : ∀ᵐ t ∂μ, p t ∈ K)
    (hx : ∀ i, Member μ p (fun t => L i (X t))) :
    ∃ (ι : Type) (_ : Fintype ι) (r : ι → ℝ) (U : ι → V),
      Fintype.card ι ≤ 7 ∧ (∀ j, r j ∈ K) ∧
      ∀ i, finiteGauge r (fun j => L i (U j)) = lux μ p (fun t => L i (X t)) := by
  let b : Y := fun i => lux μ p (fun t => L i (X t))
  have hr := hp.mono (fun _ ht => hK ht)
  have cal (i : Fin 7) := calibration hm hr (hx i)
  have hb (i : Fin 7) : 0 ≤ b i := (cal i).1
  by_cases hzero : ∀ i, b i = 0
  · let r : Fin 0 → ℝ := Fin.elim0
    refine ⟨Fin 0, inferInstance, r, fun _ => 0, by simp, fun j => Fin.elim0 j, ?_⟩
    intro i
    have hr0 : ∀ j, 0 < r j := fun j => Fin.elim0 j
    exact (zeroGauge hr0 (fun _ => map_zero (L i))).trans (hzero i).symm
  push Not at hzero
  obtain ⟨a, ha⟩ := hzero
  have ha0 : 0 < b a := lt_of_le_of_ne (hb a) (Ne.symm ha)
  let g := fun i => row p (fun t => L i (X t)) (b i)
  have hg (i : Fin 7) : Integrable (g i) μ := int_row hm hr (hx i) (b i)
  have hn (i : Fin 7) (t : Ω) : 0 ≤ g i t := row_nn _ _ _ _
  have hone (i : Fin 7) (hi : 0 < b i) : (∫ t, g i t ∂μ) = 1 := (cal i).2.2 hi
  have hactive : ∃ i, 0 < ∫ t, g i t ∂μ := ⟨a, by rw [hone a ha0]; exact one_pos⟩
  have hker : ∀ᵐ t ∂μ, ∀ i, b i = 0 → L i (X t) = 0 := by
    apply ae_all_iff.mpr
    intro i
    by_cases h : b i = 0
    · exact ((cal i).2.1 h).mono fun _ ht _ => ht
    · exact Eventually.of_forall fun _ he => (h he).elim
  have hs : ∀ᵐ t ∂μ, 0 < ∑ i, g i t →
      (fun i => g i t / ∑ j, g j t) ∈ columns K L b := by
    filter_upwards [hp, hker] with t ht hkt
    intro hmass
    exact normalized_column (L := L) (u := X t) hK hb ht hkt hmass rfl
  obtain ⟨ν, k, f, hν, hk, hf, hfi, he⟩ := normalize_measure g hg hn hactive hs
  let _ : IsProbabilityMeasure ν := hν
  exact reconstructOn (μ := ν) (fun _ => allowed_pos hK) L b hb k hk
    (compact_columns L b hcpt hK)
    (fun _ h => columns_sum h) (fun _ h => columns_rep h) f hf hfi
    (fun i hi => (he i).trans (hone i hi))

private def proj (i : Fin 3) : V →ₗ[ℝ] ℝ := LinearMap.proj i

private def forms : Forms :=
  ![proj 0, proj 1, proj 2, proj 0 + proj 1 + proj 2, proj 0 + proj 1,
    proj 1 + proj 2, proj 2 + proj 0]

/-- Exact simultaneous transfer for every measurable triple. The same powers
and same three vectors occur in all seven equalities, including zero forms. -/
theorem seven_norms_on {z : Ω → ℝ}
    (hcpt : IsCompact K) (hK : K ⊆ Set.Icc (1 : ℝ) 2)
    (hm : AEMeasurable p μ) (hp : ∀ᵐ t ∂μ, p t ∈ K)
    (hx : Member μ p x) (hy : Member μ p y) (hz : Member μ p z) :
    ∃ (ι : Type) (_ : Fintype ι) (r a b c : ι → ℝ),
      Fintype.card ι ≤ 7 ∧ (∀ j, r j ∈ K) ∧
      finiteGauge r a = lux μ p x ∧
      finiteGauge r b = lux μ p y ∧
      finiteGauge r c = lux μ p z ∧
      finiteGauge r (a + b + c) = lux μ p (x + y + z) ∧
      finiteGauge r (a + b) = lux μ p (x + y) ∧
      finiteGauge r (b + c) = lux μ p (y + z) ∧
      finiteGauge r (c + a) = lux μ p (z + x) := by
  let X : Ω → V := fun t => ![x t, y t, z t]
  have hr := hp.mono (fun _ ht => hK ht)
  have hxy := member_add hm hr hx hy
  have hX : ∀ i, Member μ p (fun t => forms i (X t)) := by
    intro i
    fin_cases i
    · exact hx
    · exact hy
    · exact hz
    · exact member_add hm hr hxy hz
    · exact hxy
    · exact member_add hm hr hy hz
    · exact member_add hm hr hz hx
  obtain ⟨ι, inst, r, U, hc, hr', he⟩ := transfer_forms forms X hcpt hK hm hp hX
  exact ⟨ι, inst, r, fun j => U j 0, fun j => U j 1, fun j => U j 2, hc, hr',
    he 0, he 1, he 2, he 3, he 4, he 5, he 6⟩

/-- Specialization to the full band of the analytic argument. -/
theorem seven_norms {z : Ω → ℝ}
    (hm : AEMeasurable p μ) (hp : ∀ᵐ t ∂μ, p t ∈ band)
    (hx : Member μ p x) (hy : Member μ p y) (hz : Member μ p z) :
    ∃ (ι : Type) (_ : Fintype ι) (r a b c : ι → ℝ),
      Fintype.card ι ≤ 7 ∧ (∀ j, r j ∈ band) ∧
      finiteGauge r a = lux μ p x ∧
      finiteGauge r b = lux μ p y ∧
      finiteGauge r c = lux μ p z ∧
      finiteGauge r (a + b + c) = lux μ p (x + y + z) ∧
      finiteGauge r (a + b) = lux μ p (x + y) ∧
      finiteGauge r (b + c) = lux μ p (y + z) ∧
      finiteGauge r (c + a) = lux μ p (z + x) :=
  seven_norms_on (show IsCompact band from isCompact_Icc) (fun _ => band_bounds) hm hp hx hy hz

/-- Lebesgue measure on the open unit interval, using representatives on ℝ. -/
def interval : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)

/-- The norm property in the original question. -/
def HH (p : ℝ → ℝ) : Prop :=
  ∀ x y z : ℝ → ℝ, Member interval p x → Member interval p y → Member interval p z →
    lux interval p (x + y) + lux interval p (y + z) + lux interval p (z + x) ≤
      lux interval p x + lux interval p y + lux interval p z + lux interval p (x + y + z)

/-- The original implication, with all hypotheses interpreted on (0,1). -/
def lee : Prop :=
  ∀ p : ℝ → ℝ, AEMeasurable p interval → (∀ᵐ t ∂interval, 1 ≤ p t ∧ p t ≤ 2) →
    HH p → ∃ c : ℝ, ∀ᵐ t ∂interval, p t = c

/-- The finite inequality used by the sampler. -/
def finiteHHOn (K : Set ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (r a b c : ι → ℝ), Fintype.card ι ≤ 7 →
    (∀ j, r j ∈ K) →
    finiteGauge r (a + b) + finiteGauge r (b + c) + finiteGauge r (c + a) ≤
      finiteGauge r a + finiteGauge r b + finiteGauge r c + finiteGauge r (a + b + c)

/-- There is no remaining measure-space premise in the reduction. -/
theorem band_of_finite : finiteHHOn band →
    ∀ p : ℝ → ℝ, AEMeasurable p interval → (∀ᵐ t ∂interval, p t ∈ band) → HH p := by
  intro h p hm hp x y z hx hy hz
  obtain ⟨ι, inst, r, a, b, c, hc, hr, e₁, e₂, e₃, e₄, e₅, e₆, e₇⟩ :=
    seven_norms hm hp hx hy hz
  have hfin := h ι r a b c hc hr
  rw [e₁, e₂, e₃, e₄, e₅, e₆, e₇] at hfin
  exact hfin

/-- The two powers actually attained by the counterexample. -/
def levels : Set ℝ := {1 + 1 / 10^8, 1 + 1 / 10^8 + 1 / 10^18}

private theorem levels_closed : IsCompact levels :=
  (Set.finite_singleton _).insert _ |>.isCompact

private theorem levels_bound : levels ⊆ Set.Icc (1 : ℝ) 2 := by
  intro r hr
  simp only [levels, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  rcases hr with rfl | rfl <;> constructor <;> norm_num

private theorem witness_values : ∀ᵐ t ∂interval, witness t ∈ levels := by
  refine Eventually.of_forall fun t => ?_
  unfold witness
  split <;> simp [levels]

/-- In particular, no intermediate exponent is needed for the original witness. -/
theorem witness_of_finite : finiteHHOn levels → HH witness := by
  intro h x y z hx hy hz
  obtain ⟨ι, inst, r, a, b, c, hc, hr, e₁, e₂, e₃, e₄, e₅, e₆, e₇⟩ :=
    seven_norms_on levels_closed levels_bound witnessProperties.1.aemeasurable
      witness_values hx hy hz
  have hfin := h ι r a b c hc hr
  rw [e₁, e₂, e₃, e₄, e₅, e₆, e₇] at hfin
  exact hfin

/-- Sufficiency of the finite inequality for the two exact levels. -/
theorem reduction : finiteHHOn levels → ¬ lee := by
  intro h conjecture
  obtain ⟨hm, _, hp, hn⟩ := witnessProperties
  exact hn (conjecture witness hm.aemeasurable (Eventually.of_forall hp) (witness_of_finite h))

/- Converse for the two-level witness. Place each of at most seven indices in
a distinct interval of length 1/16 in the half with its prescribed exponent. -/
private theorem cells {ι : Type} [Fintype ι] {r : ι → ℝ}
    (hc : Fintype.card ι ≤ 7) (hr : ∀ i, r i ∈ levels) :
    ∃ C : ι → Set ℝ, (∀ i, MeasurableSet (C i)) ∧
      (∀ i, interval.real (C i) = 1 / 16) ∧ (∀ i t, t ∈ C i → witness t = r i) ∧
      ∀ i j t, t ∈ C i → t ∈ C j → i = j := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ι ≤ Fintype.card (Fin 7) by simpa using hc)
  let start := fun i => ((e i).val : ℝ) + if r i = 1 + 1 / 10^8 then (0 : ℝ) else 8
  let C := fun i => Set.Ioo (start i / 16) ((start i + 1) / 16)
  have he (i : ι) : ((e i).val : ℝ) < 7 := by exact_mod_cast (e i).isLt
  have h0 (i : ι) : 0 ≤ ((e i).val : ℝ) := Nat.cast_nonneg _
  have hsub (i : ι) : C i ⊆ Set.Ioo 0 1 := by
    intro t ht
    change start i / 16 < t ∧ t < (start i + 1) / 16 at ht
    unfold start at ht
    split at ht <;> constructor <;> linarith [he i, h0 i]
  have hexp (i : ι) (t : ℝ) (ht : t ∈ C i) : witness t = r i := by
    change start i / 16 < t ∧ t < (start i + 1) / 16 at ht
    unfold start at ht
    have hi := hr i
    simp only [levels, Set.mem_insert_iff, Set.mem_singleton_iff] at hi
    rcases hi with hi | hi
    · rw [if_pos hi] at ht
      rw [witness, if_pos (by linarith [he i] : t < 1 / 2), hi]
    · rw [if_neg (by linarith : r i ≠ 1 + 1 / 10^8)] at ht
      rw [witness, if_neg (by linarith [h0 i] : ¬ t < 1 / 2), hi]
  refine ⟨C, fun _ => measurableSet_Ioo, ?_, hexp, ?_⟩
  · intro i
    unfold interval
    rw [measureReal_restrict_apply (show MeasurableSet (C i) from measurableSet_Ioo),
      Set.inter_eq_self_of_subset_left (hsub i)]
    unfold C
    rw [Real.volume_real_Ioo_of_le (by linarith)]
    linarith
  · intro i j t hi hj
    have hsame : r i = r j := (hexp i t hi).symm.trans (hexp j t hj)
    change start i / 16 < t ∧ t < (start i + 1) / 16 at hi
    change start j / 16 < t ∧ t < (start j + 1) / 16 at hj
    unfold start at hi hj
    rw [hsame] at hi
    have hlt : ((e i).val : ℝ) < (e j).val + (1 : ℝ) := by linarith
    have hgt : ((e j).val : ℝ) < (e i).val + (1 : ℝ) := by linarith
    have hn : (e i).val < (e j).val + 1 := by exact_mod_cast hlt
    have hn' : (e j).val < (e i).val + 1 := by exact_mod_cast hgt
    exact e.injective (Fin.ext (le_antisymm (Nat.lt_succ_iff.mp hn) (Nat.lt_succ_iff.mp hn')))

private theorem simple_model {ι : Type} [Fintype ι] {r : ι → ℝ}
    (hc : Fintype.card ι ≤ 7) (hr : ∀ i, r i ∈ levels) :
    ∃ T : (ι → ℝ) → ℝ → ℝ,
      (∀ a b, T (a + b) = T a + T b) ∧ (∀ a, Member interval witness (T a)) ∧
      ∀ a, lux interval witness (T a) = finiteGauge r a := by
  classical
  obtain ⟨C, hm, hv, hexp, huniq⟩ := cells hc hr
  let _ : IsFiniteMeasure interval := by
    constructor
    rw [interval, Measure.restrict_apply_univ, Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  let T := fun (a : ι → ℝ) (t : ℝ) =>
    ∑ i, (C i).indicator (fun _ => (16 : ℝ) ^ (r i)⁻¹ * a i) t
  have hadd (a b : ι → ℝ) : T (a + b) = T a + T b := by
    funext t
    dsimp only [T, Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : t ∈ C i <;> simp [h, mul_add]
  have hmeas (a : ι → ℝ) : AEMeasurable (T a) interval :=
    (Finset.measurable_fun_sum _ (fun i _ => measurable_const.indicator (hm i))).aemeasurable
  have htest (a : ι → ℝ) (q : ℝ) :
      modular interval witness (T a) q = ENNReal.ofReal (∑ i, |a i / q| ^ r i) := by
    let g := fun i => (C i).indicator (fun _ => 16 * |a i / q| ^ r i)
    have heq : row witness (T a) q = fun t => ∑ i, g i t := by
      funext t
      by_cases ht : ∃ i, t ∈ C i
      · obtain ⟨i, hi⟩ := ht
        have hoff (j : ι) (hj : j ≠ i) : t ∉ C j := fun h => hj (huniq j i t h hi)
        have hT : T a t = (16 : ℝ) ^ (r i)⁻¹ * a i := by
          unfold T
          rw [Finset.sum_eq_single i (fun j _ hj => Set.indicator_of_notMem (hoff j hj) _)
            (by simp), Set.indicator_of_mem hi]
        have hg : ∑ j, g j t = 16 * |a i / q| ^ r i := by
          unfold g
          rw [Finset.sum_eq_single i (fun j _ hj => Set.indicator_of_notMem (hoff j hj) _)
            (by simp), Set.indicator_of_mem hi]
        rw [row, hT, hexp i t hi, hg]
        exact absorbWeight _ _ _ _ (by norm_num) (allowed_pos levels_bound (hr i))
      · push Not at ht
        have hp : 0 < witness t := one_pos.trans_le (witnessProperties.2.2.1 t).1
        simp [row, T, g, ht, Real.zero_rpow hp.ne']
    have hg (i : ι) : Integrable (g i) interval :=
      (integrable_const _).indicator (hm i)
    have hi : Integrable (row witness (T a) q) interval := by
      rw [heq]
      exact integrable_finsetSum _ (fun i _ => hg i)
    change (∫⁻ t, ENNReal.ofReal (row witness (T a) q t) ∂interval) = _
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (row_nn _ _ _)),
      heq, integral_finsetSum _ (fun i _ => hg i)]
    apply congrArg ENNReal.ofReal
    apply Finset.sum_congr rfl
    intro i _
    unfold g
    rw [integral_indicator_const _ (hm i), hv, smul_eq_mul, ← mul_assoc]
    norm_num
  refine ⟨T, hadd, ?_, ?_⟩
  · intro a
    exact ⟨hmeas a, 1, one_pos, by rw [htest]; exact ENNReal.ofReal_lt_top⟩
  · intro a
    simp only [lux, finiteGauge, htest, ENNReal.ofReal_le_one]

/-- Exact equivalence, including necessity. Every finite triple in the
restricted family also occurs in the actual two-level space. -/
theorem witness_iff_finite : HH witness ↔ finiteHHOn levels := by
  refine ⟨?_, witness_of_finite⟩
  intro h ι inst r a b c hc hr
  obtain ⟨T, hadd, hmem, he⟩ := simple_model hc hr
  have ht := h (T a) (T b) (T c) (hmem a) (hmem b) (hmem c)
  simpa only [← hadd, he] using ht

/-- Exactly seven coordinates in increasing exponent order. There are eight
possible lists, indexed by the number of copies of the lower power. -/
def sortedSeven : Prop :=
  ∀ r : Fin 7 → ℝ, Monotone r → (∀ j, r j ∈ levels) →
    ∀ a b c : Fin 7 → ℝ,
      finiteGauge r (a + b) + finiteGauge r (b + c) + finiteGauge r (c + a) ≤
        finiteGauge r a + finiteGauge r b + finiteGauge r c + finiteGauge r (a + b + c)

/-- Zero padding and a common permutation preserve every modular at every scale. -/
theorem finite_iff_sorted : finiteHHOn levels ↔ sortedSeven := by
  constructor
  · intro h r _ hr a b c
    exact h (Fin 7) r a b c (by simp) hr
  intro h ι inst r a b c hc hr
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ι ≤ Fintype.card (Fin 7) by simpa using hc)
  let R : Fin 7 → ℝ := Function.extend e r (fun _ => 1 + 1 / 10^8)
  let U : (ι → ℝ) → Fin 7 → ℝ := fun x => Function.extend e x 0
  have hR (j : Fin 7) : R j ∈ levels := by
    by_cases hj : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := hj
      rw [show R (e i) = r i from e.injective.extend_apply r _ i]
      exact hr i
    · unfold R
      rw [Function.extend_apply' _ _ _ hj]
      simp [levels]
  have hU (x y : ι → ℝ) : U (x + y) = U x + U y := by
    funext j
    unfold U
    by_cases hj : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := hj
      simp only [e.injective.extend_apply, Pi.add_apply]
    · simp only [Pi.add_apply, Function.extend_apply' _ _ _ hj, Pi.zero_apply, zero_add]
  let σ := Tuple.sort R
  let T := fun x => U x ∘ σ
  have hadd (x y : ι → ℝ) : T (x + y) = T x + T y := by
    unfold T
    rw [hU]
    rfl
  have hs (x : ι → ℝ) (b : ℝ) :
      (∑ i, |x i / b| ^ r i) = ∑ j, |T x j / b| ^ (R ∘ σ) j := by
    trans ∑ j, |U x j / b| ^ R j
    · apply Fintype.sum_of_injective e e.injective
      · intro j hj
        have h0 : U x j = 0 := Function.extend_apply' (f := (e : ι → Fin 7)) x (0 : Fin 7 → ℝ) j hj
        rw [h0, zero_div, abs_zero, Real.zero_rpow (allowed_pos levels_bound (hR j)).ne']
      · intro i
        simp only [U, R, e.injective.extend_apply]
    · exact (Equiv.sum_comp σ (fun j => |U x j / b| ^ R j)).symm
  have he (x : ι → ℝ) : finiteGauge (R ∘ σ) (T x) = finiteGauge r x := by
    simp only [finiteGauge, hs]
  have ht := h (R ∘ σ) (Tuple.monotone_sort R) (fun i => hR (σ i)) (T a) (T b) (T c)
  simpa only [← hadd, he] using ht

theorem witness_iff_sorted : HH witness ↔ sortedSeven :=
  witness_iff_finite.trans finite_iff_sorted

theorem sorted_suffices : sortedSeven → ¬ lee :=
  fun h => reduction (finite_iff_sorted.mpr h)

end LeeTransfer
end
end

section
/-!
The Fourier component of Lee 6.6. The comparison model after dilation is
exp (-x t), with x the *dilated* coefficient b h^r. This preserves the
correct tail power even as the frequency tends to infinity.
-/

open MeasureTheory Set Filter
open scoped Real Topology ComplexConjugate Interval
noncomputable section
namespace LeeFourier

private def spin (q : ℝ) : ℂ := Complex.exp ((q : ℂ) * Complex.I)
private def angle : ℝ := π / 6

private lemma spin_norm (q : ℝ) : ‖spin q‖ = 1 := by
  simp [spin, Complex.norm_exp]

private lemma spin_d (q : ℝ) :
    HasDerivAt spin (spin q * Complex.I) q := by
  simpa only [spin, Complex.ofReal_one, one_mul] using!
    ((hasDerivAt_id' q).ofReal_comp.mul_const Complex.I).cexp

private def phase (r x w : ℝ) (a : ℂ) (q t : ℝ) : ℂ :=
  -(x : ℂ) * a * spin (r * q) * (t ^ r : ℝ) + w * Complex.I * spin q * t

private def ray (r x w : ℝ) (a : ℂ) (q t : ℝ) : ℂ :=
  spin q * Complex.exp (phase r x w a q t)

private def slope (r x w : ℝ) (a : ℂ) (q t : ℝ) : ℂ :=
  Complex.I * (1 - x * a * spin (r * q) * r * (t ^ r : ℝ) +
    w * Complex.I * spin q * t) * ray r x w a q t

private lemma angular (r x w : ℝ) (a : ℂ) (q t : ℝ) :
    HasDerivAt (fun u => ray r x w a u t) (slope r x w a q t) q := by
  have h := (((hasDerivAt_id' q).const_mul r).ofReal_comp.mul_const Complex.I).cexp
  have d := ((h.const_mul (-(x : ℂ) * a)).mul_const ((t ^ r : ℝ) : ℂ)).add
    (((spin_d q).const_mul ((w : ℂ) * Complex.I)).mul_const (t : ℂ))
  unfold slope ray phase
  refine ((spin_d q).mul d.cexp).congr_deriv ?_
  simp only [Pi.add_apply, spin, Complex.ofReal_mul, Complex.ofReal_one]
  ring

private lemma radial {r x w : ℝ} {a : ℂ} {q t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u : ℝ => Complex.I * u * ray r x w a q u)
      (slope r x w a q t) t := by
  have p := (Real.hasDerivAt_rpow_const (p := r) (Or.inl ht.ne')).ofReal_comp
  have d := (p.const_mul (-(x : ℂ) * a * spin (r * q))).add
    ((hasDerivAt_id' t).ofReal_comp.const_mul ((w : ℂ) * Complex.I * spin q))
  have hn : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  unfold slope ray phase
  refine (((hasDerivAt_id' t).ofReal_comp.const_mul Complex.I).mul
    (d.cexp.const_mul (spin q))).congr_deriv ?_
  simp only [Pi.add_apply, Real.rpow_sub_one ht.ne', Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one]
  field_simp
  ring

private lemma compact_diff {F D : ℝ → ℝ → ℂ}
    (hc : ∀ u, Continuous (F u)) (hd : Continuous (fun p : ℝ × ℝ => D p.1 p.2))
    (ha : ∀ q t, HasDerivAt (fun u => F u t) (D q t) q)
    (hb : ∀ q t, 0 < t → HasDerivAt (fun u : ℝ => Complex.I * u * F q u) (D q t) t)
    {R : ℝ} (hR : 0 ≤ R) (q : ℝ) :
    HasDerivAt (fun u => ∫ t in (0 : ℝ)..R, F u t)
      (Complex.I * R * F q R) q := by
  let S := Icc (q - 1) (q + 1)
  have hS : S ∈ 𝓝 q := Icc_mem_nhds (by linarith) (by linarith)
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (S ×ˢ Icc (0 : ℝ) R)).exists_bound_of_continuousOn hd.continuousOn
  have hdc : Continuous (D q) :=
    hd.comp (show Continuous (fun t : ℝ => (q,t)) by fun_prop)
  have hi := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := D) (bound := fun _ => C)
    (μ := volume) (a := 0) (b := R) hS
    (Eventually.of_forall fun u => (hc u).aestronglyMeasurable)
    ((hc q).intervalIntegrable _ _)
    hdc.aestronglyMeasurable
    (Eventually.of_forall fun t ht u hu => hC (u,t) ⟨hu, by
      rw [uIoc_of_le hR] at ht
      exact ⟨ht.1.le,ht.2⟩⟩)
    intervalIntegrable_const (Eventually.of_forall fun t _ u _ => ha u t)
  have hv := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f := fun t : ℝ => Complex.I * t * F q t) (f' := D q) hR
    ((Continuous.mul (by fun_prop) (hc q)).continuousOn)
    (fun t ht => hb q t ht.1) hi.1
  exact hi.2.congr_deriv (by simpa using hv)

private lemma ray_cont {r x w : ℝ} {a : ℂ} (hr : 1 ≤ r)
    (u : ℝ) : Continuous (ray r x w a u) := by
  have hpow := Real.continuous_rpow_const (q := r) (by linarith)
  unfold ray phase spin
  fun_prop (disch := right; linarith)

private lemma angularIntegral {r x w : ℝ} {a : ℂ} (hr : 1 ≤ r)
    {R : ℝ} (hR : 0 ≤ R) (q : ℝ) :
    HasDerivAt (fun u => ∫ t in (0 : ℝ)..R, ray r x w a u t)
      (Complex.I * R * ray r x w a q R) q := by
  refine compact_diff (D := slope r x w a) (ray_cont hr) ?_
    (angular r x w a) (fun _ _ ht => radial ht) hR q
  have hp : Continuous (fun p : ℝ × ℝ => p.2 ^ r) :=
    (Real.continuous_rpow_const (by linarith : 0 ≤ r)).comp continuous_snd
  unfold slope ray phase spin
  fun_prop (disch := right; linarith)

private lemma exp_lip {z y : ℂ} {M : ℝ} (hz : z.re ≤ M) (hy : y.re ≤ M) :
    ‖Complex.exp z - Complex.exp y‖ ≤ Real.exp M * ‖z - y‖ := by
  have hc : Convex ℝ {v : ℂ | v.re ≤ M} :=
    convex_halfSpace_le Complex.reLm.isLinear M
  exact hc.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun v _ => (Complex.hasDerivAt_exp v).hasDerivWithinAt)
    (fun v hv => by rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr hv) hy hz

private lemma spin_diff (q p : ℝ) : ‖spin q - spin p‖ ≤ |q - p| := by
  have h := exp_lip (z := (q : ℂ) * Complex.I) (y := (p : ℂ) * Complex.I)
    (M := 0) (by simp) (by simp)
  rw [Real.exp_zero, one_mul, ← sub_mul, norm_mul, Complex.norm_I, mul_one,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h
  exact h

private structure Regime (r x w : ℝ) (a : ℂ) : Prop where
  lo : 1 ≤ r
  hi : r ≤ 101 / 100
  pos : 0 < x
  freq : 0 ≤ w
  active : x = 1 ∨ w = 1
  near : ‖a - 1‖ ≤ 1 / 10

private lemma angle_range : 0 < angle ∧ angle ≤ 2 / 3 := by
  unfold angle
  constructor <;> linarith [Real.pi_pos,Real.pi_lt_four]

private lemma phase_re {r x w : ℝ} {a : ℂ} (h : Regime r x w a)
    {q t : ℝ} (hq : q ∈ Icc 0 angle) (ht : 0 < t) :
    (phase r x w a q t).re ≤ -(x / 2) * t ^ r - w * Real.sin q * t := by
  have hq' : 0 ≤ r * q := mul_nonneg (by linarith [h.lo]) hq.1
  have hq'' : r * q ≤ 3 / 4 := by
    have hh := mul_le_mul h.hi (hq.2.trans angle_range.2) hq.1 (by norm_num)
    linarith
  have hc : 3 / 5 ≤ (spin (r * q)).re := by
    rw [spin, Complex.exp_ofReal_mul_I_re]
    nlinarith [Real.one_sub_sq_div_two_le_cos (x := r * q)]
  have he := Complex.abs_re_le_norm ((a - 1) * spin (r * q))
  rw [norm_mul,spin_norm,mul_one,sub_mul,one_mul,Complex.sub_re] at he
  have hb : 1 / 2 ≤ (a * spin (r * q)).re := by
    linarith [(abs_le.mp (he.trans h.near)).1]
  have hp := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb h.pos.le)
    (Real.rpow_nonneg ht.le r)
  unfold phase
  rw [mul_assoc (-(x : ℂ)) a,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero,Complex.mul_re,Complex.neg_re,Complex.ofReal_re,
    Complex.neg_im,Complex.ofReal_im,neg_zero,zero_mul,sub_zero]
  have hw : (((w : ℂ) * Complex.I * spin q * t).re) = -w * Real.sin q * t := by
    simp [spin, Complex.mul_re, Complex.mul_im]
  rw [hw]
  linarith

private lemma ray_bound {r x w : ℝ} {a : ℂ} (h : Regime r x w a)
    {q t : ℝ} (hq : q ∈ Icc 0 angle) (ht : 0 < t) :
    ‖ray r x w a q t‖ ≤ Real.exp (-(x/2) * t ^ r) := by
  rw [ray, norm_mul, spin_norm, one_mul, Complex.norm_exp, Real.exp_le_exp]
  have hs : 0 ≤ Real.sin q := Real.sin_nonneg_of_nonneg_of_le_pi hq.1
    (hq.2.trans (by unfold angle; linarith [Real.pi_pos]))
  exact (phase_re h hq ht).trans
    (sub_le_self _ (mul_nonneg (mul_nonneg h.freq hs) ht.le))

private lemma ray_int {r x w : ℝ} {a : ℂ} (h : Regime r x w a)
    {q : ℝ} (hq : q ∈ Icc 0 angle) :
    IntegrableOn (ray r x w a q) (Ioi 0) := by
  have hi := integrableOn_rpow_mul_exp_neg_mul_rpow (p := r) (s := 0) (b := x/2)
    (by norm_num) (by linarith [h.lo]) (by linarith [h.pos])
  simp only [Real.rpow_zero,one_mul] at hi
  refine hi.mono' ?_ ?_
  · exact (ray_cont h.lo q).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using ray_bound h hq ht

private lemma rotate {r x w : ℝ} {a : ℂ} (h : Regime r x w a) :
    (∫ t in Ioi (0 : ℝ), ray r x w a 0 t) =
      ∫ t in Ioi (0 : ℝ), ray r x w a angle t := by
  have h0 := intervalIntegral_tendsto_integral_Ioi 0
    (ray_int h (left_mem_Icc.mpr angle_range.1.le)) tendsto_id
  have h1 := intervalIntegral_tendsto_integral_Ioi 0
    (ray_int h (right_mem_Icc.mpr angle_range.1.le)) tendsto_id
  have hu := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (x/2)
    (half_pos h.pos)).mul_const angle
  simp only [Real.rpow_one,zero_mul] at hu
  apply Eq.symm
  apply sub_eq_zero.mp
  refine tendsto_nhds_unique (h1.sub h0) (squeeze_zero_norm' ?_ hu)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  have hp : 0 < R := by linarith
  have hm := norm_image_sub_le_of_norm_deriv_le_segment'
    (a := 0) (b := angle) (C := R * Real.exp (-(x/2) * R))
    (fun q _ => (angularIntegral (x := x) (w := w) (a := a) h.lo hp.le q).hasDerivWithinAt)
    (fun q hq => by
      rw [norm_mul, norm_mul, Complex.norm_I,one_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hp]
      apply mul_le_mul_of_nonneg_left _ hp.le
      refine (ray_bound h (Ico_subset_Icc_self hq) hp).trans (Real.exp_le_exp.mpr ?_)
      have hpow := Real.rpow_le_rpow_of_exponent_le hR h.lo
      rw [Real.rpow_one] at hpow
      exact mul_le_mul_of_nonpos_left hpow (neg_nonpos.mpr (half_pos h.pos).le))
    angle (right_mem_Icc.mpr angle_range.1.le)
  simpa only [sub_zero,id_eq,Pi.sub_apply] using hm

private lemma end_re {r x w : ℝ} {a : ℂ} (h : Regime r x w a) {t : ℝ} (ht : 0 < t) :
    (phase r x w a angle t).re ≤ (1 - t) / 2 := by
  have hm := phase_re h (right_mem_Icc.mpr angle_range.1.le) ht
  rw [angle, Real.sin_pi_div_six] at hm
  have hw := mul_nonneg h.freq ht.le
  have hx := mul_nonneg h.pos.le (Real.rpow_nonneg ht.le r)
  refine hm.trans ?_
  rcases h.active with h1 | h1
  · rw [h1]
    rcases le_total t 1 with hu | hu
    · linarith [Real.rpow_nonneg ht.le r]
    · have hp := Real.rpow_le_rpow_of_exponent_le hu h.lo
      rw [Real.rpow_one] at hp
      linarith
  · rw [h1]
    linarith

private def envelope (t : ℝ) := (1 + 23/80 * t ^ 2) * Real.exp (-(1/2) * t)

private lemma envelope_data :
    IntegrableOn envelope (Ioi 0) ∧ (∫ t in Ioi (0 : ℝ), envelope t) = 33 / 5 := by
  have h0 := integrableOn_exp_mul_Ioi (a := -(1/2)) (by norm_num) 0
  have h2 := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 2) (p := 1) (b := 1/2)
    (by norm_num) (by norm_num) (by norm_num)
  have e2 := integral_rpow_mul_exp_neg_mul_rpow (q := 2) (p := 1) (b := 1/2)
    (by norm_num) (by norm_num) (by norm_num)
  simp only [Real.rpow_one, Real.rpow_two] at h2 e2
  have hg : Real.Gamma 3 = 2 := by
    norm_num
  unfold envelope
  simp only [add_mul,one_mul,mul_assoc (23 / 80 : ℝ)]
  refine ⟨h0.add (h2.const_mul _), ?_⟩
  rw [integral_add h0 (h2.const_mul _), integral_const_mul, integral_exp_mul_Ioi (by norm_num), e2]
  rw [show (-(2 + 1) / 1 : ℝ) = -((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (by norm_num : (0:ℝ) ≤ 1/2), Real.rpow_natCast]
  norm_num [hg]

private lemma power_gap {t r : ℝ} (ht : 0 < t) (hl : 1 ≤ r) (hu : r ≤ 101 / 100) :
    |t ^ r - t| ≤ (r - 1) * (1 + t ^ 2) := by
  have h := one_add_mul_self_le_rpow_one_add (s := t - 1) (by linarith) hl
  have k := rpow_one_add_le_one_add_mul_self (s := t - 1) (p := r - 1)
    (by linarith) (by linarith) (by linarith)
  rw [show 1 + (t - 1) = t by ring] at h k
  have hh := mul_le_mul_of_nonneg_left k ht.le
  rw [Real.rpow_sub_one ht.ne', mul_div_cancel₀ _ ht.ne'] at hh
  have hp := sub_nonneg.mpr hl
  apply abs_le.mpr
  constructor
  · linarith [mul_nonneg hp (add_nonneg ht.le (sq_nonneg t))]
  · linarith [mul_nonneg hp (add_nonneg zero_le_one ht.le)]

private lemma power_upper {t r : ℝ} (ht : 0 < t) (hl : 1 ≤ r) (hu : r ≤ 101 / 100) :
    t ^ r ≤ 1 + 23/80 * t ^ 2 := by
  have k := rpow_one_add_le_one_add_mul_self (s := t - 1) (p := r - 1)
    (by linarith) (by linarith) (by linarith)
  rw [show 1 + (t - 1) = t by ring] at k
  have hh := mul_le_mul_of_nonneg_left k ht.le
  rw [Real.rpow_sub_one ht.ne', mul_div_cancel₀ _ ht.ne'] at hh
  linarith [mul_nonneg (sub_nonneg.mpr hl) ht.le, sq_nonneg (t-2), sq_nonneg t,
    mul_le_mul_of_nonneg_right hu (sq_nonneg t)]

private def J (r x w : ℝ) (a : ℂ) :=
  ∫ t in Ioi (0 : ℝ), ray r x w a 0 t

private def C (r x w : ℝ) (a : ℂ) :=
  (J r x w a + conj (J r x w (conj a))) / 2

private lemma half_exp : Real.exp (1 / 2) ≤ 5 / 3 := by
  rw [Real.exp_half]
  exact Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.exp_one_lt_d9]⟩

private lemma J_gap {r s x w d : ℝ} {a b : ℂ}
    (h : Regime r x w a) (k : Regime s x w b)
    (hg : ∀ t : ℝ, 0 < t →
      ‖a * spin (r * angle) * (t ^ r : ℝ) - b * spin (s * angle) * (t ^ s : ℝ)‖ ≤
        d * (1 + 23/80 * t ^ 2)) :
    ‖J r x w a - J s x w b‖ ≤ 11 * d * x := by
  have ha := right_mem_Icc.mpr angle_range.1.le
  unfold J
  rw [rotate h, rotate k, ← integral_sub (ray_int h ha) (ray_int k ha)]
  calc
    _ ≤ ∫ t in Ioi (0 : ℝ), (5/3 * d * x) * envelope t := by
      refine norm_integral_le_of_norm_le (envelope_data.1.const_mul _) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      change 0 < t at ht
      simp only [ray,← mul_sub,norm_mul,spin_norm,one_mul]
      refine (exp_lip (end_re h ht) (end_re k ht)).trans ?_
      have he : Real.exp ((1 - t) / 2) ≤ 5/3 * Real.exp (-(1/2) * t) := by
        rw [show (1 - t) / 2 = 1/2 + -(1/2)*t by ring,Real.exp_add]
        exact mul_le_mul_of_nonneg_right half_exp (Real.exp_pos _).le
      have hf : ‖phase r x w a angle t - phase s x w b angle t‖ ≤ x * (d * (1 + 23/80 * t ^ 2)) := by
        unfold phase
        rw [add_sub_add_right_eq_sub, mul_assoc (-(x : ℂ)) a, mul_assoc (-(x : ℂ)) b,
          mul_assoc (-(x : ℂ)), mul_assoc (-(x : ℂ)), ← mul_sub, norm_mul, norm_neg,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos h.pos]
        exact mul_le_mul_of_nonneg_left (hg t ht) h.pos.le
      exact (mul_le_mul he hf (norm_nonneg _) (by positivity)).trans_eq (by unfold envelope; ring)
    _ = _ := by rw [integral_const_mul,envelope_data.2]; ring

private lemma J_coeff {r x w : ℝ} {a : ℂ} (h : Regime r x w a) :
    ‖J r x w a - J r x w 1‖ ≤ 11 * ‖a - 1‖ * x := by
  apply J_gap h {h with near := by norm_num}
  intro t ht
  rw [← sub_mul,← sub_mul,norm_mul,norm_mul,spin_norm,mul_one,
    Complex.norm_real, Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg ht.le _)]
  exact mul_le_mul_of_nonneg_left (power_upper ht h.lo h.hi) (norm_nonneg _)

private lemma J_power {r x w : ℝ} (h : Regime r x w 1) :
    ‖J r x w 1 - J 1 x w 1‖ ≤ 11 * (5 * (r - 1)) * x := by
  apply J_gap h {h with lo := le_rfl, hi := by norm_num}
  intro t ht
  simp only [one_mul,Real.rpow_one]
  have hs := spin_diff (r * angle) angle
  rw [show r * angle - angle = (r - 1)*angle by ring,
    abs_of_nonneg (mul_nonneg (sub_nonneg.mpr h.lo) angle_range.1.le)] at hs
  have hh : ‖spin (r * angle) - spin angle‖ ≤ r-1 := hs.trans
    (mul_le_of_le_one_right (sub_nonneg.mpr h.lo) (by linarith [angle_range.2]))
  calc
    _ ≤ ‖spin (r * angle) * ((t ^ r : ℝ) : ℂ) - spin (r * angle) * t‖ +
         ‖spin (r * angle) * t - spin angle * t‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (r-1)*(1 + t ^ 2) + (r-1)*t := by
        rw [← mul_sub,← sub_mul, norm_mul, spin_norm, one_mul, ← Complex.ofReal_sub,
          Complex.norm_real,Real.norm_eq_abs,norm_mul,Complex.norm_real,
          Real.norm_eq_abs,abs_of_pos ht]
        exact add_le_add (power_gap ht h.lo h.hi) (mul_le_mul_of_nonneg_right hh ht.le)
    _ ≤ _ := by
      have ht' : 1 + t^2 + t ≤ 5 * (1 + 23/80 * t^2) := by nlinarith [sq_nonneg (t-2)]
      linarith [mul_le_mul_of_nonneg_left ht' (sub_nonneg.mpr h.lo)]

private lemma regime_conj {r x w : ℝ} {a : ℂ} (h : Regime r x w a) :
    Regime r x w (conj a) := by
  refine {h with near := ?_}
  have e : ‖conj a - 1‖ = ‖a - 1‖ := by simpa using Complex.norm_conj (a - 1)
  exact e.trans_le h.near

private lemma C_real (r x w : ℝ) :
    C r x w 1 = ((J r x w 1).re : ℂ) := by
  rw [C, map_one, ← Complex.re_eq_add_conj]

private lemma C_coeff {r x w : ℝ} {a : ℂ} (h : Regime r x w a) :
    ‖C r x w a - ((J r x w 1).re : ℂ)‖ ≤ 11 * ‖a - 1‖ * x := by
  have hp := J_coeff h
  have hn := J_coeff (regime_conj h)
  have e : ‖conj a - 1‖ = ‖a - 1‖ := by
    simpa using Complex.norm_conj (a - 1)
  rw [e] at hn
  rw [← C_real, C, C, map_one, ← sub_div, add_sub_add_comm, ← map_sub,
    norm_div,Complex.norm_ofNat]
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
  exact (norm_add_le _ _).trans (by rw [Complex.norm_conj]; linarith)

private lemma ray_zero (r x w : ℝ) (a : ℂ) (t : ℝ) :
    ray r x w a 0 t =
      Complex.exp (-(x : ℂ) * a * (t ^ r : ℝ) + w * Complex.I * t) := by
  simp [ray, spin, phase]

private lemma J_model {x w : ℝ} (hx : 0 < x) :
    (J 1 x w 1).re = x / (x^2 + w^2) := by
  have hz : (-(x : ℂ) + w * Complex.I).re < 0 := by simpa using hx
  have hr (t : ℝ) : ray 1 x w 1 0 t =
      Complex.exp ((-(x : ℂ) + w * Complex.I) * t) := by
    rw [ray_zero, Real.rpow_one, mul_one,add_mul]
  unfold J
  simp_rw [hr]
  rw [integral_exp_mul_complex_Ioi hz]
  simp [Complex.div_re, Complex.normSq_apply, sq]

private lemma J_real_bounds {r x w : ℝ} (h : Regime r x w 1)
    (hr : r ≤ 1 + 1 / 10^8 + 1 / 10^18) (hx : x ≤ 1) (hw : w ≤ 1) :
    (49 / 100) * x ≤ (J r x w 1).re ∧ (J r x w 1).re ≤ (101/100)*x := by
  have hm := (Complex.abs_re_le_norm _).trans (J_power h)
  rw [Complex.sub_re, J_model h.pos] at hm
  have ha : 1 ≤ x^2 + w^2 := by
    rcases h.active with he | he <;> rw [he] <;> nlinarith [sq_nonneg x, sq_nonneg w]
  have hb : x^2 + w^2 ≤ 2 := by nlinarith [h.pos, h.freq]
  have he : x / 2 ≤ x / (x^2 + w^2) :=
    div_le_div_of_nonneg_left h.pos.le (by linarith) hb
  have hf := div_le_self h.pos.le ha
  have hg : 11 * (5 * (r - 1)) * x ≤ 1/100*x :=
    mul_le_mul_of_nonneg_right (by linarith) h.pos.le
  obtain ⟨hm1,hm2⟩ := abs_le.mp hm
  constructor <;> linarith

/-- The function whose inverse characteristic-function transform is sought. -/
def profile (r : ℝ) (a : ℂ) (t : ℝ) : ℂ :=
  Complex.exp (-a * (|t| ^ r : ℝ))

/-- With angular frequency, the Fourier factor is exp(−i t u). -/
def kernel (r : ℝ) (a : ℂ) (u t : ℝ) : ℂ :=
  profile r a t * Complex.exp (-(t : ℂ) * u * Complex.I)

/-- Actual, whole-line Lebesgue integral with normalization 1/(2π). -/
def density (r : ℝ) (a : ℂ) (u : ℝ) : ℂ :=
  (∫ t : ℝ, kernel r a u t) / (2 * (π : ℂ))

private lemma abs_integrable {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) :
    Integrable (fun t : ℝ => f |t|) := by
  have hr : IntegrableOn (fun t : ℝ => f |t|) (Ioi 0) :=
    hf.congr_fun (fun t ht => by rw [abs_of_pos (mem_Ioi.mp ht)]) measurableSet_Ioi
  have hl : IntegrableOn (fun t : ℝ => f |t|) (Iic 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let m : MeasurableEmbedding fun t : ℝ => -t := (Homeomorph.neg ℝ).measurableEmbedding
    rw [m.integrableOn_map_iff]
    simp_rw [Function.comp_def,abs_neg,neg_preimage,neg_Iic,neg_zero]
    exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hr
  have h := hl.union hr
  rwa [Iic_union_Ioi,integrableOn_univ] at h

theorem profile_integrable {r : ℝ} {a : ℂ} (hr : 0 < r) (ha : 0 < a.re) :
    Integrable (profile r a) := by
  have hi := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 0) (by norm_num) hr ha
  simp only [Real.rpow_zero,one_mul] at hi
  have hc : Continuous (fun t : ℝ => |t| ^ r) :=
    (Real.continuous_rpow_const hr.le).comp continuous_abs
  refine (abs_integrable hi).mono' ?_ (Eventually.of_forall fun t => ?_)
  · apply Continuous.aestronglyMeasurable
    unfold profile
    fun_prop (disch := right; exact hr.le)
  · simp [profile,Complex.norm_exp]

theorem kernel_integrable {r : ℝ} {a : ℂ} (hr : 0 < r) (ha : 0 < a.re) (u : ℝ) :
    Integrable (kernel r a u) := by
  have hi := profile_integrable hr ha
  refine hi.norm.mono' (hi.aestronglyMeasurable.mul
    (show Continuous (fun t : ℝ => Complex.exp (-(t : ℂ) * u * Complex.I)) by
      fun_prop).aestronglyMeasurable) (Eventually.of_forall fun t => ?_)
  simp [kernel,Complex.norm_exp]

theorem density_even (r : ℝ) (a : ℂ) (u : ℝ) :
    density r a (-u) = density r a u := by
  have e (t : ℝ) : kernel r a (-u) t = kernel r a u (-t) := by
    simp [kernel,profile]
  unfold density
  simp_rw [e]
  rw [integral_neg_eq_self]

theorem density_rescale (r : ℝ) (a : ℂ) (u : ℝ) {h : ℝ} (hh : 0 < h) :
    density r a u = h * density r (↑(h ^ r) * a) (h*u) := by
  have e (t : ℝ) : kernel r (↑(h ^ r) * a) (h * u) t = kernel r a u (h*t) := by
    unfold kernel profile
    rw [abs_mul,abs_of_pos hh, Real.mul_rpow hh.le (abs_nonneg _)]
    push_cast
    congr 2 <;> ring
  unfold density
  simp_rw [e]
  rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hh),Complex.real_smul,
      Complex.ofReal_inv,← mul_div_assoc,← mul_assoc,mul_inv_cancel₀ (by exact_mod_cast hh.ne'),
      one_mul]

private lemma split_kernel {r : ℝ} {a : ℂ} (hr : 0 < r) (ha : 0 < a.re) (u : ℝ) :
    density r a u =
     ((∫ t in Ioi (0 : ℝ), kernel r a u (-t)) + (∫ t in Ioi (0 : ℝ), kernel r a u t)) /
       (2 * (π : ℂ)) := by
  have hi := kernel_integrable hr ha u
  rw [integral_comp_neg_Ioi,neg_zero,intervalIntegral.integral_Iic_add_Ioi
    hi.integrableOn hi.integrableOn]
  rfl

private lemma C_density {r x w : ℝ} {a : ℂ} (h : Regime r x w a) :
    density r (x * a) w = C r x w a / (π : ℂ) := by
  have ha : 0 < ((x : ℂ) * a).re := by
    have hh := (Complex.abs_re_le_norm (a - 1)).trans h.near
    rw [Complex.sub_re,Complex.one_re] at hh
    rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact mul_pos h.pos (by linarith [(abs_le.mp hh).1])
  have hL : (∫ t in Ioi (0 : ℝ), kernel r (x * a) w (-t)) = J r x w a := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    dsimp only
    rw [ray_zero,kernel,profile,abs_neg,abs_of_pos (mem_Ioi.mp ht), ← Complex.exp_add]
    push_cast
    congr 1
    ring
  have hR : (∫ t in Ioi (0 : ℝ), kernel r (x * a) w t) = conj (J r x w (conj a)) := by
    rw [J, ← integral_conj]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    dsimp only
    rw [ray_zero,kernel,profile,abs_of_pos (mem_Ioi.mp ht), ← Complex.exp_add,
      ← Complex.exp_conj]
    simp only [map_add, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, starRingEnd_self_apply]
    congr 1
    ring
  rw [split_kernel (by linarith [h.lo]) ha, hL, hR, C, div_div]

/-- The two exponentials give exactly the cosine integral, including u = 0. -/
theorem density_cosine {r : ℝ} {a : ℂ} (hr : 0 < r) (ha : 0 < a.re) (u : ℝ) :
    density r a u =
    (∫ t in Ioi (0 : ℝ), Complex.exp (-a * (t ^ r : ℝ)) * (Real.cos (t*u) : ℂ)) /
      (π : ℂ) := by
  have hi := kernel_integrable hr ha u
  have hn : Integrable (fun t => kernel r a u (-t)) := by simpa using hi.comp_neg
  rw [split_kernel hr ha,← integral_add hn.integrableOn hi.integrableOn]
  have he : (∫ t in Ioi (0 : ℝ), kernel r a u (-t) + kernel r a u t) =
       2 * ∫ t in Ioi (0 : ℝ), Complex.exp (-a * (t ^ r : ℝ)) * (Real.cos (t*u) : ℂ) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    rw [kernel,kernel,profile,profile,abs_neg,abs_of_pos (mem_Ioi.mp ht),← mul_add,
        mul_left_comm (2:ℂ),Complex.ofReal_cos,Complex.two_cos]
    push_cast
    ring_nf
  rw [he]
  ring

/-- Dilate so the larger of the frequency and the original inverse length is one. -/
def scale (r b u : ℝ) : ℝ := (max (b ^ r⁻¹) |u|)⁻¹

/-- Natural size of the Fourier density. On the tail it is b / (π |u|^(1+r)). -/
def size (r b u : ℝ) : ℝ := scale r b u / π * (scale r b u ^ r * b)

private lemma scale_props {r b : ℝ} (hr : 0 < r) (hb : 0 < b) (u : ℝ) :
    let h := scale r b u
    0 < h ∧ h ^ r * b ≤ 1 ∧ h * |u| ≤ 1 ∧ (h ^ r * b = 1 ∨ h * |u| = 1) := by
  have ht := Real.rpow_pos_of_pos hb r⁻¹
  have hp : 0 < max (b ^ r⁻¹) |u| := ht.trans_le (le_max_left _ _)
  have he : (b ^ r⁻¹)⁻¹ ^ r * b = 1 := by
    rw [Real.inv_rpow ht.le, Real.rpow_inv_rpow hb.le hr.ne', inv_mul_cancel₀ hb.ne']
  dsimp only [scale]
  refine ⟨inv_pos.mpr hp, ?_, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (inv_pos.mpr hp).le
      (inv_anti₀ ht (le_max_left _ _)) hr.le) hb.le).trans_eq he
  · exact (inv_mul_le_iff₀ hp).mpr (by rw [mul_one]; exact le_max_right _ _)
  · rcases le_total (b ^ r⁻¹) |u| with h | h
    · right
      rw [max_eq_right h, inv_mul_cancel₀ (ht.trans_le h).ne']
    · left
      rwa [max_eq_left h]

private lemma scaled_eq {r b u h : ℝ} {a : ℂ} (hh : 0 < h)
    (hg : Regime r (h ^ r * b) (h * |u|) a) :
    density r (b * a) u = ((h / π : ℝ) : ℂ) * C r (h ^ r * b) (h * |u|) a := by
  have hu : density r (b * a) |u| = density r (b * a) u := by
    rcases abs_choice u with he | he
    · rw [he]
    · rw [he,density_even]
  rw [← hu, density_rescale _ _ _ hh, ← mul_assoc, ← Complex.ofReal_mul, C_density hg,
    Complex.ofReal_div]
  ring

private lemma comparison_core {r b : ℝ} {a : ℂ}
    (hl : 1 + 1 / 10^8 ≤ r) (hr : r ≤ 1 + 1 / 10^8 + 1 / 10^18)
    (hb : 0 < b) (ha : ‖a - 1‖ ≤ 4 / 10^18) (u : ℝ) :
    let S := size r b u
    let R := (density r b u).re
    0 < S ∧ density r b u = (R : ℂ) ∧ 49 / 100 * S ≤ R ∧ R ≤ 101 / 100 * S ∧
    ‖density r (b * a) u - (R : ℂ)‖ ≤ 11 * ‖a - 1‖ * S := by
  let h := scale r b u
  let x := h ^ r * b
  let w := h * |u|
  obtain ⟨hh, hx, hw, hd⟩ := scale_props (by linarith : 0 < r) hb u
  have hp : 0 < x := mul_pos (Real.rpow_pos_of_pos hh _) hb
  have hg : Regime r x w a := ⟨by linarith,by linarith,hp,
    mul_nonneg hh.le (abs_nonneg u),hd,by linarith⟩
  have hk : Regime r x w 1 := {hg with near := by norm_num}
  have he : density r b u = ((h/π * (J r x w 1).re : ℝ) : ℂ) := by
    have ht := scaled_eq hh hk
    rw [mul_one,C_real] at ht
    rw [Complex.ofReal_mul]
    exact ht
  have hs : 0 < h / π := div_pos hh Real.pi_pos
  obtain ⟨hmin,hmax⟩ := J_real_bounds hk hr hx hw
  dsimp only
  rw [he,Complex.ofReal_re]
  change 0 < h/π * x ∧ _ ∧ 49/100 * (h/π * x) ≤ _ ∧ _ ≤ 101/100 * (h/π * x) ∧
    _ ≤ 11 * ‖a-1‖ * (h/π * x)
  refine ⟨mul_pos hs hp,rfl,?_,?_,?_⟩
  · linarith [mul_le_mul_of_nonneg_left hmin hs.le]
  · linarith [mul_le_mul_of_nonneg_left hmax hs.le]
  · rw [scaled_eq hh hg,Complex.ofReal_mul,← mul_sub,norm_mul,Complex.norm_real,
        Real.norm_eq_abs,abs_of_pos hs]
    exact (mul_le_mul_of_nonneg_left (C_coeff hg) hs.le).trans_eq (by ring)

/-- Uniform comparison to the real-scale density. The same scale S works for every
frequency, including zero and the transition between the two scale choices. -/
theorem density_bounds {r b θ : ℝ}
    (hr : r ∈ Icc (1 + 1 / 10^8 : ℝ) (1 + 1 / 10^8 + 1 / 10^18))
    (hb : 0 < b) (hθ : |θ| ≤ 4 / 10^18) (u : ℝ) :
    let S := size r b u
    let R := (density r b u).re
    0 < S ∧ density r b u = (R : ℂ) ∧ 49 / 100 * S ≤ R ∧ R ≤ 101 / 100 * S ∧
    ‖density r (b * Complex.exp ((θ : ℂ) * Complex.I)) u - (R : ℂ)‖ ≤ 11 * |θ| * S := by
  have h : ‖spin θ - 1‖ ≤ |θ| := by simpa [spin] using spin_diff θ 0
  obtain ⟨hs,hre,hl,hu,hd⟩ := comparison_core hr.1 hr.2 hb (h.trans hθ) u
  exact ⟨hs,hre,hl,hu,hd.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (by norm_num)) hs.le)⟩

/-- The exact disjunction consumed by LeeChecks.weightFromComparisons.
Here R is the actual density at the positive scale b, and B is
the natural size. The second alternative works globally. -/
theorem density_comparison {r b θ : ℝ}
    (hr : r ∈ Icc (1 + 1 / 10^8 : ℝ) (1 + 1 / 10^8 + 1 / 10^18))
    (hb : 0 < b) (hθ : |θ| ≤ 4 / 10^18) (u : ℝ) :
    ∃ R B : ℝ, 0 < B ∧
      ((1 / 65537 - 14 / 10^8) * B ≤ R ∧
        ‖density r (b * Complex.exp ((θ : ℂ) * Complex.I)) u - (R : ℂ)‖ ≤ 17 * (4 / 10^18) * B ∨
       (1 / 6 - 18 / 256) * B ≤ R ∧
        ‖density r (b * Complex.exp ((θ : ℂ) * Complex.I)) u - (R : ℂ)‖ ≤ 11 * (4 / 10^18) * B) := by
  obtain ⟨hs,_,hl,_,hd⟩ := density_bounds hr hb hθ u
  refine ⟨(density r b u).re,size r b u,hs,Or.inr ⟨by linarith,?_⟩⟩
  linarith [mul_le_mul_of_nonneg_right hθ hs.le]

/-- A positive real parameter gives a strictly positive real density. -/
theorem density_positive {r b : ℝ}
    (hr : r ∈ Icc (1 + 1 / 10^8 : ℝ) (1 + 1 / 10^8 + 1 / 10^18))
    (hb : 0 < b) (u : ℝ) :
    0 < (density r b u).re ∧ (density r b u).im = 0 := by
  obtain ⟨hs,he,hl,_,_⟩ := density_bounds hr hb (θ := 0) (by norm_num) u
  exact ⟨by linarith,by rw [he,Complex.ofReal_im]⟩

/-- The size and norm bounds are uniform through the crossover. -/
theorem density_tail_bound {r b θ : ℝ}
    (hr : r ∈ Icc (1 + 1 / 10^8 : ℝ) (1 + 1 / 10^8 + 1 / 10^18))
    (hb : 0 < b) (hθ : |θ| ≤ 4 / 10^18) (u : ℝ) :
    ‖density r (b * Complex.exp ((θ : ℂ) * Complex.I)) u‖ ≤ 2 * size r b u ∧
    (|u| ≤ b ^ r⁻¹ → size r b u = (b ^ r⁻¹)⁻¹ / π) ∧
    (b ^ r⁻¹ ≤ |u| → size r b u = b / (π * |u| ^ (1 + r))) := by
  obtain ⟨hs,_,hl,hu,he⟩ := density_bounds hr hb hθ u
  have hp : 0 < r := by linarith [hr.1]
  have ht := Real.rpow_pos_of_pos hb r⁻¹
  refine ⟨?_,?_,?_⟩
  · refine (norm_le_norm_sub_add _ (((density r b u).re : ℝ) : ℂ)).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < (density r b u).re)]
    linarith [mul_le_mul_of_nonneg_right hθ hs.le]
  · intro h
    unfold size scale
    rw [max_eq_left h,Real.inv_rpow ht.le,Real.rpow_inv_rpow hb.le hp.ne',
        inv_mul_cancel₀ hb.ne',mul_one]
  · intro h
    have h0 := ht.trans_le h
    unfold size scale
    rw [max_eq_right h,Real.inv_rpow h0.le,Real.rpow_add h0,Real.rpow_one]
    ring

theorem density_continuous {r : ℝ} {a : ℂ} (hr : 0 < r) (ha : 0 < a.re) :
    Continuous (density r a) := by
  unfold density
  refine Continuous.div_const ?_ _
  refine continuous_of_dominated (bound := fun t => ‖profile r a t‖)
    (fun u => (kernel_integrable hr ha u).aestronglyMeasurable) ?_
    (profile_integrable hr ha).norm ?_
  · intro u
    exact Eventually.of_forall fun t => by simp [kernel,Complex.norm_exp]
  · filter_upwards with t
    unfold kernel
    fun_prop

private def major (t : ℝ) : ℝ :=
  if t ≤ 1 then 2 else 2 * t ^ (-(1 + 1 / 10^8 : ℝ))

private lemma major_data :
    Integrable (fun t : ℝ => major |t|) ∧ (∫ t : ℝ, major |t|) = 400000004 := by
  have hp : -(1 + 1 / 10^8 : ℝ) < -1 := by norm_num
  have h1 : IntegrableOn major (Ioc 0 1) := by
    refine (integrableOn_const (C := (2:ℝ)) (s := Ioc (0:ℝ) 1) (μ := volume) measure_Ioc_lt_top.ne).congr_fun
      (fun t ht => ?_) measurableSet_Ioc
    simp [major,ht.2]
  have h2 : IntegrableOn major (Ioi 1) := by
    refine IntegrableOn.congr_fun ((integrableOn_Ioi_rpow_of_lt hp zero_lt_one).const_mul 2)
      (fun t ht => ?_) measurableSet_Ioi
    simp [major,not_le.mpr (mem_Ioi.mp ht)]
  have ha := h1.union h2
  rw [Ioc_union_Ioi_eq_Ioi zero_le_one] at ha
  refine ⟨abs_integrable ha, ?_⟩
  have a : (∫ t in Ioc (0:ℝ) 1, major t) = ∫ _t in Ioc (0:ℝ) 1, (2:ℝ) :=
    setIntegral_congr_fun measurableSet_Ioc (fun t ht => by simp [major,ht.2])
  have b : (∫ t in Ioi (1:ℝ), major t) =
      ∫ t in Ioi (1:ℝ), 2 * t ^ (-(1 + 1 / 10^8 : ℝ)) :=
    setIntegral_congr_fun measurableSet_Ioi
      (fun t ht => by simp [major,not_le.mpr (mem_Ioi.mp ht)])
  rw [integral_comp_abs,← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ) ≤ 1),
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi h1 h2,a,b,
    integral_const_mul,integral_Ioi_rpow_of_lt hp zero_lt_one,setIntegral_const]
  norm_num [Real.volume_real_Ioc]

private lemma phase_pos {θ : ℝ} (hθ : |θ| ≤ 4 / 10^18) : 0 < (spin θ).re := by
  have he := spin_diff θ 0
  have hh : ‖spin θ - 1‖ ≤ |θ| := by simpa [spin] using he
  have hb := (Complex.abs_re_le_norm _).trans (hh.trans hθ)
  rw [Complex.sub_re, Complex.one_re] at hb
  linarith [(abs_le.mp hb).1]

private lemma unit_major {r θ : ℝ}
    (hr : r ∈ Icc (1 + 1 / 10^8 : ℝ) (1 + 1 / 10^8 + 1 / 10^18))
    (hθ : |θ| ≤ 4 / 10^18) (u : ℝ) :
    (1 + |u|) * ‖density r (spin θ) u‖ ≤ major |u| := by
  have ht := density_tail_bound hr (b := 1) zero_lt_one hθ u
  simp only [Complex.ofReal_one, one_mul, Real.one_rpow, inv_one] at ht
  have hp : 2 * (1 / π) ≤ 1 := by
    rw [← mul_div_assoc,mul_one]
    exact (div_le_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_gt_three])
  unfold major
  split_ifs with hu
  · have hh : ‖density r (spin θ) u‖ ≤ 1 := by
      refine ht.1.trans ?_
      rw [ht.2.1 hu]
      linarith
    exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 1 + |u|)).trans (by linarith)
  · have h1 := le_of_not_ge hu
    have h0 : 0 < |u| := zero_lt_one.trans_le h1
    have hh : ‖density r (spin θ) u‖ ≤ 1 / (|u| * |u| ^ r) := by
      refine ht.1.trans ?_
      rw [ht.2.2 h1, Real.rpow_add h0, Real.rpow_one, ← div_div, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    calc
      _ ≤ (2 * |u|) * (1 / (|u| * |u| ^ r)) :=
        mul_le_mul (by linarith) hh (norm_nonneg _) (by positivity)
      _ = 2 * |u| ^ (-r) := by
        rw [Real.rpow_neg h0.le]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le h1 (neg_le_neg hr.1)) (by norm_num)

/-- Scale covariance, with every positive b allowed. -/
theorem density_dilation {r b : ℝ} (hr : 0 < r) (hb : 0 < b) (a : ℂ) (u : ℝ) :
    density r (b * a) u = (((b ^ r⁻¹)⁻¹ : ℝ) : ℂ) * density r a ((b ^ r⁻¹)⁻¹ * u) := by
  have hl := Real.rpow_pos_of_pos hb r⁻¹
  have hm : (b ^ r⁻¹)⁻¹ ^ r * b = 1 := by
    rw [Real.inv_rpow hl.le,Real.rpow_inv_rpow hb.le hr.ne',inv_mul_cancel₀ hb.ne']
  rw [density_rescale r _ u (inv_pos.mpr hl), ← mul_assoc, ← Complex.ofReal_mul, hm,
    Complex.ofReal_one,one_mul]

/-- Absolute mass is uniformly bounded. The absolute first moment grows at
most as b^(1/r), with a single constant on the closed exponent and angle ranges. -/
theorem density_moments {r b θ : ℝ}
    (hr : r ∈ Icc (1 + 1 / 10^8 : ℝ) (1 + 1 / 10^8 + 1 / 10^18))
    (hb : 0 < b) (hθ : |θ| ≤ 4 / 10^18) :
    let f := density r (b * Complex.exp ((θ : ℂ) * Complex.I))
    Integrable f ∧ Integrable (fun u => |u| * ‖f u‖) ∧
    (∫ u, ‖f u‖) ≤ 400000004 ∧
    (∫ u, |u| * ‖f u‖) ≤ 400000004 * b ^ r⁻¹ := by
  intro f
  let h := (b ^ r⁻¹)⁻¹
  let g (u : ℝ) := major |h*u|
  have hp : 0 < r := by linarith [hr.1]
  have hh : 0 < h := inv_pos.mpr (Real.rpow_pos_of_pos hb _)
  have ha : 0 < ((b:ℂ) * spin θ).re := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_pos hb (phase_pos hθ)
  have hc : Continuous f := density_continuous hp ha
  have hg : Integrable g := major_data.1.comp_mul_left' hh.ne'
  have hg' : (∫ u, g u) = h⁻¹ * 400000004 := by
    have hi := Measure.integral_comp_mul_left (fun t => major |t|) h
    rw [abs_of_pos (inv_pos.mpr hh),major_data.2,smul_eq_mul] at hi
    exact hi
  have hm (u : ℝ) : ‖f u‖ ≤ h * g u ∧ |u| * ‖f u‖ ≤ g u := by
    have h0 := unit_major hr hθ (h*u)
    have h1 : ‖density r (spin θ) (h*u)‖ ≤ g u := by
      exact (le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right (abs_nonneg (h*u)) : 1 ≤ 1 + |h * u|)).trans h0
    have h2 : |h*u| * ‖density r (spin θ) (h*u)‖ ≤ g u :=
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)).trans h0
    change ‖density r (b * spin θ) u‖ ≤ _ ∧ |u| * ‖density r (b * spin θ) u‖ ≤ _
    rw [density_dilation hp hb, norm_mul,Complex.norm_real,Real.norm_eq_abs, abs_of_pos hh]
    rw [abs_mul,abs_of_pos hh] at h2
    exact ⟨mul_le_mul_of_nonneg_left h1 hh.le, by rw [← mul_assoc,mul_comm |u|]; exact h2⟩
  have hf : Integrable f := (hg.const_mul h).mono' hc.aestronglyMeasurable
    (Eventually.of_forall fun u => (hm u).1)
  have hw : Integrable (fun u => |u| * ‖f u‖) := by
    refine hg.mono' (continuous_abs.mul hc.norm).aestronglyMeasurable ?_
    filter_upwards with u
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))]
    exact (hm u).2
  refine ⟨hf,hw,?_,?_⟩
  · refine (integral_mono hf.norm (hg.const_mul h) (fun u => (hm u).1)).trans_eq ?_
    rw [integral_const_mul,hg',mul_inv_cancel_left₀ hh.ne']
  · refine (integral_mono hw hg (fun u => (hm u).2)).trans_eq ?_
    rw [hg',mul_comm]
    simp [h]

open scoped FourierTransform

/-- Change between mathlib's cycles and angular frequency. -/
theorem density_fourier (r : ℝ) (a : ℂ) (u : ℝ) :
    𝓕 (profile r a) u = ((2 * π : ℝ) : ℂ) * density r a (2 * π * u) := by
  have hπ : 2 * (π : ℂ) ≠ 0 := by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
  rw [Real.fourier_real_eq_integral_exp_smul,density,Complex.ofReal_mul,Complex.ofReal_ofNat,
    mul_div_cancel₀ _ hπ]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [smul_eq_mul,kernel,mul_comm]
  push_cast
  ring_nf

private lemma profile_cont {r : ℝ} (hr : 0 < r) (a : ℂ) : Continuous (profile r a) := by
  have hpow := (Real.continuous_rpow_const hr.le).comp continuous_abs
  unfold profile
  fun_prop (disch := exact hr.le)

private lemma inversion_aux {r : ℝ} {a : ℂ} (hr : 0 < r) (ha : 0 < a.re)
    (hd : Integrable (density r a)) (s : ℝ) :
    (∫ u : ℝ, Complex.exp ((s : ℂ) * u * Complex.I) * density r a u) = profile r a s := by
  have hπ := mul_pos (two_pos : (0:ℝ)<2) Real.pi_pos
  have hF : Integrable (𝓕 (profile r a)) := by
    have h := (hd.comp_mul_left' hπ.ne').const_mul ((2 * π : ℝ) : ℂ)
    have eq : 𝓕 (profile r a) = fun u => ((2 * π : ℝ) : ℂ) * density r a (2 * π * u) :=
      funext (density_fourier r a)
    rw [eq]
    exact h
  have hi := (profile_integrable hr ha).fourierInv_fourier_eq hF
    ((profile_cont hr a).continuousAt (x := s))
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul] at hi
  let f := fun u : ℝ => Complex.exp ((s : ℂ) * u * Complex.I) * density r a u
  have he (v : ℝ) :
      Complex.exp (((-2*π*v*(-s) : ℝ) : ℂ)*Complex.I) • 𝓕 (profile r a) v =
      (2*π : ℝ) • f (2*π*v) := by
    rw [smul_eq_mul, density_fourier, Complex.real_smul]
    dsimp only [f]
    push_cast
    ring_nf
  simp_rw [he] at hi
  rw [integral_smul,Measure.integral_comp_mul_left,smul_smul,abs_of_pos (inv_pos.mpr hπ),
    mul_inv_cancel₀ hπ.ne',one_smul] at hi
  exact hi

/-- Fourier inversion for every admitted nonzero coefficient, with a plus sign
in the characteristic function and no missing factor of 2π. -/
theorem density_transform {r b θ : ℝ}
    (hr : r ∈ Icc (1 + 1 / 10^8 : ℝ) (1 + 1 / 10^8 + 1 / 10^18))
    (hb : 0 < b) (hθ : |θ| ≤ 4 / 10^18) (s : ℝ) :
    let a : ℂ := b * Complex.exp ((θ : ℂ) * Complex.I)
    (∫ u : ℝ, Complex.exp ((s : ℂ) * u * Complex.I) * density r a u) =
      Complex.exp (-a * (|s| ^ r : ℝ)) := by
  intro a
  have ha : 0 < a.re := by
    change 0 < ((b:ℂ) * spin θ).re
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_pos hb (phase_pos hθ)
  exact inversion_aux (by linarith [hr.1]) ha (density_moments hr hb hθ).1 s

theorem density_mass {r b θ : ℝ}
    (hr : r ∈ Icc (1 + 1 / 10^8 : ℝ) (1 + 1 / 10^8 + 1 / 10^18))
    (hb : 0 < b) (hθ : |θ| ≤ 4 / 10^18) :
    (∫ u : ℝ, density r (b * Complex.exp ((θ : ℂ) * Complex.I)) u) = 1 := by
  have hr0 : r ≠ 0 := by linarith [hr.1]
  simpa [Real.zero_rpow hr0] using density_transform hr hb hθ 0

/- Check the numerical constants in the note also with its original low-frequency
normalization, including the boundary where both inequalities apply. -/
private lemma lower_low {r x w y : ℝ} (h : Regime r x w 1)
    (hr : r ≤ 1 + 1 / 10^8 + 1 / 10^18) (hx : x = y ^ r)
    (hw : w ≤ 1) (hy : 1 / 256 ≤ y) (hy' : y ≤ 1) :
    1 / 65537 - 14 / 10^8 ≤ y * (J r x w 1).re := by
  have hy0 : 0 < y := by linarith
  have hxm : x ≤ y := by
    have ht := Real.rpow_le_rpow_of_exponent_ge hy0 hy' h.lo
    rwa [Real.rpow_one,← hx] at ht
  have hxl : 999/1000 * y ≤ x := by
    have ht := one_add_mul_self_le_rpow_one_add (s := y-1) (by linarith) h.lo
    rw [show 1 + (y - 1) = y by ring,← hx] at ht
    linarith [mul_nonneg (sub_nonneg.mpr h.lo) hy0.le]
  have hp : 0 < x^2 + w^2 := by have := h.pos; positivity
  have hu : x^2 + w^2 ≤ 1 + y^2 := by nlinarith [h.pos,h.freq]
  have hm : 999/1000 * (1/65537) ≤ y * (x / (x^2 + w^2)) := by
    rw [← mul_div_assoc y x,le_div_iff₀ hp]
    nlinarith [mul_le_mul_of_nonneg_left hxl hy0.le]
  have ha : x / 2 ≤ x / (x^2 + w^2) :=
    div_le_div_of_nonneg_left h.pos.le hp (by nlinarith)
  have he := (Complex.abs_re_le_norm _).trans (J_power h)
  rw [Complex.sub_re,J_model h.pos] at he
  have hg : 11 * (5 * (r - 1)) * x ≤ x/2000 := by
    linarith [mul_le_mul_of_nonneg_right hr h.pos.le,h.pos]
  have hl : 999/1000 * (x / (x^2+w^2)) ≤ (J r x w 1).re := by
    linarith [(abs_le.mp he).1]
  linarith [mul_le_mul_of_nonneg_left hl hy0.le]

/-- Original low-frequency constants, with B the inverse length divided by π.
The test frequency includes both zero and the original threshold 256. -/
theorem density_low {r b θ u : ℝ}
    (hr : r ∈ Icc (1 + 1 / 10^8 : ℝ) (1 + 1 / 10^8 + 1 / 10^18))
    (hb : 0 < b) (hθ : |θ| ≤ 4 / 10^18) (hu : |u| ≤ 256 * b ^ r⁻¹) :
    let B := (b ^ r⁻¹)⁻¹ / π
    let R := (density r b u).re
    (1 / 65537 - 14 / 10^8) * B ≤ R ∧
    ‖density r (b * Complex.exp ((θ : ℂ) * Complex.I)) u - (R : ℂ)‖ ≤ 17 * (4 / 10^18) * B := by
  intro B R
  let L := b ^ r⁻¹
  let h := scale r b u
  let x := h ^ r * b
  let w := h * |u|
  have hp : 0 < r := by linarith [hr.1]
  have hL : 0 < L := Real.rpow_pos_of_pos hb _
  obtain ⟨hh, hx, hw, hd⟩ := scale_props hp hb u
  have hx0 : 0 < x := mul_pos (Real.rpow_pos_of_pos hh _) hb
  have hg : Regime r x w 1 := ⟨by linarith [hr.1],by linarith [hr.2],hx0,
    mul_nonneg hh.le (abs_nonneg u),hd,by norm_num⟩
  have hmax : 0 < max L |u| := hL.trans_le (le_max_left _ _)
  have hy : 1/256 ≤ h * L := by
    apply (le_inv_mul_iff₀ hmax).mpr
    have hm : max L |u| ≤ 256 * L := max_le (by linarith) hu
    linarith
  have hy' : h * L ≤ 1 := by
    apply (inv_mul_le_iff₀ hmax).mpr
    rw [mul_one]
    exact le_max_left _ _
  have hx' : x = (h * L) ^ r := by
    dsimp only [L]
    rw [Real.mul_rpow hh.le (Real.rpow_pos_of_pos hb _).le,Real.rpow_inv_rpow hb.le hp.ne']
  have hB : 0 < B := div_pos (inv_pos.mpr hL) Real.pi_pos
  constructor
  · have hl := lower_low hg hr.2 hx' hw hy hy'
    have he : R = h/π * (J r x w 1).re := by
      have ht := scaled_eq hh hg
      rw [mul_one,C_real,← Complex.ofReal_mul] at ht
      unfold R
      rw [ht,Complex.ofReal_re]
    rw [he]
    refine (mul_le_mul_of_nonneg_right hl hB.le).trans_eq ?_
    change h * L * (J r x w 1).re * (L⁻¹ / π) = _
    field_simp
  · obtain ⟨hs,_,_,_,he⟩ := density_bounds hr hb hθ u
    have hsb : size r b u ≤ B := by
      exact (mul_le_of_le_one_right (div_pos hh Real.pi_pos).le hx).trans
        (div_le_div_of_nonneg_right (inv_anti₀ hL (le_max_left _ _)) Real.pi_pos.le)
    exact he.trans (mul_le_mul (by linarith) hsb hs.le (by norm_num))

/-- Original high-frequency constants on the exact power tail. This works
already from unit scaled frequency and hence throughout the range above 256. -/
theorem density_high {r b θ u : ℝ}
    (hr : r ∈ Icc (1 + 1 / 10^8 : ℝ) (1 + 1 / 10^8 + 1 / 10^18))
    (hb : 0 < b) (hθ : |θ| ≤ 4 / 10^18) (hu : b ^ r⁻¹ ≤ |u|) :
    let B := b / (π * |u| ^ (1 + r))
    let R := (density r b u).re
    (1 / 6 - 18 / 256) * B ≤ R ∧
    ‖density r (b * Complex.exp ((θ : ℂ) * Complex.I)) u - (R : ℂ)‖ ≤ 11 * (4 / 10^18) * B := by
  dsimp only
  rw [← (density_tail_bound hr hb hθ u).2.2 hu]
  obtain ⟨hs,_,hl,_,hd⟩ := density_bounds hr hb hθ u
  exact ⟨by linarith,hd.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hθ (by norm_num)) hs.le)⟩

/-- Same interface with the coefficient specified directly as a complex number. -/
theorem density_comparison_complex {r : ℝ} {a : ℂ}
    (hr : r ∈ Icc (1 + 1 / 10^8 : ℝ) (1 + 1 / 10^8 + 1 / 10^18))
    (ha : a ≠ 0) (hθ : |a.arg| ≤ 4 / 10^18) (u : ℝ) :
    ∃ R B : ℝ, 0 < B ∧
      ((1 / 65537 - 14 / 10^8) * B ≤ R ∧ ‖density r a u - (R : ℂ)‖ ≤ 17 * (4 / 10^18) * B ∨
       (1 / 6 - 18 / 256) * B ≤ R ∧ ‖density r a u - (R : ℂ)‖ ≤ 11 * (4 / 10^18) * B) := by
  have h := density_comparison hr (norm_pos_iff.mpr ha) hθ u
  rwa [Complex.norm_mul_exp_arg_mul_I] at h

/-- Input a in polar form is sufficient even at either boundary of the sector. -/
theorem density_sector {r : ℝ} {a : ℂ}
    (hr : r ∈ Icc (1 + 1 / 10^8 : ℝ) (1 + 1 / 10^8 + 1 / 10^18))
    (ha : a ≠ 0) (hθ : |a.arg| ≤ 4 / 10^18) (u : ℝ) :
    0 < (density r a u).re ∧ |(density r a u).arg| ≤ 2 / 10^11 := by
  obtain ⟨hs,_,hl,_,he⟩ := density_bounds hr (norm_pos_iff.mpr ha) hθ u
  rw [Complex.norm_mul_exp_arg_mul_I] at he
  apply LeeChecks.sector (r := (density r ‖a‖ u).re) (by linarith)
  linarith [mul_le_mul_of_nonneg_right hθ hs.le]

/-- The upper-bank factors use the exact powers, angles and scale in §5 of the note. -/
theorem upper_bank_density {ι : Type} [Fintype ι] (hc : Fintype.card ι ≤ 7)
    (p y : ι → ℝ) (hp : ∀ j, p j ∈ Icc (1 + 1 / 10^8 : ℝ) (1 + 1 / 10^8 + 1 / 10^18))
    {v : ℝ} (hv : 0 < v) :
    let δ := fun j => 1 - (1 / (1 + 1 / 10^8)) * p j
    let a := fun j => ((v ^ δ j : ℝ) : ℂ) * Complex.exp (((π * δ j : ℝ) : ℂ) * Complex.I)
    0 ≤ -(Complex.exp (((-(π * (1 - 1 / (1 + 1 / 10^8))) : ℝ) : ℂ) * Complex.I) *
      ∏ j, density (p j) (a j) (y j)).im := by
  intro δ a
  apply LeeChecks.weightFromComparisons hc
  intro j
  apply density_comparison (hp j) (Real.rpow_pos_of_pos hv (δ j)) _ (y j)
  rw [abs_mul,abs_of_pos Real.pi_pos]
  exact (LeeChecks.spread _ (hp j).1 (hp j).2).le

end LeeFourier
end
end

section
/-!
# The scalar cut inversion for a finite Luxemburg gauge

Use a horizontal contour in logarithmic coordinates and an absolutely convergent
Frullani integral. The gauge in the public identity is a literal infimum, definitionally
equal to LeeChecks.finiteGauge. No bound on the number of coordinates is needed.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real
open Complex (I)
namespace LeeInversion

variable {ι : Type} [Fintype ι]

abbrev p₀ : ℝ := 1 + 1 / 10^8
abbrev p₁ : ℝ := 1 + 1 / 10^8 + 1 / 10^18
abbrev alpha : ℝ := 1 / p₀
abbrev beta : ℝ := π * alpha
abbrev Band (p : ι → ℝ) : Prop := ∀ j, p j ∈ Icc p₀ p₁

def rot (b : ℝ) : ℂ := Complex.exp ((b : ℂ) * I)

private lemma rot_norm (b : ℝ) : ‖rot b‖ = 1 := by simp [rot]
private lemma rot_im (b : ℝ) : (rot b).im = Real.sin b :=
  Complex.exp_ofReal_mul_I_im b
private lemma rot_re (b : ℝ) : (rot b).re = Real.cos b :=
  Complex.exp_ofReal_mul_I_re b
private lemma rot_add (a b : ℝ) : rot (a + b) = rot a * rot b := by
  simp [rot, add_mul, Complex.exp_add]
private lemma rot_zero : rot 0 = 1 := by simp [rot]

omit [Fintype ι] in
private lemma bounds {p : ι → ℝ} (hp : Band p) (j : ι) : 1 < p j ∧ p j ≤ 2 := by
  have h := hp j
  unfold p₀ p₁ at h
  constructor <;> linarith [h.1, h.2]

private lemma beta_mem : beta ∈ Ioo 0 π := by
  unfold beta alpha p₀
  constructor <;> linarith [Real.pi_pos]

private def coeff (p x : ι → ℝ) (j : ι) : ℝ := |x j| ^ p j
private def term (p x : ι → ℝ) (t : ℝ) (j : ι) : ℝ :=
  coeff p x j * Real.exp (-p j * t)
private def mass (p x : ι → ℝ) (t : ℝ) : ℝ := ∑ j, term p x t j
private def drift (p x : ι → ℝ) (t b : ℝ) : ℂ :=
  ∑ j, (term p x t j : ℂ) * rot (-p j * b)
private def cut (p x : ι → ℝ) (z : ℂ) : ℂ :=
  1 - ∑ j, (coeff p x j : ℂ) * Complex.exp (-(p j : ℂ) * z)
private def F (p x : ι → ℝ) (z : ℂ) : ℂ := Complex.exp z * Complex.log (cut p x z)
private def line (t b : ℝ) : ℂ := (t : ℂ) + (b : ℂ) * I

omit [Fintype ι] in
private lemma term_nonneg (p x : ι → ℝ) (t : ℝ) (j : ι) : 0 ≤ term p x t j :=
  mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.exp_pos _).le

omit [Fintype ι] in
private lemma term_eq (p x : ι → ℝ) (t : ℝ) (j : ι) :
    term p x t j = |x j / Real.exp t| ^ p j := by
  rw [abs_div, abs_of_pos (Real.exp_pos t), Real.div_rpow (abs_nonneg _) (Real.exp_pos _).le,
    Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, div_eq_mul_inv, ← Real.exp_neg,
    mul_comm t, ← neg_mul]
  rfl

private lemma exp_line (t b : ℝ) :
    Complex.exp (line t b) = (Real.exp t : ℂ) * rot b := by
  rw [line, Complex.exp_add, Complex.ofReal_exp]
  rfl

private lemma cut_eq (p x : ι → ℝ) (t b : ℝ) :
    cut p x (line t b) = 1 - drift p x t b := by
  unfold cut drift
  congr 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [term, Complex.ofReal_mul, Complex.ofReal_exp,
      show -(p j : ℂ) * line t b = line (-p j * t) (-p j * b) by
        simp only [line, Complex.ofReal_mul, Complex.ofReal_neg]; ring,
      exp_line, Complex.ofReal_exp, mul_assoc]

private lemma drift_le (p x : ι → ℝ) (t b : ℝ) : ‖drift p x t b‖ ≤ mass p x t := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul, rot_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (term_nonneg p x t j)]

private lemma project {p : ι → ℝ} (hp : Band p) (x : ι → ℝ) (t : ℝ)
    {b : ℝ} (hb : b ∈ Ioo 0 π) :
    Real.sin b ≤ (rot b * cut p x (line t b)).im := by
  rw [cut_eq, mul_sub, mul_one, Complex.sub_im, rot_im, sub_eq_add_neg]
  apply le_add_of_nonneg_right
  rw [neg_nonneg, drift, Finset.mul_sum, Complex.im_sum]
  refine Finset.sum_nonpos (fun j _ => ?_)
  rw [mul_left_comm, ← rot_add, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, rot_im]
  apply mul_nonpos_of_nonneg_of_nonpos (term_nonneg _ _ _ _)
  have hj := bounds hp j
  apply Real.sin_nonpos_of_nonpos_of_neg_pi_le <;>
    nlinarith [hb.1, hb.2, mul_le_mul_of_nonneg_right hj.2 hb.1.le]

private lemma cut_props {p : ι → ℝ} (hp : Band p) (x : ι → ℝ) (t : ℝ)
    {b : ℝ} (hb : b ∈ Ioo 0 π) :
    cut p x (line t b) ∈ Complex.slitPlane ∧ Real.sin b ≤ ‖cut p x (line t b)‖ := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hb.1 hb.2
  have h := project hp x t hb
  constructor
  · rw [Complex.mem_slitPlane_iff]
    by_contra! hbad
    rw [Complex.mul_im, hbad.2, mul_zero, zero_add, rot_im] at h
    exact (hs.trans_le h).not_ge (mul_nonpos_of_nonneg_of_nonpos hs.le hbad.1)
  · simpa only [norm_mul, rot_norm, one_mul] using h.trans (Complex.im_le_norm _)

private lemma diff_strip {p : ι → ℝ} (hp : Band p) (x : ι → ℝ) {z : ℂ}
    (hz : z.im ∈ Ioo 0 π) : DifferentiableAt ℂ (F p x) z := by
  have hs := (cut_props hp x z.re hz).1
  rw [line, Complex.re_add_im] at hs
  have hd : DifferentiableAt ℂ (cut p x) z := by unfold cut; fun_prop
  exact Complex.differentiableAt_exp.mul (hd.clog hs)

private def total (p x : ι → ℝ) := ∑ j, coeff p x j
private lemma total_nonneg (p x : ι → ℝ) : 0 ≤ total p x :=
  Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _

private lemma mass_bound {p : ι → ℝ} (x : ι → ℝ) (t a : ℝ)
    (h : ∀ j, -p j * t ≤ a) : mass p x t ≤ total p x * Real.exp a := by
  unfold mass total term
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (h j))
    (Real.rpow_nonneg (abs_nonneg _) _)

private def major (C t : ℝ) : ℝ :=
  if t ≤ 0 then (π + 1 + Real.log (1 + C) + 4) * Real.exp (1/2 * t)
  else (3 + 2 * π) * C * Real.exp ((1 - p₀) * t)

private lemma major_int (C : ℝ) : Integrable (major C) := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  constructor
  · refine IntegrableOn.congr_fun ((integrableOn_exp_mul_Iic (a := (1/2 : ℝ)) (by norm_num) 0).const_mul
      (π + 1 + Real.log (1 + C) + 4)) (fun t ht => ?_) measurableSet_Iic
    simp only [major, if_pos (mem_Iic.mp ht)]
  · refine IntegrableOn.congr_fun ((integrableOn_exp_mul_Ioi (a := (1 - p₀)) (by norm_num [p₀]) 0).const_mul
      ((3 + 2 * π) * C)) (fun t ht => ?_) measurableSet_Ioi
    simp only [major, if_neg (not_le.mpr (mem_Ioi.mp ht))]

private lemma major_left (C : ℝ) : Tendsto (major C) atBot (𝓝 0) := by
  have h := Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atBot (by norm_num : (0 : ℝ) < 1/2))
  refine Tendsto.congr' ?_ (show Tendsto (fun t => (π + 1 + Real.log (1+C) + 4) *
    Real.exp (1/2 * t)) atBot (𝓝 0) from by simpa using h.const_mul (π + 1 + Real.log (1+C) + 4))
  filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
  simp only [major, if_pos ht]

private lemma major_right (C : ℝ) : Tendsto (major C) atTop (𝓝 0) := by
  have h := Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg (by norm_num [p₀] : 1 - p₀ < 0))
  refine Tendsto.congr' ?_ (show Tendsto (fun t => (3 + 2 * π) * C *
    Real.exp ((1 - p₀) * t)) atTop (𝓝 0) from by simpa using h.const_mul ((3 + 2 * π) * C))
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  simp only [major, if_neg ht.not_ge]

private lemma log_bound {s : ℝ} {z : ℂ} (hs : 0 < s) (hs' : s ≤ 1) (hz : s ≤ ‖1 - z‖)
    {m : ℝ} (hm : ‖z‖ ≤ m) :
    s * |Real.log ‖1 - z‖| + |(1 - z).arg| ≤ π + 1 + Real.log (1 + m) := by
  have hn := hs.trans_le hz
  have hm0 := (norm_nonneg _).trans hm
  have ha := Complex.abs_arg_le_pi (1 - z)
  have hpos := Real.log_nonneg (by linarith : 1 ≤ 1 + m)
  rcases le_total 1 ‖1 - z‖ with h | h
  · have hl := Real.log_nonneg h
    have hu := Real.log_le_log hn ((norm_sub_le _ _).trans
      (by simpa using add_le_add_right hm 1 : ‖(1 : ℂ)‖ + ‖z‖ ≤ 1 + m))
    rw [abs_of_nonneg hl]
    linarith [mul_le_of_le_one_left hl hs']
  · have hl := Real.log_nonpos hn.le h
    rw [abs_of_nonpos hl]
    have hu := Real.log_le_sub_one_of_pos (inv_pos.mpr hn)
    rw [Real.log_inv] at hu
    have hu' := mul_le_mul_of_nonneg_left (hu.trans (sub_le_self _ zero_le_one)) hn.le
    rw [mul_inv_cancel₀ hn.ne'] at hu'
    linarith [mul_le_mul_of_nonneg_right hz (neg_nonneg.mpr hl)]

private lemma log_bound_small {s : ℝ} {z : ℂ} (hs : 0 < s) (hs' : s ≤ 1)
    (hz : s ≤ ‖1 - z‖) {m : ℝ} (hm : ‖z‖ ≤ m) :
    s * |Real.log ‖1 - z‖| + |(1 - z).arg| ≤ (3 + 2 * π) * m := by
  rcases le_total m (1/2) with h | h
  · have he : ‖Complex.log (1 - z)‖ ≤ 3/2 * m := by
      rw [sub_eq_add_neg]
      exact (Complex.norm_log_one_add_half_le_self (by rw [norm_neg]; exact hm.trans h)).trans
        (by rw [norm_neg]; gcongr)
    have hr := (Complex.abs_re_le_norm _).trans he
    have hi := (Complex.abs_im_le_norm _).trans he
    rw [Complex.log_re] at hr
    rw [Complex.log_im] at hi
    have hm0 := (norm_nonneg _).trans hm
    nlinarith [mul_le_of_le_one_left (abs_nonneg (Real.log ‖1-z‖)) hs', Real.pi_pos]
  · have h1 := Real.log_le_sub_one_of_pos (x := 1+m) (by linarith)
    nlinarith [log_bound hs hs' hz hm, Real.pi_pos]

private lemma major_est {p : ι → ℝ} (hp : Band p) (x : ι → ℝ) (t : ℝ)
    {b : ℝ} (hb : b ∈ Ioo 0 π) :
    Real.exp t * (Real.sin b * |Real.log ‖cut p x (line t b)‖| +
      |(cut p x (line t b)).arg|) ≤ major (total p x) t := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hb.1 hb.2
  have hz := (cut_props hp x t hb).2
  rw [cut_eq] at hz ⊢
  have hC := total_nonneg p x
  rw [major]
  split
  next ht =>
    have he := (drift_le p x t b).trans (mass_bound x t (-2*t) (fun j =>
      mul_le_mul_of_nonpos_right (neg_le_neg (bounds hp j).2) ht))
    have h1 := log_bound hs (Real.sin_le_one b) hz he
    have h2 : 1 + total p x * Real.exp (-2*t) ≤ (1 + total p x) * Real.exp (-2*t) := by
      rw [add_mul, one_mul]
      gcongr
      exact Real.one_le_exp_iff.mpr (by linarith)
    have h3 := Real.log_le_log (by positivity) h2
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h3
    have h4 := Real.log_nonneg (by linarith : 1 ≤ 1 + total p x)
    have h5 := Real.one_le_exp_iff.mpr (by linarith : 0 ≤ -(1/2*t))
    have h6 := Real.add_one_le_exp (-(1/2*t))
    calc
      _ ≤ Real.exp t * ((π + 1 + Real.log (1 + total p x) + 4) *
          Real.exp (-(1/2 * t))) := by
            apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
            nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_left h5
              (by positivity : 0 ≤ π + 1 + Real.log (1 + total p x))]
      _ = _ := by rw [mul_left_comm, ← Real.exp_add]; ring_nf
  next ht =>
    have he := (drift_le p x t b).trans (mass_bound x t (-p₀*t) (fun j =>
      mul_le_mul_of_nonneg_right (neg_le_neg (hp j).1) (le_of_not_ge ht)))
    refine (mul_le_mul_of_nonneg_left (log_bound_small hs (Real.sin_le_one b) hz he)
      (Real.exp_pos _).le).trans_eq ?_
    rw [show (1 - p₀) * t = t + -p₀*t by ring, Real.exp_add]
    ring

private lemma joint_bound {p : ι → ℝ} (hp : Band p) (x : ι → ℝ) (t : ℝ)
    {b : ℝ} (hb : b ∈ Ioo 0 π) :
    |(F p x (line t b)).im| ≤ major (total p x) t ∧
    ‖F p x (line t b)‖ * Real.sin b ≤ major (total p x) t := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hb.1 hb.2
  have h := major_est hp x t hb
  unfold F
  rw [exp_line]
  constructor
  · rw [mul_assoc, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      abs_mul, abs_of_pos (Real.exp_pos _), Complex.mul_im, rot_re, rot_im,
      Complex.log_re, Complex.log_im]
    apply le_trans _ h
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hs, add_comm]
    gcongr
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one b)
  · rw [norm_mul, norm_mul, rot_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), mul_assoc]
    apply le_trans _ h
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    refine (mul_le_mul_of_nonneg_right (Complex.norm_le_abs_re_add_abs_im _) hs.le).trans ?_
    rw [Complex.log_re, Complex.log_im, add_mul, mul_comm |Real.log _|]
    exact add_le_add le_rfl (mul_le_of_le_one_right (abs_nonneg _) (Real.sin_le_one _))

private lemma horizontal_int {p : ι → ℝ} (hp : Band p) (x : ι → ℝ)
    {b : ℝ} (hb : b ∈ Ioo 0 π) :
    Integrable (fun t => F p x (line t b)) := by
  have hc : Continuous (fun t => F p x (line t b)) := by
    refine continuous_iff_continuousAt.mpr (fun t => ?_)
    have hs : (line t b).im ∈ Ioo 0 π := by simpa [line] using hb
    exact (diff_strip hp x hs).continuousAt.comp (f := fun u => line u b) (by unfold line; fun_prop)
  apply ((major_int (total p x)).div_const (Real.sin b)).mono' hc.aestronglyMeasurable
  exact ae_of_all _ fun t => (le_div_iff₀ (Real.sin_pos_of_pos_of_lt_pi hb.1 hb.2)).mpr
    (joint_bound hp x t hb).2

private lemma vertical_zero {p : ι → ℝ} (hp : Band p) (x : ι → ℝ)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < π)
    {l : Filter ℝ} (hlim : Tendsto (major (total p x)) l (𝓝 0)) :
    Tendsto (fun t => ∫ y in a..b, F p x (line t y)) l (𝓝 0) := by
  obtain ⟨c, hc, hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab)
    Real.continuous_sin.continuousOn
  have hs := Real.sin_pos_of_pos_of_lt_pi (ha.trans_le hc.1) (hc.2.trans_lt hb)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun t => major (total p x) t / Real.sin c * |b - a|) l (𝓝 0)
      from by simpa using (hlim.div_const (Real.sin c)).mul_const |b-a|)
    (Eventually.of_forall fun t => norm_nonneg _) ?_
  refine Eventually.of_forall (fun t => intervalIntegral.norm_integral_le_of_norm_le_const ?_)
  intro y hy
  rw [uIoc_of_le hab] at hy
  have hy' : y ∈ Ioo 0 π := ⟨ha.trans hy.1, hy.2.trans_lt hb⟩
  exact (le_div_iff₀ hs).mpr
    ((mul_le_mul_of_nonneg_left (hm (show y ∈ Icc a b from ⟨hy.1.le,hy.2⟩))
      (norm_nonneg _)).trans (joint_bound hp x t hy').2)

private lemma rotate {p : ι → ℝ} (hp : Band p) (x : ι → ℝ)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < π) :
    (∫ t, F p x (line t a)) = ∫ t, F p x (line t b) := by
  have L := intervalIntegral_tendsto_integral (horizontal_int hp x ⟨ha,hab.trans_lt hb⟩)
    tendsto_neg_atTop_atBot tendsto_id
  have U := intervalIntegral_tendsto_integral (horizontal_int hp x ⟨ha.trans_le hab,hb⟩)
    tendsto_neg_atTop_atBot tendsto_id
  have R := vertical_zero hp x ha hab hb (major_right _)
  have S := (vertical_zero hp x ha hab hb (major_left _)).comp tendsto_neg_atTop_atBot
  have hlim := (((L.sub U).add (R.const_mul I)).sub (S.const_mul I))
  have heq : ∀ T : ℝ, (∫ t in -T..T, F p x (line t a)) - (∫ t in -T..T, F p x (line t b)) +
      I * (∫ y in a..b, F p x (line T y)) - I * (∫ y in a..b, F p x (line (-T) y)) = 0 := by
    intro T
    have hz : DifferentiableOn ℂ (F p x)
        (Complex.reProdIm (uIcc (line (-T) a).re (line T b).re)
          (uIcc (line (-T) a).im (line T b).im)) := by
      intro z hz
      have hi := (Complex.mem_reProdIm.mp hz).2
      simp only [line, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add, uIcc_of_le hab] at hi
      exact (diff_strip hp x ⟨ha.trans_le hi.1, hi.2.trans_lt hb⟩).differentiableWithinAt
    simpa [line, smul_eq_mul] using
      Complex.integral_boundary_rect_eq_zero_of_differentiableOn (F p x) (line (-T) a) (line T b) hz
  have he := tendsto_nhds_unique hlim
    (tendsto_const_nhds.congr (fun T => (heq T).symm))
  simpa [sub_eq_zero] using he

private lemma strict_mass {p x : ι → ℝ} (hp : Band p) (hx : ∃ j, x j ≠ 0) :
    StrictAnti (mass p x) := by
  obtain ⟨j,hj⟩ := hx
  intro t u htu
  refine Finset.sum_lt_sum (fun k _ => ?_) ⟨j, Finset.mem_univ _, ?_⟩
  · have hk : 0 < p k := by linarith [(bounds hp k).1]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left htu.le (neg_nonpos.mpr hk.le)))
      (Real.rpow_nonneg (abs_nonneg _) _)
  · have hk : 0 < p j := by linarith [(bounds hp j).1]
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr
      (mul_lt_mul_of_neg_left htu (neg_lt_zero.mpr hk)))
      (Real.rpow_pos_of_pos (abs_pos.mpr hj) _)

private lemma unit_level {p x : ι → ℝ} (hp : Band p) (hx : ∃ j, x j ≠ 0) :
    ∃ c : ℝ, mass p x c = 1 := by
  obtain ⟨j,hj⟩ := hx
  have ha : 1 ≤ mass p x (Real.log |x j|) := by
    refine le_trans ?_ (Finset.single_le_sum
      (f := term p x (Real.log |x j|)) (fun i _ => term_nonneg p x _ i) (Finset.mem_univ j))
    rw [term_eq, Real.exp_log (abs_pos.mpr hj), abs_div, abs_abs,
      div_self (abs_pos.mpr hj).ne', Real.one_rpow]
  have ht : Tendsto (mass p x) atTop (𝓝 0) := by
    have hh : ∀ k ∈ (Finset.univ : Finset ι), Tendsto (fun t => term p x t k) atTop (𝓝 0) := by
      intro k _
      have hk : -p k < 0 := by linarith [(bounds hp k).1]
      simpa [term] using (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg hk)).const_mul (coeff p x k)
    unfold mass
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ hh
  obtain ⟨u,hu⟩ := (ht.eventually (gt_mem_nhds zero_lt_one)).exists
  have hc : Continuous (mass p x) := by unfold mass term; fun_prop
  exact intermediate_value_univ u (Real.log |x j|) hc ⟨le_of_lt hu,ha⟩

/-- The literal modular infimum, with the same argument order as the parent file. -/
abbrev gauge (p x : ι → ℝ) : ℝ :=
  sInf {r : ℝ | 0 < r ∧ ∑ j, |x j / r| ^ p j ≤ 1}

private lemma gauge_exp {p x : ι → ℝ} (hp : Band p) (hx : ∃ j, x j ≠ 0)
    {c : ℝ} (hc : mass p x c = 1) : gauge p x = Real.exp c := by
  have ha : IsLeast {r : ℝ | 0 < r ∧ ∑ j, |x j / r| ^ p j ≤ 1} (Real.exp c) := by
    refine ⟨⟨Real.exp_pos _, ?_⟩, ?_⟩
    · simpa only [mass, term_eq] using hc.le
    · intro r hr
      by_contra! hn
      have hlt : Real.log r < c := Real.exp_lt_exp.mp (by rwa [Real.exp_log hr.1])
      have h := strict_mass hp hx hlt
      rw [hc] at h
      simp only [mass, term_eq, Real.exp_log hr.1] at h
      exact h.not_ge hr.2
  exact ha.csInf_eq

private lemma cut_limit (p x : ι → ℝ) (t : ℝ) :
    Tendsto (fun b => cut p x (line t b)) (𝓝[>] 0) (𝓝 ((1 - mass p x t : ℝ) : ℂ)) := by
  have hc : Continuous (fun b => cut p x (line t b)) := by unfold cut line; fun_prop
  have h : cut p x (line t 0) = ((1 - mass p x t : ℝ) : ℂ) := by
    simp only [cut_eq, drift, mul_zero, rot_zero, mul_one, mass, Complex.ofReal_sub,
      Complex.ofReal_one, Complex.ofReal_sum]
  rw [← h]
  exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds

private lemma arg_limit {p : ι → ℝ} (hp : Band p) (x : ι → ℝ) {t : ℝ}
    (ht : mass p x t ≠ 1) :
    Tendsto (fun b => (cut p x (line t b)).arg) (𝓝[>] 0)
      (𝓝 (if 1 < mass p x t then π else 0)) := by
  rcases lt_or_gt_of_ne ht with h | h
  · have hs : ((1 - mass p x t : ℝ) : ℂ) ∈ Complex.slitPlane :=
      Or.inl (by rw [Complex.ofReal_re]; linarith)
    rw [if_neg h.not_gt]
    simpa only [Function.comp_def, Complex.arg_ofReal_of_nonneg (sub_nonneg.mpr h.le)]
      using (Complex.continuousAt_arg hs).tendsto.comp (cut_limit p x t)
  · rw [if_pos h]
    have hr : ((1 - mass p x t : ℝ) : ℂ).re < 0 := by rw [Complex.ofReal_re]; linarith
    apply (Complex.tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero hr
      (Complex.ofReal_im _)).comp
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (cut_limit p x t)
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos Real.pi_pos))] with b hb hb'
    change 0 < b at hb
    change b < π/2 at hb'
    rw [cut_eq, Complex.sub_im, Complex.one_im, sub_nonneg, drift, Complex.im_sum]
    refine Finset.sum_nonpos (fun j _ => ?_)
    rw [Complex.mul_im, Complex.ofReal_im, zero_mul, add_zero, Complex.ofReal_re, rot_im]
    refine mul_nonpos_of_nonneg_of_nonpos (term_nonneg p x _ _) ?_
    have hj := bounds hp j
    apply Real.sin_nonpos_of_nonpos_of_neg_pi_le <;>
      nlinarith [mul_le_mul_of_nonneg_right hj.2 hb.le]

private lemma jump {p : ι → ℝ} (hp : Band p) (x : ι → ℝ) {t : ℝ}
    (ht : mass p x t ≠ 1) :
    Tendsto (fun b => (F p x (line t b)).im) (𝓝[>] 0)
      (𝓝 (Real.exp t * (if 1 < mass p x t then π else 0))) := by
  have hc : Tendsto (fun b => Complex.exp (line t b)) (𝓝[>] 0) (𝓝 (Real.exp t : ℂ)) := by
    have h : Continuous (fun b => Complex.exp (line t b)) := by unfold line; fun_prop
    simpa only [exp_line, rot_zero, mul_one] using ((h.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
  have hne : ‖((1 - mass p x t : ℝ) : ℂ)‖ ≠ 0 := by
    rw [norm_ne_zero_iff, Complex.ofReal_ne_zero]
    exact sub_ne_zero.mpr (Ne.symm ht)
  have hl := (Real.continuousAt_log hne).tendsto.comp (cut_limit p x t).norm
  have h := (((Complex.continuous_re.tendsto _).comp hc).mul (arg_limit hp x ht)).add
    (((Complex.continuous_im.tendsto _).comp hc).mul hl)
  simpa only [F, Complex.mul_im, Complex.log_re, Complex.log_im, Function.comp_def,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] using h

private lemma im_int {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℂ}
    (hf : Integrable f μ) : (∫ t, (f t).im ∂μ) = (∫ t, f t ∂μ).im := integral_im hf

private lemma log_strip_identity {p : ι → ℝ} (hp : Band p) (x : ι → ℝ) :
    (∫ t, F p x (line t beta)).im = π * gauge p x := by
  by_cases hx : ∃ j, x j ≠ 0
  · obtain ⟨c,hc⟩ := unit_level hp hx
    let q : ℝ → ℝ := (Iic c).indicator fun t => π * Real.exp t
    have hlim : Tendsto (fun b => ∫ t, (F p x (line t b)).im) (𝓝[>] 0) (𝓝 (∫ t, q t)) := by
      have hpos : ∀ᶠ b in 𝓝[>] (0 : ℝ), b ∈ Ioo 0 π := Ioo_mem_nhdsGT Real.pi_pos
      refine tendsto_integral_filter_of_dominated_convergence (major (total p x))
        (hpos.mono (fun b hb => (horizontal_int hp x hb).im.aestronglyMeasurable))
        (hpos.mono (fun b hb => ae_of_all _ fun t => ?_)) (major_int _) ?_
      · rw [Real.norm_eq_abs]
        exact (joint_bound hp x t hb).1
      · filter_upwards [volume.ae_ne c] with t ht
        have hm := strict_mass hp hx
        have hne : mass p x t ≠ 1 := fun he => ht (hm.injective (he.trans hc.symm))
        have hev : 1 < mass p x t ↔ t ≤ c := by
          rw [← hc, hm.lt_iff_gt, le_iff_lt_or_eq, or_iff_left ht]
        simpa only [q, indicator, mem_Iic, ← hev, mul_ite, mul_zero, mul_comm π]
          using jump hp x hne
    have hconst : ∀ᶠ b in 𝓝[>] (0 : ℝ),
        (∫ t, (F p x (line t b)).im) = (∫ t, F p x (line t beta)).im := by
      filter_upwards [Ioo_mem_nhdsGT beta_mem.1] with b hb
      have hh := beta_mem.2
      rw [im_int (horizontal_int hp x ⟨hb.1, hb.2.trans hh⟩),
          rotate hp x hb.1 hb.2.le hh]
    have hl' : Tendsto (fun _ : ℝ => (∫ t, F p x (line t beta)).im)
        (𝓝[>] 0) (𝓝 (∫ t, q t)) := hlim.congr' hconst
    have he := tendsto_nhds_unique tendsto_const_nhds hl'
    rw [he, gauge_exp hp hx hc]
    unfold q
    rw [integral_indicator measurableSet_Iic, integral_const_mul, integral_exp_Iic]
  · push Not at hx
    have hp0 : ∀ j, p j ≠ 0 := fun j => by linarith [(bounds hp j).1]
    have he : gauge p x = 0 := by
      have hs : {r : ℝ | 0 < r ∧ ∑ j, |x j / r| ^ p j ≤ 1} = Ioi 0 := by
        ext r
        simp [hx, fun j => Real.zero_rpow (hp0 j)]
      rw [gauge, hs, csInf_Ioi]
    simp [he, F, cut, coeff, hx, fun j => Real.zero_rpow (hp0 j)]

/-- The complex Frullani identity on the closed right half-plane.
The inner difference is taken before division by the integration variable. -/
theorem frullani {z : ℂ} (hz : 0 ≤ z.re) :
    (∫ v : ℝ in Ioi 0, (Real.exp (-v) : ℂ) / v * (1 - Complex.exp (-(v : ℂ) * z))) =
      Complex.log (1 + z) := by
  let f : ℝ → ℝ → ℂ := fun v t => Complex.exp (-(1 + (t : ℂ)*z) * v)
  have hr (t : ℝ) (ht : t ∈ Ioc 0 1) : (-(1 + (t : ℂ)*z)).re ≤ -1 := by
    simp only [Complex.neg_re, Complex.add_re, Complex.one_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    linarith [mul_nonneg ht.1.le hz]
  have hf : Integrable (Function.uncurry f)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioc 0 1))) := by
    have hi : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc 0 1) := by
      exact integrableOn_const (by simp [Real.volume_Ioc])
    refine ((integrableOn_exp_neg_Ioi 0).mul_prod hi).mono'
      (by unfold Function.uncurry f; fun_prop) ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioc)] with y hy
    change ‖f y.1 y.2‖ ≤ Real.exp (-y.1) * 1
    dsimp only [f]
    rw [Complex.norm_exp, mul_one, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, Real.exp_le_exp]
    simpa only [neg_one_mul] using mul_le_mul_of_nonneg_right (hr y.2 hy.2) (mem_Ioi.mp hy.1).le
  have he (v : ℝ) (hv : v ∈ Ioi 0) :
      (Real.exp (-v) : ℂ) / v * (1 - Complex.exp (-(v : ℂ) * z)) = z * ∫ t in Ioc 0 1, f v t := by
    by_cases h : z = 0
    · simp [h]
    have hv' : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mem_Ioi.mp hv).ne'
    have hh : f v = fun t : ℝ => (Real.exp (-v) : ℂ) * Complex.exp ((-(v : ℂ) * z) * t) := by
      funext t
      dsimp only [f]
      rw [Complex.ofReal_exp, Complex.ofReal_neg, ← Complex.exp_add]
      congr 1
      ring
    rw [hh, ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
      integral_exp_mul_complex (mul_ne_zero (neg_ne_zero.mpr hv') h),
      Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero, Complex.exp_zero]
    field_simp
    ring
  have hs : 1 + z ∈ Complex.slitPlane := Or.inl (by
    simp only [Complex.add_re, Complex.one_re]; linarith)
  rw [setIntegral_congr_fun measurableSet_Ioi he, integral_const_mul,
    integral_integral_swap hf, Complex.log_eq_integral hs, intervalIntegral.integral_of_le zero_le_one]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc (fun t ht => ?_)
  unfold f
  rw [integral_exp_mul_complex_Ioi ((hr t ht).trans_lt (by norm_num)) 0, Complex.ofReal_zero,
    mul_zero, Complex.exp_zero, Complex.real_smul, neg_div_neg_eq, one_div]

private lemma exp_diff {z : ℂ} (hz : 0 ≤ z.re) :
    ‖1 - Complex.exp (-z)‖ ≤ min 2 ‖z‖ := by
  have hb (t : ℝ) (ht : 0 ≤ t) : ‖Complex.exp ((t : ℂ) * -z)‖ ≤ 1 := by
    rw [Complex.norm_exp, Real.exp_le_one_iff, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.neg_re]
    exact mul_nonpos_of_nonneg_of_nonpos ht (neg_nonpos.mpr hz)
  refine le_min ?_ ?_
  · have h := hb 1 zero_le_one
    rw [Complex.ofReal_one, one_mul] at h
    exact (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  · have hd (t : ℝ) :
        HasDerivAt (fun q : ℝ => Complex.exp ((q : ℂ) * -z))
          (Complex.exp ((t : ℂ) * -z) * -z) t := by
      simpa using (((hasDerivAt_id (t : ℂ)).mul_const (-z)).comp_ofReal).cexp
    have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
      (fun t _ => (hd t).hasDerivWithinAt) (C := ‖z‖) (fun t ht => by
        rw [norm_mul, norm_neg]
        exact mul_le_of_le_one_left (norm_nonneg _) (hb t ht.1))
    rw [norm_sub_rev]
    simpa using h

/-- The scalar comparison integral in (5). -/
def B (q : ℝ) : ℝ := ∫ t : ℝ in Ioi 0, min 2 (t ^ (-q))

private lemma B_aux {q : ℝ} (hq : 1 < q) :
    IntegrableOn (fun t : ℝ => min 2 (t ^ (-q))) (Ioi 0) ∧ B q ≤ 2 + 1 / (q - 1) := by
  let g := fun t : ℝ => min 2 (t ^ (-q))
  have ha : IntegrableOn (fun _ : ℝ => (2 : ℝ)) (Ioc 0 1) :=
    integrableOn_const (by simp [Real.volume_Ioc])
  have hb := integrableOn_Ioi_rpow_of_lt (a := -q) (by linarith) (c := 1) zero_lt_one
  have hm (t : ℝ) (ht : 0 < t) : ‖g t‖ = g t :=
    Real.norm_of_nonneg (le_min (by norm_num) (Real.rpow_nonneg ht.le _))
  have hac : IntegrableOn g (Ioc 0 1) := by
    refine ha.mono' (by unfold g; fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [hm t ht.1]
    exact min_le_left _ _
  have hbc : IntegrableOn g (Ioi 1) := by
    refine hb.mono' (by unfold g; fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [hm t (zero_lt_one.trans ht)]
    exact min_le_right _ _
  constructor
  · rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1), integrableOn_union]
    exact ⟨hac, hbc⟩
  · change (∫ t in Ioi (0 : ℝ), g t) ≤ _
    rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1),
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hac hbc]
    refine add_le_add ((integral_mono hac ha (fun _ => min_le_left _ _)).trans_eq ?_)
      ((integral_mono hbc hb (fun _ => min_le_right _ _)).trans_eq ?_)
    · simp [Real.volume_real_Ioc]
    · rw [integral_Ioi_rpow_of_lt (by linarith : -q < -1) zero_lt_one, Real.one_rpow,
        show -q + 1 = -(q - 1) by ring, neg_div_neg_eq]

/-- Uniform explicit constant for every exponent in the proposed band. -/
theorem B_bound {q : ℝ} (hq : p₀ ≤ q) : B q ≤ 2 + 1 / (q - 1) ∧
    2 + 1 / (q - 1) ≤ 2 + 10^8 := by
  unfold p₀ at hq
  refine ⟨(B_aux (by linarith : 1 < q)).2, add_le_add le_rfl ?_⟩
  rw [div_le_iff₀ (by linarith : 0 < q - 1)]
  linarith

private def cap (q a y t : ℝ) : ℝ := min 2 (a * |y / t| ^ q)

private lemma cap_scale {q a : ℝ} (hq : 1 < q) (ha : 0 < a) (y : ℝ) :
    IntegrableOn (cap q a y) (Ioi 0) ∧
    (∫ t in Ioi 0, cap q a y t) = |y| * a ^ q⁻¹ * B q := by
  have hq0 : q ≠ 0 := by linarith
  by_cases hy : y = 0
  · have he : cap q a y = fun _ => 0 := by funext t; simp [hy, cap, Real.zero_rpow hq0]
    rw [he]
    simp [hy]
  let d := |y| * a ^ q⁻¹
  have hd : 0 < d := mul_pos (abs_pos.mpr hy) (Real.rpow_pos_of_pos ha _)
  have he : EqOn (fun u => cap q a y (d*u)) (fun u => min 2 (u ^ (-q))) (Ioi 0) := by
    intro u hu
    have hu' := mem_Ioi.mp hu
    dsimp only [cap]
    congr 1
    rw [abs_div, abs_of_pos (mul_pos hd hu'), Real.div_rpow (abs_nonneg _) (mul_pos hd hu').le,
      Real.mul_rpow hd.le hu'.le, Real.rpow_neg hu'.le]
    unfold d
    rw [Real.mul_rpow (abs_nonneg _) (Real.rpow_pos_of_pos ha _).le, Real.rpow_inv_rpow ha.le hq0]
    have hn := Real.rpow_pos_of_pos (abs_pos.mpr hy) q
    field_simp
  constructor
  · have h := (integrableOn_Ioi_comp_mul_left_iff (cap q a y) 0 hd).mp
      ((B_aux hq).1.congr_fun he.symm measurableSet_Ioi)
    simpa only [mul_zero] using h
  · have h := integral_comp_mul_left_Ioi' (cap q a y) 0 hd
    rw [mul_zero, setIntegral_congr_fun measurableSet_Ioi he, smul_eq_mul] at h
    exact h.symm

/-- Mixed modular with complex coefficients. Only the scalar scale is integrated here. -/
def modular (p x : ι → ℝ) (a : ι → ℂ) (r : ℝ) : ℂ :=
  ∑ j, a j * ((|x j / r| ^ p j : ℝ) : ℂ)

def kernel (p x : ι → ℝ) (a : ι → ℂ) (r : ℝ) : ℂ :=
  1 - Complex.exp (-modular p x a r)

private lemma modular_re (p x : ι → ℝ) {a : ι → ℂ} (ha : ∀ j, 0 ≤ (a j).re) (r : ℝ) :
    0 ≤ (modular p x a r).re := by
  rw [modular, Complex.re_sum]
  refine Finset.sum_nonneg fun j _ => ?_
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  exact mul_nonneg (ha j) (Real.rpow_nonneg (abs_nonneg _) _)

private lemma kernel_le (p x : ι → ℝ) {a : ι → ℂ} (ha : ∀ j, 0 ≤ (a j).re) (r : ℝ) :
    ‖kernel p x a r‖ ≤ ∑ j, cap (p j) ‖a j‖ (x j) r := by
  let d := fun j => ‖a j‖ * |x j / r| ^ p j
  have hd (j : ι) : 0 ≤ d j :=
    mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)
  refine (exp_diff (modular_re p x ha r)).trans ?_
  change _ ≤ ∑ j, min 2 (d j)
  by_cases h : ∀ j, d j ≤ 2
  · simp_rw [fun j => min_eq_right (h j)]
    refine (min_le_right _ _).trans ((norm_sum_le _ _).trans ?_)
    refine Finset.sum_le_sum (fun j _ => ?_)
    rw [norm_mul, Complex.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  · push Not at h
    obtain ⟨j,hj⟩ := h
    refine (min_le_left _ _).trans (le_trans ?_ (Finset.single_le_sum
      (f := fun k => min 2 (d k)) (fun k _ => le_min (by norm_num) (hd k)) (Finset.mem_univ j)))
    exact le_min le_rfl hj.le

/-- Absolute convergence with the anisotropic scale of each coordinate retained. -/
theorem kernel_integral {p : ι → ℝ} (hp : ∀ j, 1 < p j) (x : ι → ℝ)
    {a : ι → ℂ} (ha : ∀ j, 0 ≤ (a j).re) (hne : ∀ j, a j ≠ 0) :
    IntegrableOn (kernel p x a) (Ioi 0) ∧
    (∫ r in Ioi 0, ‖kernel p x a r‖) ≤ ∑ j, |x j| * ‖a j‖ ^ (p j)⁻¹ * B (p j) := by
  have hi := fun j => cap_scale (hp j) (norm_pos_iff.mpr (hne j)) (x j)
  have hh := integrable_finsetSum Finset.univ (fun j _ => (hi j).1)
  have h : IntegrableOn (kernel p x a) (Ioi 0) :=
    hh.mono' (by apply Measurable.aestronglyMeasurable; unfold kernel modular; fun_prop) (ae_of_all _ (kernel_le p x ha))
  refine ⟨h, (integral_mono h.norm hh (kernel_le p x ha)).trans_eq ?_⟩
  rw [integral_finsetSum Finset.univ (fun j _ => (hi j).1)]
  exact Finset.sum_congr rfl fun j _ => (hi j).2

/-- Principal-angle continuation in polar coordinates. The arguments π and −π
are kept separate so there is no implicit identification across the cut. -/
def delta (q : ℝ) := 1 - alpha * q
def unitCoeff (p : ι → ℝ) (b : ℝ) (j : ι) := rot (b * delta (p j))
def bankCoeff (p : ι → ℝ) (b v : ℝ) (j : ι) : ℂ :=
  (v ^ delta (p j) : ℝ) * unitCoeff p b j
def prefactor (b v : ℝ) : ℂ := (v ^ (alpha - 1) : ℝ) * rot (b * (alpha - 1))
def L (p x : ι → ℝ) (b v : ℝ) : ℂ :=
  prefactor b v * ∫ r in Ioi 0, kernel p x (bankCoeff p b v) r
def H (p x : ι → ℝ) (v : ℝ) : ℝ := -(L p x π v).im / π

omit [Fintype ι] in
theorem angle_bound {p : ι → ℝ} (hp : Band p) {b : ℝ} (hb : |b| ≤ π) (j : ι) :
    |b * delta (p j)| < 4 / 10^18 := by
  have hj := hp j
  unfold p₀ p₁ at hj
  have hd : |delta (p j)| ≤ 1 / 10^18 := by
    rw [abs_le]; unfold delta alpha p₀
    constructor <;> linarith [hj.1,hj.2]
  rw [abs_mul]
  exact (mul_le_mul hb hd (abs_nonneg _) Real.pi_pos.le).trans_lt
    (by linarith [Real.pi_lt_four])

omit [Fintype ι] in
private lemma unit_re {p : ι → ℝ} (hp : Band p) {b : ℝ} (hb : |b| ≤ π) (j : ι) :
    0 ≤ (unitCoeff p b j).re := by
  rw [unitCoeff, rot_re]
  apply Real.cos_nonneg_of_mem_Icc
  exact abs_le.mp ((angle_bound hp hb j).le.trans (by linarith [Real.pi_gt_three]))

omit [Fintype ι] in
private lemma bank_norm (p : ι → ℝ) (b : ℝ) {v : ℝ} (hv : 0 < v) (j : ι) :
    ‖bankCoeff p b v j‖ = v ^ delta (p j) := by
  rw [bankCoeff, unitCoeff, norm_mul, rot_norm, mul_one,
    Complex.norm_of_nonneg (Real.rpow_nonneg hv.le _)]

private lemma pref_norm (b : ℝ) {v : ℝ} (hv : 0 < v) :
    ‖prefactor b v‖ = v ^ (alpha - 1) := by
  rw [prefactor, norm_mul, rot_norm, mul_one, Complex.norm_of_nonneg (Real.rpow_nonneg hv.le _)]

private lemma bank_int {p : ι → ℝ} (hp : Band p) (x : ι → ℝ)
    {b v : ℝ} (hb : |b| ≤ π) (hv : 0 < v) :
    IntegrableOn (kernel p x (bankCoeff p b v)) (Ioi 0) ∧
    (∫ r in Ioi 0, ‖kernel p x (bankCoeff p b v) r‖) ≤
      ∑ j, |x j| * ‖bankCoeff p b v j‖ ^ (p j)⁻¹ * B (p j) := by
  refine kernel_integral (fun j => (bounds hp j).1) x ?_ ?_
  · intro j
    rw [bankCoeff, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonneg (Real.rpow_nonneg hv.le _) (unit_re hp hb j)
  · intro j
    rw [← norm_pos_iff, bank_norm p b hv]
    exact Real.rpow_pos_of_pos hv _

/-- The absolute estimate (5), including the prefactor, on every ray up to both banks. -/
theorem cut_bound {p : ι → ℝ} (hp : Band p) (x : ι → ℝ)
    {b v : ℝ} (hb : |b| ≤ π) (hv : 0 < v) :
    IntegrableOn (kernel p x (bankCoeff p b v)) (Ioi 0) ∧
    ‖L p x b v‖ ≤ ‖prefactor b v‖ * (∫ r in Ioi 0, ‖kernel p x (bankCoeff p b v) r‖) ∧
    ‖prefactor b v‖ * (∫ r in Ioi 0, ‖kernel p x (bankCoeff p b v) r‖) ≤
      ∑ j, |x j| * B (p j) * v ^ ((p j)⁻¹ - 1) := by
  obtain ⟨hi,he⟩ := bank_int hp x hb hv
  refine ⟨hi, ?_, (mul_le_mul_of_nonneg_left he (norm_nonneg _)).trans_eq ?_⟩
  · rw [L, norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (norm_nonneg _)
  rw [Finset.mul_sum, pref_norm b hv]
  apply Finset.sum_congr rfl
  intro j _
  have hn : p j ≠ 0 := by linarith [(bounds hp j).1]
  have hpow : v ^ (alpha - 1) * (v ^ delta (p j)) ^ (p j)⁻¹ = v ^ ((p j)⁻¹ - 1) := by
    rw [← Real.rpow_mul hv.le, ← Real.rpow_add hv]
    congr 1
    unfold delta
    field_simp
    ring
  rw [bank_norm p b hv, ← hpow]
  ring

open scoped ComplexConjugate in
private lemma rot_neg (b : ℝ) : rot (-b) = conj (rot b) := by
  simp only [rot, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
    Complex.ofReal_neg, neg_mul, mul_neg]

open scoped ComplexConjugate in
/-- The opposite bank is the conjugate. In particular, it gives the opposite imaginary sign. -/
theorem bank_conj (p x : ι → ℝ) (b v : ℝ) : L p x (-b) v = conj (L p x b v) := by
  simp only [L, prefactor, kernel, modular, bankCoeff, unitCoeff, neg_mul, rot_neg,
    map_mul, Complex.conj_ofReal, ← integral_conj, map_sub, map_one, ← Complex.exp_conj,
    map_neg, map_sum]

private lemma rot_pi : rot π = -1 := Complex.exp_pi_mul_I

omit [Fintype ι] in
private lemma phase_eq (p : ι → ℝ) (j : ι) :
    unitCoeff p π j = -rot (-p j * beta) := by
  rw [unitCoeff, show π * delta (p j) = π + -p j * beta by unfold delta beta; ring,
    rot_add, rot_pi, neg_one_mul]

private lemma orient : rot beta = -rot (π * (alpha - 1)) := by
  rw [show beta = π + π * (alpha - 1) by unfold beta; ring, rot_add, rot_pi, neg_one_mul]

private lemma log_substitution (p x : ι → ℝ) :
    (∫ t, F p x (line t beta)) =
    rot beta * ∫ r in Ioi 0, Complex.log (1 + modular p x (unitCoeff p π) r) := by
  let g := fun r => Complex.log (1 + modular p x (unitCoeff p π) r)
  have h := integral_image_eq_integral_deriv_smul_of_monotoneOn MeasurableSet.univ
    (fun t _ => (Real.hasDerivAt_exp t).hasDerivWithinAt) (Real.exp_strictMono.monotone.monotoneOn univ) g
  rw [image_univ, Real.range_exp, setIntegral_univ] at h
  change _ = rot beta * ∫ r in Ioi 0, g r
  rw [h, ← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun t => ?_
  have he : modular p x (unitCoeff p π) (Real.exp t) = -drift p x t beta := by
    rw [modular, drift, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [phase_eq, term_eq, neg_mul, mul_comm]
  dsimp only [F, g]
  rw [exp_line, cut_eq, he, ← sub_eq_add_neg, Complex.real_smul]
  ring

/-- The exponential damping of the complete density inside (4). -/
def damped (p x : ι → ℝ) (b v r : ℝ) : ℂ :=
  (Real.exp (-v) : ℂ) * prefactor b v * kernel p x (bankCoeff p b v) r

/-- The density before making the v-dependent change of radial scale. -/
def direct (p x : ι → ℝ) (b v r : ℝ) : ℂ :=
  (Real.exp (-v) : ℂ) / v * kernel p x (fun j => (v : ℂ) * unitCoeff p b j) r

private abbrev posVol := volume.restrict (Ioi (0 : ℝ))
private def boundV (p x : ι → ℝ) (v : ℝ) : ℝ :=
  ∑ j, |x j| * B (p j) * (Real.exp (-v) * v ^ ((p j)⁻¹ - 1))

private lemma boundV_int {p : ι → ℝ} (hp : Band p) (x : ι → ℝ) :
    IntegrableOn (boundV p x) (Ioi 0) := by
  unfold boundV
  refine integrable_finsetSum Finset.univ (fun j _ => ?_)
  have hj : 0 < p j := by linarith [(bounds hp j).1]
  exact (Real.GammaIntegral_convergent (inv_pos.mpr hj)).const_mul _

private lemma prod_int {p : ι → ℝ} (hp : Band p) (x : ι → ℝ) (f : ℝ → ℝ → ℂ)
    (hm : Measurable (Function.uncurry f))
    (he : ∀ v : ℝ, 0 < v → IntegrableOn (f v) (Ioi 0) ∧
      (∫ r in Ioi 0, ‖f v r‖) ≤ boundV p x v) :
    Integrable (Function.uncurry f) (posVol.prod posVol) := by
  have h : AEStronglyMeasurable (Function.uncurry f) (posVol.prod posVol) :=
    hm.aestronglyMeasurable
  apply (integrable_prod_iff h).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    exact (he v hv).1
  · refine (boundV_int hp x).mono' h.norm.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    exact (he v hv).2

/-- Absolute Fubini for (4) with the damping from (7), on either bank or any intermediate ray. -/
theorem damped_integrable {p : ι → ℝ} (hp : Band p) (x : ι → ℝ)
    {b : ℝ} (hb : |b| ≤ π) :
    Integrable (Function.uncurry (damped p x b))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  refine prod_int hp x _ ?_ (fun v hv => ?_)
  · unfold Function.uncurry damped prefactor kernel modular bankCoeff
    fun_prop
  have h := cut_bound hp x hb hv
  refine ⟨h.1.const_mul _, ?_⟩
  unfold damped
  simp_rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos (-v)).le]
  rw [integral_const_mul, mul_assoc]
  refine (mul_le_mul_of_nonneg_left h.2.2 (Real.exp_pos _).le).trans_eq ?_
  unfold boundV
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Absolute Fubini for the direct Frullani form of the same scalar integral. -/
theorem direct_integrable {p : ι → ℝ} (hp : Band p) (x : ι → ℝ)
    {b : ℝ} (hb : |b| ≤ π) :
    Integrable (Function.uncurry (direct p x b))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  refine prod_int hp x _ ?_ (fun v hv => ?_)
  · unfold Function.uncurry direct kernel modular
    fun_prop
  let a : ι → ℂ := fun j => (v : ℂ) * unitCoeff p b j
  have hn (j : ι) : ‖a j‖ = v := by
    dsimp only [a, unitCoeff]
    rw [norm_mul, Complex.norm_of_nonneg hv.le, rot_norm, mul_one]
  have hr (j : ι) : 0 ≤ (a j).re := by
    dsimp only [a]
    rw [Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.ofReal_re]
    exact mul_nonneg hv.le (unit_re hp hb j)
  have h := kernel_integral (fun j => (bounds hp j).1) x hr
    (fun j => norm_pos_iff.mp ((hn j).symm ▸ hv : 0 < ‖a j‖))
  refine ⟨h.1.const_mul _, ?_⟩
  change (∫ r in Ioi 0, ‖(Real.exp (-v) : ℂ) / v * kernel p x a r‖) ≤ _
  simp_rw [norm_mul, norm_div, Complex.norm_of_nonneg (Real.exp_pos (-v)).le,
    Complex.norm_of_nonneg hv.le]
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left h.2 (by positivity)).trans_eq ?_
  unfold boundV
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hn, Real.rpow_sub_one hv.ne']
  ring

private lemma direct_log {p : ι → ℝ} (hp : Band p) (x : ι → ℝ)
    {b : ℝ} (hb : |b| ≤ π) (r : ℝ) :
    (∫ v in Ioi 0, direct p x b v r) = Complex.log (1 + modular p x (unitCoeff p b) r) := by
  rw [← frullani (modular_re p x (unit_re hp hb) r)]
  refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
  have he : modular p x (fun j => (v : ℂ) * unitCoeff p b j) r =
      v * modular p x (unitCoeff p b) r := by
    simp only [modular, Finset.mul_sum, mul_assoc]
  dsimp only [direct, kernel]
  rw [he, neg_mul]

private lemma modular_scale (p x : ι → ℝ) (b : ℝ) {v : ℝ} (hv : 0 < v) (r : ℝ) :
    modular p x (fun j => (v : ℂ) * unitCoeff p b j) (v ^ alpha * r) =
      modular p x (bankCoeff p b v) r := by
  apply Finset.sum_congr rfl
  intro j _
  have hd := Real.rpow_pos_of_pos hv alpha
  have he : |x j / (v ^ alpha * r)| ^ p j =
      |x j / r| ^ p j / (v ^ alpha) ^ p j := by
    rw [div_mul_eq_div_div_swap, abs_div, abs_of_pos hd,
      Real.div_rpow (abs_nonneg _) hd.le]
  rw [he, bankCoeff, delta, Real.rpow_sub hv, Real.rpow_one, Real.rpow_mul hv.le,
      Complex.ofReal_div, Complex.ofReal_div]
  ring

/-- The factor of v^α in the radial Jacobian and the factor of 1/v from Frullani
leave v^(α−1). This identity keeps the full complex differential on the last ray. -/
theorem scale_identity (p x : ι → ℝ) (b : ℝ) {v : ℝ} (hv : 0 < v) :
    rot (b * alpha) * (∫ r in Ioi 0, direct p x b v r) =
    rot b * ((Real.exp (-v) : ℂ) * L p x b v) := by
  have hd := Real.rpow_pos_of_pos hv alpha
  have h := integral_comp_mul_left_Ioi' (direct p x b v) 0 hd
  rw [mul_zero, Complex.real_smul] at h
  have he : (fun r => direct p x b v (v ^ alpha * r)) =
      fun r => (Real.exp (-v) : ℂ) / v * kernel p x (bankCoeff p b v) r := by
    funext r
    dsimp only [direct, kernel]
    rw [modular_scale p x b hv r]
  rw [← h, he, integral_const_mul, L, prefactor, Real.rpow_sub_one hv.ne', Complex.ofReal_div,
    show b * alpha = b + b * (alpha - 1) by ring, rot_add]
  ring

/-- The integrability needed to take the imaginary part outside the integral in (7). -/
theorem L_integrable {p : ι → ℝ} (hp : Band p) (x : ι → ℝ)
    {b : ℝ} (hb : |b| ≤ π) :
    IntegrableOn (fun v => (Real.exp (-v) : ℂ) * L p x b v) (Ioi 0) := by
  have hi := (damped_integrable hp x hb).integral_prod_left
  simpa only [IntegrableOn, Function.uncurry, damped, integral_const_mul, mul_assoc, L] using hi

private lemma upper_le : |π| ≤ π := (abs_of_pos Real.pi_pos).le

private lemma contour_is_bank {p : ι → ℝ} (hp : Band p) (x : ι → ℝ) :
    (∫ t, F p x (line t beta)) = -(∫ v in Ioi 0, (Real.exp (-v) : ℂ) * L p x π v) := by
  calc
    _ = rot beta * ∫ r in Ioi 0, ∫ v in Ioi 0, direct p x π v r := by
      rw [log_substitution]
      simp_rw [direct_log hp x upper_le]
    _ = rot beta * ∫ v in Ioi 0, ∫ r in Ioi 0, direct p x π v r := by
      rw [integral_integral_swap (direct_integrable hp x upper_le)]
    _ = _ := by
      rw [← integral_const_mul, ← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioi (fun v hv => ?_)
      simpa only [rot_pi, neg_one_mul] using scale_identity p x π (mem_Ioi.mp hv)

/-- Formula (7), for the actual varying powers and the literal finite infimum. -/
theorem finiteGauge_inversion {p : ι → ℝ} (hp : Band p) (x : ι → ℝ) :
    gauge p x = ∫ v in Ioi 0, Real.exp (-v) * H p x v := by
  have h := log_strip_identity hp x
  rw [contour_is_bank hp x, Complex.neg_im] at h
  have hi := L_integrable hp x upper_le
  calc
    _ = -(∫ v in Ioi 0, (Real.exp (-v) : ℂ) * L p x π v).im / π := by
      rw [h, mul_div_cancel_left₀ _ Real.pi_ne_zero]
    _ = _ := by
      rw [← im_int hi, ← integral_neg, ← integral_div]
      refine setIntegral_congr_fun measurableSet_Ioi (fun v _ => ?_)
      rw [Complex.im_ofReal_mul, H]
      ring

/-- The right-hand side of (7) is absolutely convergent. -/
theorem H_integrable {p : ι → ℝ} (hp : Band p) (x : ι → ℝ) :
    IntegrableOn (fun v => Real.exp (-v) * H p x v) (Ioi 0) := by
  refine ((L_integrable hp x upper_le).im.neg.div_const π).congr (ae_of_all _ fun v => ?_)
  simp only [Pi.neg_apply, RCLike.im_to_complex, Complex.im_ofReal_mul, H]
  ring

/-- Either bank gives the same value once the orientation is accounted for. -/
theorem lower_inversion {p : ι → ℝ} (hp : Band p) (x : ι → ℝ) :
    gauge p x = ∫ v in Ioi 0, Real.exp (-v) * ((L p x (-π) v).im / π) := by
  simp only [bank_conj, Complex.conj_im]
  exact finiteGauge_inversion hp x

/-- The phase entering the sign argument of the Fourier step, prior to multiplying densities. -/
theorem upper_phase (v : ℝ) :
    prefactor π v = (v ^ (alpha - 1) : ℝ) * Complex.exp (((-(π * (1 - alpha)) : ℝ) : ℂ) * I) ∧
    prefactor (-π) v = (v ^ (alpha - 1) : ℝ) * Complex.exp (((π * (1 - alpha) : ℝ) : ℂ) * I) ∧
    rot beta = -rot (π * (alpha - 1)) := by
  refine ⟨?_, ?_, orient⟩
  · rw [prefactor, rot, show π * (alpha - 1) = -(π * (1 - alpha)) by ring]
  · rw [prefactor, rot, show -π * (alpha - 1) = π * (1 - alpha) by ring]

/-- This includes the empty index set, with no distinguished nonzero coordinate. -/
theorem vanishing {p : ι → ℝ} (hp : Band p) {x : ι → ℝ} (hx : ∀ j, x j = 0) :
    gauge p x = 0 ∧ (∀ b v, L p x b v = 0) ∧ (∀ v, H p x v = 0) := by
  have hp0 : ∀ j, p j ≠ 0 := fun j => by linarith [(bounds hp j).1]
  have h : ∀ b v, L p x b v = 0 := by
    intro b v
    simp [L, kernel, modular, hx, fun j => Real.zero_rpow (hp0 j)]
  refine ⟨?_, h, fun v => by simp [H, h]⟩
  rw [finiteGauge_inversion hp x]
  simp [H, h]

omit [Fintype ι] in
/-- No wrapping occurs. The argument is a principal value even on the two boundary rays. -/
theorem coefficient_phase {p : ι → ℝ} (hp : Band p) {b v : ℝ}
    (hb : |b| ≤ π) (hv : 0 < v) (j : ι) :
    ‖bankCoeff p b v j‖ = v ^ delta (p j) ∧
    (bankCoeff p b v j).arg = b * delta (p j) ∧
    |(bankCoeff p b v j).arg| < 4 / 10^18 := by
  have h := angle_bound hp hb j
  have hs := abs_lt.mp (h.trans (by linarith [Real.pi_gt_three] : (4 : ℝ)/10^18 < π))
  have he : (bankCoeff p b v j).arg = b * delta (p j) := by
    rw [bankCoeff, unitCoeff, rot, Complex.arg_real_mul _ (Real.rpow_pos_of_pos hv _),
      Complex.exp_mul_I]
    exact Complex.arg_cos_add_sin_mul_I ⟨hs.1,hs.2.le⟩
  exact ⟨bank_norm p b hv j, he, by rwa [he]⟩

/-- Joint continuity in polar coordinates, including one-sided continuity on each bank.
The domination uses a finite neighborhood of the positive radius, without restricting its size. -/
theorem L_continuous {p : ι → ℝ} (hp : Band p) (x : ι → ℝ) :
    ContinuousOn (fun y : ℝ × ℝ => L p x y.1 y.2) (Icc (-π) π ×ˢ Ioi 0) := by
  intro y hy
  let S := (Icc (-π) π ×ˢ Ioi (0 : ℝ))
  have hv : 0 < y.2 := hy.2
  let M := fun j => y.2 ^ delta (p j) + 1
  have hm (j : ι) : 0 < M j := add_pos (Real.rpow_pos_of_pos hv _) zero_lt_one
  have hsi := integrable_finsetSum Finset.univ (fun j _ =>
    (cap_scale (bounds hp j).1 (hm j) (x j)).1)
  have hnear : ∀ᶠ u in 𝓝[S] y, ∀ j, u.2 ^ delta (p j) < M j := by
    refine eventually_all.mpr (fun j => ?_)
    have hc : ContinuousAt (fun u : ℝ × ℝ => u.2 ^ delta (p j)) y :=
      continuous_snd.continuousAt.rpow_const (.inl hv.ne')
    exact mem_nhdsWithin_of_mem_nhds
      (hc.eventually (gt_mem_nhds (show y.2 ^ delta (p j) < M j by unfold M; linarith)))
  have hk (r : ℝ) : ContinuousAt
      (fun u : ℝ × ℝ => kernel p x (bankCoeff p u.1 u.2) r) y := by
    unfold kernel modular bankCoeff unitCoeff rot
    fun_prop (disch := first | exact Or.inl hv.ne' | exact hv.ne')
  have hpref : ContinuousAt (fun u : ℝ × ℝ => prefactor u.1 u.2) y := by
    unfold prefactor rot
    fun_prop (disch := first | exact Or.inl hv.ne' | exact hv.ne')
  refine hpref.continuousWithinAt.mul ?_
  change Tendsto (fun u : ℝ × ℝ => ∫ r in Ioi 0, kernel p x (bankCoeff p u.1 u.2) r)
    (𝓝[S] y) (𝓝 (∫ r in Ioi 0, kernel p x (bankCoeff p y.1 y.2) r))
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hsi
    (ae_of_all _ fun r => (hk r).continuousWithinAt)
  · exact Eventually.of_forall fun u => by
      apply Measurable.aestronglyMeasurable
      unfold kernel modular
      fun_prop
  · filter_upwards [self_mem_nhdsWithin,hnear] with u hu hmax
    have hu' : 0 < u.2 := hu.2
    have hr (j : ι) : 0 ≤ (bankCoeff p u.1 u.2 j).re := by
      rw [bankCoeff, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.ofReal_re]
      exact mul_nonneg (Real.rpow_nonneg hu'.le _) (unit_re hp (abs_le.mpr hu.1) j)
    refine ae_of_all _ fun r => (kernel_le p x hr r).trans ?_
    refine Finset.sum_le_sum (fun j _ => ?_)
    dsimp only [cap]
    rw [bank_norm p u.1 hu']
    exact min_le_min le_rfl (mul_le_mul_of_nonneg_right (hmax j).le
      (Real.rpow_nonneg (abs_nonneg _) _))

/-- On the positive real ray (4) is the unscaled real Laplace expression. -/
theorem real_ray (p x : ι → ℝ) {v : ℝ} (hv : 0 < v) :
    (v : ℂ) * L p x 0 v =
      ∫ r in Ioi (0 : ℝ), 1 - Complex.exp (-(v : ℂ) * ↑(∑ j, |x j / r| ^ p j : ℝ)) := by
  let g := kernel p x (fun j => (v : ℂ) * unitCoeff p 0 j)
  have h := integral_comp_mul_left_Ioi' g 0 (Real.rpow_pos_of_pos hv alpha)
  rw [mul_zero, Complex.real_smul] at h
  have he : (fun t => g (v ^ alpha * t)) = kernel p x (bankCoeff p 0 v) := by
    funext t
    dsimp only [g, kernel]
    rw [modular_scale p x 0 hv t]
  rw [he] at h
  have h0 : (v : ℂ) * L p x 0 v = ∫ r in Ioi 0, g r := by
    rw [← h, L, prefactor, zero_mul, rot_zero, mul_one, Real.rpow_sub_one hv.ne',
      Complex.ofReal_div, ← mul_assoc, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hv.ne')]
  rw [h0]
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
  simp only [g, kernel, modular, unitCoeff, zero_mul, rot_zero, mul_one, Complex.ofReal_sum,
    neg_mul, Finset.mul_sum, Finset.sum_neg_distrib]

/-! ## The original real regularizer in (6)

The one-contour proof above does not need this regularizer. We also verify the precise
arctangent formula and its limit, with the same finite infimum and no equality-set assumption.
-/

def A (ε d : ℝ) : ℝ :=
  (Real.arctan (1 / ε) - Real.arctan ((1 - d) / ε)) / π

private lemma A_int {ε : ℝ} (hε : 0 < ε) (d : ℝ) :
    A ε d = (∫ t in 1-d..1, ε / (ε^2 + t^2)) / π := by
  simp_rw [div_eq_mul_inv (a := ε) (b := ε^2 + _ ^ 2)]
  rw [intervalIntegral.integral_const_mul, integral_inv_sq_add_sq hε.ne',
    ← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul]
  rfl

/-- The complex regularized integral in the original (6). -/
def abel (ε d u : ℝ) : ℂ :=
  Complex.exp ((I - ε) * u) * (1 - Complex.exp (-I * u * d)) / u

theorem abel_formula {ε d : ℝ} (hε : 0 < ε) (hd : 0 ≤ d) :
    IntegrableOn (abel ε d) (Ioi 0) ∧ (∫ u in Ioi 0, abel ε d u).im / π = A ε d := by
  let f : ℝ → ℝ → ℂ := fun u t => Complex.exp ((-(ε : ℂ) + I * t) * u)
  have hf : Integrable (Function.uncurry f) (posVol.prod (volume.restrict (Ioc (1-d) 1))) := by
    have hi : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc (1-d) 1) :=
      integrableOn_const (by simp [Real.volume_Ioc])
    refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hε) 0).mul_prod hi).mono'
      (by unfold Function.uncurry f; fun_prop) (ae_of_all _ fun y => ?_)
    simp [Function.uncurry, f, Complex.norm_exp]
  have he (u : ℝ) (hu : u ∈ Ioi 0) : abel ε d u = I * ∫ t in Ioc (1-d) 1, f u t := by
    have hu' := Complex.ofReal_ne_zero.mpr (mem_Ioi.mp hu).ne'
    have hh : f u = fun t : ℝ => Complex.exp (-(ε : ℂ) * u) * Complex.exp ((I*u)*t) := by
      funext t
      dsimp only [f]
      rw [← Complex.exp_add]
      congr 1
      ring
    rw [hh, ← intervalIntegral.integral_of_le (sub_le_self _ hd),
      intervalIntegral.integral_const_mul, integral_exp_mul_complex (mul_ne_zero Complex.I_ne_zero hu'),
      Complex.ofReal_sub, Complex.ofReal_one, mul_one, mul_sub, mul_one, sub_eq_add_neg (I * _),
      Complex.exp_add, abel, show (I - ε) * u = -(ε : ℂ)*u + I*u by ring,
      Complex.exp_add, neg_mul, neg_mul]
    field_simp
  have ha : IntegrableOn (abel ε d) (Ioi 0) :=
    IntegrableOn.congr_fun (hf.integral_prod_left.const_mul I) (fun u hu => (he u hu).symm)
      measurableSet_Ioi
  refine ⟨ha, ?_⟩
  have hR : (∫ t in Ioc (1-d) 1, ∫ u in Ioi 0, f u t).re =
      ∫ t in Ioc (1-d) 1, (∫ u in Ioi 0, f u t).re :=
    (integral_re hf.integral_prod_right).symm
  rw [setIntegral_congr_fun measurableSet_Ioi he, integral_const_mul, integral_integral_swap hf,
    Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add, hR,
    A_int hε, intervalIntegral.integral_of_le (sub_le_self _ hd)]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
  dsimp only [f]
  rw [integral_exp_mul_complex_Ioi (by simpa : (-(ε : ℂ) + I*t).re < 0) 0,
    Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div, one_div, Complex.neg_re,
    Complex.inv_re, Complex.normSq_apply]
  simp [sq, neg_div]

theorem A_bound {ε d : ℝ} (hε : 0 < ε) (hd : 0 ≤ d) :
    0 ≤ A ε d ∧ A ε d ≤ 1 ∧ A ε d ≤ 2 * d := by
  have h0 : 0 ≤ A ε d := div_nonneg (sub_nonneg.mpr (Real.arctan_mono
    (div_le_div_of_nonneg_right (sub_le_self _ hd) hε.le))) Real.pi_pos.le
  have h1 : A ε d ≤ 1 := by
    unfold A
    rw [div_le_iff₀ Real.pi_pos]
    linarith [Real.arctan_lt_pi_div_two (1/ε), Real.neg_pi_div_two_lt_arctan ((1-d)/ε)]
  refine ⟨h0,h1,?_⟩
  rcases le_total d (1/2) with h | h
  · have hi : ‖∫ t in 1-d..1, ε / (ε^2 + t^2)‖ ≤ 1 * |1-(1-d)| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
      rw [uIoc_of_le (sub_le_self _ hd)] at ht
      rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg (ε-1/2), ht.1]
    rw [Real.norm_eq_abs, sub_sub_cancel, abs_of_nonneg hd, one_mul] at hi
    rw [A_int hε, div_le_iff₀ Real.pi_pos]
    nlinarith [(le_abs_self _).trans hi, Real.pi_gt_three]
  · linarith

private lemma A_limit {d : ℝ} (hd : d ≠ 1) :
    Tendsto (fun ε => A ε d) (𝓝[>] 0) (𝓝 (if 1 < d then 1 else 0)) := by
  have ha : Tendsto (fun ε : ℝ => Real.arctan (1 / ε)) (𝓝[>] 0) (𝓝 (π/2)) := by
    simp only [one_div]
    exact (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp
      tendsto_inv_nhdsGT_zero
  rcases lt_or_gt_of_ne hd with h | h
  · have hb : Tendsto (fun ε : ℝ => Real.arctan ((1-d)/ε)) (𝓝[>] 0) (𝓝 (π/2)) := by
      simp only [div_eq_mul_inv]
      exact (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp
        (tendsto_inv_nhdsGT_zero.const_mul_atTop (sub_pos.mpr h))
    simpa only [A, sub_self, zero_div, if_neg h.not_gt] using (ha.sub hb).div_const π
  · have hb : Tendsto (fun ε : ℝ => Real.arctan ((1-d)/ε)) (𝓝[>] 0) (𝓝 (-(π/2))) := by
      simp only [div_eq_mul_inv]
      exact (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atBot).comp
        (tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg (sub_neg.mpr h))
    simpa only [A, show (π/2 - -(π/2))/π = 1 by field_simp; norm_num, if_pos h]
      using (ha.sub hb).div_const π

theorem A_half : Tendsto (fun ε => A ε 1) (𝓝[>] 0) (𝓝 (1/2)) := by
  have ha := (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp
    tendsto_inv_nhdsGT_zero
  simpa only [A, sub_self, zero_div, Real.arctan_zero, sub_zero, one_div,
    Function.comp_def, show (π/2)/π = (2 : ℝ)⁻¹ by field_simp] using ha.div_const π

def rho (p x : ι → ℝ) (r : ℝ) : ℝ := ∑ j, |x j / r| ^ p j

private lemma A_major (p x : ι → ℝ) {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    ‖A ε (rho p x r)‖ ≤ 2 * ∑ j, cap (p j) 1 (x j) r := by
  let d := fun j => |x j / r| ^ p j
  have hd (j : ι) : 0 ≤ d j := Real.rpow_nonneg (abs_nonneg _) _
  have h0 : 0 ≤ rho p x r := Finset.sum_nonneg (fun j _ => hd j)
  obtain ⟨h₀,h₁,h₂⟩ := A_bound hε h0
  rw [Real.norm_of_nonneg h₀]
  simp only [cap, one_mul]
  by_cases h : ∀ j, d j ≤ 2
  · exact h₂.trans_eq (congrArg (fun u : ℝ => 2*u) (Finset.sum_congr rfl fun j _ =>
      (min_eq_right (h j)).symm))
  · push Not at h
    obtain ⟨j,hj⟩ := h
    have hle : 2 ≤ ∑ i, min 2 (d i) := (le_min le_rfl hj.le).trans (Finset.single_le_sum
      (f := fun i => min 2 (d i)) (fun i _ => le_min (by norm_num) (hd i)) (Finset.mem_univ j))
    change _ ≤ 2 * ∑ i, min 2 (d i)
    linarith

/-- The original regularized limit (6) with ordinary Lebesgue integration. -/
theorem indicator_limit {p : ι → ℝ} (hp : Band p) (x : ι → ℝ) :
    (∀ ε : ℝ, 0 < ε → IntegrableOn (fun r => A ε (rho p x r)) (Ioi 0)) ∧
    Tendsto (fun ε => ∫ r in Ioi 0, A ε (rho p x r)) (𝓝[>] 0) (𝓝 (gauge p x)) := by
  have hdom := (integrable_finsetSum Finset.univ (fun j =>
    fun _ => (cap_scale (bounds hp j).1 zero_lt_one (x j)).1)).const_mul 2
  have hm (ε : ℝ) : AEStronglyMeasurable (fun r => A ε (rho p x r)) posVol := by
    apply Measurable.aestronglyMeasurable
    unfold A rho
    fun_prop
  refine ⟨fun ε hε => hdom.mono' (hm ε) (ae_of_all _ (A_major p x hε)), ?_⟩
  by_cases hx : ∃ j, x j ≠ 0
  · obtain ⟨c, hc⟩ := unit_level hp hx
    let q : ℝ → ℝ := (Ioc 0 (Real.exp c)).indicator fun _ => 1
    have he : (∫ r in Ioi 0, q r) = gauge p x := by
      rw [gauge_exp hp hx hc]
      unfold q
      rw [setIntegral_indicator measurableSet_Ioc, inter_eq_self_of_subset_right Ioc_subset_Ioi_self,
        setIntegral_const, Real.volume_real_Ioc, sub_zero, max_eq_left (Real.exp_pos c).le]
      simp
    rw [← he]
    refine tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall hm) ?_ hdom ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact ae_of_all _ (A_major p x hε)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi, posVol.ae_ne (Real.exp c)] with r hr hne
      have hr' := mem_Ioi.mp hr
      have hmass : rho p x r = mass p x (Real.log r) := by
        simp only [rho, mass, term_eq, Real.exp_log hr']
      have ha := strict_mass hp hx
      have hn : rho p x r ≠ 1 := by
        intro h
        have he' := ha.injective (hmass.symm.trans (h.trans hc.symm))
        exact hne (by rw [← he', Real.exp_log hr'])
      have hi : 1 < rho p x r ↔ r ∈ Ioc 0 (Real.exp c) := by
        rw [hmass, ← hc, ha.lt_iff_gt, mem_Ioc, and_iff_right hr',
          le_iff_lt_or_eq, or_iff_left hne, ← Real.exp_lt_exp (x := Real.log r),
          Real.exp_log hr']
      by_cases h : 1 < rho p x r
      · simpa only [q, indicator_of_mem (hi.mp h), if_pos h] using A_limit hn
      · simpa only [q, indicator_of_notMem (mt hi.mpr h), if_neg h] using A_limit hn
  · push Not at hx
    have hp0 : ∀ j, p j ≠ 0 := fun j => by linarith [(bounds hp j).1]
    simp [rho, hx, fun j => Real.zero_rpow (hp0 j), A, (vanishing hp hx).1]

private lemma gamma_rate {q ε : ℝ} (hq : 0 < q) (hε : 0 < ε) :
    IntegrableOn (fun u : ℝ => Real.exp (-ε * u) * u ^ (q - 1)) (Ioi 0) := by
  have hi := (integrableOn_Ioi_comp_mul_left_iff
    (fun v : ℝ => Real.exp (-v) * v ^ (q - 1)) 0 hε).mpr
      (by rw [mul_zero]; exact Real.GammaIntegral_convergent hq)
  refine (hi.div_const (ε ^ (q - 1))).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have he := Real.rpow_pos_of_pos hε (q - 1)
  rw [Real.mul_rpow hε.le (mem_Ioi.mp hu).le, neg_mul]
  field_simp

/-- Absolute convergence before the exchange of the scale and frequency in (6).
This is separate from the two absolutely integrable densities used in the log proof. -/
theorem abel_integrable {p : ι → ℝ} (hp : Band p) (x : ι → ℝ) {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun y : ℝ × ℝ => abel ε (rho p x y.2) y.1)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  let f := fun y : ℝ × ℝ => abel ε (rho p x y.2) y.1
  have hm : AEStronglyMeasurable f (posVol.prod posVol) := by
    apply Measurable.aestronglyMeasurable
    unfold f abel rho
    fun_prop
  have hs (u : ℝ) (hu : 0 < u) :
      IntegrableOn (fun r => f (u,r)) (Ioi 0) ∧
      (∫ r in Ioi (0 : ℝ), ‖f (u,r)‖) ≤
        ∑ j, |x j| * B (p j) * (Real.exp (-ε*u) * u ^ ((p j)⁻¹ - 1)) := by
    let a := fun _ : ι => I * (u : ℂ)
    have hn (j : ι) : ‖a j‖ = u := by
      simp only [a, norm_mul, Complex.norm_I, one_mul, Complex.norm_of_nonneg hu.le]
    have h := kernel_integral (fun j => (bounds hp j).1) x (a := a)
      (fun j => by simp [a]) (fun j => norm_pos_iff.mp ((hn j).symm ▸ hu : 0 < ‖a j‖))
    have he : (fun r => f (u,r)) =
        fun r => Complex.exp ((I - ε)*u) / u * kernel p x a r := by
      funext r
      have ha : modular p x a r = I * u * (rho p x r : ℂ) := by
        simp only [modular, a, rho, Complex.ofReal_sum, Finset.mul_sum]
      dsimp only [f, abel, kernel]
      rw [ha, neg_mul, neg_mul, div_mul_eq_mul_div]
    change IntegrableOn (fun r => f (u,r)) (Ioi 0) ∧
      (∫ r in Ioi (0 : ℝ), ‖(fun r => f (u,r)) r‖) ≤ _
    rw [he]
    refine ⟨h.1.const_mul _, ?_⟩
    have he' : ‖Complex.exp ((I - ε) * u)‖ = Real.exp (-ε * u) := by
      simp [Complex.norm_exp]
    simp_rw [norm_mul, norm_div, he', Complex.norm_of_nonneg hu.le]
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left h.2 (by positivity)).trans_eq ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hn j, Real.rpow_sub_one hu.ne']
    ring
  have hgamma := integrable_finsetSum Finset.univ (fun j _ =>
    (gamma_rate (inv_pos.mpr (by linarith [(bounds hp j).1] : 0 < p j)) hε).const_mul
      (|x j| * B (p j)))
  apply (integrable_prod_iff hm).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact (hs u hu).1
  · refine hgamma.mono' hm.norm.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    exact (hs u hu).2

end LeeInversion

end
end

section
/-!
Finite product measures for Lee's Conjecture 6.6. This module uses ordinary
Lebesgue measure, angular frequencies, and real linear forms. The analytic inputs are discharged in LeeSolution. All products, the radial integral and both integrations of Hlawka's
inequality are proved here.
-/

open MeasureTheory Set Filter
open scoped Real Topology
noncomputable section
namespace LeeProduct

variable {ι : Type} [Fintype ι]

/-- The radial oscillation, also defined at zero by Lean's division convention. -/
def oscillation (w r : ℝ) : ℝ := 1 - Real.cos (w / r)

private lemma osc_nonneg (w r : ℝ) : 0 ≤ oscillation w r :=
  sub_nonneg.mpr (Real.cos_le_one _)

private lemma osc_meas (w : ℝ) : Measurable (oscillation w) := by
  unfold oscillation
  fun_prop

/-- Absolute convergence at zero and infinity, including w = 0. -/
theorem oscillation_integrable (w : ℝ) : IntegrableOn (oscillation w) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 by norm_num)]
  apply IntegrableOn.union
  · have h : IntegrableOn (fun _ : ℝ => (2 : ℝ)) (Ioc (0 : ℝ) 1) :=
      integrableOn_const (by simp)
    apply Integrable.mono' h (osc_meas w).aestronglyMeasurable
    filter_upwards with r
    rw [Real.norm_eq_abs, abs_of_nonneg (osc_nonneg _ _)]
    unfold oscillation
    linarith [Real.neg_one_le_cos (w / r)]
  · have h := integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num)
      (show (0 : ℝ) < 1 by norm_num)
    apply Integrable.mono' (h.const_mul (w ^ 2 / 2)) (osc_meas w).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (1 : ℝ)))] with r hr
    have hr0 : 0 ≤ r := zero_le_one.trans (mem_Ioi.mp hr).le
    rw [Real.norm_eq_abs, abs_of_nonneg (osc_nonneg _ _)]
    calc
      oscillation w r ≤ (w / r) ^ 2 / 2 := by
        unfold oscillation
        linarith [Real.one_sub_sq_div_two_le_cos (x := w / r)]
      _ = _ := by
        rw [Real.rpow_neg hr0, Real.rpow_two, div_pow]
        ring

/-- The constant in (8), defined in radial coordinates. -/
def c₀ : ℝ := ∫ r in Ioi 0, oscillation 1 r

theorem c₀_pos : 0 < c₀ := by
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall (osc_nonneg 1)) (oscillation_integrable 1)).mpr
  refine lt_of_lt_of_le (IsOpen.measure_pos (μ := volume) (isOpen_Ioi (a := (1 : ℝ)))
    ⟨2, by norm_num⟩) (measure_mono ?_)
  intro r hr
  have hr1 : 1 < r := hr
  have hr0 : 0 < r := zero_lt_one.trans hr1
  have he : 1 / r ≤ π := by
    have := one_div_le_one_div_of_le zero_lt_one hr1.le
    linarith [Real.pi_gt_three]
  have hc := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl he (one_div_pos.mpr hr0)
  rw [Real.cos_zero] at hc
  exact ⟨(sub_pos.mpr hc).ne', hr0⟩

theorem c₀_formula : c₀ = ∫ t in Ioi (0 : ℝ), (1 - Real.cos t) / t ^ 2 := by
  unfold c₀
  rw [← integral_comp_rpow_Ioi (oscillation 1) (show (-1 : ℝ) ≠ 0 by norm_num)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  simp only [oscillation, Real.rpow_one, one_div, inv_inv, smul_eq_mul,
    abs_neg, abs_one, one_mul, show (-1 : ℝ) - 1 = -2 by norm_num,
    Real.rpow_neg (mem_Ioi.mp ht).le, Real.rpow_two]
  ring

/-- The substitution r ↦ r/|w| is used only off w = 0. -/
theorem radial_identity (w : ℝ) :
    (∫ r in Ioi 0, oscillation w r) = c₀ * |w| := by
  by_cases hw : w = 0
  · simp [hw, oscillation]
  have hw' := abs_pos.mpr hw
  have eq (r : ℝ) : oscillation w r = oscillation 1 (|w|⁻¹ * r) := by
    unfold oscillation
    rw [one_div, mul_inv, inv_inv, ← div_eq_mul_inv]
    rcases le_total 0 w with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, neg_div, Real.cos_neg]
  simp_rw [eq]
  rw [integral_comp_mul_left_Ioi _ _ (inv_pos.mpr hw'), mul_zero, inv_inv, smul_eq_mul,
    mul_comm, c₀]

/-- The Lebesgue product is indexed by the finite type used in sampling. -/
abbrev productMeasure (ι : Type) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi (fun _ : ι => (volume : Measure ℝ))

def densityProduct (f : ι → ℝ → ℂ) (y : ι → ℝ) : ℂ := ∏ i, f i (y i)

def pairing (x y : ι → ℝ) : ℝ := ∑ i, x i * y i

def phase (u : ℝ) : ℂ := Complex.exp ((u : ℂ) * Complex.I)

/-- The precise Fourier input, in angular frequency with a positive sign.
The mass follows by setting s = 0 when p > 0. -/
def Transform (p : ℝ) (a : ℂ) (f : ℝ → ℂ) : Prop :=
  ∀ s : ℝ, (∫ t : ℝ, phase (s * t) * f t) = Complex.exp (-a * (|s| ^ p : ℝ))

def exponent (p : ι → ℝ) (a : ι → ℂ) (x : ι → ℝ) : ℂ :=
  ∑ i, a i * (|x i| ^ p i : ℝ)

private lemma pair_cont (x : ι → ℝ) : Continuous (pairing x) := by
  unfold pairing
  fun_prop

private lemma pair_add (x z y : ι → ℝ) : pairing (x + z) y = pairing x y + pairing z y := by
  simp only [pairing, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private lemma pair_neg (x y : ι → ℝ) : pairing (-x) y = -pairing x y := by
  simp [pairing, Finset.sum_neg_distrib]

private lemma pair_div (x y : ι → ℝ) (r : ℝ) :
    pairing (fun j => x j / r) y = pairing x y / r := by
  unfold pairing
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => div_mul_eq_mul_div _ _ _

variable {p : ι → ℝ} {a : ι → ℂ} {f : ι → ℝ → ℂ}

theorem product_mass (hp : ∀ i, 0 < p i) (ht : ∀ i, Transform (p i) (a i) (f i)) :
    Integrable (densityProduct f) (productMeasure ι) ∧
    (∫ y, densityProduct f y ∂productMeasure ι) = 1 := by
  have hm (i : ι) : (∫ t, f i t) = 1 := by
    simpa [phase, Real.zero_rpow (hp i).ne'] using ht i 0
  constructor
  · exact Integrable.fintype_prod (μ := fun _ : ι => (volume : Measure ℝ)) (f := f)
      (fun i => Integrable.of_integral_ne_zero (by rw [hm]; exact one_ne_zero))
  · unfold densityProduct productMeasure
    rw [integral_fintype_prod_eq_prod (E := fun _ => ℝ) f]
    simp [hm]

/-- Fubini on the product, before symmetrizing. -/
theorem product_transform (ht : ∀ i, Transform (p i) (a i) (f i)) (x : ι → ℝ) :
    (∫ y, phase (pairing x y) * densityProduct f y ∂productMeasure ι) =
      Complex.exp (-exponent p a x) := by
  let g := fun (i : ι) (t : ℝ) => phase (x i * t) * f i t
  calc
    _ = (∫ y, ∏ i, g i (y i) ∂productMeasure ι) := by
      apply integral_congr_ae
      filter_upwards with y
      simp only [g, phase, pairing, densityProduct, Complex.ofReal_sum, Finset.sum_mul,
        Complex.exp_sum, Finset.prod_mul_distrib]
    _ = ∏ i, ∫ t, g i t := integral_fintype_prod_eq_prod (E := fun _ => ℝ) g
    _ = _ := by
      simp only [g, fun i => ht i (x i), exponent, ← Finset.sum_neg_distrib,
        Complex.exp_sum, neg_mul]

private lemma phase_integrable (hf : Integrable (densityProduct f) (productMeasure ι))
    (x : ι → ℝ) :
    Integrable (fun y => phase (pairing x y) * densityProduct f y) (productMeasure ι) := by
  apply hf.bdd_mul (c := 1)
  · apply Continuous.aestronglyMeasurable
    exact ((Complex.continuous_ofReal.comp (pair_cont x)).mul continuous_const).cexp
  · exact Eventually.of_forall fun y => (Complex.norm_exp_ofReal_mul_I _).le

/-- Averaging opposite frequencies works for complex densities. Taking the
real part of the full transform instead would discard the imaginary component. -/
theorem product_cosine (hp : ∀ i, 0 < p i) (ht : ∀ i, Transform (p i) (a i) (f i))
    (x : ι → ℝ) :
    (∫ y, (Real.cos (pairing x y) : ℂ) * densityProduct f y ∂productMeasure ι) =
      Complex.exp (-exponent p a x) := by
  have hf := (product_mass hp ht).1
  have he : exponent p a (-x) = exponent p a x := by simp [exponent]
  apply mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num)
  rw [← integral_const_mul]
  calc
    _ = ∫ y, (phase (pairing x y) * densityProduct f y +
        phase (pairing (-x) y) * densityProduct f y) ∂productMeasure ι := by
      apply integral_congr_ae
      filter_upwards with y
      rw [← mul_assoc, Complex.ofReal_cos, Complex.two_cos, add_mul, pair_neg,
        phase, phase, Complex.ofReal_neg]
    _ = _ := by
      rw [integral_add (phase_integrable hf x) (phase_integrable hf (-x)),
        product_transform ht x, product_transform ht (-x), he, two_mul]

/-- The scalar ray defect before taking the signed imaginary part. -/
def defect (p : ι → ℝ) (a : ι → ℂ) (x : ι → ℝ) (r : ℝ) : ℂ :=
  1 - Complex.exp (-exponent p a (fun i => x i / r))

theorem product_defect (hp : ∀ i, 0 < p i) (ht : ∀ i, Transform (p i) (a i) (f i))
    (x : ι → ℝ) (r : ℝ) :
    Integrable (fun y => (oscillation (pairing x y) r : ℂ) * densityProduct f y)
      (productMeasure ι) ∧
    (∫ y, (oscillation (pairing x y) r : ℂ) * densityProduct f y ∂productMeasure ι) =
      defect p a x r := by
  obtain ⟨hf, hm⟩ := product_mass hp ht
  let u := fun i => x i / r
  have hcos : Integrable (fun y => (Real.cos (pairing u y) : ℂ) * densityProduct f y)
      (productMeasure ι) := by
    apply hf.bdd_mul (c := 1)
    · exact (Complex.continuous_ofReal.comp (Real.continuous_cos.comp (pair_cont u))).aestronglyMeasurable
    · filter_upwards with y
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact Real.abs_cos_le_one _
  have e (y : ι → ℝ) : (oscillation (pairing x y) r : ℂ) * densityProduct f y =
      densityProduct f y - (Real.cos (pairing u y) : ℂ) * densityProduct f y := by
    simp only [oscillation, u, pair_div, Complex.ofReal_sub, Complex.ofReal_one, sub_mul, one_mul]
  simp_rw [e]
  exact ⟨hf.sub hcos, by rw [integral_sub hf hcos, hm, product_cosine hp ht]; rfl⟩

private lemma exponent_tail (hp : ∀ i, 1 < p i) (a : ι → ℂ) (x : ι → ℝ) :
    IntegrableOn (fun r => exponent p a (fun i => x i / r)) (Ioi 1) := by
  unfold exponent IntegrableOn
  apply integrable_finsetSum
  intro i _
  have h : IntegrableOn (fun r : ℝ => r ^ (-p i)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith [hp i]) zero_lt_one
  have hr : Integrable (fun r : ℝ => |x i| ^ p i * r ^ (-p i))
      (volume.restrict (Ioi 1)) := h.const_mul _
  refine (hr.ofReal.const_mul (a i)).congr ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (1 : ℝ)))] with r hr1
  have hr0 := zero_lt_one.trans (mem_Ioi.mp hr1)
  rw [abs_div, abs_of_pos hr0, Real.div_rpow (abs_nonneg _) hr0.le,
    Real.rpow_neg hr0.le, div_eq_mul_inv]
  rfl

/-- Absolute convergence of the complex scalar ray, derived from the bounded
product transform and the p > 1 tail. No moment bound is assumed. -/
theorem defect_integrable (hp : ∀ i, 1 < p i) (ht : ∀ i, Transform (p i) (a i) (f i))
    (x : ι → ℝ) : IntegrableOn (defect p a x) (Ioi 0) := by
  have hf := (product_mass (fun i => zero_lt_one.trans (hp i)) ht).1
  let M := 1 + ∫ y, ‖densityProduct f y‖ ∂productMeasure ι
  let u := fun (r : ℝ) i => x i / r
  have hb (r : ℝ) : ‖defect p a x r‖ ≤ M := by
    unfold defect
    rw [← product_transform ht]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one]
    apply add_le_add_right
    refine (norm_integral_le_integral_norm _).trans ?_
    simp only [norm_mul, phase, Complex.norm_exp_ofReal_mul_I, one_mul, le_refl]
  have hm : Measurable (defect p a x) := by
    unfold defect exponent
    fun_prop
  rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 by norm_num)]
  apply IntegrableOn.union
  · have h : IntegrableOn (fun _ : ℝ => M) (Ioc (0 : ℝ) 1) := integrableOn_const (by simp)
    exact Integrable.mono' h hm.aestronglyMeasurable (Eventually.of_forall hb)
  · have h := (exponent_tail hp a x).norm.const_mul (max 2 M)
    apply Integrable.mono' h hm.aestronglyMeasurable
    filter_upwards with r
    change ‖defect p a x r‖ ≤ max 2 M * ‖exponent p a (u r)‖
    rcases le_total ‖exponent p a (u r)‖ 1 with he | he
    · change ‖1 - Complex.exp (-exponent p a (u r))‖ ≤ _
      rw [norm_sub_rev]
      refine (Complex.norm_exp_sub_one_le (by rwa [norm_neg])).trans ?_
      rw [norm_neg]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    · exact (hb r).trans ((le_max_right _ _).trans (le_mul_of_one_le_right
        (le_max_of_le_left (by norm_num : (0 : ℝ) ≤ 2)) he))

/-- The signed imaginary part at the upper bank. -/
def weight (q : ℂ) (f : ι → ℝ → ℂ) (y : ι → ℝ) : ℝ :=
  -(q * densityProduct f y).im

def projected (q : ℂ) (p : ι → ℝ) (a : ι → ℂ) (x : ι → ℝ) : ℝ :=
  -(q * ∫ r in Ioi 0, defect p a x r).im

private lemma signed_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {g : Ω → ℂ} (hg : Integrable g μ) (q : ℂ) :
    (∫ y, -(q * g y).im ∂μ) = -(q * ∫ y, g y ∂μ).im := by
  rw [integral_neg, ← integral_const_mul]
  exact congrArg Neg.neg (integral_im (hg.const_mul q))

private lemma weighted_slice (hp : ∀ i, 0 < p i) (ht : ∀ i, Transform (p i) (a i) (f i))
    (x : ι → ℝ) (q : ℂ) (r : ℝ) :
    Integrable (fun y => oscillation (pairing x y) r * weight q f y) (productMeasure ι) ∧
    (∫ y, oscillation (pairing x y) r * weight q f y ∂productMeasure ι) =
      -(q * defect p a x r).im := by
  obtain ⟨hi,he⟩ := product_defect hp ht x r
  have h (y : ι → ℝ) : oscillation (pairing x y) r * weight q f y =
      -(q * ((oscillation (pairing x y) r : ℂ) * densityProduct f y)).im := by
    rw [mul_left_comm q, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, weight, mul_neg]
  simp_rw [h]
  exact ⟨(hi.const_mul q).im.neg, by rw [signed_integral hi, he]⟩

variable {q : ℂ}

/-- Tonelli's criterion in the direction r first. The inner norm integral
collapses to the scalar ray after projecting to the common nonnegative weight. -/
theorem weighted_fubini (hp : ∀ i, 1 < p i) (ht : ∀ i, Transform (p i) (a i) (f i))
    (hw : ∀ y, 0 ≤ weight q f y) (x : ι → ℝ) :
    Integrable (fun z : ℝ × (ι → ℝ) => oscillation (pairing x z.2) z.1 * weight q f z.2)
      ((volume.restrict (Ioi 0)).prod (productMeasure ι)) := by
  have hp' := fun i => zero_lt_one.trans (hp i)
  have hW : Integrable (weight q f) (productMeasure ι) :=
    (((product_mass hp' ht).1.const_mul q).im).neg
  have hm : Measurable (fun z : ℝ × (ι → ℝ) => oscillation (pairing x z.2) z.1) :=
    measurable_const.sub (Real.continuous_cos.measurable.comp
      (((pair_cont x).measurable.comp measurable_snd).div measurable_fst))
  refine (integrable_prod_iff (hm.aestronglyMeasurable.mul
    hW.aestronglyMeasurable.comp_snd)).mpr ⟨Eventually.of_forall
      (fun r => (weighted_slice hp' ht x q r).1), ?_⟩
  have hi : IntegrableOn (fun r => -(q * defect p a x r).im) (Ioi 0) :=
    ((defect_integrable hp ht x).const_mul q).im.neg
  refine Integrable.congr hi (Eventually.of_forall fun r => ?_)
  dsimp only [Pi.mul_apply]
  rw [← (weighted_slice hp' ht x q r).2]
  apply integral_congr_ae
  filter_upwards with y
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (osc_nonneg _ _) (hw y))]

/-- Formula (8) before the positive scalar normalization. Absolute
integrability of every weighted linear form is part of the conclusion. -/
theorem absolute_representation (hp : ∀ i, 1 < p i)
    (ht : ∀ i, Transform (p i) (a i) (f i)) (hw : ∀ y, 0 ≤ weight q f y) (x : ι → ℝ) :
    Integrable (fun y => |pairing x y| * weight q f y) (productMeasure ι) ∧
    projected q p a x = c₀ * ∫ y, |pairing x y| * weight q f y ∂productMeasure ι := by
  have h := weighted_fubini hp ht hw x
  have hrad (y : ι → ℝ) :
      (∫ r in Ioi 0, oscillation (pairing x y) r * weight q f y) =
        c₀ * (|pairing x y| * weight q f y) := by
    rw [integral_mul_const, radial_identity, mul_assoc]
  constructor
  · refine (h.integral_prod_right.const_mul c₀⁻¹).congr (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [hrad, inv_mul_cancel_left₀ c₀_pos.ne']
  · unfold projected
    rw [← signed_integral (defect_integrable hp ht x) q]
    calc
      _ = ∫ r in Ioi 0, ∫ y, oscillation (pairing x y) r * weight q f y ∂productMeasure ι :=
        integral_congr_ae (Eventually.of_forall fun r =>
          (weighted_slice (fun i => zero_lt_one.trans (hp i)) ht x q r).2.symm)
      _ = ∫ y, (∫ r in Ioi 0, oscillation (pairing x y) r * weight q f y) ∂productMeasure ι :=
        integral_integral_swap h
      _ = _ := by simp_rw [hrad]; rw [integral_const_mul]

open LeeChecks (scalarHH spread sector)

/-- At the upper bank the negative imaginary part controls the full modulus. -/
private theorem upperBank {ι : Type} [Fintype ι] (hc : Fintype.card ι ≤ 7) (z : ι → ℂ)
    (ha : ∀ i, |(z i).arg| ≤ 2 / 10^11) :
    ‖∏ i, z i‖ ≤ 10^8 * -(Complex.exp
      (((-(π * (1 - 1 / (1 + 1 / 10^8))) : ℝ) : ℂ) * Complex.I) * ∏ i, z i).im := by
  let θ : ℝ := π * (1 - 1 / (1 + 1 / 10^8))
  let φ : ℝ := ∑ i, (z i).arg
  have hcard : (Fintype.card ι : ℝ) ≤ 7 := by exact_mod_cast hc
  have hp : |φ| ≤ 14 / 10^11 := by
    calc
      |φ| ≤ ∑ i, |(z i).arg| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : ι, (2 / 10^11 : ℝ) := Finset.sum_le_sum (fun i _ => ha i)
      _ = (Fintype.card ι : ℝ) * (2 / 10^11) := by simp
      _ ≤ 14 / 10^11 := by linarith
  have hsin : Real.sin (-θ + φ) ≤ 0 := by
    have hb := abs_le.mp hp
    unfold θ
    apply Real.sin_nonpos_of_nonpos_of_neg_pi_le <;> linarith [Real.pi_gt_three]
  have hbound : |-θ + φ| ≤ π / 2 := by
    have hb := abs_le.mp hp
    unfold θ
    rw [abs_le]
    constructor <;> linarith [Real.pi_gt_three]
  have hdist : 2 / 10^8 ≤ |-θ + φ| := by
    refine le_trans ?_ (neg_le_abs _)
    unfold θ
    linarith [Real.pi_gt_three, (abs_le.mp hp).2]
  have hπ : (1 : ℝ) / 2 ≤ 2 / π := by
    rw [le_div_iff₀ Real.pi_pos]
    linarith [Real.pi_lt_four]
  have hsep : 1 ≤ 10^8 * -Real.sin (-θ + φ) := by
    have h := Real.mul_abs_le_abs_sin hbound
    rw [abs_of_nonpos hsin] at h
    linarith [mul_le_mul_of_nonneg_right hπ (abs_nonneg (-θ + φ))]
  have hprod : (∏ i, z i) = ((∏ i, ‖z i‖ : ℝ) : ℂ) *
      Complex.exp ((φ : ℂ) * Complex.I) := by
    unfold φ
    rw [Complex.ofReal_prod, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum,
        ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun i _ => (Complex.norm_mul_exp_arg_mul_I (z i)).symm)
  have hrot : Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) * (∏ i, z i) =
      ((∏ i, ‖z i‖ : ℝ) : ℂ) * Complex.exp (((-θ + φ : ℝ) : ℂ) * Complex.I) := by
    rw [hprod, Complex.ofReal_add, add_mul, Complex.exp_add, mul_left_comm]
  change ‖∏ i, z i‖ ≤ 10^8 * -(Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) * (∏ i, z i)).im
  rw [norm_prod, hrot, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, Complex.exp_ofReal_mul_I_im]
  rw [← mul_neg, mul_left_comm]
  exact le_mul_of_one_le_right (Finset.prod_nonneg (fun i _ => norm_nonneg (z i))) hsep

/-- Combine the two frequency comparisons directly into positivity of the
    signed imaginary part. The positive auxiliary scale includes any dilation. -/
private theorem weightFromComparisons {ι : Type} [Fintype ι] (hc : Fintype.card ι ≤ 7)
    (z : ι → ℂ)
    (h : ∀ i, ∃ R B : ℝ, 0 < B ∧
      ((1 / 65537 - 14 / 10^8) * B ≤ R ∧ ‖z i - (R : ℂ)‖ ≤ 17 * (4 / 10^18) * B ∨
       (1 / 6 - 18 / 256) * B ≤ R ∧ ‖z i - (R : ℂ)‖ ≤ 11 * (4 / 10^18) * B)) :
    ‖∏ i, z i‖ ≤ 10^8 * -(Complex.exp
      (((-(π * (1 - 1 / (1 + 1 / 10^8))) : ℝ) : ℂ) * Complex.I) * ∏ i, z i).im := by
  apply upperBank hc
  intro i
  obtain ⟨R, B, hB, hcomp⟩ := h i
  have hR : 0 < R := by rcases hcomp with a | a <;> linarith [a.1]
  have hrel : ‖z i - (R : ℂ)‖ ≤ (7 / 10^12 : ℝ) * R := by
    rcases hcomp with a | a <;> linarith [a.1, a.2]
  exact (sector hR hrel).2

/-- The order of pair sums agrees with the seven sampled forms. -/
def HH (G : (ι → ℝ) → ℝ) : Prop :=
  ∀ x y z, G (x + y) + G (y + z) + G (z + x) ≤ G x + G y + G z + G (x + y + z)

omit [Fintype ι] in
private lemma hh_mul {G : (ι → ℝ) → ℝ} (h : HH G) {c : ℝ} (hc : 0 ≤ c) :
    HH (fun x => c * G x) := by
  intro x y z
  simpa only [mul_add] using mul_le_mul_of_nonneg_left (h x y z) hc

omit [Fintype ι] in
private lemma hh_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {G : (ι → ℝ) → Ω → ℝ} (hi : ∀ x, Integrable (G x) μ)
    (h : ∀ᵐ t ∂μ, HH (fun x => G x t)) : HH (fun x => ∫ t, G x t ∂μ) := by
  intro x y z
  have e := integral_mono_ae
    (((hi (x + y)).add (hi (y + z))).add (hi (z + x)))
    ((((hi x).add (hi y)).add (hi z)).add (hi (x + y + z)))
    (h.mono fun _ ht => ht x y z)
  rw [integral_add' ((hi (x + y)).add (hi (y + z))) (hi (z + x)),
      integral_add' (hi (x + y)) (hi (y + z)),
      integral_add' (((hi x).add (hi y)).add (hi z)) (hi (x + y + z)),
      integral_add' ((hi x).add (hi y)) (hi z), integral_add' (hi x) (hi y)] at e
  exact e

/-- One v, one product weight, all seven linear forms. -/
theorem projected_hlawka (hp : ∀ i, 1 < p i) (ht : ∀ i, Transform (p i) (a i) (f i))
    (hw : ∀ y, 0 ≤ weight q f y) : HH (projected q p a) := by
  let G := fun x y => |pairing x y| * weight q f y
  have hi : ∀ x, Integrable (G x) (productMeasure ι) :=
    fun x => (absolute_representation hp ht hw x).1
  have h : HH (fun x => ∫ y, G x y ∂productMeasure ι) := by
    apply hh_integral hi
    filter_upwards with y
    intro b c d
    simpa only [G, pair_add, add_mul] using mul_le_mul_of_nonneg_right
      (scalarHH (pairing b y) (pairing c y) (pairing d y)) (hw y)
  have eq : projected q p a = fun x => c₀ * ∫ y, G x y ∂productMeasure ι :=
    funext fun x => (absolute_representation hp ht hw x).2
  rw [eq]
  exact hh_mul h c₀_pos.le

abbrev p₀ : ℝ := 1 + 1 / 10^8
abbrev p₁ : ℝ := 1 + 1 / 10^8 + 1 / 10^18
abbrev band := Icc p₀ p₁
abbrev alpha : ℝ := 1 / p₀
def delta (r : ℝ) : ℝ := 1 - alpha * r
def rotation : ℂ := phase (π * (alpha - 1))
def coefficient (r b : ℝ) : ℂ := (b : ℂ) * phase (π * delta r)

/-- The inverse transform has angular frequency and the whole-line factor 1/(2π). -/
def density (r : ℝ) (a : ℂ) (u : ℝ) : ℂ :=
  (∫ t : ℝ, Complex.exp (-a * (|t| ^ r : ℝ)) *
    Complex.exp (-(t : ℂ) * u * Complex.I)) / (2 * (π : ℂ))

/-- First one-dimensional input, the undamped transform at every frequency. -/
def FourierInput : Prop :=
  ∀ {r b θ : ℝ}, r ∈ band → 0 < b → |θ| ≤ 4 / 10^18 →
    ∀ s : ℝ, (∫ u : ℝ, Complex.exp ((s : ℂ) * u * Complex.I) * density r (b * phase θ) u) =
      Complex.exp (-(b * phase θ) * (|s| ^ r : ℝ))

/-- Second one-dimensional input, the two comparison alternatives in the note. -/
def ComparisonInput : Prop :=
  ∀ {r b θ : ℝ}, r ∈ band → 0 < b → |θ| ≤ 4 / 10^18 → ∀ u : ℝ,
    ∃ R B : ℝ, 0 < B ∧
      ((1 / 65537 - 14 / 10^8) * B ≤ R ∧
        ‖density r (b * phase θ) u - (R : ℂ)‖ ≤ 17 * (4 / 10^18) * B ∨
       (1 / 6 - 18 / 256) * B ≤ R ∧
        ‖density r (b * phase θ) u - (R : ℂ)‖ ≤ 11 * (4 / 10^18) * B)

def factors (p b : ι → ℝ) (j : ι) : ℝ → ℂ := density (p j) (coefficient (p j) (b j))

private lemma angle_le {r : ℝ} (hr : r ∈ band) : |π * delta r| ≤ 4 / 10^18 := by
  rw [abs_mul, abs_of_pos Real.pi_pos]
  exact (spread r hr.1 hr.2).le

omit [Fintype ι] in
private lemma greater_one (hp : ∀ i, p i ∈ band) (i : ι) : 1 < p i := by
  have h : 1 + 1 / 10^8 ≤ p i := (hp i).1
  linarith

omit [Fintype ι] in
private lemma factors_transform (hF : FourierInput) (hp : ∀ i, p i ∈ band)
    {b : ι → ℝ} (hb : ∀ i, 0 < b i) (i : ι) :
    Transform (p i) (coefficient (p i) (b i)) (factors p b i) := by
  intro s
  simp only [phase, Complex.ofReal_mul]
  exact hF (hp i) (hb i) (angle_le (hp i)) s

/-- Uniform modulus bound for every positive dilation of all kernels. -/
theorem weight_dominates (hC : ComparisonInput) (hc : Fintype.card ι ≤ 7)
    (hp : ∀ i, p i ∈ band) {b : ι → ℝ} (hb : ∀ i, 0 < b i) (y : ι → ℝ) :
    ‖densityProduct (factors p b) y‖ ≤ 10^8 * weight rotation (factors p b) y := by
  have hr : π * (alpha - 1) = -(π * (1 - alpha)) := by ring
  unfold weight rotation densityProduct
  rw [hr]
  exact weightFromComparisons hc (fun i => factors p b i (y i))
    (fun i => hC (hp i) (hb i) (angle_le (hp i)) (y i))

theorem weight_nonneg (hC : ComparisonInput) (hc : Fintype.card ι ≤ 7)
    (hp : ∀ i, p i ∈ band) {b : ι → ℝ} (hb : ∀ i, 0 < b i) (y : ι → ℝ) :
    0 ≤ weight rotation (factors p b) y := by
  have h := (norm_nonneg _).trans (weight_dominates hC hc hp hb y)
  linarith

/-- Literal finite Luxemburg gauge, definitionally equal to LeeChecks.finiteGauge. -/
def gauge (p x : ι → ℝ) : ℝ := sInf {t : ℝ | 0 < t ∧ ∑ i, |x i / t| ^ p i ≤ 1}

/-- The product construction never uses a totalized zero integral for a
nonzero vector. Admissible scales exist and dominate every coordinate. -/
theorem gauge_positive (hp : ∀ i, 1 < p i) {x : ι → ℝ} (hx : x ≠ 0) : 0 < gauge p x := by
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  let B := 1 + ∑ i, |x i|
  have hB : 0 < B := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hm : ∑ i, |x i / B| ^ p i ≤ 1 := by
    calc
      _ ≤ ∑ i, |x i| / B := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_div, abs_of_pos hB]
        apply Real.rpow_le_self_of_le_one (div_nonneg (abs_nonneg _) hB.le) _ (hp i).le
        apply (div_le_one hB).mpr
        exact (Finset.single_le_sum (f := fun k => |x k|) (fun k _ => abs_nonneg _)
          (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
      _ ≤ 1 := by rw [← Finset.sum_div]; exact (div_le_one hB).mpr (le_add_of_nonneg_left zero_le_one)
  refine (abs_pos.mpr hj).trans_le (le_csInf ⟨B, hB, hm⟩ ?_)
  rintro t ⟨ht, hs⟩
  have hle : |x j / t| ^ p j ≤ 1 :=
    (Finset.single_le_sum (f := fun i => |x i / t| ^ p i)
      (fun i _ => Real.rpow_nonneg (abs_nonneg _) _) (Finset.mem_univ j)).trans hs
  by_contra! h
  rw [abs_div, abs_of_pos ht] at hle
  exact (Real.one_lt_rpow ((one_lt_div ht).mpr h) (zero_lt_one.trans (hp j))).not_ge hle

/-- The ray at arbitrary positive real scales. The common phase is independent of x. -/
def ray (p b x : ι → ℝ) : ℝ :=
  projected rotation p (fun i => coefficient (p i) (b i)) x

/-- Common projected Hlawka inequality for arbitrary coordinate dilations. -/
theorem ray_hlawka (hF : FourierInput) (hC : ComparisonInput) (hc : Fintype.card ι ≤ 7)
    (hp : ∀ i, p i ∈ band) {b : ι → ℝ} (hb : ∀ i, 0 < b i) :
    HH (ray p b) :=
  projected_hlawka (greater_one hp) (factors_transform hF hp hb)
    (weight_nonneg hC hc hp hb)

/-- Exact coefficients v^(1−αp) on the upper bank. -/
def bankScale (p : ι → ℝ) (v : ℝ) (i : ι) := v ^ delta (p i)

def bankL (p x : ι → ℝ) (v : ℝ) : ℂ :=
  (v ^ (alpha - 1) : ℝ) * rotation *
    ∫ r in Ioi 0, defect p (fun i => coefficient (p i) (bankScale p v i)) x r

def H (p x : ι → ℝ) (v : ℝ) : ℝ := -(bankL p x v).im / π

private lemma H_eq (p x : ι → ℝ) (v : ℝ) :
    H p x v = (v ^ (alpha - 1) / π) * ray p (bankScale p v) x := by
  unfold H bankL ray projected
  rw [mul_assoc, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, zero_mul, add_zero]
  ring

/-- Formula (8), with one shared nonnegative weight for every x at fixed v. -/
theorem equation_eight (hF : FourierInput) (hC : ComparisonInput) (hc : Fintype.card ι ≤ 7)
    (hp : ∀ i, p i ∈ band) {v : ℝ} (hv : 0 < v) :
    let W := weight rotation (factors p (bankScale p v))
    (∀ y, 0 ≤ W y) ∧ ∀ x,
      Integrable (fun y => |pairing x y| * W y) (productMeasure ι) ∧
      H p x v = c₀ / π * v ^ (alpha - 1) *
        ∫ y, |pairing x y| * W y ∂productMeasure ι := by
  have hb : ∀ i, 0 < bankScale p v i := fun _ => Real.rpow_pos_of_pos hv _
  have hw := weight_nonneg hC hc hp hb
  refine ⟨hw, fun x => ?_⟩
  obtain ⟨hi,he⟩ := absolute_representation (greater_one hp)
    (factors_transform hF hp hb) hw x
  refine ⟨hi, ?_⟩
  rw [H_eq, ray, he]
  ring

theorem H_hlawka (hF : FourierInput) (hC : ComparisonInput) (hc : Fintype.card ι ≤ 7)
    (hp : ∀ i, p i ∈ band) {v : ℝ} (hv : 0 < v) : HH (fun x => H p x v) := by
  have hb : ∀ i, 0 < bankScale p v i := fun _ => Real.rpow_pos_of_pos hv _
  simp_rw [H_eq]
  exact hh_mul (ray_hlawka hF hC hc hp hb)
    (div_nonneg (Real.rpow_nonneg hv.le _) Real.pi_pos.le)

private lemma ray_zero (hp : ∀ i, 1 < p i) (b : ι → ℝ) : ray p b 0 = 0 := by
  have hn (i : ι) := (zero_lt_one.trans (hp i)).ne'
  simp [ray, projected, defect, exponent, fun i => Real.zero_rpow (hn i)]

/-- An exact scalar inversion identity suffices for integrability. At nonzero
x this follows from positivity of the actual infimum. At zero the integrand
must be checked separately. -/
theorem outer_integrable {F : (ι → ℝ) → ℝ → ℝ}
    (hp : ∀ i, 1 < p i) (hzero : ∀ v, F 0 v = 0)
    (hinv : ∀ x, gauge p x = ∫ v in Ioi 0, F x v) (x : ι → ℝ) :
    IntegrableOn (F x) (Ioi 0) := by
  by_cases hx : x = 0
  · rw [hx, show F 0 = fun _ => 0 from funext hzero]
    exact integrable_zero ℝ ℝ _
  · apply Integrable.of_integral_ne_zero
    rw [← hinv]
    exact (gauge_positive hp hx).ne'

private lemma integrate_parameter {F : (ι → ℝ) → ℝ → ℝ}
    (hp : ∀ i, 1 < p i) (hzero : ∀ v, F 0 v = 0)
    (hinv : ∀ x, gauge p x = ∫ v in Ioi 0, F x v)
    (hall : ∀ v, 0 < v → HH (fun x => F x v)) : HH (gauge p) := by
  have he : gauge p = fun x => ∫ v in Ioi 0, F x v := funext hinv
  rw [he]
  refine hh_integral (G := F) (outer_integrable hp hzero hinv) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  exact hall v hv

/-- The only scalar inversion input for the rescaled ray. -/
def ScalarInput (p : ι → ℝ) : Prop :=
  ∀ x, gauge p x = ∫ v in Ioi 0, Real.exp (-v) * H p x v

/-- Conditional finite result. Its three named analytic inputs are explicit. -/
theorem gauge_hlawka (hF : FourierInput) (hC : ComparisonInput) (hc : Fintype.card ι ≤ 7)
    (hp : ∀ i, p i ∈ band) (hInv : ScalarInput p) : HH (gauge p) := by
  refine integrate_parameter (F := fun x v => Real.exp (-v) * H p x v)
    (greater_one hp) ?_ hInv ?_
  · intro v
    rw [H_eq, ray_zero (greater_one hp), mul_zero, mul_zero]
  · intro v hv
    exact hh_mul (H_hlawka hF hC hc hp hv) (Real.exp_pos _).le

/-- Before the last change of radial variables in the logarithmic proof,
the positive real scale is v in every coordinate. -/
def logRay (p x : ι → ℝ) (v : ℝ) : ℝ :=
  (phase (π * alpha) *
    ∫ r in Ioi 0, defect p (fun i => coefficient (p i) v) x r).im

/-- Alternative one-line input after Frullani and Fubini, with the Jacobian
e^(−v)/v. This formulation avoids introducing v^α in the radial variable. -/
def LogRayInput (p : ι → ℝ) : Prop :=
  ∀ x, gauge p x = ∫ v in Ioi 0, Real.exp (-v) / v / π * logRay p x v

/-- The upper logarithmic ray has precisely the same sign as (8). -/
theorem logRay_eq (p x : ι → ℝ) (v : ℝ) :
    logRay p x v = ray p (fun _ => v) x := by
  have he : phase (π * alpha) = -rotation := by
    unfold rotation phase
    rw [show π * alpha = π + π * (alpha - 1) by ring, Complex.ofReal_add,
      add_mul, Complex.exp_add, Complex.exp_pi_mul_I, neg_one_mul]
  rw [logRay, he, neg_mul, Complex.neg_im]
  rfl

/-- The alternative scalar input requires no further inversion assumption. -/
theorem gauge_hlawka_log (hF : FourierInput) (hC : ComparisonInput) (hc : Fintype.card ι ≤ 7)
    (hp : ∀ i, p i ∈ band) (hInv : LogRayInput p) : HH (gauge p) := by
  refine integrate_parameter (F := fun x v => Real.exp (-v) / v / π * logRay p x v)
    (greater_one hp) ?_ hInv ?_
  · intro v
    rw [logRay_eq, ray_zero (greater_one hp), mul_zero]
  · intro v hv
    simp_rw [logRay_eq]
    exact hh_mul (ray_hlawka hF hC hc hp (b := fun _ => v) (fun _ => hv))
      (div_nonneg (div_nonneg (Real.exp_pos _).le hv.le) Real.pi_pos.le)

/-- Interface to the seven-coordinate sampler. This is an implication
from the three displayed analytic lemmas, for exactly the prescribed band. -/
theorem finite_bridge (hF : FourierInput) (hC : ComparisonInput)
    (hInv : ∀ (κ : Type) [Fintype κ] (r : κ → ℝ), Fintype.card κ ≤ 7 →
      (∀ j, r j ∈ band) → ScalarInput r) :
    ∀ (κ : Type) [Fintype κ] (r x y z : κ → ℝ), Fintype.card κ ≤ 7 → (∀ j, r j ∈ band) →
      gauge r (x + y) + gauge r (y + z) + gauge r (z + x) ≤
        gauge r x + gauge r y + gauge r z + gauge r (x + y + z) := by
  intro κ inst r x y z hc hp
  exact gauge_hlawka hF hC hc hp (hInv κ r hc hp) x y z

/-- A stronger check of the paper's complex Fubini step. The absolute
product density is controlled by the projected weight, so both iterated
complex integrals and the absolute first moment converge. -/
theorem complex_fubini (hF : FourierInput) (hC : ComparisonInput) (hc : Fintype.card ι ≤ 7)
    (hp : ∀ i, p i ∈ band) {b : ι → ℝ} (hb : ∀ i, 0 < b i) (x : ι → ℝ) :
    let P := densityProduct (factors p b)
    Integrable (fun z : ℝ × (ι → ℝ) => (oscillation (pairing x z.2) z.1 : ℂ) * P z.2)
      ((volume.restrict (Ioi 0)).prod (productMeasure ι)) ∧
    Integrable (fun y => |pairing x y| * ‖P y‖) (productMeasure ι) := by
  intro P
  let W := weight rotation (factors p b)
  have ht := factors_transform hF hp hb
  have hw := weight_nonneg hC hc hp hb
  have he : ∀ y, ‖P y‖ ≤ 10^8 * W y := weight_dominates hC hc hp hb
  have hf : Integrable P (productMeasure ι) :=
    (product_mass (fun i => zero_lt_one.trans (greater_one hp i)) ht).1
  constructor
  · have hm : Measurable (fun z : ℝ × (ι → ℝ) => (oscillation (pairing x z.2) z.1 : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp (measurable_const.sub
        (Real.continuous_cos.measurable.comp
          (((pair_cont x).measurable.comp measurable_snd).div measurable_fst)))
    apply Integrable.mono' ((weighted_fubini (greater_one hp) ht hw x).const_mul (10^8))
      (hm.aestronglyMeasurable.mul hf.aestronglyMeasurable.comp_snd)
    filter_upwards with z
    rw [Pi.mul_apply, norm_mul, Complex.norm_of_nonneg (osc_nonneg _ _), mul_left_comm (10^8 : ℝ)]
    exact mul_le_mul_of_nonneg_left (he z.2) (osc_nonneg _ _)
  · apply Integrable.mono' (((absolute_representation (greater_one hp) ht hw x).1).const_mul (10^8))
      ((pair_cont x).abs.aestronglyMeasurable.mul hf.norm.aestronglyMeasurable)
    filter_upwards with y
    rw [Pi.mul_apply, Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _)),
      mul_left_comm (10^8 : ℝ)]
    exact mul_le_mul_of_nonneg_left (he y) (abs_nonneg _)

/- Exact controls. Each is a proved statement in the same kernel replay. -/

/-- The two signs of the phase cannot be interchanged on the upper bank.
Even an empty product has strictly negative imaginary part after rotation. -/
theorem sign_control (g : Fin 0 → ℝ → ℂ) (y : Fin 0 → ℝ) :
    (rotation * densityProduct g y).im < 0 ∧ 0 < weight rotation g y := by
  have h : rotation.im < 0 := by
    rw [rotation, phase, Complex.exp_ofReal_mul_I_im]
    unfold alpha p₀
    apply Real.sin_neg_of_neg_of_neg_pi_lt <;> linarith [Real.pi_pos]
  simpa [densityProduct, weight] using And.intro h (neg_pos.mpr h)

/-- A non-unit normalization of a correct one-dimensional density necessarily
fails at the origin. This includes omission of the factor 1/(2π). -/
theorem normalization_control {r : ℝ} {a : ℂ} {g : ℝ → ℂ}
    (hr : 0 < r) (ht : Transform r a g) {c : ℂ} (hc : c ≠ 1) :
    ¬ Transform r a (fun u => c * g u) := by
  intro h
  have hm : (∫ t, g t) = 1 := by simpa [phase, Real.zero_rpow hr.ne'] using ht 0
  have hw : (∫ t, c * g t) = 1 := by simpa [phase, Real.zero_rpow hr.ne'] using h 0
  rw [integral_const_mul, hm, mul_one] at hw
  exact hc hw

/-- In particular, the unnormalized whole-line transform has the wrong mass. -/
theorem two_pi_control {r : ℝ} {a : ℂ} {g : ℝ → ℂ}
    (hr : 0 < r) (ht : Transform r a g) :
    ¬ Transform r a (fun u => 2 * (π : ℂ) * g u) := by
  apply normalization_control hr ht
  exact_mod_cast (show (2 : ℝ) * π ≠ 1 by linarith [Real.pi_gt_three])

/-- The cosine step does not factor pointwise. -/
theorem cosine_control :
    Real.cos (π / 2 + π / 2) ≠ Real.cos (π / 2) * Real.cos (π / 2) := by
  rw [add_halves, Real.cos_pi, Real.cos_pi_div_two]
  norm_num

/-- Applying Hlawka before radial integration gives a false statement.
At r = 1 the scalar triple (π/3,π/3,π/3) has deficit exactly −1. -/
theorem oscillation_control :
    let t := π / 3
    3 * oscillation t 1 + oscillation (t + t + t) 1 - 3 * oscillation (t + t) 1 = -1 := by
  simp only [oscillation, div_one]
  rw [show π / 3 + π / 3 + π / 3 = π by ring,
    show π / 3 + π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi,
    Real.cos_pi_div_three]
  norm_num

/-- Negative projections require the absolute value on the right. -/
theorem negative_projection_control :
    (∫ r in Ioi 0, oscillation (-1) r) = c₀ ∧
      (∫ r in Ioi 0, oscillation (-1) r) ≠ c₀ * (-1) := by
  rw [radial_identity, abs_neg, abs_one, mul_one, mul_neg_one]
  exact ⟨rfl, by linarith [c₀_pos]⟩

/-- Zero projections and the zero input are covered without dividing by their norm. -/
theorem vanishing_control (hp : ∀ i, 1 < p i) (v : ℝ) :
    H p 0 v = 0 ∧ logRay p 0 v = 0 ∧ (∫ r in Ioi 0, oscillation 0 r) = 0 := by
  simp only [H_eq, logRay_eq, ray_zero hp, mul_zero, radial_identity, abs_zero, and_self]

end LeeProduct
end
end

/-!
## Identification of the analytic inputs and the source-level conclusion

The real integral test below is made only after checking membership with the
extended nonnegative integral. The Fourier and scalar integrability results
are stated explicitly at the types used in the product argument.
-/
section
open MeasureTheory Filter
open scoped Real ENNReal
namespace LeeTransfer

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p x : Ω → ℝ}

/-- Positive-scale admissibility and finite modular at some scale agree. -/
theorem member_iff_admissible (hm : AEMeasurable p μ) (hp : ∀ᵐ t ∂μ, 1 ≤ p t ∧ p t ≤ 2) :
    Member μ p x ↔ AEMeasurable x μ ∧ ∃ b : ℝ, 0 < b ∧ modular μ p x b ≤ 1 := by
  constructor
  · intro hx
    let b := max 1 (energy μ p x 1)
    have hb : 1 ≤ b := le_max_left _ _
    have hb0 := one_pos.trans_le hb
    refine ⟨hx.1, b, hb0, (energy_test hm hp hx b).mpr ?_⟩
    apply le_of_mul_le_mul_left _ hb0
    calc
      b * energy μ p x b ≤ 1 * energy μ p x 1 := scale_mono hm hp hx one_pos hb
      _ = energy μ p x 1 := one_mul _
      _ ≤ b := le_max_right _ _
      _ = b * 1 := (mul_one _).symm
  · rintro ⟨hx, b, hb, h⟩
    exact ⟨hx, b, hb, lt_of_le_of_lt h ENNReal.one_lt_top⟩

/-- On a member the infimum also has its literal real-integral expression. -/
theorem lux_real (hm : AEMeasurable p μ) (hp : ∀ᵐ t ∂μ, 1 ≤ p t ∧ p t ≤ 2)
    (hx : Member μ p x) :
    (∀ b : ℝ, 0 < b → Integrable (fun t => |x t / b| ^ p t) μ) ∧
    lux μ p x = sInf {b : ℝ | 0 < b ∧ (∫ t, |x t / b| ^ p t ∂μ) ≤ 1} := by
  refine ⟨fun b _ => int_row hm hp hx b, ?_⟩
  simp only [lux, energy_test hm hp hx, energy, row]

end LeeTransfer

namespace LeeSolution

open LeeChecks LeeTransfer

/-- Identity of the angular-frequency conventions, including the normalization. -/
theorem density_eq (r : ℝ) (a : ℂ) (u : ℝ) :
    LeeProduct.density r a u = LeeFourier.density r a u := rfl

theorem fourier_input : LeeProduct.FourierInput := by
  intro r b θ hr hb hθ s
  exact LeeFourier.density_transform hr hb hθ s

/-- Both the density and the oscillatory integrand are genuinely integrable. -/
theorem fourier_integrable {r b θ : ℝ} (hr : r ∈ band) (hb : 0 < b)
    (hθ : |θ| ≤ 4 / 10^18) (s : ℝ) :
    let f := LeeProduct.density r (b * LeeProduct.phase θ)
    Integrable f ∧ Integrable (fun u => |u| * ‖f u‖) ∧
    Integrable (fun u : ℝ => Complex.exp ((s : ℂ) * u * Complex.I) * f u) := by
  intro f
  have h := LeeFourier.density_moments hr hb hθ
  refine ⟨h.1, h.2.1, Integrable.of_integral_ne_zero ?_⟩
  intro he
  exact Complex.exp_ne_zero _ ((fourier_input hr hb hθ s).symm.trans he)

theorem comparison_input : LeeProduct.ComparisonInput := by
  intro r b θ hr hb hθ u
  exact LeeFourier.density_comparison hr hb hθ u

variable {ι : Type} [Fintype ι]

/-- The three gauge definitions have exactly the same infimum. -/
theorem gauge_eq (p x : ι → ℝ) :
    LeeProduct.gauge p x = finiteGauge p x ∧ LeeInversion.gauge p x = finiteGauge p x :=
  ⟨rfl, rfl⟩

/-- The same bank, coefficient powers, negative imaginary part and divisor π. -/
theorem H_eq (p x : ι → ℝ) (v : ℝ) :
    LeeProduct.H p x v = LeeInversion.H p x v := rfl

theorem scalar_integrable {p : ι → ℝ} (hp : ∀ i, p i ∈ band) (x : ι → ℝ) :
    IntegrableOn (fun v => Real.exp (-v) * LeeProduct.H p x v) (Set.Ioi 0) :=
  LeeInversion.H_integrable hp x

theorem scalar_input {p : ι → ℝ} (hp : ∀ i, p i ∈ band) : LeeProduct.ScalarInput p :=
  fun x => LeeInversion.finiteGauge_inversion hp x

/-- A single nonnegative weight works simultaneously for every vector at v. -/
theorem representation {p : ι → ℝ} (hc : Fintype.card ι ≤ 7)
    (hp : ∀ i, p i ∈ band) {v : ℝ} (hv : 0 < v) :
    let W := LeeProduct.weight LeeProduct.rotation (LeeProduct.factors p (LeeProduct.bankScale p v))
    (∀ y, 0 ≤ W y) ∧ ∀ x,
      Integrable (fun y => |LeeProduct.pairing x y| * W y) (LeeProduct.productMeasure ι) ∧
      LeeProduct.H p x v = LeeProduct.c₀ / π * v ^ (LeeProduct.alpha - 1) *
        ∫ y, |LeeProduct.pairing x y| * W y ∂LeeProduct.productMeasure ι :=
  LeeProduct.equation_eight fourier_input comparison_input hc hp hv

/-- All three analytic premises of the product argument are now supplied. -/
theorem finite_band : finiteHHOn band :=
  LeeProduct.finite_bridge fourier_input comparison_input (fun _ _ _ _ hp => scalar_input hp)

/-- This includes every measurable exponent taking values in the closed band. -/
theorem band_hlawka : ∀ p : ℝ → ℝ,
    AEMeasurable p interval → (∀ᵐ t ∂interval, p t ∈ band) → HH p :=
  band_of_finite finite_band

theorem witness_hlawka : HH witness :=
  band_hlawka witness witnessProperties.1.aemeasurable
    (Eventually.of_forall witnessProperties.2.1)

theorem sorted_seven : sortedSeven := witness_iff_sorted.mp witness_hlawka

/-- The counterexample is everywhere measurable and in range, and is
nonconstant modulo null sets even after restriction to the open unit interval. -/
theorem counterexample :
    Measurable witness ∧ (∀ t, 1 ≤ witness t ∧ witness t ≤ 2) ∧ HH witness ∧
    ¬ ∃ c : ℝ, ∀ᵐ t ∂interval, witness t = c :=
  ⟨witnessProperties.1, witnessProperties.2.2.1, witness_hlawka, witnessProperties.2.2.2⟩

/-- Pointwise range and measurable representatives for the exponent also
give a false implication. The vectors still range over every member. -/
theorem pointwise_disproof :
    ¬ (∀ p : ℝ → ℝ, Measurable p → (∀ t ∈ Set.Ioo (0 : ℝ) 1, 1 ≤ p t ∧ p t ≤ 2) →
      (∀ x y z : ℝ → ℝ, Member interval p x → Member interval p y → Member interval p z →
        lux interval p (x + y) + lux interval p (y + z) + lux interval p (z + x) ≤
          lux interval p x + lux interval p y + lux interval p z + lux interval p (x + y + z)) →
      ∃ c : ℝ, ∀ᵐ t ∂interval, p t = c) := by
  intro h
  obtain ⟨hm, hp, hh, hn⟩ := counterexample
  exact hn (h witness hm (fun t _ => hp t) hh)

/-- Negation of Lee, arXiv:2610.23785v2, Conjecture 6.6, for the original
Luxemburg norm on the real Nakano space over (0,1). -/
theorem disproof : ¬ LeeTransfer.lee := by
  intro h
  obtain ⟨hm, hp, hh, hn⟩ := counterexample
  exact hn (h witness hm.aemeasurable (Eventually.of_forall hp) hh)

end LeeSolution
end

/- Public declarations, in source order. -/
#print axioms LeeChecks.scalarHH
#print axioms LeeChecks.integralHH
#print axioms LeeChecks.sevenColumns
#print axioms LeeChecks.sevenMoments
#print axioms LeeChecks.absorbWeight
#print axioms LeeChecks.gaugeLevel
#print axioms LeeChecks.finiteGauge
#print axioms LeeChecks.zeroGauge
#print axioms LeeChecks.calibratedGauge
#print axioms LeeChecks.reconstruct
#print axioms LeeChecks.witness
#print axioms LeeChecks.witnessProperties
#print axioms LeeChecks.spread
#print axioms LeeChecks.sector
#print axioms LeeChecks.upperBank
#print axioms LeeChecks.weightFromComparisons
#print axioms LeeChecks.reconstructOn
#print axioms LeeTransfer.modular
#print axioms LeeTransfer.Member
#print axioms LeeTransfer.lux
#print axioms LeeTransfer.ae_congr
#print axioms LeeTransfer.member_add
#print axioms LeeTransfer.calibration
#print axioms LeeTransfer.band
#print axioms LeeTransfer.seven_norms_on
#print axioms LeeTransfer.seven_norms
#print axioms LeeTransfer.interval
#print axioms LeeTransfer.HH
#print axioms LeeTransfer.lee
#print axioms LeeTransfer.finiteHHOn
#print axioms LeeTransfer.band_of_finite
#print axioms LeeTransfer.levels
#print axioms LeeTransfer.witness_of_finite
#print axioms LeeTransfer.reduction
#print axioms LeeTransfer.witness_iff_finite
#print axioms LeeTransfer.sortedSeven
#print axioms LeeTransfer.finite_iff_sorted
#print axioms LeeTransfer.witness_iff_sorted
#print axioms LeeTransfer.sorted_suffices
#print axioms LeeFourier.profile
#print axioms LeeFourier.kernel
#print axioms LeeFourier.density
#print axioms LeeFourier.profile_integrable
#print axioms LeeFourier.kernel_integrable
#print axioms LeeFourier.density_even
#print axioms LeeFourier.density_rescale
#print axioms LeeFourier.density_cosine
#print axioms LeeFourier.scale
#print axioms LeeFourier.size
#print axioms LeeFourier.density_bounds
#print axioms LeeFourier.density_comparison
#print axioms LeeFourier.density_positive
#print axioms LeeFourier.density_tail_bound
#print axioms LeeFourier.density_continuous
#print axioms LeeFourier.density_dilation
#print axioms LeeFourier.density_moments
#print axioms LeeFourier.density_fourier
#print axioms LeeFourier.density_transform
#print axioms LeeFourier.density_mass
#print axioms LeeFourier.density_low
#print axioms LeeFourier.density_high
#print axioms LeeFourier.density_comparison_complex
#print axioms LeeFourier.density_sector
#print axioms LeeFourier.upper_bank_density
#print axioms LeeInversion.p₀
#print axioms LeeInversion.p₁
#print axioms LeeInversion.alpha
#print axioms LeeInversion.beta
#print axioms LeeInversion.Band
#print axioms LeeInversion.rot
#print axioms LeeInversion.gauge
#print axioms LeeInversion.frullani
#print axioms LeeInversion.B
#print axioms LeeInversion.B_bound
#print axioms LeeInversion.modular
#print axioms LeeInversion.kernel
#print axioms LeeInversion.kernel_integral
#print axioms LeeInversion.delta
#print axioms LeeInversion.unitCoeff
#print axioms LeeInversion.bankCoeff
#print axioms LeeInversion.prefactor
#print axioms LeeInversion.L
#print axioms LeeInversion.H
#print axioms LeeInversion.angle_bound
#print axioms LeeInversion.cut_bound
#print axioms LeeInversion.bank_conj
#print axioms LeeInversion.damped
#print axioms LeeInversion.direct
#print axioms LeeInversion.damped_integrable
#print axioms LeeInversion.direct_integrable
#print axioms LeeInversion.scale_identity
#print axioms LeeInversion.L_integrable
#print axioms LeeInversion.finiteGauge_inversion
#print axioms LeeInversion.H_integrable
#print axioms LeeInversion.lower_inversion
#print axioms LeeInversion.upper_phase
#print axioms LeeInversion.vanishing
#print axioms LeeInversion.coefficient_phase
#print axioms LeeInversion.L_continuous
#print axioms LeeInversion.real_ray
#print axioms LeeInversion.A
#print axioms LeeInversion.abel
#print axioms LeeInversion.abel_formula
#print axioms LeeInversion.A_bound
#print axioms LeeInversion.A_half
#print axioms LeeInversion.rho
#print axioms LeeInversion.indicator_limit
#print axioms LeeInversion.abel_integrable
#print axioms LeeProduct.oscillation
#print axioms LeeProduct.oscillation_integrable
#print axioms LeeProduct.c₀
#print axioms LeeProduct.c₀_pos
#print axioms LeeProduct.c₀_formula
#print axioms LeeProduct.radial_identity
#print axioms LeeProduct.productMeasure
#print axioms LeeProduct.densityProduct
#print axioms LeeProduct.pairing
#print axioms LeeProduct.phase
#print axioms LeeProduct.Transform
#print axioms LeeProduct.exponent
#print axioms LeeProduct.product_mass
#print axioms LeeProduct.product_transform
#print axioms LeeProduct.product_cosine
#print axioms LeeProduct.defect
#print axioms LeeProduct.product_defect
#print axioms LeeProduct.defect_integrable
#print axioms LeeProduct.weight
#print axioms LeeProduct.projected
#print axioms LeeProduct.weighted_fubini
#print axioms LeeProduct.absolute_representation
#print axioms LeeProduct.HH
#print axioms LeeProduct.projected_hlawka
#print axioms LeeProduct.p₀
#print axioms LeeProduct.p₁
#print axioms LeeProduct.band
#print axioms LeeProduct.alpha
#print axioms LeeProduct.delta
#print axioms LeeProduct.rotation
#print axioms LeeProduct.coefficient
#print axioms LeeProduct.density
#print axioms LeeProduct.FourierInput
#print axioms LeeProduct.ComparisonInput
#print axioms LeeProduct.factors
#print axioms LeeProduct.weight_dominates
#print axioms LeeProduct.weight_nonneg
#print axioms LeeProduct.gauge
#print axioms LeeProduct.gauge_positive
#print axioms LeeProduct.ray
#print axioms LeeProduct.ray_hlawka
#print axioms LeeProduct.bankScale
#print axioms LeeProduct.bankL
#print axioms LeeProduct.H
#print axioms LeeProduct.equation_eight
#print axioms LeeProduct.H_hlawka
#print axioms LeeProduct.outer_integrable
#print axioms LeeProduct.ScalarInput
#print axioms LeeProduct.gauge_hlawka
#print axioms LeeProduct.logRay
#print axioms LeeProduct.LogRayInput
#print axioms LeeProduct.logRay_eq
#print axioms LeeProduct.gauge_hlawka_log
#print axioms LeeProduct.finite_bridge
#print axioms LeeProduct.complex_fubini
#print axioms LeeProduct.sign_control
#print axioms LeeProduct.normalization_control
#print axioms LeeProduct.two_pi_control
#print axioms LeeProduct.cosine_control
#print axioms LeeProduct.oscillation_control
#print axioms LeeProduct.negative_projection_control
#print axioms LeeProduct.vanishing_control
#print axioms LeeTransfer.member_iff_admissible
#print axioms LeeTransfer.lux_real
#print axioms LeeSolution.density_eq
#print axioms LeeSolution.fourier_input
#print axioms LeeSolution.fourier_integrable
#print axioms LeeSolution.comparison_input
#print axioms LeeSolution.gauge_eq
#print axioms LeeSolution.H_eq
#print axioms LeeSolution.scalar_integrable
#print axioms LeeSolution.scalar_input
#print axioms LeeSolution.representation
#print axioms LeeSolution.finite_band
#print axioms LeeSolution.band_hlawka
#print axioms LeeSolution.witness_hlawka
#print axioms LeeSolution.sorted_seven
#print axioms LeeSolution.counterexample
#print axioms LeeSolution.pointwise_disproof
#print axioms LeeSolution.disproof
