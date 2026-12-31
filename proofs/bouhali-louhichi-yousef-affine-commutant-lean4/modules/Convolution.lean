import Moments
import Mathlib.MeasureTheory.Integral.Prod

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
