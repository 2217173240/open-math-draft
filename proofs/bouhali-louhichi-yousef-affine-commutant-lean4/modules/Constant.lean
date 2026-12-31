import Trace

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
