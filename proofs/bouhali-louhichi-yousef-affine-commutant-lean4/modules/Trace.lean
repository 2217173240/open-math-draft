import Below
import Convolution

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
