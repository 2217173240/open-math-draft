import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.Bernoulli
import Mathlib.Tactic

/-!
# A disproof of Feng Qi's Conjecture 12.1 (arXiv:2612.47060v1)

The source definitions for k ≥ 1 appear below, including the logarithmic derivative of Γ.
The case m = 0 suffices. Euler's formula gives a rescaled limit whose negative logarithm
would have alternating derivatives. Taylor series at positive real centers then force
a three-point inequality that fails at the imaginary boundary. The contradiction excludes
even an unbounded sequence of orders k without a strict violation.
-/

noncomputable section
open Filter Set Topology
open scoped ContDiff
namespace Qi

/- Secants control derivatives of convex approximants. -/
private lemma tower_limit {s : Set ℝ} (hs : IsOpen s) (hc : Convex ℝ s)
    (A : ℕ → ℕ → ℝ → ℝ) (B : ℕ → ℝ → ℝ)
    (hA : ∀ᶠ n in atTop, ∀ j x, x ∈ s →
      HasDerivAt (A n j) (-A n (j+1) x) x ∧ 0 ≤ A n (j+2) x)
    (hB : ∀ j x, x ∈ s → HasDerivAt (B j) (-B (j+1) x) x)
    (h0 : ∀ x ∈ s, Tendsto (fun n ↦ A n 0 x) atTop (𝓝 (B 0 x))) :
    ∀ j x, x ∈ s → Tendsto (fun n ↦ A n j x) atTop (𝓝 (B j x)) := by
  intro j
  induction j with
  | zero => exact h0
  | succ j ih =>
    intro x hx
    have hcv : ∀ᶠ n in atTop, ConvexOn ℝ s (A n j) ∧
        HasDerivAt (A n j) (-A n (j+1) x) x := by
      filter_upwards [hA] with n hn
      refine ⟨?_, (hn j x hx).1⟩
      apply convexOn_of_hasDerivWithinAt2_nonneg hc (f' := fun y ↦ -A n (j+1) y)
        (f'' := A n (j+2))
      · exact fun y hy ↦ (hn j y hy).1.continuousAt.continuousWithinAt
      · exact fun y hy ↦ (hn j y (interior_subset hy)).1.hasDerivWithinAt
      · intro y hy
        simpa using! (hn (j+1) y (interior_subset hy)).1.neg.hasDerivWithinAt
          (s := interior s)
      · exact fun y hy ↦ (hn j y (interior_subset hy)).2
    have sl (y : ℝ) (hy : y ∈ s) :
        Tendsto (fun n ↦ slope (A n j) x y) atTop (𝓝 (slope (B j) x y)) := by
      simp only [slope_def_field]
      exact ((ih y hy).sub (ih x hx)).div_const (y-x)
    have lim := (hB j x hx).tendsto_slope
    suffices h : Tendsto (fun n ↦ -A n (j+1) x) atTop (𝓝 (-B (j+1) x)) by
      simpa using h.neg
    apply tendsto_order.mpr
    constructor
    · intro a ha
      obtain ⟨y, hy, hyx, hay⟩ := ((eventually_mem_set.mpr
        (show s ∈ 𝓝[<] x from nhdsWithin_le_nhds (hs.mem_nhds hx))).and
        ((eventually_mem_set.mpr self_mem_nhdsWithin).and ((lim.mono_left (nhdsLT_le_nhdsNE x)).eventually
          (lt_mem_nhds ha)))).exists
      filter_upwards [hcv, (sl y hy).eventually (lt_mem_nhds hay)]
        with n hn hny
      exact hny.trans_le ((slope_comm _ _ _).le.trans
        (hn.1.slope_le_of_hasDerivAt hy hx hyx hn.2))
    · intro a ha
      obtain ⟨y, hy, hxy, hya⟩ := ((eventually_mem_set.mpr
        (show s ∈ 𝓝[>] x from nhdsWithin_le_nhds (hs.mem_nhds hx))).and
        ((eventually_mem_set.mpr self_mem_nhdsWithin).and ((lim.mono_left (nhdsGT_le_nhdsNE x)).eventually
          (gt_mem_nhds ha)))).exists
      filter_upwards [hcv, (sl y hy).eventually (gt_mem_nhds hya)]
        with n hn hny
      exact (hn.1.le_slope_of_hasDerivAt hx hy hxy hn.2).trans_lt hny

private lemma smooth_iter {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {s : Set 𝕜} (hs : IsOpen s) {f : 𝕜 → 𝕜} (hf : ContDiffOn 𝕜 ∞ f s) (j : ℕ) :
    ContDiffOn 𝕜 ∞ (iteratedDeriv j f) s := by
  induction j with
  | zero => simpa using hf
  | succ j ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv_of_isOpen hs le_rfl

private lemma iter_deriv {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {s : Set 𝕜} (hs : IsOpen s) {f : 𝕜 → 𝕜} (hf : ContDiffOn 𝕜 ∞ f s)
    (j : ℕ) {x : 𝕜} (hx : x ∈ s) :
    HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j+1) f x) x := by
  rw [iteratedDeriv_succ]
  exact (((smooth_iter hs hf j).differentiableOn (by simp) x hx).differentiableAt
    (hs.mem_nhds hx)).hasDerivAt

private def signed (f : ℝ → ℝ) (j : ℕ) (x : ℝ) := (-1 : ℝ)^j * iteratedDeriv j f x

private lemma signed_deriv {s : Set ℝ} (hs : IsOpen s) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f s) (j : ℕ) {x : ℝ} (hx : x ∈ s) :
    HasDerivAt (signed f j) (-signed f (j+1) x) x := by
  simpa [signed, pow_succ] using! (iter_deriv hs hf j hx).const_mul ((-1:ℝ)^j)

private def lg (x : ℝ) := Real.log (Real.Gamma x)

private lemma gamma_smooth : ContDiffOn ℝ ∞ Real.Gamma (Ioi 0) := by
  have hc : DifferentiableOn ℂ Complex.Gamma {z : ℂ | 0 < z.re} := by
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    apply Complex.differentiableAt_Gamma
    intro m hm
    change 0 < z.re at hz
    rw [hm, Complex.neg_re, Complex.natCast_re] at hz
    linarith [Nat.cast_nonneg (α := ℝ) m]
  intro x hx
  have hg : AnalyticAt ℂ Complex.Gamma (x : ℂ) :=
    hc.analyticAt (isOpen_lt continuous_const Complex.continuous_re |>.mem_nhds
      (show 0 < (x : ℂ).re from hx))
  simpa only [Complex.Gamma_ofReal, Complex.ofReal_re] using
    (hg.contDiffAt (n := ∞)).real_of_complex.contDiffWithinAt (s := Ioi 0)

private lemma lg_smooth : ContDiffOn ℝ ∞ lg (Ioi 0) :=
  gamma_smooth.log (fun _ hx ↦ (Real.Gamma_pos_of_pos hx).ne')

/-- The real digamma function in the source. -/
def psi (x : ℝ) : ℝ := deriv Real.Gamma x / Real.Gamma x

private lemma lg_deriv {x : ℝ} (hx : 0 < x) : deriv lg x = psi x := by
  exact (((gamma_smooth.differentiableOn (by simp) x hx).differentiableAt
    (Ioi_mem_nhds hx)).hasDerivAt.log (Real.Gamma_pos_of_pos hx).ne').deriv

/- Signed derivatives of the finite approximants to log Γ. -/
private def euler (N : ℕ) : ℕ → ℝ → ℝ
  | 0 => fun x ↦ Real.BohrMollerup.logGammaSeq x N
  | 1 => fun x ↦ (∑ m ∈ Finset.range (N+1), 1 / (x + m)) - Real.log N
  | k+2 => fun x ↦ ∑ m ∈ Finset.range (N+1), ((k+1).factorial : ℝ) / (x + m) ^ (k+2)

private lemma sum_deriv (N k : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ ↦ ∑ m ∈ Finset.range (N+1), (k.factorial : ℝ) / (y + m) ^ (k+1))
      (-euler N (k+2) x) x := by
  simp only [euler, ← Finset.sum_neg_distrib]
  refine HasDerivAt.fun_sum (A := fun (m : ℕ) (y : ℝ) ↦ (k.factorial : ℝ) / (y + m) ^ (k+1)) ?_
  intro m _
  have hp : x + (m : ℝ) ≠ 0 := by positivity
  have h := (hasDerivAt_const x (k.factorial : ℝ)).div
    (((hasDerivAt_id' x).add_const (m : ℝ)).pow (k+1)) (pow_ne_zero _ hp)
  convert! h using 1
  simp only [Pi.pow_apply, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel,
    pow_succ]
  field_simp
  ring

private lemma euler_deriv (N j : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (euler N j) (-euler N (j+1) x) x := by
  match j with
  | 0 =>
    have h : HasDerivAt (fun y : ℝ ↦ ∑ m ∈ Finset.range (N+1), Real.log (y + m))
        (∑ m ∈ Finset.range (N+1), 1 / (x + m)) x := by
      refine HasDerivAt.fun_sum (A := fun (m : ℕ) (y : ℝ) ↦ Real.log (y + m)) ?_
      intro m _
      simpa using ((hasDerivAt_id' x).add_const (m : ℝ)).log (by dsimp; positivity)
    simpa [euler, Real.BohrMollerup.logGammaSeq] using!
      ((((hasDerivAt_id' x).mul_const (Real.log N)).add_const (Real.log N.factorial)).sub h)
  | 1 => simpa [euler] using (sum_deriv N 0 hx).sub_const (Real.log N)
  | n+2 => exact sum_deriv N (n+1) hx

private lemma poly_sum (k : ℕ) (hk : 0 < k) {x : ℝ} (hx : 0 < x) :
    HasSum (fun m : ℕ ↦ (k.factorial : ℝ) / (x + m)^(k+1))
      ((-1:ℝ)^(k-1) * iteratedDeriv k psi x) := by
  have h := tower_limit isOpen_Ioi (convex_Ioi (0:ℝ)) euler (signed lg)
    (Eventually.of_forall fun N j y hy ↦ ⟨euler_deriv N j hy, by
      change 0 < y at hy
      simp only [euler]
      exact Finset.sum_nonneg fun _ _ ↦ by positivity⟩)
    (fun j _ hy ↦ signed_deriv isOpen_Ioi lg_smooth j hy)
    (fun y hy ↦ by simpa [euler, signed, lg] using Real.BohrMollerup.tendsto_log_gamma hy)
    (k+1) x hx
  have heq : deriv lg =ᶠ[𝓝 x] psi := by
    filter_upwards [Ioi_mem_nhds hx] with y hy using lg_deriv hy
  rw [signed, iteratedDeriv_succ', heq.iteratedDeriv_eq] at h
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun m ↦ by positivity),
    ← tendsto_add_atTop_iff_nat 1]
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  simpa [euler, pow_succ] using h

/- Qi's positive-k branch. The sum has m terms, indexed here from zero. -/
def coefficient (k n : ℕ) : ℝ :=
  (bernoulli (2*n) : ℝ) * ((2*n+k-1).factorial : ℝ) / (2*n).factorial

def remainder (k m : ℕ) (x : ℝ) : ℝ :=
  (-1:ℝ)^(k-1) * iteratedDeriv k psi x - ((k-1).factorial : ℝ) / x^k -
    (k.factorial : ℝ) / (2 * x^(k+1)) -
      ∑ j ∈ Finset.range m, coefficient k (j+1) / x^(2*(j+1)+k)

def normalized (k m : ℕ) (x : ℝ) : ℝ :=
  x^(2*m+k+2) / coefficient k (m+1) * remainder k m x

def negativeLog (k m : ℕ) (x : ℝ) : ℝ := -Real.log (normalized k m x)

private lemma normalized_zero (k : ℕ) (y : ℝ) :
    normalized k 0 y = y^(k+2) / (((k+1).factorial : ℝ) / 12) *
      ((-1:ℝ)^(k-1) * iteratedDeriv k psi y - ((k-1).factorial : ℝ) / y^k -
        (k.factorial : ℝ) / (2 * y^(k+1))) := by
  have hc : coefficient k 1 = ((k+1).factorial : ℝ) / 12 := by
    unfold coefficient
    rw [show 2 * 1 + k - 1 = k + 1 by omega]
    norm_num [bernoulli_two, Nat.factorial]
    ring
  simp [normalized, remainder, hc]

private lemma normalized_smooth (k : ℕ) : ContDiffOn ℝ ∞ (normalized k 0) (Ioi 0) := by
  have hpsi : ContDiffOn ℝ ∞ psi (Ioi 0) :=
    (lg_smooth.deriv_of_isOpen isOpen_Ioi le_rfl).congr fun _ hx ↦ (lg_deriv hx).symm
  have h := smooth_iter isOpen_Ioi hpsi k
  rw [show normalized k 0 = _ from funext (normalized_zero k)]
  exact ContDiffOn.mul (contDiffOn_id.pow _ |>.div_const _)
    (((contDiffOn_const.mul h).sub (contDiffOn_const.div (contDiffOn_id.pow _)
      (fun _ hx ↦ pow_ne_zero _ (ne_of_gt hx)))).sub
        (contDiffOn_const.div (contDiffOn_const.mul (contDiffOn_id.pow _))
          (fun _ hx ↦ mul_ne_zero (by norm_num) (pow_ne_zero _ (ne_of_gt hx)))))

private def mode (k : ℕ) (x : ℝ) (m : ℕ) : ℝ :=
  1 / (1 + ((m : ℝ) / x) / k)^(k+1)

private def series (k : ℕ) (x : ℝ) : ℝ := ∑' m, mode k x m

private lemma mode_sum {k : ℕ} (hk : 0 < k) {x : ℝ} (hx : 0 < x) :
    HasSum (mode k x) (((k:ℝ)*x)^(k+1) / (k.factorial : ℝ) *
      ((-1:ℝ)^(k-1) * iteratedDeriv k psi (k*x))) := by
  have hk' : 0 < (k:ℝ) := by positivity
  have hf : 0 < (k.factorial:ℝ) := by positivity
  convert! (poly_sum k hk (mul_pos hk' hx)).mul_left (((k:ℝ)*x)^(k+1) / k.factorial) using 1
  funext m
  unfold mode
  rw [show 1 + ((m:ℝ)/x)/k = (k*x+m)/(k*x) by field_simp, div_pow]
  field_simp

/- Exact rescaling of the original remainder, before taking any limit. -/
private lemma scale {k : ℕ} (hk : 0 < k) {x : ℝ} (hx : 0 < x) :
    normalized k 0 (k*x) = 12 * x * ((k:ℝ) / (k+1)) * (series k x - x - 1/2) := by
  have hk' : 0 < (k:ℝ) := by positivity
  have hf : 0 < ((k-1).factorial:ℝ) := by positivity
  have fac : (k.factorial:ℝ) = k * ((k-1).factorial:ℝ) := by
    exact_mod_cast (show k.factorial = k * (k-1).factorial from by
      cases k with
      | zero => omega
      | succ n => exact Nat.factorial_succ n)
  rw [normalized_zero, series, (mode_sum hk hx).tsum_eq, Nat.factorial_succ k,
    Nat.cast_mul, Nat.cast_add_one, fac, pow_succ _ (k+1), pow_succ _ k]
  field_simp

private def idx (n : ℕ) := n+1

private lemma idx_pos (n : ℕ) : 0 < idx n := by unfold idx; omega

private lemma idx_top : Tendsto idx atTop atTop :=
  tendsto_atTop_mono (fun n ↦ show n ≤ idx n by unfold idx; omega) tendsto_id

private lemma mode_limit (x : ℝ) (m : ℕ) :
    Tendsto (fun k ↦ mode k x m) atTop (𝓝 (Real.exp (-x⁻¹) ^ m)) := by
  have ht : Tendsto (fun k : ℕ ↦ 1 + ((m:ℝ)/x)/k) atTop (𝓝 1) := by
    simpa using ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop
      ((m:ℝ)/x)).const_add 1
  have h := ((Real.tendsto_one_add_div_pow_exp ((m:ℝ) / x)).mul ht).inv₀
    (show Real.exp ((m:ℝ)/x) * 1 ≠ 0 by positivity)
  rw [← Real.exp_nat_mul, mul_neg, ← div_eq_mul_inv, Real.exp_neg]
  simpa [mode, pow_succ] using h

private lemma mode_bound (n m : ℕ) {x : ℝ} (hx : 0 < x) :
    ‖mode (idx n) x m‖ ≤ (2*x)^2 * (1 / |(m:ℝ) + 2*x|^(2:ℝ)) := by
  have hk : 0 < (idx n : ℝ) := by exact_mod_cast idx_pos n
  let u := ((m:ℝ)/x)/(idx n : ℝ)
  have hu : 0 ≤ u := by unfold u; positivity
  let l := (idx n + 1) / 2
  have hl : (idx n:ℝ) ≤ 2 * (l:ℝ) := by
    exact_mod_cast (show idx n ≤ 2*l by unfold l; omega)
  have b : ((m:ℝ)+2*x)/(2*x) ≤ (1+u)^l := by
    calc
      _ = 1 + ((idx n:ℝ) / 2)*u := by unfold u; field_simp; ring
      _ ≤ 1 + (l:ℝ)*u := add_le_add_right (mul_le_mul_of_nonneg_right (by linarith) hu) _
      _ ≤ _ := one_add_mul_le_pow (by linarith) l
  rw [Real.rpow_two, abs_of_pos (by positivity), ← div_eq_mul_one_div, ← div_pow,
    ← inv_div, inv_pow, ← one_div]
  unfold mode
  rw [Real.norm_of_nonneg (by positivity)]
  apply one_div_le_one_div_of_le (by positivity)
  calc
    _ ≤ ((1 + u)^l)^2 := pow_le_pow_left₀ (by positivity) b 2
    _ ≤ (1 + u)^(idx n + 1) := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by linarith) (by unfold l; omega)

private def geom (x : ℝ) := (1 - Real.exp (-x⁻¹))⁻¹

private lemma series_limit {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n ↦ series (idx n) x) atTop (𝓝 (geom x)) := by
  have hg := hasSum_geometric_of_lt_one (Real.exp_pos (-x⁻¹)).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (inv_pos.mpr hx)))
  unfold geom
  rw [← hg.tsum_eq]
  exact tendsto_tsum_of_dominated_convergence
    (((Real.summable_one_div_nat_add_rpow (2*x) 2).mpr (by norm_num)).mul_left ((2*x)^2))
    (fun m ↦ (mode_limit x m).comp idx_top)
    (Eventually.of_forall fun n m ↦ mode_bound n m hx)

private lemma series_le {k : ℕ} (hk : 0 < k) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    series k x ≤ series k y := by
  refine ((mode_sum hk hx).summable.tsum_le_tsum ?_
    (mode_sum hk (hx.trans_le hxy)).summable)
  intro m
  unfold mode
  have hy : 0 < y := hx.trans_le hxy
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ (by positivity) (add_le_add_right
      (div_le_div_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) hx hxy)
        (Nat.cast_nonneg k)) _) _)

private def realH (x : ℝ) := 12 * x * (geom x - x - 1/2)

private lemma normalized_limit {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n ↦ normalized (idx n) 0 (idx n*x)) atTop (𝓝 (realH x)) := by
  have h := (((tendsto_natCast_div_add_atTop (1:ℝ)).comp idx_top).const_mul (12*x)).mul
    (((series_limit hx).sub_const x).sub_const (1/2))
  simp only [mul_one, Function.comp_def] at h
  exact h.congr (fun n ↦ (scale (idx_pos n) hx).symm)

/- Pointwise convergence and monotonicity of the sums give local positivity
   on a fixed interval for every sufficiently large order. -/
private lemma positive_interval {x : ℝ} (hx : 0 < x) (hpos : 0 < realH x) :
    ∃ a b : ℝ, 0 < a ∧ a < x ∧ x < b ∧ ∀ᶠ n in atTop, ∀ y ∈ Ioo a b,
      0 < normalized (idx n) 0 (idx n*y) := by
  have hden : 0 < 1 - Real.exp (-x⁻¹) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (inv_pos.mpr hx)))
  have cg : ContinuousAt geom x := by
    unfold geom
    have h : ContinuousAt (fun y : ℝ ↦ 1 - Real.exp (-y⁻¹)) x := by fun_prop (disch := exact hx.ne')
    exact h.inv₀ hden.ne'
  have hgap : x + 1/2 < geom x := by
    have he := pos_of_mul_pos_right hpos (show 0 ≤ 12*x by positivity)
    linarith
  obtain ⟨a, ha, hax, hag⟩ : ∃ a : ℝ, 0 < a ∧ a < x ∧ x+1/2 < geom a := by
    have hu : ∀ᶠ a in 𝓝[<] x, 0 < a ∧ a < x ∧ x+1/2 < geom a := by
      filter_upwards [show Ioi 0 ∈ 𝓝[<] x from nhdsWithin_le_nhds (Ioi_mem_nhds hx),
        self_mem_nhdsWithin, (cg.tendsto.mono_left nhdsWithin_le_nhds).eventually
          (lt_mem_nhds hgap)] with a ha hax hag using ⟨ha,hax,hag⟩
    exact hu.exists
  obtain ⟨b, hxb, hb⟩ := exists_between (show x < geom a - 1/2 by linarith)
  refine ⟨a, b, ha, hax, hxb, ?_⟩
  filter_upwards [(series_limit ha).eventually (lt_mem_nhds
    (show b + 1/2 < geom a by linarith))] with n hn
  intro y hy
  have hp := idx_pos n
  have hyv := ha.trans hy.1
  rw [scale hp hyv]
  exact mul_pos (by positivity) (by linarith [hy.2, series_le hp ha hy.1.le])

/- A holomorphic logarithm on the entire open right half-plane. -/
private def RHP := {z : ℂ | 0 < z.re}

private lemma rhp_open : IsOpen RHP := isOpen_lt continuous_const Complex.continuous_re

private lemma nz {z : ℂ} (h : 0 < z.re) : z ≠ 0 := by
  rintro rfl
  exact (lt_irrefl 0) h

private lemma pos_inv {z : ℂ} (h : 0 < z.re) : 0 < z⁻¹.re := by
  rw [Complex.inv_re]
  exact div_pos h (Complex.normSq_pos.mpr (nz h))

private lemma sinh_gap {t : ℝ} (ht : 0 < t) :
    0 < t * Real.cosh t - Real.sinh t := by
  have aux : StrictMonoOn (fun t : ℝ ↦ t * Real.cosh t - Real.sinh t) (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
    · fun_prop
    rw [interior_Ici]
    intro t ht
    have ht' : 0 < t := ht
    have h := (((hasDerivAt_id' t).mul (Real.hasDerivAt_cosh t)).sub
      (Real.hasDerivAt_sinh t)).deriv
    change 0 < deriv ((fun t : ℝ ↦ t) * Real.cosh - Real.sinh) t
    rw [h]
    nlinarith [Real.sinh_pos_iff.mpr ht']
  simpa using aux (show (0:ℝ) ∈ Ici 0 by simp) (show t ∈ Ici 0 from ht.le) ht

private lemma real_hyperbolic {a : ℝ} (ha : 0 < a) :
    2 * (Real.cosh a - 1) < a * Real.sinh a := by
  have hu := sinh_gap (show 0 < a/2 by positivity)
  have hs := Real.sinh_pos_iff.mpr (show 0 < a/2 by positivity)
  rw [show a = 2*(a/2) by ring, Real.cosh_two_mul, Real.sinh_two_mul]
  nlinarith [Real.cosh_sq_sub_sinh_sq (a/2), mul_pos hu hs]

private lemma real_comparison {a : ℝ} (ha : 0 < a) (b : ℝ) :
    2 * (a / (a*a + b*b)) < Real.sinh a / (Real.cosh a - Real.cos b) := by
  have hc := Real.one_lt_cosh.mpr ha.ne'
  have hd : 0 < Real.cosh a - Real.cos b := sub_pos.mpr ((Real.cos_le_one b).trans_lt hc)
  have hb : 2 * (1 - Real.cos b) ≤ b*b := by
    have h := sq_le_sq.mpr (Real.abs_sin_le_abs (x := b/2))
    rw [show b = 2*(b/2) by ring, Real.cos_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq (b/2)]
  rw [← mul_div_assoc, div_lt_div_iff₀ (by nlinarith) hd]
  nlinarith [mul_lt_mul_of_pos_right (real_hyperbolic ha) ha,
    mul_le_mul_of_nonneg_left hb ha.le,
    mul_le_mul_of_nonneg_right (Real.self_lt_sinh_iff.mpr ha).le (mul_self_nonneg b)]

private def e (z : ℂ) := Complex.exp (-z⁻¹)
private def L (z : ℂ) := (1 + e z) / (1 - e z) - 2*z
private def H (z : ℂ) := 6 * z * L z
private def F (z : ℂ) := -Complex.log 6 - Complex.log z - Complex.log (L z)

private lemma e_ne {z : ℂ} (hz : 0 < z.re) : 1 - e z ≠ 0 := by
  have h : ‖e z‖ < 1 := by
    rw [e, Complex.norm_exp, Complex.neg_re, Real.exp_lt_one_iff]
    exact neg_lt_zero.mpr (pos_inv hz)
  exact sub_ne_zero.mpr fun he ↦ (ne_of_lt h) (by rw [← he, norm_one])

private lemma coth_re (w : ℂ) :
    ((1 + Complex.exp (-w)) / (1 - Complex.exp (-w))).re =
      Real.sinh w.re / (Real.cosh w.re - Real.cos w.im) := by
  let q := Complex.exp (-w)
  have hq : Complex.normSq q = Real.exp (-w.re) ^ 2 := by
    rw [Complex.normSq_eq_norm_sq, Complex.norm_exp, Complex.neg_re]
  have he : q.re = Real.exp (-w.re) * Real.cos w.im := by
    rw [Complex.exp_re, Complex.neg_re, Complex.neg_im, Real.cos_neg]
  have hd : Complex.normSq (1-q) =
      2 * Real.exp (-w.re) * (Real.cosh w.re - Real.cos w.im) := by
    rw [Complex.normSq_sub, Complex.normSq_one, hq, one_mul, Complex.conj_re,
      he, Real.cosh_eq, Real.exp_neg]
    field_simp
  have hn : (1+q).re * (1-q).re + (1+q).im * (1-q).im =
      2 * Real.exp (-w.re) * Real.sinh w.re := by
    rw [show (1+q).re * (1-q).re + (1+q).im * (1-q).im =
        1 - Complex.normSq q by simp [Complex.normSq_apply]; ring, hq,
      Real.sinh_eq, Real.exp_neg]
    field_simp
  change ((1+q)/(1-q)).re = _
  rw [Complex.div_re, ← add_div, hn, hd, mul_div_mul_left _ _ (by positivity)]

private lemma L_pos {z : ℂ} (hz : 0 < z.re) : 0 < (L z).re := by
  have h := real_comparison (pos_inv hz) z⁻¹.im
  rw [← Complex.normSq_apply, ← Complex.inv_re, inv_inv] at h
  simpa [L, e, Complex.sub_re, coth_re, sub_pos] using h

private lemma F_smooth : ContDiffOn ℂ ∞ F RHP := by
  have hf : DifferentiableOn ℂ F RHP := by
    intro z hz
    have hp : 0 < z.re := hz
    have he : DifferentiableAt ℂ e z :=
      ((differentiableAt_id.inv (nz hp)).neg).cexp
    have hl : DifferentiableAt ℂ L z :=
      ((differentiableAt_const 1).add he |>.div ((differentiableAt_const 1).sub he)
        (e_ne hp)).sub (differentiableAt_id.const_mul 2)
    exact (((differentiableAt_const (-Complex.log 6)).sub
      (Complex.differentiableAt_log (Or.inl hp))).sub
      (hl.clog (Or.inl (L_pos hp)))).differentiableWithinAt
  exact fun z hz ↦ (hf.analyticAt (rhp_open.mem_nhds hz)).contDiffAt.contDiffWithinAt

private lemma exp_F {z : ℂ} (hz : 0 < z.re) : Complex.exp (-F z) = H z := by
  rw [F, show -(-Complex.log 6 - Complex.log z - Complex.log (L z)) =
    Complex.log 6 + Complex.log z + Complex.log (L z) by ring,
    Complex.exp_add, Complex.exp_add, Complex.exp_log (by norm_num : (6:ℂ) ≠ 0),
    Complex.exp_log (nz hz), Complex.exp_log (nz (L_pos hz))]
  rfl

private def realL (x : ℝ) := (1 + Real.exp (-x⁻¹)) / (1 - Real.exp (-x⁻¹)) - 2*x

private lemma L_real (x : ℝ) : L x = (realL x : ℂ) := by
  simp [L, realL, e, Complex.ofReal_exp]

private lemma realL_pos {x : ℝ} (hx : 0 < x) : 0 < realL x := by
  simpa [L_real] using L_pos (z := (x:ℂ)) hx

private lemma realH_eq {x : ℝ} (hx : 0 < x) : realH x = 6*x*realL x := by
  have hd : 0 < 1 - Real.exp (-x⁻¹) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (inv_pos.mpr hx)))
  unfold realH geom realL
  rw [div_eq_mul_inv (1 + Real.exp (-x⁻¹))]
  linear_combination 6*x*(mul_inv_cancel₀ hd.ne')

private lemma realH_pos {x : ℝ} (hx : 0 < x) : 0 < realH x := by
  rw [realH_eq hx]
  exact mul_pos (by positivity) (realL_pos hx)

private def realF (x : ℝ) := -Real.log (realH x)

private lemma F_real {x : ℝ} (hx : 0 < x) : F x = (realF x : ℂ) := by
  rw [F, L_real, realF, realH_eq hx, Real.log_mul (by positivity) (realL_pos hx).ne',
    Real.log_mul (by norm_num) hx.ne', Complex.ofReal_neg, Complex.ofReal_add,
    Complex.ofReal_add, Complex.ofReal_log (by norm_num : (0:ℝ) ≤ 6),
    Complex.ofReal_log hx.le, Complex.ofReal_log (realL_pos hx).le, Complex.ofReal_ofNat]
  ring

private lemma coth_bound {t : ℝ} (ht : 0 < t) :
    3 / t * (Real.cosh t / Real.sinh t - 1/t) ≤ 1 := by
  have hu : StrictMonoOn (fun r : ℝ ↦ (3+r^2)*Real.sinh r - 3*r*Real.cosh r) (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
    · fun_prop
    rw [interior_Ici]
    intro r hr
    have hr' : 0 < r := hr
    have hd := ((((hasDerivAt_id' r).pow 2).const_add 3).mul (Real.hasDerivAt_sinh r)).sub
      (((hasDerivAt_id' r).const_mul 3).mul (Real.hasDerivAt_cosh r))
    have hd' : HasDerivAt (fun r : ℝ ↦ (3+r^2)*Real.sinh r - 3*r*Real.cosh r)
        (r*(r*Real.cosh r - Real.sinh r)) r := by
      convert! hd using 1
      simp only [Pi.pow_apply]
      ring
    rw [hd'.deriv]
    exact mul_pos hr' (sinh_gap hr')
  have hh := hu (show (0:ℝ) ∈ Ici 0 by simp) (show t ∈ Ici 0 from ht.le) ht
  simp only [Real.sinh_zero, mul_zero, zero_mul, sub_zero] at hh
  have hs := Real.sinh_pos_iff.mpr ht
  field_simp
  linarith

private lemma realF_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ realF x := by
  unfold realF
  apply neg_nonneg.mpr
  apply Real.log_nonpos (realH_pos hx).le
  let t := x⁻¹/2
  have ht : 0 < t := by unfold t; positivity
  have he : Real.exp (-x⁻¹) = Real.exp (-t) / Real.exp t := by
    rw [← Real.exp_sub]
    congr 1
    unfold t
    ring
  have hq : (1 + Real.exp (-x⁻¹)) / (1 - Real.exp (-x⁻¹)) =
      Real.cosh t / Real.sinh t := by
    rw [he, Real.cosh_eq, Real.sinh_eq]
    field_simp
  rw [realH_eq hx, realL, hq, show 6*x = 3 / t by unfold t; field_simp; norm_num,
    show 2*x = 1 / t by unfold t; field_simp]
  exact coth_bound ht

private lemma realF_smooth : ContDiffOn ℝ ∞ realF (Ioi 0) := by
  have h : ContDiffOn ℝ ∞ (fun x : ℝ ↦ (F x).re) (Ioi 0) := by
    intro x hx
    exact ((F_smooth.contDiffAt (rhp_open.mem_nhds (show (x:ℂ) ∈ RHP from hx))).real_of_complex
      ).contDiffWithinAt
  exact h.congr (fun _ hx ↦ by rw [F_real hx, Complex.ofReal_re])

private lemma F_iter_real (j : ℕ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv j F (x:ℂ) = Complex.ofReal (iteratedDeriv j realF x) := by
  induction j generalizing x with
  | zero => simpa only [iteratedDeriv_zero] using F_real hx
  | succ j ih =>
    have h := (iter_deriv rhp_open F_smooth j (show (x:ℂ) ∈ RHP from hx)).comp_ofReal
    have g := (iter_deriv isOpen_Ioi realF_smooth j hx).ofReal_comp
    exact h.unique (g.congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds hx] with y hy using ih hy))

private def region (k : ℕ) := Ioi 0 ∩ normalized k 0 ⁻¹' Ioi 0

private lemma region_open (k : ℕ) : IsOpen (region k) :=
  (normalized_smooth k).continuousOn.isOpen_inter_preimage isOpen_Ioi isOpen_Ioi

private lemma negativeLog_smooth (k : ℕ) : ContDiffOn ℝ ∞ (negativeLog k 0) (region k) :=
  (((normalized_smooth k).mono (inter_subset_left (t := normalized k 0 ⁻¹' Ioi 0))).log
    (fun _ hx ↦ ne_of_gt hx.2)).neg

/-- At any positive point with positive remainder, these are ordinary smooth derivatives. -/
theorem smooth_at {k : ℕ} {x : ℝ} (hx : 0 < x) (ht : 0 < normalized k 0 x) :
    ContDiffAt ℝ ∞ (negativeLog k 0) x :=
  (negativeLog_smooth k).contDiffAt ((region_open k).mem_nhds ⟨hx,ht⟩)

private def scaled (k j : ℕ) (x : ℝ) :=
  (k:ℝ)^j * signed (negativeLog k 0) j (k*x)

private lemma scaled_deriv (k j : ℕ) {x : ℝ} (hx : k*x ∈ region k) :
    HasDerivAt (scaled k j) (-scaled k (j+1) x) x := by
  have h := (signed_deriv (region_open k) (negativeLog_smooth k) j hx).comp x
    ((hasDerivAt_id' x).const_mul (k:ℝ))
  unfold scaled
  convert! h.const_mul ((k:ℝ)^j) using 1
  simp only [pow_succ]
  ring

/-- A strict violation at a positive, smooth point of the m = 0 branch. -/
def Violation (k : ℕ) : Prop :=
  ∃ x : ℝ, 0 < x ∧ 0 < normalized k 0 x ∧
    ∃ j : ℕ, 0 < j ∧ (-1:ℝ)^j * iteratedDeriv j (negativeLog k 0) x < 0

private lemma limit_signs (s : ℕ → ℕ) (hs : Tendsto s atTop atTop)
    (hg : ∀ n, ¬Violation (idx (s n))) (j : ℕ) {x : ℝ} (hx : 0 < x) :
    0 ≤ signed realF j x := by
  by_cases hj : j = 0
  · simpa [hj, signed] using realF_nonneg hx
  obtain ⟨a,b,ha,hax,hxb,hp⟩ := positive_interval hx (realH_pos hx)
  let k := fun n ↦ idx (s n)
  have hreg : ∀ᶠ n in atTop, ∀ y ∈ Ioo a b, k n * y ∈ region (k n) := by
    filter_upwards [hs.eventually hp] with n hn
    intro y hy
    exact ⟨mul_pos (Nat.cast_pos.mpr (idx_pos (s n))) (ha.trans hy.1), hn y hy⟩
  have nonneg (n l : ℕ) (hl : 0 < l) (y : ℝ) (hy : k n * y ∈ region (k n)) :
      0 ≤ scaled (k n) l y := by
    apply mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
    exact le_of_not_gt fun hlt ↦ hg n ⟨_, hy.1, hy.2, l, hl, hlt⟩
  have h := tower_limit isOpen_Ioo (convex_Ioo a b) (fun n ↦ scaled (k n)) (signed realF)
    (hreg.mono fun n hn l y hy ↦ ⟨scaled_deriv _ _ (hn y hy), nonneg n (l+2) (by omega) _ (hn y hy)⟩)
    (fun l _ hy ↦ signed_deriv isOpen_Ioi realF_smooth l (ha.trans hy.1))
    (fun y hy ↦ by
      have hy' := ha.trans hy.1
      simpa [scaled, signed, k, negativeLog, realF, Function.comp_def] using
        (((normalized_limit hy').comp hs).log (realH_pos hy').ne').neg)
    j x ⟨hax,hxb⟩
  exact ge_of_tendsto h (hreg.mono fun n hn ↦ nonneg n j (Nat.pos_of_ne_zero hj) x (hn x ⟨hax,hxb⟩))

private def weight (c r : ℝ) (j : ℕ) :=
  (j.factorial : ℝ)⁻¹ * signed realF j c * r^j

/- The Taylor series of F(c - r u) has real coefficients. The signs obtained
   from the limit make every coefficient nonnegative. -/
private lemma taylor {c r : ℝ} (hr : 0 < r) (hc : r < c) {u : ℂ} (hu : ‖u‖ ≤ 1) :
    HasSum (fun j ↦ (weight c r j : ℂ) * u^j) (F (c - r*u)) := by
  have hp := hr.trans hc
  have hd : DifferentiableOn ℂ F (Metric.ball (c:ℂ) c) := by
    refine (F_smooth.differentiableOn (by simp)).mono ?_
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    change 0 < z.re
    have hb := (Complex.abs_re_le_norm (z - c)).trans_lt hz
    rw [Complex.sub_re, Complex.ofReal_re] at hb
    linarith [(abs_lt.mp hb).1]
  have hm : (c:ℂ) - r*u ∈ Metric.ball (c:ℂ) c := by
    rw [Metric.mem_ball, dist_eq_norm, sub_right_comm, sub_self, zero_sub,
      norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact (mul_le_of_le_one_right hr.le hu).trans_lt hc
  convert! Complex.hasSum_taylorSeries_on_ball hd hm using 1
  funext j
  rw [F_iter_real j hp, smul_eq_mul, smul_eq_mul, sub_right_comm, sub_self, zero_sub]
  unfold weight signed
  push_cast
  rw [neg_eq_neg_one_mul ((r:ℂ)*u), mul_pow, mul_pow]
  ring

private lemma trig_pos {u : ℂ} (hu : ‖u‖ ≤ 1) :
    0 ≤ 3 + 4 * u.re + 2 * (u^2).re := by
  have hsq := pow_le_pow_left₀ (norm_nonneg u) hu 2
  rw [Complex.sq_norm, Complex.normSq_apply] at hsq
  rw [pow_two, Complex.mul_re]
  nlinarith [sq_nonneg (1 + 2*u.re)]

private lemma circle (h : ∀ j x, 0 < x → 0 ≤ signed realF j x)
    {c r : ℝ} (hr : 0 < r) (hc : r < c) {u : ℂ} (hu : ‖u‖ ≤ 1) :
    0 ≤ 3 * (F (c-r*(1:ℂ))).re + 4 * (F (c-r*u)).re + 2 * (F (c-r*u^2)).re := by
  have hu' (m : ℕ) : ‖u^m‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hu
  have h1 := (Complex.hasSum_re (taylor hr hc (le_of_eq (norm_one (α := ℂ))))).mul_left 3
  have h2 := (Complex.hasSum_re (taylor hr hc hu)).mul_left 4
  have h3 := (Complex.hasSum_re (taylor hr hc (hu' 2))).mul_left 2
  rw [← ((h1.add h2).add h3).tsum_eq]
  apply tsum_nonneg
  intro j
  have hw : 0 ≤ weight c r j := by
    unfold weight
    exact mul_nonneg (mul_nonneg (by positivity) (h j c (hr.trans hc))) (by positivity)
  simp only [one_pow, mul_one, Complex.ofReal_re, Complex.re_ofReal_mul]
  rw [← pow_mul, mul_comm 2 j, pow_mul]
  nlinarith [mul_nonneg hw (trig_pos (hu' j))]

/- Let the center x+r recede to infinity, taking u = (1 + v/r)⁻¹. -/
private lemma vertical (h : ∀ j x, 0 < x → 0 ≤ signed realF j x)
    {x : ℝ} (hx : 0 < x) {v : ℂ} (hv : v.re = 0) :
    0 ≤ 3 * (F x).re + 4 * (F (x+v)).re + 2 * (F (x+2*v)).re := by
  let u := fun r : ℝ ↦ (1 + v * (r⁻¹:ℝ))⁻¹
  have hrp (r : ℝ) : (1 + v * (r⁻¹:ℝ)).re = 1 := by simp [hv]
  have hu (r : ℝ) : ‖u r‖ ≤ 1 := by
    unfold u
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ ((hrp r).ge.trans (Complex.re_le_norm _))
  have ht : Tendsto u atTop (𝓝 1) := by
    have hi := Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_inv_atTop_zero (𝕜 := ℝ))
    simpa [u, Function.comp_def] using
      (((hi.const_mul v).const_add 1).inv₀ (by simp))
  have hd (z : ℂ) (hz : 0 < z.re) : ContinuousAt (fun w ↦ (F w).re) z :=
    Complex.continuous_re.continuousAt.comp
      (F_smooth.continuousOn.continuousAt (rhp_open.mem_nhds hz))
  have h1 : Tendsto (fun r ↦ (x:ℂ)+v*u r) atTop (𝓝 (x+v)) := by
    simpa using ((ht.const_mul v).const_add (x:ℂ))
  have h2 : Tendsto (fun r ↦ (x:ℂ)+v*u r*(1+u r)) atTop (𝓝 (x+2*v)) := by
    convert! (((ht.const_mul v).mul (ht.const_add 1)).const_add (x:ℂ)) using 2
    ring
  have h3 := (hd _ (show 0 < ((x:ℂ)+v).re by simpa [hv] using hx)).tendsto.comp h1
  have h4 := (hd _ (show 0 < ((x:ℂ)+2*v).re by simpa [hv] using hx)).tendsto.comp h2
  apply ge_of_tendsto (((h3.const_mul 4).const_add (3 * (F x).re)).add (h4.const_mul 2))
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  have hh := circle h hr (show r < x+r by linarith) (hu r)
  have aux : (r:ℂ) * (1-u r) = v * u r := by
    have hne : 1 + v * (r⁻¹:ℝ) ≠ 0 := nz ((hrp r).symm ▸ zero_lt_one)
    have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have hu_eq : (1 + v * (r⁻¹:ℝ)) * u r = 1 := mul_inv_cancel₀ hne
    rw [Complex.ofReal_inv] at hu_eq
    field_simp at hu_eq
    linear_combination -hu_eq
  rw [Complex.ofReal_add, mul_one, add_sub_cancel_right,
    show (x:ℂ)+r-r*u r = x+v*u r by rw [← aux]; ring,
    show (x:ℂ)+r-r*u r^2 = x+v*u r*(1+u r) by rw [← aux]; ring] at hh
  exact hh

private lemma norm_H {z : ℂ} (hz : 0 < z.re) : ‖H z‖ = Real.exp (-(F z).re) := by
  rw [← exp_F hz, Complex.norm_exp, Complex.neg_re]

private lemma product_le (h : ∀ j x, 0 < x → 0 ≤ signed realF j x)
    {x : ℝ} (hx : 0 < x) {v : ℂ} (hv : v.re = 0) :
    ‖H x‖^3 * ‖H (x+v)‖^4 * ‖H (x+2*v)‖^2 ≤ 1 := by
  have hv1 : 0 < ((x:ℂ)+v).re := by simpa [hv] using hx
  have hv2 : 0 < ((x:ℂ)+2*v).re := by simpa [hv] using hx
  rw [norm_H (z := (x:ℂ)) hx, norm_H hv1, norm_H hv2,
    ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
    ← Real.exp_add, ← Real.exp_add, Real.exp_le_one_iff]
  push_cast
  linarith [vertical h hx hv]

/- The three boundary orders are +1, -1, -1. -/
private lemma cast_zero : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[>] 0) (𝓝 0) := by
  simpa using (Complex.continuous_ofReal.continuousAt (x := (0:ℝ))).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))

private lemma at_origin :
    Tendsto (fun x : ℝ ↦ (x:ℂ)⁻¹ * H x) (𝓝[>] 0) (𝓝 6) := by
  have ht : Tendsto (fun x : ℝ ↦ e x) (𝓝[>] 0) (𝓝 0) := by
    have h := Complex.continuous_ofReal.continuousAt.tendsto.comp
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_inv_nhdsGT_zero)
    simpa [Function.comp_def, e, Complex.ofReal_exp] using h
  have hl : Tendsto (fun x : ℝ ↦ L x) (𝓝[>] 0) (𝓝 1) := by
    simpa [L] using (((ht.const_add 1).div (ht.const_sub 1) (by norm_num)).sub
      (cast_zero.const_mul 2))
  have hh := hl.const_mul 6
  rw [mul_one] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hz : (x : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt (show 0 < x from hx))
  unfold H
  field_simp

private lemma at_pole {v : ℂ} (hv : v ≠ 0) (he : e v = 1) :
    Tendsto (fun x : ℝ ↦ (x:ℂ) * H (x + v)) (𝓝[>] 0) (𝓝 (-12*v^3)) := by
  have hd : HasDerivAt (fun x : ℝ ↦ 1 - e (x + v)) (-1/v^2) 0 := by
    have h : HasDerivAt (fun z : ℂ ↦ 1 - e (z + v)) (-1/v^2) ((0:ℝ):ℂ) := by
      rw [Complex.ofReal_zero]
      have h1 := (((hasDerivAt_id' (0:ℂ)).add_const v).inv
        (show (0:ℂ) + v ≠ 0 by simpa)).neg.cexp
      have h2 := h1.const_sub 1
      change Complex.exp (-v⁻¹) = 1 at he
      simpa [e, he, neg_div] using! h2
    exact h.comp_ofReal
  have hs : Tendsto (fun x : ℝ ↦ (x:ℂ)⁻¹ * (1 - e (x+v))) (𝓝[>] 0) (𝓝 (-1/v^2)) := by
    simpa [he, Complex.real_smul] using hd.tendsto_slope_zero_right
  have ht : Tendsto (fun x : ℝ ↦ (x:ℂ) + v) (𝓝[>] 0) (𝓝 v) := by
    simpa using cast_zero.add_const v
  have he' : Tendsto (fun x : ℝ ↦ e (x+v)) (𝓝[>] 0) (𝓝 1) := by
    rw [← he]
    exact (show ContinuousAt e v by unfold e; fun_prop (disch := assumption)).tendsto.comp ht
  have hl := (ht.const_mul 6).mul (((he'.const_add 1).mul
    (hs.inv₀ (by exact div_ne_zero (by norm_num) (pow_ne_zero 2 hv)))).sub
      (cast_zero.mul (ht.const_mul 2)))
  rw [show 6*v*((1+1)*(-1/v^2)⁻¹-0*(2*v)) = -12*v^3 by rw [inv_div]; ring] at hl
  refine hl.congr (fun x ↦ ?_)
  unfold H L
  rw [mul_inv_rev, inv_inv, div_eq_mul_inv]
  ring

private lemma obstruction (h : ∀ j x, 0 < x → 0 ≤ signed realF j x) : False := by
  let v : ℂ := Complex.I / (4 * Real.pi)
  have hpi : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hv : v ≠ 0 := div_ne_zero Complex.I_ne_zero (mul_ne_zero (by norm_num) hpi)
  have hv2 : 2*v ≠ 0 := mul_ne_zero (by norm_num) hv
  have hr : v.re = 0 := by simp [v, Complex.div_re]
  have he1 : e v = 1 := by
    rw [e, show -v⁻¹ = 2 * Real.pi * Complex.I + 2 * Real.pi * Complex.I by
      unfold v
      rw [inv_div, div_eq_mul_inv, Complex.inv_I]
      ring, Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]
  have he2 : e (2*v) = 1 := by
    rw [e, show -(2*v)⁻¹ = 2 * Real.pi * Complex.I by
      unfold v
      rw [mul_inv_rev, inv_div, div_eq_mul_inv, Complex.inv_I]
      ring, Complex.exp_two_pi_mul_I]
  have hp := ((at_origin.norm.pow 3).mul ((at_pole hv he1).norm.pow 4)).mul
    ((at_pole hv2 he2).norm.pow 2)
  have hz : Tendsto (fun x : ℝ ↦ x^3) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (tendsto_id (α := ℝ) (x := 𝓝 0)) (s := Ioi 0)).pow 3
  have bad : ‖(6:ℂ)‖^3 * ‖-12*v^3‖^4 * ‖-12*(2*v)^3‖^2 ≤ 0 := by
    refine le_of_tendsto_of_tendsto hp hz ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : 0 < x := hx
    simp only [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hx'.le]
    have hle := mul_le_mul_of_nonneg_left (product_le h hx' hr) (pow_nonneg hx'.le 3)
    rw [mul_one] at hle
    convert! hle using 1
    field_simp
  have hne : 0 < ‖(6:ℂ)‖^3 * ‖-12*v^3‖^4 * ‖-12*(2*v)^3‖^2 :=
    mul_pos (mul_pos (by norm_num)
      (pow_pos (norm_pos_iff.mpr (mul_ne_zero (by norm_num) (pow_ne_zero _ hv))) _))
      (pow_pos (norm_pos_iff.mpr (mul_ne_zero (by norm_num) (pow_ne_zero _ hv2))) _)
  exact (not_lt_of_ge bad) hne

/-- All sufficiently large polygamma orders violate the sign test for m = 0. -/
theorem eventually_violate : ∀ᶠ k : ℕ in atTop, Violation k := by
  by_contra hn
  have hf := frequently_atTop.mp (not_eventually.mp hn)
  have aux (n : ℕ) : ∃ m, n ≤ m ∧ ¬Violation (idx m) := by
    obtain ⟨_ | m, hm, h⟩ := hf (n+1)
    · omega
    exact ⟨m,by omega,h⟩
  choose s hs hg using aux
  have ht : Tendsto s atTop atTop := tendsto_atTop_mono hs tendsto_id
  exact obstruction (fun j _ hx ↦ limit_signs s ht hg j hx)

/-- A finite derivative, at a point where the original normalized remainder is positive. -/
theorem counterexample :
    ∃ k : ℕ, 0 < k ∧ ∃ x : ℝ, 0 < x ∧ 0 < normalized k 0 x ∧
      ∃ j : ℕ, 0 < j ∧ (-1:ℝ)^j * iteratedDeriv j (fun t ↦ -Real.log (normalized k 0 t)) x < 0 := by
  obtain ⟨k,hk,hn⟩ := ((eventually_gt_atTop (0:ℕ)).and eventually_violate).exists
  exact ⟨k,hk,hn⟩

def CompletelyMonotone (f : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ f (Ioi 0) ∧ ∀ j x, 0 < x → 0 ≤ (-1:ℝ)^j * iteratedDeriv j f x

/-- The positive-k subfamily alone contradicts Qi's universal Conjecture 12.1. -/
theorem disproof :
    ¬∀ k : ℕ, 0 < k → ∀ m : ℕ, CompletelyMonotone (negativeLog k m) := by
  rintro hall
  obtain ⟨k,hk,x,hx,_,j,_,hj⟩ := counterexample
  exact (not_lt_of_ge ((hall k hk 0).2 j x hx)) hj

/-- The same positive-order sign fails for the log of the reciprocal. -/
theorem reciprocal_counterexample :
    ∃ k : ℕ, 0 < k ∧ ∃ x : ℝ, 0 < x ∧ 0 < normalized k 0 x ∧
      ∃ j : ℕ, 0 < j ∧ (-1:ℝ)^j *
        iteratedDeriv j (fun t ↦ Real.log (1 / normalized k 0 t)) x < 0 := by
  simpa only [one_div, Real.log_inv] using counterexample

#print axioms smooth_at
#print axioms eventually_violate
#print axioms counterexample
#print axioms disproof
#print axioms reciprocal_counterexample
end Qi
