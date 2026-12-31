import Solution_Full
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
Independent checks of the interfaces. This file is separate from the submission.
The last theorem works for any bounded operators with these coefficients in
a total monomial system. Constructing the concrete Hilbert space and its
projection, and identifying polar and planar normalized area, are external.
-/
noncomputable section
namespace Referee
open Set Filter MeasureTheory Bouhali Bouhali.Disk AddCircle

theorem equal_area {f g : ℂ → ℂ} (hf : BoundedDisk f) (hg : BoundedDisk g) :
    EqualAE f g ↔ pull f =ᵐ[area] pull g := by
  let F := hf.1.mk (pull f)
  let G := hg.1.mk (pull g)
  have f0 : pull f =ᵐ[area] F := hf.1.ae_eq_mk
  have g0 : pull g =ᵐ[area] G := hg.1.ae_eq_mk
  constructor
  · intro e
    refine f0.trans (EventuallyEq.trans ?_ g0.symm)
    have me : MeasurableSet {p | F p = G p} :=
      measurableSet_eq_fun hf.1.stronglyMeasurable_mk.measurable
        hg.1.stronglyMeasurable_mk.measurable
    apply (Measure.ae_prod_iff_ae_ae me).mpr
    filter_upwards [e, Measure.ae_ae_of_ae_prod f0, Measure.ae_ae_of_ae_prod g0] with t ht et eu
    filter_upwards [ht, et, eu] with a ha ea eb
    exact ea.symm.trans (ha.trans eb)
  · exact fun h => Measure.ae_ae_of_ae_prod h

def coord (p : ℝ × Angle) := point p.1 p.2
def strip := {p : ℝ × Angle | p.1 ∈ Ioo (0:ℝ) 1}

theorem coordEmbedding : MeasurableEmbedding (strip.domRestrict coord) := by
  have hc : Continuous coord := (Complex.continuous_ofReal.comp
    (Real.continuous_sqrt.comp continuous_fst)).mul
      ((map_continuous (fourier 1)).comp continuous_snd)
  have hs : MeasurableSet strip := measurable_fst measurableSet_Ioo
  have hn (t : ℝ) (θ : Angle) : ‖point t θ‖ = Real.sqrt t := by
    rw [point,norm_mul,fourier_apply,Circle.norm_coe,mul_one,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg t)]
  apply ContinuousOn.measurableEmbedding hs hc.continuousOn
  rintro ⟨t,a⟩ ht ⟨u,b⟩ hu h
  change t ∈ Ioo (0:ℝ) 1 at ht
  change u ∈ Ioo (0:ℝ) 1 at hu
  change point t a = point u b at h
  have he := congrArg norm h
  rw [hn,hn] at he
  have eq := congrArg (fun x : ℝ => x^2) he
  rw [Real.sq_sqrt ht.1.le, Real.sq_sqrt hu.1.le] at eq
  subst u
  have hpos : (↑(Real.sqrt t) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht.1).ne'
  unfold point at h
  have h1 := mul_left_cancel₀ hpos h
  rw [fourier_one, fourier_one] at h1
  have hcirc : toCircle a = toCircle b := by
    apply Subtype.ext
    exact h1
  exact Prod.ext rfl (injective_toCircle one_ne_zero hcirc)

theorem bounded_representative (f : ℂ → ℂ) :
    BoundedDisk f ↔ ∃ g : ℂ → ℂ, Measurable g ∧
      (∃ C : ℝ, ∀ z, ‖g z‖ ≤ C) ∧ pull f =ᵐ[area] pull g := by
  constructor
  · rintro ⟨hf,C,hC⟩
    let F := hf.mk (pull f)
    have hm : Measurable F := hf.stronglyMeasurable_mk.measurable
    obtain ⟨g,hg,hg'⟩ := coordEmbedding.exists_measurable_extend
      (hm.comp measurable_subtype_coe) (fun _ => inferInstance)
    let U := {z | ‖g z‖ ≤ max 0 C}
    have hU : MeasurableSet U := measurableSet_le hg.norm measurable_const
    refine ⟨U.indicator g,hg.indicator hU,⟨max 0 C,fun z => ?_⟩,?_⟩
    · by_cases h : z ∈ U
      · rw [indicator_of_mem h]
        exact h
      rw [indicator_of_notMem h,norm_zero]
      exact le_max_left _ _
    have hs : ∀ᵐ p ∂area, p ∈ strip :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
    filter_upwards [hs,hC,hf.ae_eq_mk] with p hp hcp hep
    have he : g (coord p) = F p := congrFun hg' ⟨p,hp⟩
    have eq : pull f p = g (coord p) := hep.trans he.symm
    have hmem : coord p ∈ U := by
      change ‖g (coord p)‖ ≤ max 0 C
      rw [← eq]
      exact hcp.trans (le_max_right _ _)
    exact eq.trans (indicator_of_mem hmem g).symm
  · rintro ⟨g,hg,⟨C,hC⟩,he⟩
    have hc : Continuous coord := (Complex.continuous_ofReal.comp
      (Real.continuous_sqrt.comp continuous_fst)).mul
        ((map_continuous (fourier 1)).comp continuous_snd)
    have hm : Measurable (pull g) := hg.comp hc.measurable
    refine ⟨hm.aestronglyMeasurable.congr he.symm, C,?_⟩
    filter_upwards [he] with p hp
    rw [hp]
    exact hC _

def Cut (f : ℂ → ℂ) (N : ℤ) :=
  ∀ x y, y ∉ Finset.Icc (1:ℤ) (x+N) → bergman f x y = 0

theorem finite_columns {f : ℂ → ℂ} (hf : BoundedDisk f) (ht : RightTerminating (angular f)) :
    ∃ N, Cut f N := by
  obtain ⟨N,hN⟩ := toeplitz_upper ht
  refine ⟨N,fun x y hy => ?_⟩
  rw [projection_entries hf]
  unfold Bouhali.matrix operator
  split
  · rename_i h
    rw [Finset.mem_Icc] at hy
    exact hN _ (by omega) _ (by omega) (by omega)
  · rfl

theorem finite_product {f : ℂ → ℂ} {N : ℤ} (h : Cut f N) (g : ℂ → ℂ) (x y : ℤ) :
    (∑' k, bergman f x k * bergman g k y) =
      ∑ k ∈ Finset.Icc (1:ℤ) (x+N), bergman f x k * bergman g k y :=
  tsum_eq_sum fun k hk => by rw [h x k hk,zero_mul]

theorem target_terminates {m : ℕ} (hm : 3 ≤ m) {g : ℂ → ℂ} (hg : HInfinity g) :
    RightTerminating (angular (target m g)) := by
  refine ⟨↑m,fun n hn => ?_⟩
  filter_upwards [target_modes hm hg n] with t ht
  rw [ht]
  simp [symbol,show n ≠ ↑m by omega,show ¬ n ≤ 0 by omega]

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable (e : ℤ → E) (l : ℤ → E →ₗ[ℂ] ℂ)
variable (dual : ∀ i j, 1 ≤ i → 1 ≤ j → l i (e j) = if i=j then 1 else 0)
variable (sep : ∀ v w : E, (∀ i, 1 ≤ i → l i v = l i w) → v=w)

include dual sep in
theorem expand_column {f : ℂ → ℂ} {N : ℤ} (hf : Cut f N) (A : E →L[ℂ] E)
    (act : ∀ x y, 1 ≤ x → 1 ≤ y → l y (A (e x)) = bergman f x y)
    {x : ℤ} (hx : 1 ≤ x) :
    A (e x) = ∑ k ∈ Finset.Icc (1:ℤ) (x+N), bergman f x k • e k := by
  apply sep
  intro y hy
  rw [act x y hx hy,map_sum]
  by_cases h : y ∈ Finset.Icc (1:ℤ) (x+N)
  · rw [Finset.sum_eq_single_of_mem y h]
    · rw [map_smul,dual y y hy hy,if_pos rfl,smul_eq_mul,mul_one]
    intro k hk hky
    rw [map_smul,dual y k hy (Finset.mem_Icc.mp hk).1,if_neg hky.symm,smul_zero]
  · rw [hf x y h]
    symm
    apply Finset.sum_eq_zero
    intro k hk
    have hne : y ≠ k := by rintro rfl; exact h hk
    rw [map_smul,dual y k hy (Finset.mem_Icc.mp hk).1,if_neg hne,smul_zero]

include dual sep in
theorem product_coeff {f g : ℂ → ℂ} {N : ℤ} (hf : Cut f N) (A B : E →L[ℂ] E)
    (ha : ∀ x y, 1 ≤ x → 1 ≤ y → l y (A (e x)) = bergman f x y)
    (hb : ∀ x y, 1 ≤ x → 1 ≤ y → l y (B (e x)) = bergman g x y)
    {x y : ℤ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    (∑' k, bergman f x k * bergman g k y) = l y (B (A (e x))) := by
  rw [finite_product hf,expand_column e l dual sep hf A ha hx,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [map_smul,map_smul,hb k y (Finset.mem_Icc.mp hk).1 hy,smul_eq_mul]

include dual sep in
theorem operator_iff (dense : Dense (Submodule.span ℂ (e '' Ici 1) : Set E))
    {f g : ℂ → ℂ} (hf : BoundedDisk f) (ht : RightTerminating (angular f))
    (hg : BoundedDisk g) (hu : RightTerminating (angular g)) (A B : E →L[ℂ] E)
    (ha : ∀ x y, 1 ≤ x → 1 ≤ y → l y (A (e x)) = bergman f x y)
    (hb : ∀ x y, 1 ≤ x → 1 ≤ y → l y (B (e x)) = bergman g x y) :
    BergmanCommute f g ↔ B.comp A = A.comp B := by
  obtain ⟨M,hM⟩ := finite_columns hf ht
  obtain ⟨N,hN⟩ := finite_columns hg hu
  constructor
  · intro h
    apply ContinuousLinearMap.ext_on dense
    rintro _ ⟨x,hx,rfl⟩
    apply sep
    intro y hy
    have hxy := h x y hx hy
    rw [product_coeff e l dual sep hM A B ha hb hx hy,
        product_coeff e l dual sep hN B A hb ha hx hy] at hxy
    exact hxy
  · intro h x y hx hy
    rw [product_coeff e l dual sep hM A B ha hb hx hy,
        product_coeff e l dual sep hN B A hb ha hx hy]
    exact congrArg (l y) (DFunLike.congr_fun h (e x))
end

#print axioms Referee.equal_area
#print axioms Referee.coordEmbedding
#print axioms Referee.bounded_representative
#print axioms Referee.finite_columns
#print axioms Referee.finite_product
#print axioms Referee.target_terminates
#print axioms Referee.expand_column
#print axioms Referee.product_coeff
#print axioms Referee.operator_iff
end Referee
end
