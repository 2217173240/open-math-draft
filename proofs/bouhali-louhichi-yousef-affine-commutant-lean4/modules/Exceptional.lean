import Responses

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
