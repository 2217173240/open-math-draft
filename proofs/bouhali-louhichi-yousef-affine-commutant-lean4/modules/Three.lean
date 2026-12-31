import Constant
import Mathlib.Topology.Algebra.InfiniteSum.Real

noncomputable section
namespace Bouhali.Three
open Filter Finset MeasureTheory Set Mellin
open scoped Topology

/-- A nonnegative nonincreasing kernel on the positive integer inputs. -/
structure Down (f : ℕ → ℝ) : Prop where
  nn : ∀ x, 1 ≤ x → 0 ≤ f x
  dec : ∀ x, 1 ≤ x → f (x+1) ≤ f x

theorem Down.mul {f g : ℕ → ℝ} (hf : Down f) (hg : Down g) :
    Down (fun x => f x * g x) :=
  ⟨fun x hx => mul_nonneg (hf.nn x hx) (hg.nn x hx),
    fun x hx => mul_le_mul (hf.dec x hx) (hg.dec x hx)
      (hg.nn (x+1) (by omega)) (hf.nn x hx)⟩

def seq (f : ℕ → ℝ) (x k : ℕ) := f (x+3*k) - f (x+3*k+1)
def residue (f : ℕ → ℝ) (x : ℕ) := ∑' k, seq f x k

private theorem seq_bound {f : ℕ → ℝ} (hf : Down f) {x : ℕ} (hx : 1 ≤ x) (n : ℕ) :
    ∑ k ∈ range n, seq f x k ≤ f x := by
  have he := sum_range_sub' (fun k => f (x+3*k)) n
  rw [mul_zero,add_zero] at he
  have hn := hf.nn (x+3*n) (by omega)
  apply le_trans _ (sub_le_self (f x) hn)
  rw [← he]
  apply sum_le_sum
  intro i _
  apply sub_le_sub_left
  rw [show x+3*(i+1)=x+3*i+2+1 by omega]
  exact (hf.dec _ (by omega)).trans (hf.dec _ (by omega))

theorem Down.summable {f : ℕ → ℝ} (hf : Down f) {x : ℕ} (hx : 1 ≤ x) :
    Summable (seq f x) :=
  summable_of_sum_range_le (fun _ => sub_nonneg.mpr (hf.dec _ (by omega))) (seq_bound hf hx)

theorem residue_bounds {f : ℕ → ℝ} (hf : Down f) {x : ℕ} (hx : 1 ≤ x) :
    0 ≤ residue f x ∧ residue f x ≤ f x :=
  ⟨tsum_nonneg (fun _ => sub_nonneg.mpr (hf.dec _ (by omega))),
    (hf.summable hx).tsum_le_of_sum_range_le (seq_bound hf hx)⟩

theorem residue_step {f : ℕ → ℝ} (hf : Down f) {x : ℕ} (hx : 1 ≤ x) :
    residue f x = (f x - f (x+1)) + residue f (x+3) := by
  unfold residue
  rw [(hf.summable hx).tsum_eq_zero_add]
  congr 1
  apply tsum_congr
  intro k
  simp only [seq,show x+3*(k+1)=x+3+3*k by omega]

def P (n x : ℕ) := -H 3 n x
def L (n x : ℕ) : ℝ := (n:ℝ)/(((x:ℝ)+1)*(x+n+1))
def G (n x : ℕ) := P n (x-1) - P n x
def V := mm (firstV 3 2 5 0)
def B (x : ℕ) := 2 / ((x:ℝ)+1)
def K (x : ℕ) := 1 / ((x:ℝ)*(x+1))

theorem L_eq (n x : ℕ) : L n x = -shiftD n x := by
  unfold L shiftD
  field_simp
  ring

theorem P_step (n x : ℕ) : P n x = L n x + P n (x+3) := by
  unfold P
  rw [L_eq]
  unfold shiftD
  linarith only [H_step (by decide : 0 < 3) n x]

theorem V_step (x : ℕ) : V x = L 2 x * P 5 x + V (x+3) := by
  have h := firstV_step (m := 3) (s := 2) (N := 5) (by decide) (by decide) (by decide) 0 x
  unfold V P
  rw [L_eq]
  linarith only [h]

theorem P_positive (n x : ℕ) (hn : 0 < n) : 0 < P n x := by
  unfold P
  rw [← R_moment (by decide : 0 < 3)]
  apply mm_pos (R_int (by decide) _)
  intro t ht
  exact mul_pos (geom_pos hn ht.1.le) (one_div_pos.mpr (geom_pos (by decide : 0 < 3) ht.1.le))

theorem P_down (n : ℕ) (hn : 0 < n) : Down (P n) := by
  refine ⟨fun x _ => (P_positive n x hn).le, ?_⟩
  intro x _
  unfold P
  exact neg_le_neg (sub_pos.mp (H_increases (by decide) hn x)).le

theorem L_down (n : ℕ) : Down (L n) := by
  constructor
  · intro x _
    unfold L
    positivity
  intro x _
  unfold L
  push_cast
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity))

theorem G_down (n : ℕ) (hn : 0 < n) : Down (G n) := by
  constructor
  · intro x hx
    unfold G P
    have h := H_increases (m := 3) (by decide) hn (x-1)
    rw [Nat.sub_add_cancel hx] at h
    linarith
  intro x hx
  have h := H_concave (m := 3) (by decide) hn (x-1)
  rw [show x-1+2 = x+1 by omega,Nat.sub_add_cancel hx] at h
  unfold G P
  rw [Nat.add_sub_cancel]
  linarith

private theorem signFromStep {F : ℕ → ℝ} (ht : Tendsto F atTop (𝓝 0))
    (hs : ∀ k, F (k+3) ≤ F k) (x : ℕ) : 0 ≤ F x := by
  have hh : Tendsto (fun k : ℕ => x+3*k) atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_id
    intro k
    change k ≤ x+3*k
    omega
  apply le_of_tendsto (ht.comp hh)
  apply Eventually.of_forall
  intro k
  change F (x+3*k) ≤ F x
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show x+3*(k+1)=x+3*k+3 by omega]
    exact (hs _).trans ih

private theorem V_tends : Tendsto V atTop (𝓝 0) :=
  mm_tends (firstV_int (by decide) (by decide) (by decide) _)

theorem V_bounds (x : ℕ) : 0 ≤ V x ∧ V x ≤ P 2 x * P 5 x := by
  constructor
  · apply signFromStep V_tends
    intro k
    have hl : 0 ≤ L 2 k := by unfold L; positivity
    linarith only [V_step k,mul_nonneg hl (P_positive 5 k (by decide)).le]
  have hp : ∀ n, Tendsto (P n) atTop (𝓝 0) := by
    intro n
    have h := (H_tends (by decide : 0 < 3) n).neg
    rw [neg_zero] at h
    exact h
  have ht := ((hp 2).mul (hp 5)).sub V_tends
  rw [zero_mul,sub_zero] at ht
  apply sub_nonneg.mp (signFromStep ht _ x)
  intro k
  have hl : 0 ≤ L 5 k := by unfold L; positivity
  rw [P_step 2 k,V_step k]
  have h5 : P 5 (k+3) ≤ P 5 k := by linarith only [P_step 5 k,hl]
  nlinarith only [mul_le_mul_of_nonneg_left h5 (P_positive 2 (k+3) (by decide)).le]

theorem V_down : Down V := by
  refine ⟨fun x _ => (V_bounds x).1, ?_⟩
  intro x _
  have ht := V_tends.sub (V_tends.comp (tendsto_add_atTop_nat 1))
  rw [sub_zero] at ht
  apply sub_nonneg.mp (signFromStep ht _ x)
  intro k
  simp only [Function.comp_apply]
  have hl : L 2 (k+1) ≤ L 2 k := by
    unfold L
    push_cast
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity))
  have hp : P 5 (k+1) ≤ P 5 k :=
    neg_le_neg (sub_pos.mp (H_increases (by decide : 0 < 3) (by decide : 0 < 5) k)).le
  have hm := mul_le_mul hl hp (P_positive 5 (k+1) (by decide)).le
    (by unfold L; positivity)
  rw [show k+3+1=k+1+3 by omega]
  linarith only [V_step k,V_step (k+1),hm]

theorem B_down : Down B := by
  constructor
  · intro x _; unfold B; positivity
  intro x _
  unfold B
  push_cast
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)

theorem K_down : Down K := by
  constructor
  · intro x _; unfold K; positivity
  intro x hx
  have hp : 0 < (x:ℝ) := by exact_mod_cast (show 0 < x by omega)
  unfold K
  push_cast
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity))

/-- Twelve decreasing kernels used for a second rational enclosure. -/
def kernel : ℕ → ℕ → ℝ
  | 0 => L 1
  | 1 => L 2
  | 2 => fun x => L 1 x * P 4 x
  | 3 => fun x => L 1 x * P 5 x
  | 4 => fun x => L 2 x * P 5 x
  | 5 => G 4
  | 6 => fun x => B x * G 4 x
  | 7 => G 5
  | 8 => fun x => B x * G 5 x
  | 9 => K
  | 10 => fun x => K x * P 2 x
  | _ => fun x => K x * V x

theorem kernel_down (i : ℕ) : Down (kernel i) := by
  unfold kernel
  split
  · apply L_down
  · apply L_down
  · exact (L_down 1).mul (P_down 4 (by decide))
  · exact (L_down 1).mul (P_down 5 (by decide))
  · exact (L_down 2).mul (P_down 5 (by decide))
  · exact G_down 4 (by decide)
  · exact B_down.mul (G_down 4 (by decide))
  · exact G_down 5 (by decide)
  · exact B_down.mul (G_down 5 (by decide))
  · exact K_down
  · exact K_down.mul (P_down 2 (by decide))
  · exact K_down.mul V_down

def trial (n : ℕ) (e : ℝ) (x : ℕ) : ℝ :=
  (n:ℝ)/(3*(x+1)) + n*(3-(n:ℝ))/(6*(x+1)*(x+2)) +
    e/(((x:ℝ)+1)*(x+2)*(x+3))

private theorem trial_tends (n : ℕ) (e : ℝ) : Tendsto (trial n e) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℕ => (x:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right (by norm_num)) tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun x : ℕ => (x:ℝ)+2) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right (by norm_num)) tendsto_natCast_atTop_atTop
  have h3 : Tendsto (fun x : ℕ => (x:ℝ)+3) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right (by norm_num)) tendsto_natCast_atTop_atTop
  have ha := (tendsto_const_nhds (x := (n:ℝ))).div_atTop
    (h1.const_mul_atTop (by norm_num : (0:ℝ)<3))
  have hb := (tendsto_const_nhds (x := n*(3-(n:ℝ)))).div_atTop
    ((h1.const_mul_atTop (by norm_num : (0:ℝ)<6)).atTop_mul_atTop₀ h2)
  have hc := (tendsto_const_nhds (x := e)).div_atTop
    ((h1.atTop_mul_atTop₀ h2).atTop_mul_atTop₀ h3)
  have hh := (ha.add hb).add hc
  rw [add_zero,add_zero] at hh
  exact hh

private theorem trial_step {n : ℕ} (hn : n = 2 ∨ n = 4 ∨ n = 5) (x : ℕ) :
    trial n (-20) x - trial n (-20) (x+3) ≤ L n x ∧
    L n x ≤ trial n 20 x - trial n 20 (x+3) := by
  rcases hn with rfl | rfl | rfl <;> constructor <;> unfold trial L <;>
    push_cast <;> norm_num <;> rw [← sub_nonneg] <;>
    field_simp <;> ring_nf <;> positivity

theorem trial_bounds {n : ℕ} (hn : n = 2 ∨ n = 4 ∨ n = 5) (x : ℕ) :
    trial n (-20) x ≤ P n x ∧ P n x ≤ trial n 20 x := by
  have hp : Tendsto (P n) atTop (𝓝 0) := by
    have h := (H_tends (by decide : 0 < 3) n).neg
    rw [neg_zero] at h
    exact h
  have hl := hp.sub (trial_tends n (-20))
  have hu := (trial_tends n 20).sub hp
  rw [sub_zero] at hl hu
  constructor
  · apply sub_nonneg.mp (signFromStep hl _ x)
    intro k
    linarith only [P_step n k,(trial_step hn k).1]
  · apply sub_nonneg.mp (signFromStep hu _ x)
    intro k
    linarith only [P_step n k,(trial_step hn k).2]
