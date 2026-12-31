import Moments

noncomputable section
namespace Bouhali
open Filter Finset Set MeasureTheory Mellin
open scoped Topology

/-- First entry below the boundary that would be present in the continued
equation. Here x and j are natural numbers and j-x is truncated. -/
def cut (j x : ℕ) : ℝ := ((j-x:ℕ):ℝ) / ((x:ℝ)+1)

def pot (m q j x : ℕ) : ℝ := ((j:ℝ)+1) * H m (q+j) x + cut j x

private theorem cut_delta (j x : ℕ) :
    cut j x - cut j (x+1) = if x < j then ((j:ℝ)+1)*J x else 0 := by
  by_cases hx : x < j
  · rw [if_pos hx]
    unfold cut J
    rw [Nat.cast_sub hx.le, Nat.cast_sub (show x+1 ≤ j by omega),Nat.cast_succ]
    rw [show (x:ℝ)+1+1 = x+2 by ring]
    field_simp
    ring
  · simp [cut,Nat.sub_eq_zero_of_le (show j ≤ x by omega),
      Nat.sub_eq_zero_of_le (show j ≤ x+1 by omega),hx]

private theorem pot_delta {m : ℕ} (hm : 0 < m) (q j x : ℕ) :
    pot m q j (x+1) - pot m q j x =
      ((j:ℝ)+1) * ((if j ≤ x then J x else 0) - (W m (x+(q+j))-W m (x+m))) := by
  unfold pot
  have hp := H_slope m (q+j) x
  have hc := cut_delta j x
  have hw := W_step hm x
  by_cases hj : j ≤ x
  · rw [if_pos hj]
    rw [if_neg (not_lt.mpr hj)] at hc
    linear_combination (j+1:ℝ)*hp - hc + (j+1:ℝ)*hw
  · rw [if_neg hj]
    rw [if_pos (lt_of_not_ge hj)] at hc
    linear_combination (j+1:ℝ)*hp - hc + (j+1:ℝ)*hw

private theorem pot_tends {m : ℕ} (hm : 0 < m) (q j : ℕ) :
    Tendsto (pot m q j) atTop (𝓝 0) := by
  have ht := (H_tends hm (q+j)).const_mul ((j:ℝ)+1)
  rw [mul_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop j] with x hx
  simp [pot,cut,Nat.sub_eq_zero_of_le hx]

/-- The boundary potential after summing over the available Taylor indices. -/
def potential (m q : ℕ) (b C : ℕ → ℂ) (x : ℕ) :=
  ∑ j ∈ range (m-q), (pot m q j x : ℂ) * (b j * C (q+j))

private theorem potential_tends {m : ℕ} (hm : 0 < m) (q : ℕ) (b C : ℕ → ℂ) :
    Tendsto (potential m q b C) atTop (𝓝 0) := by
  have hp : ∀ j ∈ range (m-q), Tendsto
      (fun x => (pot m q j x : ℂ) * (b j * C (q+j))) atTop (𝓝 (0:ℂ)) := by
    intro j _
    simpa only [Function.comp_apply,Complex.ofReal_zero,zero_mul] using
      (Complex.continuous_ofReal.continuousAt.tendsto.comp
        (pot_tends hm q j)).mul_const (b j * C (q+j))
  unfold potential
  simpa only [sum_const_zero] using
    (tendsto_finsetSum (range (m-q)) hp)

private theorem pad_sum {a b : ℕ} (h : a ≤ b) (f : ℕ → ℂ) :
    ∑ i ∈ range a, f i = ∑ i ∈ range b, if i < a then f i else 0 := by
  rw [← sum_filter]
  have he : (range b).filter (fun i => i < a) = range a := by
    ext i
    simp only [mem_filter,Finset.mem_range]
    omega
  rw [he]

private theorem prefix_pad {m q r : ℕ} (hr : r < m) (b C : ℕ → ℂ) :
    rowSum b C q r = ∑ j ∈ range (m-q),
      if q+j ≤ r then ((j:ℂ)+1)*b j*C (q+j) else 0 := by
  unfold rowSum
  rw [pad_sum (b := m-q) (by omega)]
  apply sum_congr rfl
  intro j _
  simp only [show j < r+1-q ↔ q+j ≤ r by omega]

private theorem suffix_sum (m x i : ℕ) (hi : i ≤ m) (z : ℂ) :
    (∑ r ∈ range m, ((W m (x+r) - W m (x+(r+1)) : ℝ) : ℂ) *
       (if i ≤ r then z else 0)) =
      ((W m (x+i) - W m (x+m) : ℝ) : ℂ) * z := by
  let F := fun r => ((W m (x+r) : ℂ) - (W m (x+(r+1)):ℂ)) * z
  have hs (n : ℕ) : (∑ r ∈ range n, F r) =
      ((W m x:ℂ) - (W m (x+n):ℂ)) * z := by
    unfold F
    rw [← sum_mul, sum_range_sub' (fun r => (W m (x+r):ℂ)),add_zero]
  have he : (∑ r ∈ range m, ((W m (x+r) - W m (x+(r+1)) : ℝ) : ℂ) *
      (if i ≤ r then z else 0)) = (∑ r ∈ range m, F r) - (∑ r ∈ range i, F r) := by
    rw [pad_sum hi F, ← sum_sub_distrib]
    apply sum_congr rfl
    intro r _
    by_cases hir : i ≤ r
    · simp [hir,not_lt.mpr hir,F]
    · simp [hir,lt_of_not_ge hir,F]
  rw [he,hs,hs,Complex.ofReal_sub]
  ring

private theorem prefix_sum {m q : ℕ} (_hm : 0 < m) (b C : ℕ → ℂ) (x : ℕ) :
    (J x:ℂ) * (∑ r ∈ range m, stoch m x r • rowSum b C q r) =
      ∑ j ∈ range (m-q), ((W m (x+(q+j))-W m (x+m):ℝ):ℂ) *
        (((j:ℂ)+1)*b j*C (q+j)) := by
  have hJ := Complex.ofReal_ne_zero.mpr (J_pos x).ne'
  rw [mul_sum]
  have he : (∑ r ∈ range m, (J x:ℂ) * (stoch m x r • rowSum b C q r)) =
      ∑ r ∈ range m, ∑ j ∈ range (m-q),
        ((W m (x+r) - W m (x+(r+1)) : ℝ) : ℂ) *
          (if q+j ≤ r then ((j:ℂ)+1)*b j*C (q+j) else 0) := by
    apply sum_congr rfl
    intro r hr
    rw [Complex.real_smul,prefix_pad (mem_range.mp hr),← mul_sum]
    unfold stoch
    rw [Complex.ofReal_div]
    field_simp
  rw [he,sum_comm]
  apply sum_congr rfl
  intro j hj
  have := mem_range.mp hj
  exact suffix_sum m x (q+j) (by omega) _

theorem potential_implies_row {m q x : ℕ} (hm : 0 < m) (hx : q+x < m)
    (b C : ℕ → ℂ) (he : potential m q b C (x+1) = potential m q b C x) :
    rowSum b C q (q+x) = ∑ r ∈ range m, stoch m x r • rowSum b C q r := by
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (J_pos x).ne')
  rw [prefix_sum hm, prefix_pad hx, mul_sum]
  apply sub_eq_zero.mp
  rw [← sum_sub_distrib]
  have hp := sub_eq_zero.mpr he
  unfold potential at hp
  rw [← sum_sub_distrib] at hp
  refine Eq.trans (sum_congr rfl ?_) hp
  intro j _
  rw [← sub_mul,← Complex.ofReal_sub,pot_delta hm]
  by_cases hj : j ≤ x
  · rw [if_pos hj, if_pos (show q+j ≤ q+x by omega)]
    push_cast
    ring
  · rw [if_neg hj, if_neg (show ¬ q+j ≤ q+x by omega)]
    push_cast
    ring

/-- The actual (cut) x-th entry of a diagonal n. -/
def realEntry (A : ℤ → ℤ → ℂ) (n : ℤ) (x : ℕ) :=
  if 0 < (x:ℤ)+n then A n x else 0

theorem entry_smooth {A : ℤ → ℤ → ℂ} (hr : Radial A) (n : ℤ) :
    Tendsto (fun x : ℕ => realEntry A n x - realEntry A n (x+1)) atTop (𝓝 0) := by
  let a := (-n).toNat+1
  rw [← tendsto_add_atTop_iff_nat a]
  have ht := hr.smooth (n := n) (x := ↑a) (by unfold a; omega)
  apply ht.congr
  intro k
  unfold realEntry
  have ha : 0 < (a:ℤ)+n := by unfold a; omega
  rw [if_pos (by omega),if_pos (by omega),
    show (↑(k+a):ℤ) = ↑a+↑k by omega, show (↑(k+a+1):ℤ) = ↑a+↑(k+1:ℕ) by omega]

/-- Solving a recurrence by adjacent differences avoids choosing any
residue-dependent integration constant. -/
theorem solve_entry {m : ℕ} (hm : 0 < m) {A : ℤ → ℤ → ℂ} (hr : Radial A)
    {n : ℤ} {p : ℕ → ℂ} (hp : Tendsto p atTop (𝓝 0)) {a : ℕ}
    (h : ∀ x ≥ a, realEntry A n x - realEntry A n (x+m) = p x - p (x+m)) :
    ∀ x ≥ a, realEntry A n x - p x = realEntry A n a - p a := by
  have hf := (entry_smooth hr n).comp (tendsto_add_atTop_nat a)
  have hg := (hp.sub (hp.comp (tendsto_add_atTop_nat 1))).comp (tendsto_add_atTop_nat a)
  rw [sub_zero] at hg
  have hfg : (fun k : ℕ => realEntry A n (k+a) - realEntry A n (k+a+1)) =
      (fun k : ℕ => p (k+a) - p (k+a+1)) := by
    apply decay_unique hm hf hg
    intro k
    simp only [Function.comp_apply]
    rw [show k+m+a = k+a+m by omega,show k+a+m+1 = k+a+1+m by omega]
    linear_combination h (k+a) (by omega) - h (k+a+1) (by omega)
  intro x hx
  induction x, hx using Nat.le_induction with
  | base => rfl
  | succ x hx ih =>
    have ht := congrFun hfg (x-a)
    simp only [Nat.sub_add_cancel hx] at ht
    linear_combination ih - ht

private theorem pot_step {m : ℕ} (hm : 0 < m) (q j x : ℕ) (hj : j < m) :
    pot m q j x - pot m q j (x+m) =
      (if j < x then ((x:ℝ)-j)/(x+1) else 0) - ((x:ℝ)+q)/(x+q+j+1) := by
  have he : cut j x = (if j < x then 0 else ((j:ℝ)-x)/(x+1)) := by
    unfold cut
    split
    · rename_i h
      simp [Nat.sub_eq_zero_of_le h.le]
    · rename_i h
      rw [Nat.cast_sub (not_lt.mp h)]
  have h0 : cut j (x+m) = 0 := by simp [cut,Nat.sub_eq_zero_of_le (by omega : j ≤ x+m)]
  unfold pot
  rw [h0,add_zero,he,add_sub_right_comm,← mul_sub,H_step hm]
  push_cast
  rw [← add_assoc (x:ℝ) (q:ℝ) (j:ℝ)]
  split <;> field_simp <;> ring

private theorem low_term {m N : ℕ} (hm : 0 < m) (hN : N < m) {A : ℤ → ℤ → ℂ}
    {b : ℕ → ℂ} (hr : Radial A) (he : MatrixEquation m N b A) (q j x : ℕ)
    (hx : 1 ≤ x) (hj : j < m) :
    b j * part A q x j = ((pot m q j x : ℂ) - (pot m q j (x+m) : ℂ)) *
      (b j * A (↑(q+j):ℤ) 1) := by
  have h := unforced (m := ↑m) (by omega) hr he (n := ↑q+↑j)
    (by omega) (a := 1) le_rfl (by omega)
  unfold part
  rw [← Complex.ofReal_sub,pot_step hm q j x hj,h _ (show (1:ℤ) ≤ x by omega)]
  by_cases hlt : j < x
  · rw [if_pos hlt,if_pos (show (j:ℤ) < x by omega),h _ (by omega)]
    push_cast
    ring
  · rw [if_neg hlt,if_neg (show ¬(j:ℤ) < x by omega)]
    push_cast
    ring

def topCoords (A : ℤ → ℤ → ℂ) (N n : ℕ) : ℂ := if n ≤ N then A n 1 else 0

theorem matrix_prefix_rows {m N : ℕ} (hm : 3 ≤ m) (hN : N < m)
    {A : ℤ → ℤ → ℂ} {b : ℕ → ℂ} (hr : Radial A) (he : MatrixEquation m N b A) :
    PrefixRows m b (topCoords A N) := by
  have hm0 : 0 < m := by omega
  intro q hq x hx hxm
  let C := topCoords A N
  have hstep : ∀ y : ℕ, 1 ≤ y →
      realEntry A ((q:ℤ)-m) y - realEntry A ((q:ℤ)-m) (y+m) =
      potential m q b C y - potential m q b C (y+m) := by
    intro y hy
    have hrec := he q y (by omega) (by omega)
    unfold realEntry
    rw [if_pos (show (0:ℤ) < ↑(y+m:ℕ)+(↑q-↑m) by omega),Nat.cast_add,hrec]
    unfold potential
    rw [← sum_sub_distrib, pad_sum (b := m-q) (by omega)]
    apply sum_congr rfl
    intro j hj
    have hjm := Finset.mem_range.mp hj
    rw [← sub_mul,low_term hm0 hN hr he q j y hy (by omega)]
    by_cases h : q+j ≤ N
    · rw [if_pos (by omega)]
      simp only [C,topCoords,if_pos h]
    · rw [if_neg (by omega)]
      simp only [C,topCoords,if_neg h,mul_zero]
  have hs := solve_entry hm0 hr (potential_tends hm0 q b C) hstep
  have hf := hs x hx
  have hg := hs (x+1) (by omega)
  have heq : potential m q b C (x+1) = potential m q b C x := by
    have hv := hg.trans hf.symm
    unfold realEntry at hv
    rw [if_neg (show ¬(0:ℤ) < ↑(x+1:ℕ)+(↑q-↑m) by omega),
      if_neg (show ¬(0:ℤ) < ↑x+(↑q-↑m) by omega)] at hv
    exact sub_right_inj.mp hv
  exact ⟨stoch m x, fun r _ => stoch_pos hm0 x r, stoch_sum hm0 x,
    potential_implies_row hm0 hxm b C heq⟩

theorem lower_classification {m N : ℕ} (hm : 3 ≤ m) (hN : N < m) (hpos : 0 < N)
    {A : ℤ → ℤ → ℂ} {b : ℕ → ℂ} (hr : Radial A) (he : MatrixEquation m N b A)
    (hb : b 0 ≠ 0) (hc : A N 1 ≠ 0) :
    N = m-1 ∧ ∀ j, 0 < j → j < m → b j = 0 := by
  obtain ⟨hzero,hbj⟩ := below_degree hm hb (matrix_prefix_rows hm hN hr he)
  have hn : topCoords A N N ≠ 0 := by simpa [topCoords] using hc
  have htop : N = m-1 := by
    by_contra hn'
    exact hn (hzero N hpos (by omega))
  exact ⟨htop, hbj (by rw [← htop]; exact hn)⟩

private theorem lower_first {m : ℕ} (hm : 3 ≤ m)
    {A : ℤ → ℤ → ℂ} {b : ℕ → ℂ} (hr : Radial A)
    (he : MatrixEquation m (↑(m-1:ℕ)) b A) {x : ℕ} (hx : 1 ≤ x) :
    A (-1) x = ((H m (m-1) x - H m (m-1) 1 : ℝ):ℂ) *
      (b 0 * A (↑(m-1:ℕ)) 1) := by
  have hm0 : 0 < m := by omega
  let N := m - 1
  let p := fun k => (H m N k:ℂ) * (b 0 * A N 1)
  have hp : Tendsto p atTop (𝓝 0) := by
    have h := (Complex.continuous_ofReal.continuousAt.tendsto.comp (H_tends hm0 N)).mul_const
      (b 0 * A N 1)
    simp only [Complex.ofReal_zero, zero_mul] at h
    exact h
  have ha : ∀ k : ℕ, 1 ≤ k → realEntry A (-1) k - realEntry A (-1) (k+m) =
      p k - p (k+m) := by
    intro k hk
    have hs := he N k (by omega) (by omega)
    rw [show (↑(m-1:ℕ):ℤ) - ↑N + 1 = 1 by unfold N; omega,Int.toNat_one,
      sum_range_one,show (↑N:ℤ)-m = -1 by unfold N; omega] at hs
    unfold realEntry
    rw [if_pos (show (0:ℤ)<↑(k+m:ℕ)+ -1 by omega),Nat.cast_add,hs]
    rw [low_term hm0 (by omega) hr he N 0 k hk (by omega)]
    simp [pot,cut,p,sub_mul]
  have hs := solve_entry hm0 hr hp ha x hx
  have hA : realEntry A (-1) x = A (-1) x := by
    unfold realEntry
    split
    · rfl
    · exact (hr.boundary (by omega) (by omega)).symm
  have hB : realEntry A (-1) 1 = 0 := by norm_num [realEntry]
  rw [hA,hB] at hs
  rw [Complex.ofReal_sub]
  unfold p N at hs
  linear_combination hs

private def lowPotential (m x : ℕ) :=
  ((m:ℝ)+1)*H m (m-1) x + cut m x

private theorem lowPotential_tends {m : ℕ} (hm : 0 < m) :
    Tendsto (lowPotential m) atTop (𝓝 0) := by
  have ht := (H_tends hm (m-1)).const_mul ((m:ℝ)+1)
  rw [mul_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop m] with x hx
  simp [lowPotential,cut,Nat.sub_eq_zero_of_le hx]

private theorem lowPotential_step {m : ℕ} (hm : 3 ≤ m) (x : ℕ) :
    lowPotential m x - lowPotential m (x+m) =
      (if m < x then ((x:ℝ)-m)/(x+1) else 0) - ((x:ℝ)-1)/(x+m) := by
  have he : cut m x = (if m < x then 0 else ((m:ℝ)-x)/(x+1)) := by
    unfold cut
    split
    · rename_i h
      simp [Nat.sub_eq_zero_of_le h.le]
    · rename_i h
      rw [Nat.cast_sub (not_lt.mp h)]
  have h0 : cut m (x+m) = 0 := by simp [cut,Nat.sub_eq_zero_of_le (by omega : m ≤ x+m)]
  unfold lowPotential
  rw [h0,add_zero,he,add_sub_right_comm,← mul_sub,H_step (by omega),
    Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one,show (x:ℝ)+(m-1)+1 = x+m by ring]
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  split <;> field_simp <;> ring

private theorem low_last_part {m : ℕ} (hm : 3 ≤ m)
    {A : ℤ → ℤ → ℂ} {b : ℕ → ℂ} (hr : Radial A)
    (he : MatrixEquation m (↑(m-1:ℕ)) b A) {x : ℕ} (hx : 2 ≤ x) :
    part A (-1) x m = ((lowPotential m x - lowPotential m (x+m):ℝ):ℂ) * A (↑(m-1:ℕ)) 1 := by
  have h := unforced (m := ↑m) (by omega) hr he (n := ↑(m-1:ℕ))
    (by omega) (a := 1) le_rfl (by omega)
  unfold part
  rw [show (-1:ℤ)+↑m = ↑(m-1:ℕ) by omega,h _ (show (1:ℤ) ≤ x by omega),
    lowPotential_step hm,show (x:ℤ)+ -1+↑m+1 = ↑x+↑m by omega]
  by_cases hlt : m < x
  · rw [if_pos hlt,if_pos (show (m:ℤ) < x by omega),h _ (by omega)]
    push_cast
    ring
  · rw [if_neg hlt,if_neg (show ¬(m:ℤ)<x by omega)]
    push_cast
    ring

private theorem low_last_equation {m : ℕ} (hm : 3 ≤ m)
    {A : ℤ → ℤ → ℂ} {b : ℕ → ℂ} (hr : Radial A)
    (he : MatrixEquation m (↑(m-1:ℕ)) b A)
    (hb : ∀ j, 0 < j → j < m → b j = 0) {x : ℕ} (hx : 2 ≤ x) :
    realEntry A (-1-m) x - realEntry A (-1-m) (x+m) =
      (lowerG (H m (m-1)) x : ℂ) * (b 0 ^ 2 * A (↑(m-1:ℕ)) 1) +
      ((lowPotential m x - lowPotential m (x+m):ℝ):ℂ) * (b m * A (↑(m-1:ℕ)) 1) := by
  have hq := he (-1) x (by omega) (by omega)
  have hs : ∑ j ∈ range m, b j * part A (-1) x j = b 0 * part A (-1) x 0 := by
    apply sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))
    intro j hj hj0
    rw [hb j (Nat.pos_of_ne_zero hj0) (Finset.mem_range.mp hj),zero_mul]
  rw [show (↑(m-1:ℕ)-(-1)+1 : ℤ).toNat = m+1 by omega,
    sum_range_succ,hs,low_last_part hm hr he hx] at hq
  unfold realEntry
  rw [if_pos (show (0:ℤ) < ↑(x+m:ℕ) + (-1-↑m) by omega),Nat.cast_add,hq]
  have hi : (0:ℤ)<↑x := by omega
  have hx0 : (x:ℂ) ≠ 0 := by exact_mod_cast (show x ≠ 0 by omega)
  have hx1 : (x:ℂ)+1 ≠ 0 := by exact_mod_cast (show x+1 ≠ 0 by omega)
  unfold part lowerG
  simp only [Nat.cast_zero,if_pos hi,sub_zero,add_zero,
    show (x:ℤ)+ -1 + 1 = x by omega,lower_first hm hr he (by omega : 1 ≤ x)]
  push_cast
  field_simp
  ring

private theorem decreasing_to_zero {m : ℕ} (hm : 0 < m) {F : ℕ → ℝ}
    (ht : Tendsto F atTop (𝓝 0)) (hd : ∀ x ≥ 2, F (x+m) < F x) :
    ∀ x ≥ 2, 0 < F x := by
  have hn : ∀ x ≥ 2, 0 ≤ F x := by
    intro x hx
    have hdiv : Tendsto (fun k : ℕ => x+k*m) atTop atTop := by
      apply tendsto_atTop_mono _ tendsto_id
      intro k
      exact le_trans (Nat.le_mul_of_pos_right k hm) (Nat.le_add_left _ _)
    apply le_of_tendsto (ht.comp hdiv)
    apply Eventually.of_forall
    intro k
    change F (x+k*m) ≤ F x
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul,← Nat.add_assoc]
      exact (hd _ (by omega)).le.trans ih
  intro x hx
  exact (hn (x+m) (by omega)).trans_lt (hd x hx)

private theorem low_signs {m : ℕ} (hm : 3 ≤ m) :
    lowPotential m (m-1) > lowPotential m m ∧ lowPotential m m < lowPotential m (m+1) := by
  have hm0 : 0 < m := by omega
  have hp : 0 < (m:ℝ)+1 := by positivity
  have step (x : ℕ) : lowPotential m (x+1) - lowPotential m x =
      ((m:ℝ)+1)*(H m (m-1) (x+1)-H m (m-1) x) -
        (if x < m then ((m:ℝ)+1)*J x else 0) := by
    rw [← cut_delta]
    unfold lowPotential
    ring
  constructor
  · have h := step (m-1)
    have hlt := H_small hm0 (by omega : m-1 < m) (m-1)
    have hneg := mul_lt_mul_of_pos_left hlt hp
    rw [if_pos (by omega : m-1 < m),show m-1+1 = m by omega] at h
    rw [show m-1+1 = m by omega] at hneg
    linarith
  · have h := step m
    rw [if_neg (lt_irrefl m)] at h
    linarith only [h,mul_pos hp (H_increases hm0 (by omega : 0 < m-1) m)]

/-- Complete lower-degree exclusion in the radial matrix formulation,
uniform over all complex Taylor sequences and every positive N less than m. -/
theorem no_lower_degree {m N : ℕ} (hm : 3 ≤ m) (hN : N < m) (hpos : 0 < N)
    {A : ℤ → ℤ → ℂ} {b : ℕ → ℂ} (hr : Radial A) (he : MatrixEquation m N b A)
    (hb : b 0 ≠ 0) (hc : A N 1 ≠ 0) : False := by
  obtain ⟨hn,hbj⟩ := lower_classification hm hN hpos hr he hb hc
  subst N
  have hm0 : 0 < m := by omega
  let u := b 0 ^ 2 * A (↑(m-1:ℕ)) 1
  let v := b m * A (↑(m-1:ℕ)) 1
  have hu : u ≠ 0 := mul_ne_zero (pow_ne_zero 2 hb) hc
  let F := fun x => realEntry A (-1-m) x
  let P := lowPotential m
  let R := fun x => (F x - (P x:ℂ)*v) / u
  let D := fun x => (R x - R (x+1)).re
  have ht : Tendsto D atTop (𝓝 0) := by
    have hp : Tendsto (fun x => (P x:ℂ)) atTop (𝓝 0) := by
      have hh := Complex.continuous_ofReal.continuousAt.tendsto.comp (lowPotential_tends hm0)
      rw [Complex.ofReal_zero] at hh
      exact hh
    have ht1 := ((entry_smooth hr (-1-m)).sub
      ((hp.sub (hp.comp (tendsto_add_atTop_nat 1))).mul_const v)).div_const u
    simp only [sub_zero,zero_mul,zero_div] at ht1
    have hr0 : Tendsto (fun x => R x - R (x+1)) atTop (𝓝 0) := by
      apply ht1.congr
      intro x
      simp only [Function.comp_apply,R,F]
      ring
    have ht2 := Complex.continuous_re.continuousAt.tendsto.comp hr0
    rw [Complex.zero_re] at ht2
    exact ht2
  have hstep (x : ℕ) (hx : 2 ≤ x) :
      R x - R (x+m) = (lowerG (H m (m-1)) x : ℂ) := by
    have hh := low_last_equation hm hr he hbj hx
    change F x - F (x+m) = (lowerG (H m (m-1)) x : ℂ)*u +
      ((P x - P (x+m):ℝ):ℂ) * v at hh
    rw [Complex.ofReal_sub] at hh
    unfold R
    field_simp
    linear_combination hh
  have hd : ∀ x ≥ 2, D (x+m) < D x := by
    intro x hx
    have hp := lowerG_dec (H m (m-1))
      (fun y _ => H_increases hm0 (by omega) y)
      (fun y _ => H_concave hm0 (by omega) y) x hx
    have hh := congrArg Complex.re (hstep x hx)
    have hh' := congrArg Complex.re (hstep (x+1) (by omega))
    simp only [Complex.sub_re,Complex.ofReal_re] at hh hh'
    unfold D
    rw [show x+m+1 = x+1+m by omega]
    simp only [Complex.sub_re]
    linarith only [hh,hh',hp]
  have hstrict := decreasing_to_zero hm0 ht hd
  have hinit (x : ℕ) (hx : x ≤ m+1) : R x = -(P x:ℂ)*(v/u) := by
    have hz : F x = 0 := if_neg (by omega : ¬ (0:ℤ)<↑x+(-1-↑m))
    unfold R
    rw [hz]
    ring
  have heq (x : ℕ) (hx : 2 ≤ x) (hx' : x ≤ m) : 0 < (P (x+1)-P x)*(v/u).re := by
    have h := hstrict x hx
    unfold D at h
    rw [hinit x (by omega),hinit (x+1) (by omega),show -(P x:ℂ)*(v/u) -
      -(P (x+1):ℂ)*(v/u) = ↑(P (x+1)-P x)*(v/u) by push_cast; ring,
      Complex.re_ofReal_mul] at h
    exact h
  have h1 := heq (m-1) (by omega) (by omega)
  rw [show m-1+1 = m by omega] at h1
  obtain ⟨ha,hb'⟩ := low_signs hm
  have h2 := heq m (by omega) le_rfl
  have h3 : 0 < (v/u).re := pos_of_mul_pos_right h2 (sub_pos.mpr hb').le
  exact (mul_neg_of_neg_of_pos (sub_neg.mpr ha) h3).not_ge h1.le
