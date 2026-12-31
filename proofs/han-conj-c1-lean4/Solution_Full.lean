import Mathlib

/-!
# Han's Conjecture 2.5 on the shifted Mahler product

The proof works with the coefficientwise infinite product over the integers.
After a diagonal rescaling, a kernel computation over the two-element field
computes the full valuation, including the interior of each gap.
-/

namespace HanC1

noncomputable section
open Finset
open scoped Classical

abbrev F := ZMod 2

/-- Indicator of positive powers of two, including one. -/
def P (j : ℕ) : F := if ∃ k : ℕ, j = 2 ^ k then 1 else 0

lemma P_pow (k : ℕ) : P (2 ^ k) = 1 := if_pos ⟨k, rfl⟩

lemma P_one : P 1 = 1 := by simpa using P_pow 0

lemma P_double (j : ℕ) : P (2 * j) = P j := by
  have e : (∃ k : ℕ, 2 * j = 2 ^ k) ↔ ∃ k : ℕ, j = 2 ^ k := by
    constructor
    · rintro ⟨_|k, h⟩
      · simp only [pow_zero] at h
        omega
      · rw [pow_succ] at h
        exact ⟨k, by omega⟩
    · rintro ⟨k, rfl⟩
      exact ⟨k+1, by rw [pow_succ, mul_comm]⟩
  simp only [P, e]

lemma P_odd {j : ℕ} (hj : 0 < j) : P (2 * j + 1) = 0 := by
  apply if_neg
  rintro ⟨_|k, h⟩
  · rw [pow_zero] at h
    omega
  · rw [pow_succ] at h
    omega

/-- Number of indices in residue class a in m*q+r consecutive indices. -/
def len (q r a : ℕ) := if a < r then q+1 else q

lemma sum_blocks {A : Type*} [AddCommMonoid A] (f : ℕ → A) (m q r : ℕ) (hr : r ≤ m) :
    ∑ j ∈ range (m*q+r), f j =
      ∑ a ∈ range m, ∑ s ∈ range (len q r a), f (m*s+a) := by
  have h : ∑ j ∈ range (m*q), f j =
      ∑ a ∈ range m, ∑ s ∈ range q, f (m*s+a) := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, sum_range_add, ih]
      simp only [sum_range_succ, sum_add_distrib]
  rw [sum_range_add, h]
  have hr' : ∑ a ∈ range r, f (m*q+a) =
      ∑ a ∈ range m, if a < r then f (m*q+a) else 0 := by
    rw [← sum_filter]
    congr 1
    ext a
    simp only [mem_filter, mem_range]
    omega
  rw [hr', ← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  by_cases ha : a < r <;> simp [len, ha, sum_range_succ]

/-- In a symmetric quadratic form over F₂, only the diagonal contributes. -/
lemma diagonal_sum (B : ℕ → ℕ → F) (hs : ∀ i j, B i j = B j i) (n : ℕ) :
    ∑ i ∈ range n, ∑ j ∈ range n, B i j = ∑ i ∈ range n, B i i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ (fun i => B i i)]
    simp only [sum_range_succ, sum_add_distrib, ih]
    have e : (∑ i ∈ range n, B i n) = ∑ i ∈ range n, B n i :=
      sum_congr rfl (fun i _ => hs i n)
    rw [e]
    have h2 : (2 : F) = 0 := by decide
    linear_combination (∑ i ∈ range n, B n i) * h2

/-- A reusable characteristic-two pairing. -/
lemma pair_diagonal (w K : ℕ → F) (q : ℕ) (hz : ∀ j, 0 < j → K (2*j) = 0) :
    ∑ p ∈ range (q+1), w p * (∑ s ∈ range (q+1), K (p+s) * w s) =
      w 0 * (K 0 * w 0) := by
  simp only [mul_sum]
  let B (p s : ℕ) := w p * (K (p+s) * w s)
  have hs (p s : ℕ) : B p s = B s p := by
    dsimp [B]
    rw [add_comm p s]
    ring
  rw [diagonal_sum B hs, sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos _))]
  intro i _ hi
  simp [B, ← two_mul, hz i (Nat.pos_of_ne_zero hi)]

def Regular (b n : ℕ) : Prop :=
  ∀ x : ℕ → F, (∀ p < n, ∑ s ∈ range n, P (p+s+b) * x s = 0) →
    ∀ s < n, x s = 0

/-- The extra column has its free coordinate at index zero. -/
lemma drop_head {q : ℕ} (reg : Regular 2 q) (x : ℕ → F)
    (hx : ∀ p < q, ∑ s ∈ range (q+1), P (p+s+1) * x s = 0)
    (h0 : x 0 = 0) : ∀ s < q+1, x s = 0 := by
  have h (p : ℕ) (hp : p < q) :
      ∑ s ∈ range q, P (p+s+2) * x (s+1) = 0 := by
    specialize hx p hp
    rw [sum_range_succ', h0, mul_zero, add_zero] at hx
    simpa only [← add_assoc] using hx
  rintro (_|s) hs
  · exact h0
  · exact reg (fun i => x (i+1)) h s (by omega)

lemma regular_one {q : ℕ} (reg : Regular 2 q) : Regular 1 (q+1) := by
  intro x hx
  apply drop_head reg x (fun p hp => hx p (by omega))
  have e := pair_diagonal x (fun j => P (j+1)) q (fun _ hj => P_odd hj)
  have hz : ∑ p ∈ range (q+1), x p * (∑ s ∈ range (q+1), P (p+s+1) * x s) = 0 :=
    sum_eq_zero (fun p hp => by rw [hx p (mem_range.mp hp), mul_zero])
  rw [hz] at e
  simpa [P_one, show ∀ v : F, v * v = v by decide] using e.symm

lemma sum_parity {A : Type*} [AddCommMonoid A] (f : ℕ → A) (n : ℕ) :
    ∑ j ∈ range n, f j =
      (∑ s ∈ range ((n+1)/2), f (2*s)) + ∑ s ∈ range (n/2), f (2*s+1) := by
  have h := sum_blocks f 2 (n/2) (n%2) (by omega)
  have e : len (n/2) (n%2) 0 = (n+1)/2 := by unfold len; split <;> omega
  have e' : len (n/2) (n%2) 1 = n/2 := by unfold len; split <;> omega
  rw [Nat.div_add_mod] at h
  simpa only [sum_range_succ, sum_range_zero, zero_add, add_zero, e, e'] using h

lemma regular_two {n : ℕ} (he : Regular 1 ((n+1)/2)) (ho : Regular 2 (n/2)) :
    Regular 2 n := by
  intro x hx
  have hm (p s : ℕ) : P (2*p + (2*s+1) + 2) = 0 := by
    rw [show 2*p+(2*s+1)+2 = 2*(p+s+1)+1 by omega]
    exact P_odd (by omega)
  have xe : ∀ s < (n+1)/2, x (2*s) = 0 := by
    apply he (fun s => x (2*s))
    intro p hp
    specialize hx (2*p) (by omega)
    rw [sum_parity] at hx
    have heq (s : ℕ) : P (2*p + 2*s + 2) = P (p+s+1) := by
      rw [show 2*p+2*s+2 = 2*(p+s+1) by omega, P_double]
    simpa only [heq, hm, zero_mul, sum_const_zero, add_zero] using hx
  have xo : ∀ s < n/2, x (2*s+1) = 0 := by
    apply ho (fun s => x (2*s+1))
    intro p hp
    specialize hx (2*p+1) (by omega)
    rw [sum_parity] at hx
    have heq (s : ℕ) : P (2*p+1+(2*s+1)+2) = P (p+s+2) := by
      rw [show 2*p+1+(2*s+1)+2 = 2*(p+s+2) by omega, P_double]
    have heq' (s : ℕ) : P (2*p+1+2*s+2) = 0 := by
      rw [add_comm (2*p+1) (2*s), hm]
    simpa only [heq, heq', zero_mul, sum_const_zero, zero_add] using hx
  intro i hi
  rcases show i = 2*(i/2) ∨ i = 2*(i/2)+1 by omega with h|h
  · simpa only [← h] using xe (i/2) (by omega)
  · simpa only [← h] using xo (i/2) (by omega)

lemma both_regular (n : ℕ) : Regular 1 n ∧ Regular 2 n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => constructor <;> intro x hx s hs <;> omega
    | succ q =>
      have h1 := regular_one (ih q (by omega)).2
      refine ⟨h1, regular_two ?_ (ih _ (by omega)).2⟩
      by_cases h : (q+1+1)/2 = q+1
      · rw [h]; exact h1
      · exact (ih _ (by omega)).1

/-- The admissible odd exception and all powers, including 2^0. -/
def Allowed (m : ℕ) : Prop := m = 3 ∨ ∃ k : ℕ, m = 2 ^ k

lemma Allowed.pos {m : ℕ} (hm : Allowed m) : 0 < m := by
  rcases hm with rfl|⟨k, rfl⟩ <;> positivity

/-- Only the leading diagonal position of the compressed perturbation survives. -/
lemma diagonal_gap {m d a b : ℕ} (hm : Allowed m) (hd : 2*d ≤ m)
    (ha : a < d) (hb : b < d) (j : ℕ) (hj : 0 < j) :
    P (m*(2*j)+(a+b+1)) = 0 := by
  rcases hm with rfl|⟨k, rfl⟩
  · rw [show 3*(2*j)+(a+b+1) = 2*(3*j)+1 by omega]
    exact P_odd (by omega)
  · apply if_neg
    rintro ⟨l, he⟩
    have hle : k ≤ l := by
      by_contra! h
      have hlt : (2 : ℕ)^l < 2^k := pow_lt_pow_right₀ (by decide) h
      have hmul := Nat.mul_le_mul_left (2^k) (show 1 ≤ 2*j by omega)
      rw [mul_one] at hmul
      omega
    have hdiv : 2^k ∣ 2^k * (2*j) + (a+b+1) := he.symm ▸ pow_dvd_pow 2 hle
    have hu : 2^k ∣ a+b+1 := (Nat.dvd_add_right (dvd_mul_right _ _)).mp hdiv
    have := Nat.le_of_dvd (by omega) hu
    omega

def opposite (m a : ℕ) := m-1-a

def basic (m k : ℕ) : F := if m ∣ k then P (k / m) else 0

def reduced (m d i j : ℕ) : F :=
  basic m (i+j+1) + if i%m < d ∧ j%m < m-d then P (i+j+1) else 0

lemma div_residues {m i j : ℕ} (hm : 0 < m) (h : m ∣ i+j+1) :
    i%m + j%m + 1 = m := by
  have e : i+j+1 = m*(i/m+j/m)+(i%m+j%m+1) := by
    rw [mul_add]
    have := Nat.div_add_mod i m
    have := Nat.div_add_mod j m
    omega
  rw [e, Nat.dvd_add_right (dvd_mul_right _ _)] at h
  have hl := Nat.le_of_dvd (by omega) h
  obtain ⟨k, hk⟩ := h
  have hi := Nat.mod_lt i hm
  have hj := Nat.mod_lt j hm
  rcases k with _|_|k
  · simp at hk
  · omega
  · have := Nat.mul_le_mul_left m (show 2 ≤ k+1+1 by omega)
    omega

lemma basic_block {m a b : ℕ} (ha : a < m) (hb : b < m) (p s : ℕ) :
    basic m (m*p+a+(m*s+b)+1) =
      if b = opposite m a then P (p+s+1) else 0 := by
  have hm : 0 < m := by omega
  unfold basic opposite
  by_cases h : b = m-1-a
  · have e : m*p+a+(m*s+b)+1 = m*(p+s+1) := by
      rw [mul_add, mul_add, mul_one]
      omega
    rw [e, if_pos (dvd_mul_right _ _), Nat.mul_div_cancel_left _ hm, if_pos h]
  · have hnd : ¬ m ∣ m*p+a+(m*s+b)+1 := by
      intro hd
      have he := div_residues (i := m*p+a) (j := m*s+b) hm hd
      rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at he
      omega
    rw [if_neg hnd, if_neg h]

lemma index_bound {m q r a p : ℕ} (ha : a < m) (hr : r < m) :
    m*p+a < m*q+r ↔ p < len q r a := by
  rcases lt_trichotomy p q with h|h|h
  · have h' := Nat.mul_le_mul_left m (show p+1 ≤ q by omega)
    rw [Nat.mul_succ] at h'
    unfold len
    split <;> omega
  · subst p
    unfold len
    split <;> omega
  · have h' := Nat.mul_le_mul_left m (show q+1 ≤ p by omega)
    rw [Nat.mul_succ] at h'
    unfold len
    split <;> omega

/-- The contribution of the opposite residue class to a row. -/
def paired (m q r : ℕ) (z : ℕ → ℕ → F) (a p : ℕ) : F :=
  ∑ s ∈ range (len q r (opposite m a)), P (p+s+1) * z (opposite m a) s

def perturb (m q r d : ℕ) (z : ℕ → ℕ → F) (a p : ℕ) : F :=
  ∑ b ∈ range (m-d), ∑ s ∈ range (len q r b), P (m*(p+s)+(a+b+1)) * z b s

lemma block_equation {m q r d a : ℕ} (ha : a < m) (hr : r < m)
    (x : ℕ → F) (p : ℕ) :
    ∑ j ∈ range (m*q+r), reduced m d (m*p+a) j * x j =
      paired m q r (fun b s => x (m*s+b)) a p +
      if a < d then perturb m q r d (fun b s => x (m*s+b)) a p else 0 := by
  simp only [reduced, add_mul, sum_add_distrib]
  congr 1
  · rw [sum_blocks _ m q r hr.le]
    have hop : opposite m a < m := by unfold opposite; omega
    rw [sum_eq_single_of_mem (opposite m a) (mem_range.mpr hop)]
    · unfold paired
      apply sum_congr rfl
      intro s _
      rw [basic_block ha hop, if_pos rfl]
    · intro b hb hne
      apply sum_eq_zero
      intro s _
      rw [basic_block ha (mem_range.mp hb), if_neg hne, zero_mul]
  · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ha]
    by_cases had : a < d
    · rw [if_pos had, sum_blocks _ m q r hr.le]
      unfold perturb
      refine (sum_subset (range_mono (Nat.sub_le m d)) ?_).symm.trans ?_
      · intro b hb hbd
        simp only [mem_range] at hb hbd
        apply sum_eq_zero
        intro s _
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hb, if_neg (by tauto), zero_mul]
      · apply sum_congr rfl
        intro b hb
        have hb' := mem_range.mp hb
        apply sum_congr rfl
        intro s _
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : b < m), if_pos ⟨had, hb'⟩,
          show m*p+a+(m*s+b)+1 = m*(p+s)+(a+b+1) by ring]
    · simp [had]

def Null (q : ℕ) (w : ℕ → F) : Prop :=
  ∀ p < q, ∑ s ∈ range (q+1), P (p+s+1) * w s = 0

lemma Null.proportional {q : ℕ} {w y : ℕ → F} (hw : Null q w) (hy : Null q y)
    (h0 : w 0 = 1) : ∀ s < q+1, y s = w s * y 0 := by
  have hz : Null q (fun s => y s - w s * y 0) := by
    intro p hp
    simp only [mul_sub, ← mul_assoc, sum_sub_distrib, ← sum_mul, hy p hp, hw p hp,
      zero_mul, sub_zero]
  intro s hs
  exact sub_eq_zero.mp (drop_head (both_regular q).2 _ hz (by simp [h0]) s hs)

lemma Null.pair_zero {q : ℕ} {w : ℕ → F} (hw : Null q w) (y : ℕ → F) :
    ∑ p ∈ range (q+1), w p * (∑ s ∈ range q, P (p+s+1) * y s) = 0 := by
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro s hs
  have h := hw s (mem_range.mp hs)
  simp_rw [← mul_assoc, ← sum_mul, mul_comm (w _) (P _), add_comm _ s]
  rw [h, zero_mul]

/-- Compress the perturbed corner against any normalized null vector. -/
lemma compressed {m q r d a : ℕ} (hm : Allowed m) (hd : 2*d ≤ m) (hdr : d ≤ r)
    (ha : a < d) (z : ℕ → ℕ → F) (hmiddle : ∀ b, d ≤ b → b < m-d →
      ∀ s < len q r b, z b s = 0)
    (hnull : ∀ b < d, Null q (z b)) {w : ℕ → F} (hw : Null q w) (h0 : w 0 = 1) :
    ∑ p ∈ range (q+1), w p * perturb m q r d z a p =
      ∑ b ∈ range d, P (a+b+1) * z b 0 := by
  unfold perturb
  simp only [mul_sum]
  rw [sum_comm]
  refine (sum_subset (range_mono (show d ≤ m-d by omega)) ?_).symm.trans ?_
  · intro b hb hbd
    simp only [mem_range] at hb hbd
    apply sum_eq_zero
    intro p _
    apply sum_eq_zero
    intro s hs
    rw [hmiddle b (by omega) hb s (mem_range.mp hs), mul_zero, mul_zero]
  · apply sum_congr rfl
    intro b hb
    have hb' := mem_range.mp hb
    rw [show len q r b = q+1 by simp [len, show b < r by omega]]
    let K (j : ℕ) := P (m*j+(a+b+1))
    calc
      _ = (∑ p ∈ range (q+1), w p * (∑ s ∈ range (q+1), K (p+s) * w s)) * z b 0 := by
        simp only [sum_mul, mul_sum]
        apply sum_congr rfl
        intro p _
        apply sum_congr rfl
        intro s hs
        rw [hw.proportional (hnull b hb') h0 s (mem_range.mp hs)]
        simp only [K, mul_assoc]
      _ = _ := by
        rw [pair_diagonal w K q (diagonal_gap hm hd ha hb')]
        simp [K, h0]

/-- Block equations with the unbalanced classes at the two ends. -/
def System (m q r d : ℕ) (z : ℕ → ℕ → F) : Prop :=
  ∀ a < m, ∀ p < len q r a,
    paired m q r z a p + (if a < d then perturb m q r d z a p else 0) = 0

lemma system_middle {m q r d : ℕ} {z : ℕ → ℕ → F} (hz : System m q r d z)
    (hd : d = min r (m-r)) (b : ℕ) (hl : d ≤ b) (hu : b < m-d) :
    ∀ s < len q r b, z b s = 0 := by
  apply (both_regular (len q r b)).1 (z b)
  intro p hp
  have he : len q r (opposite m b) = len q r b := by
    unfold len opposite
    split <;> split <;> omega
  have hop : opposite m b < m := by unfold opposite; omega
  have hn : ¬ opposite m b < d := by unfold opposite; omega
  have hh := hz _ hop p (he.symm ▸ hp)
  have hi : opposite m (opposite m b) = b := by unfold opposite; omega
  simpa only [paired, hi, if_neg hn, add_zero] using hh

lemma system_left {m q r d : ℕ} {z : ℕ → ℕ → F} (hz : System m q r d z)
    (hd : d = min r (m-r)) (b : ℕ) (hb : b < d) : Null q (z b) := by
  intro p hp
  have hop : opposite m b < m := by unfold opposite; omega
  have hn : ¬ opposite m b < d := by unfold opposite; omega
  have he : len q r (opposite m b) = q := by unfold len opposite; split <;> omega
  have hh := hz _ hop p (he.symm ▸ hp)
  have hi : opposite m (opposite m b) = b := by unfold opposite; omega
  have hlen : len q r b = q+1 := if_pos (by omega)
  simpa only [paired, hi, hlen, if_neg hn, add_zero] using hh

lemma system_first {m q r d : ℕ} {z : ℕ → ℕ → F} (hm : Allowed m)
    (hz : System m q r d z) (hd : d = min r (m-r)) :
    ∀ b < d, z b 0 = 0 := by
  by_contra! h
  obtain ⟨b, hb, hb0⟩ := h
  have hw : Null q (z b) := system_left hz hd b hb
  have h0 : z b 0 = 1 := (show ∀ v : F, v ≠ 0 → v = 1 by decide) _ hb0
  apply hb0
  refine (both_regular d).1 (fun j => z j 0) ?_ b hb
  intro a ha
  rw [← compressed hm (show 2*d ≤ m by omega) (by omega : d ≤ r) ha z
    (system_middle hz hd) (system_left hz hd) hw h0]
  have he : len q r a = q+1 := if_pos (by omega)
  have he' : len q r (opposite m a) = q := by unfold len opposite; split <;> omega
  have hs : ∑ p ∈ range (q+1), z b p * (paired m q r z a p + perturb m q r d z a p) = 0 := by
    apply sum_eq_zero
    intro p hp
    have hh := hz a (by omega) p (by rw [he]; exact mem_range.mp hp)
    rw [if_pos ha] at hh
    rw [hh, mul_zero]
  simp only [mul_add, sum_add_distrib, paired, he', hw.pair_zero, zero_add] at hs
  exact hs

lemma system_zero {m q r d : ℕ} {z : ℕ → ℕ → F} (hm : Allowed m)
    (hz : System m q r d z) (hd : d = min r (m-r)) :
    ∀ b < m, ∀ s < len q r b, z b s = 0 := by
  have hfront : ∀ b < m-d, ∀ s < len q r b, z b s = 0 := by
    intro b hb
    by_cases h : b < d
    · rw [show len q r b = q+1 from if_pos (by omega)]
      exact drop_head (both_regular q).2 (z b) (system_left hz hd b h) (system_first hm hz hd b h)
    · exact system_middle hz hd b (by omega) hb
  intro b hb
  by_cases h : b < m-d
  · exact hfront b h
  have hlen : len q r b = q := if_neg (by omega)
  rw [hlen]
  apply (both_regular q).1 (z b)
  intro p hp
  have hop : opposite m b < m := by unfold opposite; omega
  have hi : opposite m (opposite m b) = b := by unfold opposite; omega
  have hpert : perturb m q r d z (opposite m b) p = 0 := by
    apply sum_eq_zero
    intro j hj
    apply sum_eq_zero
    intro s hs
    rw [hfront j (mem_range.mp hj) s (mem_range.mp hs), mul_zero]
  have hh := hz _ hop p (by unfold len; split <;> omega)
  simpa only [paired, hi, hlen, hpert, ite_self, add_zero] using hh

/-- The minimum of the distances to the lower and upper multiples.
At a multiple the first argument is already zero. -/
def distance (n m : ℕ) := min (n%m) (m-n%m)

lemma reduced_kernel {m n : ℕ} (hm : Allowed m) (x : ℕ → F)
    (hx : ∀ i < n, ∑ j ∈ range n, reduced m (distance n m) i j * x j = 0) :
    ∀ j < n, x j = 0 := by
  let q := n/m
  let r := n%m
  let d := distance n m
  have hr : r < m := Nat.mod_lt n hm.pos
  have hn : m*q+r = n := Nat.div_add_mod _ _
  let z (a s : ℕ) := x (m*s+a)
  have hz : System m q r d z := by
    intro a ha p hp
    have hi : m*p+a < n := hn ▸ (index_bound ha hr).mpr hp
    have he := block_equation (d := d) (q := q) ha hr x p
    rw [hn] at he
    exact he.symm.trans (hx _ hi)
  intro j hj
  have ha := Nat.mod_lt j hm.pos
  have hp : j/m < len q r (j%m) := by
    rw [← index_bound ha hr, Nat.div_add_mod, hn]
    exact hj
  have h := system_zero hm hz rfl (j%m) ha (j/m) hp
  simpa only [z, Nat.div_add_mod] using h

lemma reduced_det {m : ℕ} (hm : Allowed m) (n : ℕ) :
    (Matrix.of (fun i j : Fin n => reduced m (distance n m) i j)).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let x (j : ℕ) := if h : j < n then v ⟨j, h⟩ else 0
  have he (j : Fin n) : x j = v j := by simp [x, j.isLt]
  have hx (i : ℕ) (hi : i < n) :
      ∑ j ∈ range n, reduced m (distance n m) i j * x j = 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => reduced m (distance n m) i j * x j)]
    simp only [he]
    exact congrFun hv0 ⟨i, hi⟩
  apply hv
  funext j
  rw [← he]
  exact reduced_kernel hm x hx j j.isLt

/-! ## Integral normalization of the determinant -/

def rowExp (u m d i : ℕ) := if i%m < d then u else 0
def colExp (u m d j : ℕ) := if j%m < m-d then 0 else u

lemma periodic_sum (W : ℕ → ℕ) {m : ℕ} (hm : 0 < m) (n : ℕ) :
    ∑ i : Fin n, W (i.val % m) =
      (n/m) * (∑ a ∈ range m, W a) + ∑ a ∈ range (n%m), W a := by
  have h (q : ℕ) : ∑ i ∈ range (m*q), W (i%m) = q * ∑ a ∈ range m, W a := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, sum_range_add, ih, Nat.succ_mul]
      congr 1
      exact sum_congr rfl (fun a ha => by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (mem_range.mp ha)])
  rw [Fin.sum_univ_eq_sum_range (fun i => W (i%m))]
  conv_lhs => arg 1; rw [← Nat.div_add_mod n m]
  rw [sum_range_add, h]
  congr 1
  apply sum_congr rfl
  intro a ha
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (lt_trans (mem_range.mp ha) (Nat.mod_lt _ hm))]

lemma sum_before (u d N : ℕ) (hd : d ≤ N) :
    (∑ a ∈ range N, if a < d then u else 0) = d*u := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [sum_range_add]
  have h : (∑ a ∈ range d, if a < d then u else 0) = ∑ _a ∈ range d, u :=
    sum_congr rfl (fun _ ha => if_pos (mem_range.mp ha))
  simp [h]

lemma scaling_count (u n : ℕ) {m : ℕ} (hm : 0 < m) :
    (∑ i : Fin n, rowExp u m (distance n m) i) =
      (∑ j : Fin n, colExp u m (distance n m) j) + u * distance n m := by
  let d := distance n m
  have hr := Nat.mod_lt n hm
  have hd : d = min (n%m) (m-n%m) := rfl
  have hw : (∑ a ∈ range m, if a < m-d then 0 else u) = d*u := by
    have hh : (∑ a ∈ range (m-d), if a < m-d then 0 else u) = 0 :=
      sum_eq_zero (fun _ ha => if_pos (mem_range.mp ha))
    conv_lhs => arg 1; rw [show m = (m-d)+d by omega]
    rw [sum_range_add, hh]
    simp
  have hz : (∑ a ∈ range (n%m), if a < m-d then 0 else u) = 0 := by
    apply sum_eq_zero
    intro a ha
    have := mem_range.mp ha
    exact if_pos (by omega)
  change (∑ i : Fin n, if i.val%m < d then u else 0) =
    (∑ j : Fin n, if j.val%m < m-d then 0 else u) + u*d
  rw [periodic_sum (fun a => if a < d then u else 0) hm,
    periodic_sum (fun a => if a < m-d then 0 else u) hm,
    sum_before u d m (by omega), sum_before u d (n%m) (by omega), hw, hz, add_zero, mul_comm u d]

/-- The two pieces of a moment, prior to the diagonal scaling. -/
def Moment (t u m k : ℕ) (v : ℤ) : Prop :=
  ∃ B L : ℤ, v = 2^t * (B + 2^u * L) ∧
    (¬ m ∣ k → B = 0) ∧ (B : F) = basic m k ∧ (L : F) = P k

lemma even_power {u : ℕ} (hu : 0 < u) : ((2^u : ℤ) : F) = 0 := by
  rw [Int.cast_pow, show ((2 : ℤ) : F) = 0 by decide, zero_pow (by omega : u ≠ 0)]

lemma scale_entry {t u m d i j : ℕ} {v : ℤ} (hu : 0 < u) (hm : 0 < m)
    (hv : Moment t u m (i+j+1) v) :
    ∃ y : ℤ, 2^colExp u m d j * v = 2^(t+rowExp u m d i) * y ∧
      (y : F) = reduced m d i j := by
  obtain ⟨B,L,he,hB,hb,hl⟩ := hv
  unfold colExp rowExp reduced
  by_cases hi : i%m < d <;> by_cases hj : j%m < m-d
  · have hn : ¬ m ∣ i+j+1 := by
      intro h
      have := div_residues (i := i) (j := j) hm h
      omega
    have hz := hB hn
    refine ⟨L, ?_, ?_⟩
    · rw [he, hz, if_pos hj, if_pos hi, pow_add]; ring
    · rw [← hb, hz, Int.cast_zero, if_pos ⟨hi, hj⟩, zero_add, hl]
  · refine ⟨B + 2^u * L, ?_, ?_⟩
    · rw [he, if_neg hj, if_pos hi, pow_add]; ring
    · simp only [Int.cast_add, Int.cast_mul, even_power hu, zero_mul, add_zero, hb,
        if_neg (show ¬(i%m < d ∧ j%m < m-d) by tauto)]
  · refine ⟨B + 2^u * L, ?_, ?_⟩
    · rw [he, if_pos hj, if_neg hi, pow_zero, one_mul, add_zero]
    · simp only [Int.cast_add, Int.cast_mul, even_power hu, zero_mul, add_zero, hb,
        if_neg (show ¬(i%m < d ∧ j%m < m-d) by tauto)]
  · have hn : ¬ m ∣ i+j+1 := by
      intro h
      have := div_residues (i := i) (j := j) hm h
      omega
    refine ⟨2^u * (B + 2^u * L), ?_, ?_⟩
    · rw [he, if_neg hj, if_neg hi, add_zero]; ring
    · rw [Int.cast_mul, even_power hu, zero_mul, ← hb, hB hn, Int.cast_zero,
        if_neg (by tauto), add_zero]

lemma det_factor {t u m n : ℕ} (hu : 0 < u) (hm : Allowed m)
    (M : Matrix (Fin n) (Fin n) ℤ)
    (hM : ∀ i j : Fin n, Moment t u m (i.val+j.val+1) (M i j)) :
    ∃ y : ℤ, M.det = 2^(t*n + u*distance n m) * y ∧ (y : F) ≠ 0 := by
  let d := distance n m
  choose Y eqY redY using fun i j : Fin n => scale_entry (d := d) hu hm.pos (hM i j)
  let N := Matrix.of Y
  refine ⟨N.det, ?_, ?_⟩
  · let c (j : Fin n) := (2 : ℤ)^colExp u m d j
    let e (i : Fin n) := (2 : ℤ)^(t+rowExp u m d i)
    have hmat : Matrix.of (fun i j => c j * M i j) = Matrix.of (fun i j => e i * N i j) := by
      ext i j
      exact eqY i j
    have h := congrArg Matrix.det hmat
    rw [Matrix.det_mul_row c M, Matrix.det_mul_column e N] at h
    simp only [c, e, d, prod_pow_eq_pow_sum, sum_add_distrib, sum_const, card_univ,
      Fintype.card_fin, smul_eq_mul, scaling_count u n hm.pos] at h
    apply mul_left_cancel₀ (show (2 : ℤ)^(∑ j : Fin n, colExp u m d j) ≠ 0 by positivity)
    rw [h, ← mul_assoc, ← pow_add]
    congr 2
    unfold d
    ring
  · rw [Int.cast_det]
    have hmred : N.map (fun x : ℤ => (x : F)) =
        Matrix.of (fun i j : Fin n => reduced m d i j) := by
      ext i j
      exact redY i j
    rw [hmred]
    exact reduced_det hm n

lemma exact_valuation {e : ℕ} {v y : ℤ} (he : v = 2^e * y) (hy : (y : F) ≠ 0) :
    v ≠ 0 ∧ padicValInt 2 v = e := by
  have hyn : y ≠ 0 := fun h => hy (by rw [h, Int.cast_zero])
  have hd : ¬ ((2 : ℕ) : ℤ) ∣ y :=
    fun h => hy ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h)
  have hp : padicValInt 2 ((2 : ℤ)^e) = e := by
    simpa only [Int.natAbs_pow, show (2 : ℤ).natAbs = 2 by rfl, padicValInt] using
      (padicValNat.prime_pow (p := 2) e)
  rw [he]
  refine ⟨mul_ne_zero (by positivity) hyn, ?_⟩
  rw [padicValInt.mul (by positivity) hyn, hp, padicValInt.eq_zero_of_not_dvd hd, add_zero]

/-! ## The Mahler product and its two coefficient layers -/

open PowerSeries Filter
open scoped PowerSeries.WithPiTopology Topology

def factor (ρ : Polynomial ℤ) (k : ℕ) : PowerSeries ℤ :=
  expand (2^k) (by positivity) (ρ : PowerSeries ℤ)

/-- The coefficientwise infinite product. -/
def G (ρ : Polynomial ℤ) : PowerSeries ℤ := ∏' k : ℕ, factor ρ k

/-- Removing the constant term and shifting down by one. -/
def f (ρ : Polynomial ℤ) : PowerSeries ℤ := mk fun j => coeff (j+1) (G ρ)

def H (n : ℕ) (g : PowerSeries ℤ) : ℤ :=
  (Matrix.of (fun i j : Fin n => coeff (i.val+j.val) g)).det

lemma product_converges (ρ : Polynomial ℤ) (hρ : ρ.coeff 0 = 1) :
    HasProd (factor ρ) (G ρ) := by
  let R := (ρ : PowerSeries ℤ) - 1
  have ho : 1 ≤ R.order := by
    rw [one_le_order_iff_constCoeff_eq_zero, ← coeff_zero_eq_constantCoeff]
    simp [R, hρ]
  let g (k : ℕ) := expand (2^k) (by positivity) R
  have hg : Tendsto (fun k => (g k).order) atTop (𝓝 ⊤) := by
    refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr ?_
    intro n
    filter_upwards [eventually_ge_atTop n] with k hk
    have hnk : (n : ℕ∞) < ((2^k : ℕ) : ℕ∞) := by
      exact_mod_cast lt_of_le_of_lt hk Nat.lt_two_pow_self
    rw [show g k = _ from rfl, order_expand, nsmul_eq_mul]
    exact hnk.trans_le (le_mul_of_one_le_right (by positivity) ho)
  have he : factor ρ = fun k => 1 + g k := by
    funext k
    simp [factor, g, R]
  have hprod : Multipliable (factor ρ) := by
    rw [he]
    exact WithPiTopology.multipliable_one_add_of_tendsto_order_atTop_nhds_top ℤ hg
  exact hprod.hasProd

lemma eventual_coeff (ρ : Polynomial ℤ) (hρ : ρ.coeff 0 = 1) (j : ℕ) :
    ∀ᶠ N in atTop, coeff j (∏ k ∈ range N, factor ρ k) = coeff j (G ρ) := by
  have ht := (WithPiTopology.tendsto_iff_coeff_tendsto ℤ _ _ _).mp
    (product_converges ρ hρ).tendsto_prod_nat j
  exact ht.eventually (eventually_nhds_iff.mpr ⟨{coeff j (G ρ)}, fun _ h => h,
    isOpen_discrete _, Set.mem_singleton _⟩)

lemma G_constant (ρ : Polynomial ℤ) (hρ : ρ.coeff 0 = 1) : constantCoeff (G ρ) = 1 := by
  obtain ⟨N, hn⟩ := (eventual_coeff ρ hρ 0).exists
  have hc : constantCoeff (ρ : PowerSeries ℤ) = 1 := by
    rw [← coeff_zero_eq_constantCoeff, Polynomial.coeff_coe, hρ]
  rw [← coeff_zero_eq_constantCoeff, ← hn, coeff_zero_eq_constantCoeff, map_prod]
  simp [factor, hc]

lemma f_spec (ρ : Polynomial ℤ) (hρ : ρ.coeff 0 = 1) : X * f ρ = G ρ - 1 := by
  have h := eq_X_mul_shift_add_const (G ρ)
  rw [G_constant ρ hρ, map_one] at h
  exact (eq_sub_iff_add_eq.mpr h.symm)

/-- Han's specified polynomial residue. -/
def model (m t u : ℕ) (a c : ℤ) : Polynomial ℤ :=
  1 + Polynomial.C (2^(t+u)*a) * Polynomial.X +
    Polynomial.C (2^t*c) * Polynomial.X^m

/-- Coefficientwise congruence with no restrictions on the remaining terms. -/
def Matches (ρ : Polynomial ℤ) (m t u : ℕ) (a c : ℤ) : Prop :=
  ∀ j, ρ.coeff j ≡ (model m t u a c).coeff j [ZMOD 2^(t+u+1)]

lemma lift_model {ρ : Polynomial ℤ} {m t u : ℕ} {a c : ℤ} (h : Matches ρ m t u a c) :
    ∃ R : PowerSeries ℤ, (ρ : PowerSeries ℤ) =
      (model m t u a c : PowerSeries ℤ) + C (2^(t+u+1)) * R := by
  choose v hv using fun j => Int.modEq_iff_dvd.mp (h j).symm
  refine ⟨mk v, ?_⟩
  ext j
  rw [map_add, coeff_C_mul, coeff_mk, Polynomial.coeff_coe, Polynomial.coeff_coe]
  exact (sub_eq_iff_eq_add'.mp (hv j))

/-- A product written with a pure m-multiple component and a smaller perturbation. -/
def layers (m t u : ℕ) (hm : 0 < m) (B L : PowerSeries ℤ) : PowerSeries ℤ :=
  1 + C (2^t) * (expand m hm.ne' B + C (2^u) * L)

lemma factor_layers {ρ : Polynomial ℤ} {m t u : ℕ} {a c : ℤ} (hm : 0 < m)
    (h : Matches ρ m t u a c) (k : ℕ) :
    ∃ R : PowerSeries ℤ, factor ρ k = layers m t u hm (C c * X^(2^k))
      (C a * X^(2^k) + C 2 * R) := by
  obtain ⟨S, hS⟩ := lift_model h
  refine ⟨expand (2^k) (by positivity) S, ?_⟩
  unfold factor layers
  rw [hS]
  simp only [model, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_one,
    Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_pow, map_add, map_mul, expand_C,
    map_one, map_pow, expand_X, pow_add, pow_one]
  rw [← pow_mul, ← pow_mul, mul_comm (2^k) m]
  ring

lemma layers_mul {m t u : ℕ} (hm : 0 < m) (B L D A : PowerSeries ℤ) :
    layers m t u hm B L * layers m t u hm D A =
      layers m t u hm (B + D + C (2^t) * (B*D))
        (L + A + C (2^t) * ((expand m hm.ne' B + C (2^u)*L)*A + L*expand m hm.ne' D)) := by
  simp only [layers, map_mul, map_add, expand_C]
  ring

def Lead (N : ℕ) (S : PowerSeries ℤ) : Prop :=
  ∀ j, ((coeff j S : ℤ) : F) = if j < 2^N then P j else 0

lemma P_zero : P 0 = 0 := by
  apply if_neg
  rintro ⟨k, h⟩
  exact (show (2 : ℕ)^k ≠ 0 by positivity) h.symm

lemma lead_zero : Lead 0 0 := by
  intro j
  cases j <;> simp [P_zero]

lemma P_increment (N j : ℕ) :
    (if j < 2^N then P j else 0) + (if j = 2^N then 1 else 0) =
      if j < 2^(N+1) then P j else 0 := by
  have hl : (2 : ℕ)^N < 2^(N+1) := pow_lt_pow_right₀ (by decide) (by omega)
  rcases lt_trichotomy j (2^N) with h|h|h
  · rw [if_pos h, if_neg h.ne, add_zero, if_pos (h.trans hl)]
  · subst j
    rw [if_neg (lt_irrefl _), if_pos rfl, if_pos hl, P_pow, zero_add]
  · rw [if_neg (not_lt.mpr h.le), if_neg h.ne', zero_add]
    split
    · rename_i hj
      symm
      apply if_neg
      rintro ⟨k, rfl⟩
      rcases le_or_gt k N with hk|hk
      · exact (not_lt.mpr (Nat.pow_le_pow_right (by decide) hk)) h
      · exact (not_lt.mpr (Nat.pow_le_pow_right (by decide) hk)) hj
    · rfl

lemma lead_step {N t : ℕ} {S D : PowerSeries ℤ} (hs : Lead N S) (ht : 0 < t)
    (hd : ∀ j, ((coeff j D : ℤ) : F) = if j = 2^N then 1 else 0) (R : PowerSeries ℤ) :
    Lead (N+1) (S + D + C (2^t) * R) := by
  intro j
  rw [map_add, map_add, coeff_C_mul, Int.cast_add, Int.cast_add, Int.cast_mul,
    even_power ht, zero_mul, add_zero, hs, hd, P_increment]

lemma lead_monomial {c : ℤ} (hc : Odd c) (k j : ℕ) :
    ((coeff j (C c * X^(2^k)) : ℤ) : F) = if j = 2^k then 1 else 0 := by
  rw [coeff_C_mul, coeff_X_pow, Int.cast_mul, ZMod.intCast_eq_one_iff_odd.mpr hc, one_mul]
  split <;> simp

lemma finite_layers {ρ : Polynomial ℤ} {m t u : ℕ} {a c : ℤ}
    (hm : 0 < m) (ht : 0 < t) (ha : Odd a) (hc : Odd c)
    (h : Matches ρ m t u a c) (N : ℕ) :
    ∃ B L, (∏ k ∈ range N, factor ρ k) = layers m t u hm B L ∧ Lead N B ∧ Lead N L := by
  induction N with
  | zero =>
    exact ⟨0, 0, by simp [layers], lead_zero, lead_zero⟩
  | succ k ih =>
    obtain ⟨B,L,he,hB,hL⟩ := ih
    obtain ⟨R,hr⟩ := factor_layers hm h k
    rw [prod_range_succ, he, hr, layers_mul]
    refine ⟨_, _, rfl, lead_step hB ht (lead_monomial hc k) _, lead_step hL ht ?_ _⟩
    intro j
    rw [map_add, Int.cast_add, lead_monomial ha, coeff_C_mul, Int.cast_mul,
      show ((2 : ℤ) : F) = 0 by decide, zero_mul, add_zero]

lemma product_moment {ρ : Polynomial ℤ} {m t u : ℕ} {a c : ℤ}
    (hm : 0 < m) (ht : 0 < t) (ha : Odd a) (hc : Odd c)
    (hρ : ρ.coeff 0 = 1) (h : Matches ρ m t u a c) (j : ℕ) (hj : 0 < j) :
    Moment t u m j (coeff j (G ρ)) := by
  obtain ⟨N, he, hn⟩ := ((eventual_coeff ρ hρ j).and (eventually_ge_atTop j)).exists
  have hjN : j < 2^N := lt_of_le_of_lt hn Nat.lt_two_pow_self
  obtain ⟨B,L,hprod,hB,hL⟩ := finite_layers hm ht ha hc h N
  rw [← he, hprod]
  refine ⟨coeff j (expand m hm.ne' B), coeff j L, ?_, ?_, ?_, ?_⟩
  · rw [layers, map_add, coeff_one, if_neg hj.ne', zero_add, coeff_C_mul, map_add, coeff_C_mul]
  · exact fun hn => coeff_expand_of_not_dvd m hm.ne' B hn
  · rw [coeff_expand]
    unfold basic
    split
    · rw [hB, if_pos ((Nat.div_le_self _ _).trans_lt hjN)]
    · exact Int.cast_zero
  · rw [hL, if_pos hjN]

lemma distance_spec (n m : ℕ) :
    min (n%m) ((-(n : ℤ)) % (m : ℤ)).toNat = distance n m := by
  rw [Int.neg_emod, Int.natAbs_natCast, ← Int.natCast_emod]
  unfold distance
  split
  · rename_i h
    have h' : m ∣ n := by exact_mod_cast h
    simp [Nat.mod_eq_zero_of_dvd h']
  · omega

/-- Han, Conjecture 2.5. The determinant is nonzero and has the exact claimed valuation.
The definitions of G and f use the infinite product and the shift proved in f_spec. -/
theorem conj_C1 (ρ : Polynomial ℤ) (m t u : ℕ) (a c : ℤ)
    (hρ : ρ.coeff 0 = 1) (hm : m = 3 ∨ ∃ k : ℕ, m = 2^k)
    (ht : 1 ≤ t) (hu : 1 ≤ u) (ha : Odd a) (hc : Odd c)
    (h : ∀ j, ρ.coeff j ≡ (1 + Polynomial.C (2^(t+u)*a) * Polynomial.X +
      Polynomial.C (2^t*c) * Polynomial.X^m : Polynomial ℤ).coeff j [ZMOD 2^(t+u+1)])
    (n : ℕ) (_hn : 1 ≤ n) :
    H n (f ρ) ≠ 0 ∧ padicValInt 2 (H n (f ρ)) = t*n + u*min (n%m) ((-(n : ℤ)) % (m : ℤ)).toNat := by
  rw [distance_spec]
  let M := Matrix.of (fun i j : Fin n => coeff (i.val+j.val) (f ρ))
  have hM (i j : Fin n) : Moment t u m (i.val+j.val+1) (M i j) := by
    simp only [M, Matrix.of_apply, f, coeff_mk]
    exact product_moment (Allowed.pos hm) ht ha hc hρ h _ (by omega)
  obtain ⟨_, he, hy⟩ := det_factor hu hm M hM
  exact exact_valuation he hy

end
end HanC1

#print axioms HanC1.product_converges
#print axioms HanC1.f_spec
#print axioms HanC1.conj_C1
