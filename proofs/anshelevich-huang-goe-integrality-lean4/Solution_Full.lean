import Mathlib

/-!
# Integrality of the GOE Eulerian numbers

Michael Anshelevich and Yi-Chieh Huang, *Gaussian Ensembles, Jack Extreme
Characters, and Jack Positivity*, arXiv:2612.40890v1, Open Problem 1.

At the identity permutation, the defining Jack extreme character equation
is a scalar expansion of 1. Evaluating it at q = -1/(2m) gives an integer
triangular system with diagonal 1, via half the super Catalan numbers.
-/

namespace GOE

open Finset
open scoped Nat

/-- The GOE specialization of the two-term recurrence. The conditional
in the first term implements the convention for the index −1. -/
def p : ℕ → ℕ → ℚ
  | 0, _ => 0
  | 1, j => if j = 0 then 1 else 0
  | n + 2, j =>
    if j < n + 2 then
      (if j = 0 then 0 else
        (↑(2 * (n + 2 - j)) : ℚ) / ↑(2 * (n + 2) - j) * p (n + 1) (j - 1)) +
      (↑(j + 1) : ℚ) / ↑(2 * (n + 2) - 1 - j) * p (n + 1) j
    else 0

/-- The GOE variant of the Gaussian Eulerian numbers. -/
def a (n j : ℕ) : ℚ :=
  (↑((2 * n - 1)‼) : ℚ) * 2 ^ (n - 1 - j) * p n j

theorem p_out {n j : ℕ} (h : n ≤ j) : p n j = 0 := by
  match n with
  | 0 => rfl
  | 1 => simp [p, show j ≠ 0 by omega]
  | n + 2 => simp [p, Nat.not_lt_of_ge h]

theorem p_pos {n j : ℕ} (hj : j < n) : 0 < p n j := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      have : j = 0 := by omega
      simp [this, p]
    | succ n =>
      rw [p, if_pos hj]
      by_cases h : j = 0
      · subst j
        rw [if_pos rfl, zero_add]
        have hd : 0 < 2 * (n + 2) - 1 - 0 := by omega
        have hp := ih (show 0 < n + 1 by omega)
        positivity
      · rw [if_neg h]
        have hn : 0 < n + 2 - j := by omega
        have hd : 0 < 2 * (n + 2) - j := by omega
        have hp := ih (show j - 1 < n + 1 by omega)
        have hq : 0 ≤ p (n + 1) j := by
          by_cases h' : j < n + 1
          · exact (ih h').le
          · rw [p_out (by omega)]
        exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)

/-- The basis from the definition of Jack extreme characters at α = 2. -/
def basis (n j : ℕ) (q : ℚ) : ℚ :=
  (∏ i ∈ range (n - 1 - j), (1 + 2 * ((i : ℚ) + 1) * q)) *
  (∏ i ∈ range j, (1 - ((i : ℚ) + 1) * q))

/-- The defining equation at the identity, where the normalized character
is 1 and the permutation length is 0. -/
def IsJackRow (n : ℕ) (c : ℕ → ℚ) : Prop :=
  ∀ q : ℚ, ∑ j ∈ range n, c j * basis n j q = 1

private def up (n j : ℕ) : ℚ :=
  (↑(2 * (n - j)) : ℚ) / ↑(2 * n + 1 - j)

private def stay (n j : ℕ) : ℚ :=
  (↑(j + 1) : ℚ) / ↑(2 * n + 1 - j)

private theorem split_p {n j : ℕ} (hn : 0 < n) (hj : j < n + 1) :
    p (n + 1) j =
      (if j = 0 then 0 else up n (j - 1) * p n (j - 1)) + stay n j * p n j := by
  obtain _ | n := n
  · omega
  rw [p, if_pos hj]
  unfold up stay
  rw [show 2 * (n + 2) - 1 - j = 2 * (n + 1) + 1 - j by omega]
  by_cases h : j = 0
  · simp [h]
  rw [show n + 2 - j = n + 1 - (j - 1) by omega,
      show 2 * (n + 2) - j = 2 * (n + 1) + 1 - (j - 1) by omega]

private theorem basis_step {n j : ℕ} (hj : j < n) (q : ℚ) :
    up n j * basis (n + 1) (j + 1) q + stay n j * basis (n + 1) j q =
      basis n j q := by
  unfold basis up stay
  rw [show n + 1 - 1 - (j + 1) = n - 1 - j by omega,
      show n + 1 - 1 - j = n - 1 - j + 1 by omega,
      prod_range_succ, prod_range_succ]
  have hd : (↑(2 * n + 1 - j) : ℚ) ≠ 0 := by
    exact_mod_cast (show 2 * n + 1 - j ≠ 0 by omega)
  generalize (∏ i ∈ range (n - 1 - j), (1 + 2 * ((i : ℚ) + 1) * q)) = A
  generalize (∏ i ∈ range j, (1 - ((i : ℚ) + 1) * q)) = B
  field_simp
  rw [Nat.cast_mul, Nat.cast_sub (show j ≤ n - 1 by omega), Nat.cast_sub (show 1 ≤ n by omega),
      Nat.cast_sub (show j ≤ n by omega), Nat.cast_sub (show j ≤ 2 * n + 1 by omega)]
  push_cast
  ring

/-- The recurrence gives exactly the identity-character expansion. -/
theorem jack_row {n : ℕ} (hn : 0 < n) : IsJackRow n (p n) := by
  induction n, hn using Nat.le_induction with
  | base => intro q; simp [p, basis]
  | succ n hn ih =>
    intro q
    calc
      _ = ∑ j ∈ range (n + 1),
          ((if j = 0 then 0 else up n (j - 1) * p n (j - 1)) * basis (n + 1) j q +
           stay n j * p n j * basis (n + 1) j q) := by
            refine sum_congr rfl fun j hj => ?_
            rw [split_p hn (mem_range.mp hj), add_mul]
      _ = ∑ j ∈ range n, p n j * basis n j q := by
            rw [sum_add_distrib, sum_range_succ', sum_range_succ (fun j =>
              stay n j * p n j * basis (n + 1) j q)]
            simp only [↓reduceIte, zero_mul, add_zero, Nat.add_one_ne_zero,
              Nat.add_sub_cancel, p_out (le_refl n), mul_zero]
            rw [← sum_add_distrib]
            refine sum_congr rfl fun j hj => ?_
            rw [← basis_step (mem_range.mp hj) q]
            ring
      _ = 1 := ih q

/-- Half the super Catalan number (2n)!(2m)!/(2 n! m! (n+m)!). -/
def halfSuper (n m : ℕ) : ℚ :=
  (↑((2 * n - 1)‼) : ℚ) * 2 ^ (n - 1) * ↑((2 * m)!) /
    (↑(m !) * ↑((n + m)!))

private theorem halfSuper_zero (n : ℕ) :
    halfSuper (n + 1) 0 = ↑((2 * n + 1).choose (n + 1)) := by
  have h := Nat.add_choose_mul_factorial_mul_factorial n (n + 1)
  rw [show n + (n + 1) = 2 * n + 1 by omega, Nat.factorial_eq_mul_doubleFactorial (2 * n),
    Nat.doubleFactorial_two_mul] at h
  have h' : (↑((2 * n + 1).choose (n + 1)) : ℚ) * ↑(n !) * ↑((n + 1)!) =
      ↑((2 * n + 1)‼) * (2 ^ n * ↑(n !)) := by exact_mod_cast h
  unfold halfSuper
  rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega]
  simp only [Nat.add_sub_cancel, mul_zero, Nat.factorial_zero, Nat.cast_one, mul_one,
    one_mul, add_zero]
  apply (div_eq_iff (by positivity)).mpr
  apply mul_right_cancel₀ (show (↑(n !) : ℚ) ≠ 0 by positivity)
  linear_combination -h'

private theorem halfSuper_step {n : ℕ} (hn : 0 < n) (m : ℕ) :
    halfSuper n (m + 1) = 4 * halfSuper n m - halfSuper (n + 1) m := by
  unfold halfSuper
  rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega, Nat.doubleFactorial_add_one,
    show 2 * (m + 1) = 2 * m + 1 + 1 by omega,
    Nat.factorial_succ (2 * m + 1), Nat.factorial_succ (2 * m),
    Nat.factorial_succ m, show n + (m + 1) = n + m + 1 by omega,
    show n + 1 + m = n + m + 1 by omega, Nat.factorial_succ (n + m),
    Nat.add_sub_cancel, show (2 : ℚ) ^ n = 2 ^ (n - 1) * 2 by
      rw [← pow_succ, Nat.sub_add_cancel hn]]
  push_cast
  field_simp
  ring

private def integers : Subring ℚ := (Int.castRingHom ℚ).range

private theorem halfSuper_int {n : ℕ} (hn : 0 < n) (m : ℕ) : halfSuper n m ∈ integers := by
  induction m generalizing n with
  | zero =>
    obtain _ | n := n
    · omega
    rw [halfSuper_zero]
    exact natCast_mem integers _
  | succ m ih =>
    rw [halfSuper_step hn]
    exact integers.sub_mem (integers.mul_mem (ofNat_mem integers 4) (ih hn))
      (ih (Nat.succ_pos n))

/-- At the evaluation point, the first product becomes a falling factorial. -/
private theorem special_basis (n j s : ℕ) (hj : j < n) :
    (2 * (↑(s + 1) : ℚ)) ^ (n - 1) * basis n j (-1 / (2 * ↑(s + 1))) =
      2 ^ (n - 1 - j) * ↑(s.descFactorial (n - 1 - j)) *
        ↑((2 * (s + 1) + 1).ascFactorial j) := by
  let x : ℚ := 2 * ↑(s + 1)
  have hx : x ≠ 0 := by unfold x; positivity
  have h₁ :
      x ^ (n - 1 - j) * (∏ i ∈ range (n - 1 - j), (1 + 2 * ((i : ℚ) + 1) * (-1 / x))) =
      2 ^ (n - 1 - j) * ↑(s.descFactorial (n - 1 - j)) := by
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    by_cases hr : n - 1 - j ≤ s
    · have hc (z : ℚ) : z ^ (n - 1 - j) = ∏ _i ∈ range (n - 1 - j), z := by simp
      rw [hc x, hc 2, ← prod_mul_distrib, ← prod_mul_distrib]
      refine prod_congr rfl fun i hi => ?_
      have hi' := mem_range.mp hi
      rw [Nat.cast_sub (by omega : i ≤ s)]
      field_simp
      unfold x
      push_cast
      ring
    · have hs : s ∈ range (n - 1 - j) := mem_range.mpr (by omega)
      rw [prod_eq_zero hs (by
            field_simp
            unfold x
            push_cast
            ring), prod_eq_zero hs (by simp), mul_zero, mul_zero]
  have h₂ : x ^ j * (∏ i ∈ range j, (1 - ((i : ℚ) + 1) * (-1 / x))) =
      ↑((2 * (s + 1) + 1).ascFactorial j) := by
    rw [Nat.ascFactorial_eq_prod_range, Nat.cast_prod,
      show x ^ j = ∏ _i ∈ range j, x by simp, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    field_simp
    unfold x
    push_cast
    ring
  unfold basis
  rw [show (2 * (↑(s + 1) : ℚ)) ^ (n - 1) = x ^ (n - 1 - j) * x ^ j by
    rw [← pow_add, Nat.sub_add_cancel (by omega : j ≤ n - 1)]]
  rw [mul_mul_mul_comm, h₁, h₂]

private theorem factorial_identity (n j s : ℕ) (hj : j < n) :
    (2 * (s + 1))! * s.descFactorial (n - 1 - j) *
        (2 * (s + 1) + 1).ascFactorial j =
      (2 * (s + 1) + j).choose (n + (s + 1)) * (n + (s + 1))! * s ! := by
  by_cases hr : n - 1 - j ≤ s
  · have hk : n + (s + 1) ≤ 2 * (s + 1) + j := by omega
    have h := Nat.choose_mul_factorial_mul_factorial hk
    rw [show 2 * (s + 1) + j - (n + (s + 1)) = s - (n - 1 - j) by omega] at h
    calc
      _ = ((2 * (s + 1))! * (2 * (s + 1) + 1).ascFactorial j) *
          s.descFactorial (n - 1 - j) := by ac_rfl
      _ = _ := by
        rw [Nat.factorial_mul_ascFactorial, ← h, mul_assoc, Nat.factorial_mul_descFactorial hr]
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega),
      Nat.choose_eq_zero_of_lt (by omega : 2 * (s + 1) + j < n + (s + 1))]
    simp

private theorem special_term (n j s : ℕ) (hj : j < n) (c : ℚ) :
    (halfSuper n (s + 1) * (↑(s + 1) : ℚ) ^ n) *
      (c * basis n j (-1 / (2 * ↑(s + 1)))) =
    (↑((2 * n - 1)‼) : ℚ) * 2 ^ (n - 1 - j) * c *
      ↑((2 * (s + 1) + j).choose (n + (s + 1))) := by
  have hfac : (↑((2 * (s + 1))!) : ℚ) * ↑(s.descFactorial (n - 1 - j)) *
        ↑((2 * (s + 1) + 1).ascFactorial j) =
      ↑((2 * (s + 1) + j).choose (n + (s + 1))) * ↑((n + (s + 1))!) * ↑(s !) := by
    exact_mod_cast factorial_identity n j s hj
  have hp : (↑(s + 1) : ℚ) ^ n = ↑(s + 1) ^ (n - 1) * ↑(s + 1) := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
  unfold halfSuper
  rw [Nat.factorial_succ s, Nat.cast_mul, hp]
  have hs := special_basis n j s hj
  rw [mul_pow] at hs
  generalize basis n j (-1 / (2 * ↑(s + 1))) = b at hs ⊢
  field_simp
  linear_combination
    (↑((2 * (s + 1))!) * c) * hs + (2 ^ (n - 1 - j) * c) * hfac

/-- The binomial transform. For s < n the diagonal term j = n − 1 − s
has coefficient one, and every term with smaller j vanishes. -/
theorem triangular {n : ℕ} {c : ℕ → ℚ} (hc : IsJackRow n c) (s : ℕ) :
    ∑ j ∈ range n, (↑((2 * n - 1)‼) : ℚ) * 2 ^ (n - 1 - j) * c j *
      ↑((2 * (s + 1) + j).choose (n + (s + 1))) =
    halfSuper n (s + 1) * (↑(s + 1) : ℚ) ^ n := by
  let q : ℚ := -1 / (2 * ↑(s + 1))
  calc
    _ = ∑ j ∈ range n, (halfSuper n (s + 1) * (↑(s + 1) : ℚ) ^ n) *
            (c j * basis n j q) := by
          exact sum_congr rfl fun j hj => (special_term n j s (mem_range.mp hj) (c j)).symm
    _ = _ := by rw [← mul_sum, hc q, mul_one]

private theorem back_substitution (n : ℕ) (v : ℕ → ℚ) (K : ℕ → ℕ → ℚ)
    (hK : ∀ m i, K m i ∈ integers)
    (hoff : ∀ m i, m + i < n → K m i = 0)
    (hdiag : ∀ m i, m + i = n → K m i = 1)
    (ht : ∀ m, 0 < m → ∑ i ∈ range n, v i * K m i ∈ integers)
    (j : ℕ) (hj : j < n) : v j ∈ integers := by
  generalize hs : n - 1 - j = s
  induction s using Nat.strong_induction_on generalizing j with
  | h s ih =>
    let f (i : ℕ) := v i * K (s + 1) i
    have hsum : ∑ i ∈ range n, f i ∈ integers := ht (s + 1) (by omega)
    have hrest : ∑ i ∈ (range n).erase j, f i ∈ integers := by
      refine integers.sum_mem fun i hi => ?_
      obtain ⟨hne, hi⟩ := mem_erase.mp hi
      have hi' := mem_range.mp hi
      unfold f
      rcases lt_or_gt_of_ne hne with hl | hg
      · rw [hoff _ _ (by omega), mul_zero]
        exact integers.zero_mem
      · exact integers.mul_mem (ih (n - 1 - i) (by omega) i hi' rfl) (hK _ _)
    rw [← add_sum_erase _ f (mem_range.mpr hj)] at hsum
    have hj' := integers.sub_mem hsum hrest
    rw [add_sub_cancel_right] at hj'
    unfold f at hj'
    rwa [hdiag _ _ (by omega), mul_one] at hj'

private theorem row_integral {n : ℕ} {c : ℕ → ℚ} (hc : IsJackRow n c)
    (j : ℕ) (hj : j < n) :
    (↑((2 * n - 1)‼) : ℚ) * 2 ^ (n - 1 - j) * c j ∈ integers := by
  refine back_substitution n (fun i => (↑((2 * n - 1)‼) : ℚ) * 2 ^ (n - 1 - i) * c i)
    (fun m i => ↑((2 * m + i).choose (n + m))) (fun _ _ => natCast_mem integers _)
    ?_ ?_ ?_ j hj
  · intro m i h
    rw [Nat.choose_eq_zero_of_lt (show 2 * m + i < n + m by omega), Nat.cast_zero]
  · intro m i h
    rw [show 2 * m + i = n + m by omega, Nat.choose_self, Nat.cast_one]
  · rintro (_ | m) hm
    · omega
    rw [triangular hc m]
    exact integers.mul_mem (halfSuper_int (by omega) _) (integers.pow_mem (natCast_mem integers _) _)

/-- Every row satisfying the original scalar Jack expansion has integral
GOE-scaled entries. -/
theorem jack_integrality {n : ℕ} {c : ℕ → ℚ} (hc : IsJackRow n c)
    {j : ℕ} (hj : j < n) :
    ∃ z : ℤ, (↑((2 * n - 1)‼) : ℚ) * 2 ^ (n - 1 - j) * c j = z := by
  obtain ⟨z, hz⟩ := row_integral hc j hj
  exact ⟨z, hz.symm⟩

/-- Open Problem 1, integrality and strict positivity at every valid index. -/
theorem goe_integrality (n j : ℕ) (hn : 1 ≤ n) (hj : j < n) :
    ∃ k : ℕ, 0 < k ∧ a n j = (k : ℚ) := by
  obtain ⟨z, hz⟩ := jack_integrality (jack_row hn) hj
  change a n j = ↑z at hz
  have h : 0 < a n j := by
    unfold a
    have hp := p_pos hj
    positivity
  rw [hz] at h
  have hz' : 0 < z := by exact_mod_cast h
  exact ⟨z.toNat, by omega, by rw [hz, ← Int.cast_natCast, Int.toNat_of_nonneg hz'.le]⟩

/-! ## Integral multiplicities for the insertion model -/

/-- Total number of admissible color choices over a descent class,
before inserting the new largest letter. -/
def colored (n j : ℕ) : ℚ :=
  (↑(2 * (2 * n + 1)) : ℚ) / ↑(2 * n + 1 - j) * a n j

private def ballot (n m j : ℕ) : ℚ :=
  (↑((2 * m + j).choose (n + m)) : ℚ) - ↑((2 * m + j).choose (n + m + 1))

private theorem ballot_mul (n m j : ℕ) (hj : j < n) :
    ballot n m j * ↑(n + m + 1) =
      ↑(2 * n + 1 - j) * (↑((2 * m + j).choose (n + m)) : ℚ) := by
  have h := Nat.add_one_mul_choose_eq (2 * m + j) (n + m)
  rw [Nat.choose_succ_succ'] at h
  have hh : (↑(2 * m + j + 1) : ℚ) * ↑((2 * m + j).choose (n + m)) =
      (↑((2 * m + j).choose (n + m)) + ↑((2 * m + j).choose (n + m + 1))) *
      ↑(n + m + 1) := by exact_mod_cast h
  unfold ballot
  rw [Nat.cast_sub (by omega : j ≤ 2 * n + 1)]
  push_cast at hh ⊢
  linear_combination hh

private theorem halfSuper_succ {n : ℕ} (hn : 0 < n) (m : ℕ) :
    halfSuper (n + 1) m =
      (↑(2 * (2 * n + 1)) : ℚ) / ↑(n + m + 1) * halfSuper n m := by
  unfold halfSuper
  rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega, Nat.doubleFactorial_add_one,
    show n + 1 + m = n + m + 1 by omega, Nat.factorial_succ (n + m),
    Nat.add_sub_cancel, show (2 : ℚ) ^ n = 2 ^ (n - 1) * 2 by
      rw [← pow_succ, Nat.sub_add_cancel hn]]
  push_cast
  field_simp

private theorem colored_transform {n : ℕ} (hn : 0 < n) (m : ℕ) (hm : 0 < m) :
    ∑ j ∈ range n, colored n j * ballot n m j = halfSuper (n + 1) m * (m : ℚ) ^ n := by
  have ht : ∑ j ∈ range n, a n j * (↑((2 * m + j).choose (n + m)) : ℚ) =
      halfSuper n m * (m : ℚ) ^ n := by
    obtain _ | s := m
    · omega
    exact triangular (jack_row hn) s
  rw [halfSuper_succ hn, mul_assoc, ← ht, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have h := mem_range.mp hj
  have hd : (↑(2 * n + 1 - j) : ℚ) ≠ 0 := by
    exact_mod_cast (show 2 * n + 1 - j ≠ 0 by omega)
  have hb := (eq_div_iff (show (↑(n + m + 1) : ℚ) ≠ 0 by positivity)).mpr (ballot_mul n m j h)
  rw [colored, hb]
  field_simp

/-- The rational weight on an entire descent class is always integral. -/
theorem colored_integrality (n j : ℕ) (hj : j < n) :
    ∃ k : ℕ, 0 < k ∧ colored n j = k := by
  have h : colored n j ∈ integers := by
    refine back_substitution n (colored n) (ballot n) ?_ ?_ ?_ ?_ j hj
    · exact fun _ _ => integers.sub_mem (natCast_mem integers _) (natCast_mem integers _)
    · intro m i hmi
      unfold ballot
      rw [Nat.choose_eq_zero_of_lt (show 2 * m + i < n + m by omega),
        Nat.choose_eq_zero_of_lt (show 2 * m + i < n + m + 1 by omega)]
      simp
    · intro m i hmi
      unfold ballot
      rw [show 2 * m + i = n + m by omega, Nat.choose_self, Nat.choose_succ_self]
      simp
    · intro m hm
      rw [colored_transform (by omega) m hm]
      exact integers.mul_mem (halfSuper_int (by omega) _) (integers.pow_mem (natCast_mem integers _) _)
  obtain ⟨z, hz⟩ := h
  change (z : ℚ) = colored n j at hz
  have hp : 0 < (z : ℚ) := by
    rw [hz]
    unfold colored a
    have hd : 0 < 2 * n + 1 - j := by omega
    have hpos := p_pos hj
    positivity
  have hz' : 0 < z := by exact_mod_cast hp
  exact ⟨z.toNat, by omega, by rw [← hz, ← Int.cast_natCast, Int.toNat_of_nonneg hz'.le]⟩

/-- Inserting the new largest letter either increases the descent count
by one or preserves it. The two coefficients count the eligible gaps. -/
theorem insertion_step {n j : ℕ} (hn : 0 < n) (hj : j < n + 1) :
    a (n + 1) j =
      (if j = 0 then 0 else (↑(n + 1 - j) : ℚ) * colored n (j - 1)) +
      (↑(j + 1) : ℚ) * colored n j := by
  unfold colored a
  rw [split_p hn hj, show 2 * (n + 1) - 1 = 2 * n + 1 by omega,
    Nat.doubleFactorial_add_one, Nat.cast_mul, Nat.add_sub_cancel, mul_add]
  congr 1
  · by_cases h : j = 0
    · simp [h]
    rw [if_neg h, if_neg h, show n - 1 - (j - 1) = n - j by omega]
    unfold up
    rw [show n - (j - 1) = n + 1 - j by omega]
    push_cast
    ring
  · by_cases h : j < n
    · unfold stay
      rw [show (2 : ℚ) ^ (n - j) = 2 ^ (n - 1 - j) * 2 by
        rw [← pow_succ, show n - 1 - j + 1 = n - j by omega]]
      push_cast
      ring
    · rw [p_out (by omega : n ≤ j)]
      simp

/-! ## Identification with the normalized Jack extreme characters -/

/-- Complex form of the basis in the defining character identity. -/
noncomputable def complexBasis (n j : ℕ) (q : ℂ) : ℂ :=
  (∏ i ∈ range (n - 1 - j), (1 + 2 * ((i : ℂ) + 1) * q)) *
  (∏ i ∈ range j, (1 - ((i : ℂ) + 1) * q))

private theorem complexBasis_rat (n j : ℕ) (q : ℚ) :
    complexBasis n j q = ↑(basis n j q) := by
  simp [complexBasis, basis]

private theorem basis_diag (n j : ℕ) :
    0 < basis n j (1 / ((j : ℚ) + 1)) := by
  unfold basis
  refine mul_pos (prod_pos fun _ _ => by positivity) (prod_pos fun i hi => ?_)
  have h : (i : ℚ) < j := by exact_mod_cast mem_range.mp hi
  rw [sub_pos, ← mul_div_assoc, mul_one, div_lt_iff₀ (by positivity)]
  linarith

private theorem basis_off {j k : ℕ} (hjk : j < k) (n : ℕ) :
    basis n k (1 / ((j : ℚ) + 1)) = 0 := by
  unfold basis
  rw [prod_eq_zero (mem_range.mpr hjk) (by field_simp; ring), mul_zero]

/-- The scalar expansion determines the probabilities even among complex rows. -/
theorem jack_row_unique {n : ℕ} {u : ℕ → ℂ} (hu : ∀ q : ℂ,
    ∑ j ∈ range n, u j * complexBasis n j q = 1) {j : ℕ} (hj : j < n) :
    u j = ↑(p n j) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    let q : ℚ := 1 / ((j : ℚ) + 1)
    have hq := hu q
    simp only [complexBasis_rat] at hq
    have hp : ∑ i ∈ range n, (↑(p n i) : ℂ) * ↑(basis n i q) = 1 := by
      exact_mod_cast jack_row (show 0 < n by omega) q
    have hs : ∑ i ∈ range n, (u i - ↑(p n i)) * ↑(basis n i q) = 0 := by
      simp only [sub_mul, sum_sub_distrib, hq, hp, sub_self]
    rw [sum_eq_single_of_mem j (mem_range.mpr hj) (by
      intro k hk hne
      rcases lt_or_gt_of_ne hne with h | h
      · rw [ih k h (mem_range.mp hk), sub_self, zero_mul]
      · rw [show basis n k q = 0 from basis_off h n, Rat.cast_zero, mul_zero])] at hs
    have hd : (↑(basis n j q) : ℂ) ≠ 0 := by
      exact_mod_cast (show basis n j q ≠ 0 from (basis_diag n j).ne')
    exact sub_eq_zero.mp ((mul_eq_zero.mp hs).resolve_right hd)

/-- Permutation length in the paper. Mathlib records the nontrivial cycles,
so the fixed points cancel in n minus the number of cycles. -/
def permLength {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  σ.cycleType.sum - σ.cycleType.card

/-- Definition of the normalized Jack extreme characters specialized to α = 2. -/
def JackExtreme (n : ℕ) (u : ℕ → ℂ) (τ : ℕ → Equiv.Perm (Fin n) → ℂ) : Prop :=
  (∀ j < n, τ j 1 = 1) ∧
    ∀ (q : ℂ) (σ : Equiv.Perm (Fin n)), q ^ permLength σ =
      ∑ j ∈ range n, u j * complexBasis n j q * τ j σ

/-- The full character definition implies the recurrence-defined row. -/
theorem JackExtreme.probabilities {n : ℕ} {u : ℕ → ℂ}
    {τ : ℕ → Equiv.Perm (Fin n) → ℂ} (h : JackExtreme n u τ) {j : ℕ} (hj : j < n) :
    u j = ↑(p n j) := by
  refine jack_row_unique (fun q => ?_) hj
  calc
    _ = ∑ i ∈ range n, u i * complexBasis n i q * τ i 1 := by
        exact sum_congr rfl fun i hi => by rw [h.1 i (mem_range.mp hi), mul_one]
    _ = q ^ permLength (1 : Equiv.Perm (Fin n)) := (h.2 q 1).symm
    _ = 1 := by simp [permLength]

/-- Raising the row by one allows multiplication by any linear polynomial. -/
private theorem raise_row {n e : ℕ} {u : ℕ → ℂ} (hu : ∀ q : ℂ,
    ∑ j ∈ range n, u j * complexBasis n j q = q ^ e) (c d : ℂ) :
    ∃ v : ℕ → ℂ, ∀ q : ℂ, ∑ j ∈ range (n + 1), v j * complexBasis (n + 1) j q =
      q ^ e * (c + d * q) := by
  let L (j : ℕ) : ℂ := if j < n then
    u j * (((j : ℂ) + 1) * c + d) / (2 * (↑(n - j) : ℂ) + (j + 1)) else 0
  let R (j : ℕ) : ℂ :=
    u j * (2 * (↑(n - j) : ℂ) * c - d) / (2 * (↑(n - j) : ℂ) + (j + 1))
  refine ⟨fun j => (if j = 0 then 0 else R (j - 1)) + L j, fun q => ?_⟩
  simp only [add_mul, sum_add_distrib]
  rw [sum_range_succ', sum_range_succ (fun j => L j * complexBasis (n + 1) j q)]
  have hn : L n = 0 := by simp [L]
  simp only [↓reduceIte, zero_mul, add_zero, Nat.add_one_ne_zero, Nat.add_sub_cancel, hn]
  rw [← sum_add_distrib, ← hu q, sum_mul]
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.mp hj
  unfold complexBasis L R
  rw [if_pos hj', show n + 1 - 1 - (j + 1) = n - 1 - j by omega,
    show n + 1 - 1 - j = n - 1 - j + 1 by omega, prod_range_succ, prod_range_succ]
  generalize (∏ i ∈ range (n - 1 - j), (1 + 2 * ((i : ℂ) + 1) * q)) = A
  generalize (∏ i ∈ range j, (1 - ((i : ℂ) + 1) * q)) = B
  have hd : (2 * (↑(n - j) : ℂ) + (j + 1)) ≠ 0 := by
    exact_mod_cast (show 2 * (n - j) + (j + 1) ≠ 0 by omega)
  field_simp
  rw [Nat.cast_sub (show j ≤ n - 1 by omega), Nat.cast_sub (show 1 ≤ n by omega),
      Nat.cast_sub (show j ≤ n by omega)]
  push_cast
  ring

private theorem monomial_expansion {n e : ℕ} (he : e < n) :
    ∃ u : ℕ → ℂ, ∀ q : ℂ, ∑ j ∈ range n, u j * complexBasis n j q = q ^ e := by
  induction n generalizing e with
  | zero => omega
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      have : e = 0 := by omega
      exact ⟨fun _ => 1, fun q => by simp [this, complexBasis]⟩
    cases e with
    | zero =>
      obtain ⟨u, hu⟩ := ih (show 0 < n by omega)
      simpa using raise_row hu 1 0
    | succ e =>
      obtain ⟨u, hu⟩ := ih (show e < n by omega)
      simpa [pow_succ] using raise_row hu 0 1

/-- The recurrence-defined row admits the entire normalized character expansion. -/
theorem jack_extreme_exists {n : ℕ} (hn : 1 ≤ n) :
    ∃ τ, JackExtreme n (fun j => ↑(p n j)) τ := by
  have hlength (σ : Equiv.Perm (Fin n)) : permLength σ < n := by
    by_cases h : σ = 1
    · simpa [h, permLength] using (show 0 < n from hn)
    have hc := Equiv.Perm.card_cycleType_pos.mpr h
    have hs := Equiv.Perm.sum_cycleType_le σ
    rw [Fintype.card_fin] at hs
    unfold permLength
    omega
  choose w hw using fun σ => monomial_expansion (hlength σ)
  have hne (j : ℕ) (hj : j < n) : (↑(p n j) : ℂ) ≠ 0 := by
    exact_mod_cast (p_pos hj).ne'
  refine ⟨fun j σ => w σ j / ↑(p n j), ?_, ?_⟩
  · intro j hj
    have h1 := hw 1
    simp only [permLength, Equiv.Perm.cycleType_one, Multiset.sum_zero, Multiset.card_zero,
      Nat.sub_zero, pow_zero] at h1
    change w 1 j / ↑(p n j) = 1
    rw [jack_row_unique h1 hj, div_self (hne j hj)]
  · intro q σ
    rw [← hw σ q]
    refine sum_congr rfl fun j hj => ?_
    have h := hne j (mem_range.mp hj)
    field_simp

/-- Integrality directly for any normalized Jack extreme characters as defined
in the paper. The probability row need not be assumed rational. -/
theorem JackExtreme.goe_integrality {n : ℕ} {u : ℕ → ℂ}
    {τ : ℕ → Equiv.Perm (Fin n) → ℂ} (h : JackExtreme n u τ) {j : ℕ} (hj : j < n) :
    ∃ k : ℕ, 0 < k ∧ (↑((2 * n - 1)‼) : ℂ) * 2 ^ (n - 1 - j) * u j = k := by
  obtain ⟨k, hk, hak⟩ := GOE.goe_integrality n j (by omega) hj
  refine ⟨k, hk, ?_⟩
  rw [h.probabilities hj]
  unfold a at hak
  exact_mod_cast hak

#print axioms jack_row
#print axioms triangular
#print axioms jack_integrality
#print axioms goe_integrality
#print axioms colored_integrality
#print axioms insertion_step
#print axioms jack_row_unique
#print axioms jack_extreme_exists
#print axioms JackExtreme.probabilities
#print axioms JackExtreme.goe_integrality

end GOE
