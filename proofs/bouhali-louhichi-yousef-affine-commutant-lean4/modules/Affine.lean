import Exceptional

noncomputable section
namespace Bouhali
open Mellin

/-- Only the m-th upper diagonal can be highest above zero. This uses
all cases, including the rational certificate at m = 3. -/
theorem positive_highest {m : ℕ} (hm : 3 ≤ m) {N : ℤ} (hn : 0 < N)
    {b : ℕ → ℂ} (hb : b 0 ≠ 0) {A : Diags}
    (hr : Radial A) (he : MatrixEquation m N b A) (hc : A N 1 ≠ 0) :
    N = m := by
  lift N to ℕ using hn.le
  rcases lt_trichotomy N m with h | h | h
  · exact (no_lower_degree hm h (by omega) hr he hb hc).elim
  · exact_mod_cast h
  by_cases h1 : b 1 = 0
  · exact (no_constant_above hm h hr he hc hb h1).elim
  by_cases hexc : m = 3 ∧ N = 5
  · obtain ⟨rfl,rfl⟩ := hexc
    exact (Three.no_exception hr he hb h1 hc).elim
  exact (no_linear_above hm h hr he hc hb h1 (by omega)).elim

def IdentityOnEntries (A B : Diags) : Prop :=
  ∀ n x : ℤ, 1 ≤ x → 1 ≤ x+n → A n x = B n x

theorem entry_invariance {A B : Diags} (h : IdentityOnEntries A B) :
    matrix A = matrix B := by
  funext x y
  unfold matrix
  split
  · rename_i hs
    exact h _ _ (by omega) (by omega)
  rfl

theorem commutes_congr {A B C D : Diags} (h : IdentityOnEntries A B)
    (h' : IdentityOnEntries C D) : commutes A C ↔ commutes B D := by
  unfold commutes product
  rw [entry_invariance h,entry_invariance h']

theorem commutes_minus {m : ℕ} (hm : 3 ≤ m) {b : ℕ → ℂ}
    {A B : Diags} {N : ℤ} (hu : upper A N) (hv : upper B N)
    (hA : commutes A (phi m b)) (hB : commutes B (phi m b)) (c : ℂ) :
    commutes (minus A B c) (phi m b) := by
  have hm0 : (0:ℤ) < m := by omega
  exact (matrix_iff hm0 b (upper_minus hu hv c)).mpr
    (equation_minus ((matrix_iff hm0 b hu).mp hA) ((matrix_iff hm0 b hv).mp hB) c)

theorem upper_ident {N : ℤ} (hn : 0 ≤ N) : upper ident N := by
  intro n h _ _ _
  exact if_neg (by omega)

theorem commutes_ident {m : ℕ} (hm : 3 ≤ m) (b : ℕ → ℂ) :
    commutes ident (phi m b) :=
  (matrix_iff (by omega : (0:ℤ)<m) b (upper_ident (N := 0) le_rfl)).mpr
    (ident_eqn (by omega) b)

private theorem residual_zero {m : ℕ} (hm : 3 ≤ m) {b : ℕ → ℂ} (hb : b 0 ≠ 0)
    {A : Diags} (hr : Radial A) (hu : ∃ N, upper A N) (hc : commutes A (phi m b))
    (hz : A 0 1 = 0) (hmz : A m 1 = 0) :
    ∀ n x : ℤ, 1 ≤ x → 1 ≤ x+n → A n x = 0 := by
  let hit := fun n : ℤ => ∃ x : ℤ, 1 ≤ x ∧ 1 ≤ x+n ∧ A n x ≠ 0
  intro n x hx hx' 
  by_contra hne
  obtain ⟨J,hJ⟩ := hu
  have hbd : ∃ z, ∀ i, hit i → i ≤ z := by
    refine ⟨J,?_⟩
    rintro i ⟨k,hk,hki,hik⟩
    by_contra! h
    exact hik (hJ i h k hk hki)
  obtain ⟨N,⟨k,hk,hkN,hkn⟩,hmax⟩ := Int.exists_greatest_of_bdd hbd
    (show ∃ i, hit i from ⟨n,x,hx,hx',hne⟩)
  have hupper : upper A N := by
    intro i hi y hy hyi
    by_contra h
    exact hi.not_ge (hmax i ⟨y,hy,hyi,h⟩)
  have hm0 : (0:ℤ) < m := by omega
  have he := (matrix_iff hm0 b hupper).mp hc
  by_cases hN : N < 0
  · have hval := unforced hm0 hr he (n := N) (by omega)
      (a := -N) (by omega) (by omega) k (by omega)
    exact hkn (hval.trans (hr.boundary (by omega) (by omega)))
  have hval := unforced hm0 hr he (n := N) (by omega) (a := 1)
    le_rfl (by omega) k hk
  have hc' : A N 1 ≠ 0 := fun h => hkn (hval.trans h)
  have hn0 : 0 < N := by
    by_contra! h
    exact hc' (by rw [show N = 0 by omega]; exact hz)
  exact hc' (by rw [positive_highest hm hn0 hb hr he hc']; exact hmz)

def affine (m : ℕ) (b : ℕ → ℂ) (α β : ℂ) (n x : ℤ) : ℂ :=
  α * phi m b n x + β * ident n x

theorem affine_commutes {m : ℕ} (hm : 3 ≤ m) (b : ℕ → ℂ) (α β : ℂ) :
    commutes (affine m b α β) (phi m b) := by
  have hp := upper_phi (by omega : (0:ℤ)<m) (by omega : (m:ℤ) ≤ m) b
  have hi := upper_ident (by omega : (0:ℤ) ≤ m)
  have hc : commutes (phi m b) (phi m b) := fun _ _ _ _ => rfl
  have ha := commutes_minus hm hp hp hc hc (1-α)
  have hh := commutes_minus hm (upper_minus hp hp (1-α)) hi ha
    (commutes_ident hm b) (-β)
  have he : minus (minus (phi m b) (phi m b) (1-α)) ident (-β) = affine m b α β := by
    funext n x
    unfold minus affine
    ring
  rwa [he] at hh

/-- Entrywise affine commutant theorem for every integrable radial
moment representation. The sequence b need not be finitely supported. -/
theorem matrix_affine {m : ℕ} (hm : 3 ≤ m) {b : ℕ → ℂ} (hb : b 0 ≠ 0)
    {A : Diags} (hr : Radial A) (hu : ∃ N, upper A N) :
    commutes A (phi m b) ↔ ∃ α β, IdentityOnEntries A (affine m b α β) := by
  constructor
  · intro hc
    obtain ⟨J,hJ⟩ := hu
    let N := max J (m:ℤ)
    have ha : upper A N := fun i hi => hJ i ((le_max_left _ _).trans_lt hi)
    have hm0 : (0:ℤ)<m := by omega
    have hp := upper_phi hm0 (le_max_right J m) b
    have hφ : commutes (phi m b) (phi m b) := fun _ _ _ _ => rfl
    let α := A m 1
    let B := minus A (phi m b) α
    let β := B 0 1
    let D := minus B ident β
    have hB := upper_minus ha hp α
    have hI := upper_ident (N := N) (hm0.le.trans (le_max_right _ _))
    have hD : Radial D := minus_radial (minus_radial hr (phi_radial hm0 b) α) ident_radial β
    have hdc : commutes D (phi m b) :=
      commutes_minus hm hB hI (commutes_minus hm ha hp hc hφ α) (commutes_ident hm b) β
    have hz : D 0 1 = 0 := by simp [D,minus,ident,β]
    have hzm : D m 1 = 0 := by simp [D,B,minus,ident,phi,α,show m ≠ 0 by omega]
    have hzero := residual_zero hm hb hD ⟨N, upper_minus hB hI β⟩ hdc hz hzm
    refine ⟨α,β,?_⟩
    intro n x hx hy
    have hh := hzero n x hx hy
    change A n x - α*phi m b n x - β*ident n x = 0 at hh
    unfold affine
    linear_combination hh
  · rintro ⟨α,β,he⟩
    exact (commutes_congr he (C := phi m b) (D := phi m b)
      (fun _ _ _ _ => rfl)).mpr (affine_commutes hm b α β)
