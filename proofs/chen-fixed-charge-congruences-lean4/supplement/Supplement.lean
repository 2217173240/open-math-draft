/-! Source-level supplement. Append to the pinned transport/Solution_Full.lean with assemble.py. -/
/-! Identifying the admissible charges and the least canonical residue. -/
namespace Chen43

/-- The admissible half-integers, including both endpoints when k is even. -/
def Admissible (k : ℕ) (β : ℚ) : Prop :=
  (∃ z : ℤ, β = (k : ℚ)/2 + z) ∧ 0 ≤ β ∧ β ≤ (k : ℚ)/2

/-- On the admissible set, k/2 - β is a nonnegative integer. -/
def charge (k : ℕ) (β : ℚ) : ℕ := ((k : ℚ)/2 - β).num.toNat

theorem charge_spec {k : ℕ} {β : ℚ} (h : Admissible k β) :
    2 * charge k β ≤ k ∧ β = (k : ℚ)/2 - charge k β := by
  obtain ⟨⟨z, hz⟩, h₀, h₁⟩ := h
  have hn : 0 ≤ -z := by
    exact_mod_cast (show (0:ℚ) ≤ -(z:ℚ) by linarith)
  have he : (k : ℚ)/2 - β = ((-z : ℤ) : ℚ) := by push_cast; linarith
  have hc : (charge k β : ℚ) = (k : ℚ)/2 - β := by
    unfold charge
    rw [he, Rat.num_intCast, ← Int.cast_natCast, Int.toNat_of_nonneg hn]
  constructor
  · exact_mod_cast (show (2:ℚ) * charge k β ≤ k by linarith)
  · linarith

#print axioms charge_spec

theorem charge_parametrization {k j : ℕ} (hj : 2*j ≤ k) :
    Admissible k ((k : ℚ)/2 - j) ∧ charge k ((k : ℚ)/2 - j) = j := by
  have h : Admissible k ((k : ℚ)/2 - j) := by
    have h' : (2:ℚ)*j ≤ k := by exact_mod_cast hj
    refine ⟨⟨-(j:ℤ), ?_⟩, ?_, ?_⟩
    · push_cast
      ring
    · linarith
    · linarith [Nat.cast_nonneg (α := ℚ) j]
  refine ⟨h, ?_⟩
  have he : (charge k ((k : ℚ)/2 - j) : ℚ) = j := by linarith [(charge_spec h).2]
  exact_mod_cast he

#print axioms charge_parametrization

/-- Least nonnegative representative of (3(2β)^2 - 2k^2)/(24k) modulo p. -/
noncomputable def delta (p k j : ℕ) : ℕ :=
  ((((3*(k-2*j)^2 : ℕ) : ZMod p) - ((2*k^2 : ℕ) : ZMod p)) *
    ((24*k : ℕ) : ZMod p)⁻¹).val

theorem delta_spec {p k : ℕ} (e : Eligible p k) (j : ℕ) :
    delta p k j < p ∧ Canonical p k j (delta p k j) := by
  let : NeZero p := ⟨(eligible_prime e).ne_zero⟩
  refine ⟨ZMod.val_lt _, ?_⟩
  rw [Canonical, ← ZMod.natCast_eq_natCast_iff, Nat.cast_add,
    Nat.cast_mul (24*k), delta, ZMod.natCast_zmod_val]
  rw [mul_left_comm, ZMod.coe_mul_inv_eq_one (24*k) (coprime e).symm, mul_one, sub_add_cancel]

#print axioms delta_spec

theorem canonical_eq_delta {p k j δ : ℕ} (e : Eligible p k) (hd : δ < p) :
    Canonical p k j δ ↔ δ = delta p k j := by
  obtain ⟨hδ, hc⟩ := delta_spec e j
  refine ⟨fun h => ?_, fun h => h.symm ▸ hc⟩
  have he : δ ≡ delta p k j [MOD p] := by
    apply Nat.ModEq.cancel_left_of_coprime (coprime e)
    exact Nat.ModEq.add_right_cancel' (2*k^2) (Nat.ModEq.trans h (Nat.ModEq.symm hc))
  exact (Nat.mod_eq_of_lt hd).symm.trans (Eq.trans he (Nat.mod_eq_of_lt hδ))

#print axioms canonical_eq_delta

/-- Numerator on Chen's side, which is an integer on the admissible set. -/
def betaTerm (β : ℚ) := (12 * β^2).num.toNat

theorem beta_term {k : ℕ} {β : ℚ} (hβ : Admissible k β) :
    (betaTerm β : ℚ) = 12 * β^2 ∧ betaTerm β = 3*(k-2*charge k β)^2 := by
  obtain ⟨hj, he⟩ := charge_spec hβ
  have hcast : ((k - 2*charge k β : ℕ) : ℚ) = 2*β := by
    rw [Nat.cast_sub hj]
    push_cast
    linarith
  have hnum : 12 * β^2 = ((3 * (k - 2*charge k β)^2 : ℕ) : ℚ) := by
    rw [Nat.cast_mul, Nat.cast_pow, hcast]
    norm_num
    ring
  have hval : betaTerm β = 3 * (k - 2*charge k β)^2 := by
    unfold betaTerm
    rw [hnum, Rat.num_natCast, Int.toNat_natCast]
  exact ⟨by rw [hval, ← hnum], hval⟩

#print axioms beta_term

/-- Chen's inverse-residue formula, evaluated directly at β. -/
noncomputable def sourceDelta (p k : ℕ) (β : ℚ) : ℕ :=
  (((betaTerm β : ZMod p) - ((2*k^2 : ℕ) : ZMod p)) * ((24*k : ℕ) : ZMod p)⁻¹).val

theorem sourceDelta_eq {k : ℕ} {β : ℚ} (hβ : Admissible k β) (p : ℕ) :
    sourceDelta p k β = delta p k (charge k β) := by
  unfold sourceDelta delta
  rw [(beta_term hβ).2]

#print axioms sourceDelta_eq

/-- The specified value solves the congruence and is least among all natural solutions. -/
theorem sourceDelta_spec {p k : ℕ} {β : ℚ} (e : Eligible p k) (hβ : Admissible k β) :
    sourceDelta p k β < p ∧
    24*k*sourceDelta p k β + 2*k^2 ≡ betaTerm β [MOD p] ∧
    ∀ d : ℕ, 24*k*d + 2*k^2 ≡ betaTerm β [MOD p] → sourceDelta p k β ≤ d := by
  rw [sourceDelta_eq hβ, (beta_term hβ).2]
  obtain ⟨hlt, hc⟩ := delta_spec e (charge k β)
  refine ⟨hlt, hc, ?_⟩
  intro d hd
  have he : delta p k (charge k β) ≡ d [MOD p] := by
    apply Nat.ModEq.cancel_left_of_coprime (coprime e)
    exact Nat.ModEq.add_right_cancel' (2*k^2) (Nat.ModEq.trans hc (Nat.ModEq.symm hd))
  exact (Eq.trans (Nat.mod_eq_of_lt hlt).symm he).le.trans (Nat.mod_le d p)

#print axioms sourceDelta_spec
end Chen43

/-! Chen's two-way statement, expressed with both parameter conventions. -/
namespace Chen43

/-- The complete progression at each fixed charge. -/
theorem chen_4_3 {p k j δ : ℕ} (e : Eligible p k) (hj : 2*j ≤ k) (hd : δ < p) :
    (∀ n : ℕ, p ∣ cp k j (p*n+δ)) ↔ δ = delta p k j :=
  (Transport.chen_43 e hj hd).trans (canonical_eq_delta e hd)

#print axioms chen_4_3

/-- Form with Chen's original admissible half-integer parameter. -/
theorem chen_4_3_beta {p k δ : ℕ} {β : ℚ} (e : Eligible p k) (hβ : Admissible k β)
    (hd : δ < p) :
    (∀ n : ℕ, p ∣ cp k (charge k β) (p*n+δ)) ↔ δ = delta p k (charge k β) :=
  chen_4_3 e (charge_spec hβ).1 hd

#print axioms chen_4_3_beta

/-- Every different residue has at least one nonvanishing coefficient. -/
theorem noncanonical_witness {p k j δ : ℕ} (e : Eligible p k) (hj : 2*j ≤ k)
    (hd : δ < p) (hne : δ ≠ delta p k j) : ∃ n : ℕ, ¬p ∣ cp k j (p*n+δ) :=
  not_forall.mp (mt (chen_4_3 e hj hd).mp hne)

#print axioms noncanonical_witness

/-- Uniqueness among all residues, including the existence assertion. -/
theorem unique_progression {p k j : ℕ} (e : Eligible p k) (hj : 2*j ≤ k) :
    ∃! δ : ℕ, δ < p ∧ Congruence p k j δ := by
  have hd := (delta_spec e j).1
  refine ⟨delta p k j, ⟨hd, (chen_4_3 e hj hd).mpr rfl⟩, ?_⟩
  intro δ h
  exact (chen_4_3 e hj h.1).mp h.2

#print axioms unique_progression

/-- Conjecture 4.3 with the eight classes and all quantifiers written out. -/
theorem chen_conjecture_4_3 :
    ∀ p k : ℕ,
      ((p = 5 ∧ (k % 5 = 1 ∨ k % 5 = 2)) ∨
       (p = 7 ∧ (k % 7 = 1 ∨ k % 7 = 4 ∨ k % 7 = 5)) ∨
       (p = 11 ∧ (k % 11 = 1 ∨ k % 11 = 5 ∨ k % 11 = 7))) →
    ∀ β : ℚ, ((∃ z : ℤ, β = (k : ℚ)/2 + z) ∧ 0 ≤ β ∧ β ≤ (k : ℚ)/2) →
    ∀ δ : ℕ, δ < p →
      ((∀ n : ℕ, p ∣ cp k (charge k β) (p*n+δ)) ↔ δ = sourceDelta p k β) := by
  intro p k e β hβ δ hd
  rw [sourceDelta_eq hβ]
  exact chen_4_3 e (charge_spec hβ).1 hd

#print axioms chen_conjecture_4_3

/-- The signed Laurent coefficient of the original product, after x = ζ⁻¹. -/
noncomputable def sourceCoefficient (k : ℕ) (β : ℚ) (d : ℕ) : ℤ :=
  PowerSeries.coeff d
    (((Theta.rect (PowerSeries.X : PowerSeries ℤ) (d+1) d)^k).coeff (charge k β : ℤ))

theorem sourceCoefficient_eq (k : ℕ) (β : ℚ) (d : ℕ) :
    sourceCoefficient k β d = (cp k (charge k β) d : ℤ) :=
  (Theta.product_layer k d d (charge k β) le_rfl).trans (Theta.charges_cp k (charge k β) d)

#print axioms sourceCoefficient_eq

/-- Equivalence directly for the Laurent-product coefficients. -/
theorem product_progression {p k δ : ℕ} {β : ℚ} (e : Eligible p k) (hβ : Admissible k β)
    (hd : δ < p) :
    (∀ n : ℕ, (p : ℤ) ∣ sourceCoefficient k β (p*n+δ)) ↔ δ = sourceDelta p k β := by
  simp only [sourceCoefficient_eq, Int.natCast_dvd_natCast]
  exact chen_conjecture_4_3 p k e β hβ δ hd

#print axioms product_progression

/-- The constant term may vanish modulo p in a noncanonical progression. -/
theorem constant_term_control : 5 ∣ cp 6 3 0 ∧ ¬ Congruence 5 6 3 0 := by
  refine ⟨by decide, ?_⟩
  exact mt (Transport.chen_43 (p:=5) (k:=6) (j:=3) (δ:=0)
    (by unfold Eligible; decide) (by decide) (by decide)).mp (by unfold Canonical; decide)

#print axioms constant_term_control

/-- Exchanging the two admissible charges at k=2 changes the true progression. -/
theorem fixed_charge_control : Congruence 5 2 0 3 ∧ ¬ Congruence 5 2 1 3 := by
  constructor
  · exact (Transport.chen_43 (p:=5) (k:=2) (j:=0) (δ:=3)
      (by unfold Eligible; decide) (by decide) (by decide)).mpr (by unfold Canonical; decide)
  · exact mt (Transport.chen_43 (p:=5) (k:=2) (j:=1) (δ:=3)
      (by unfold Eligible; decide) (by decide) (by decide)).mp (by unfold Canonical; decide)

#print axioms fixed_charge_control
end Chen43
