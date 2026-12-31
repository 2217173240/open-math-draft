
/- Independent source-form corollaries, appended to a private byte copy only. -/
namespace ProfileAudit
open RainbowProfiles SimpleGraph
open scoped Classical

def AtGraph {V : Type} (G : SimpleGraph V) (n m N : ℕ) : Prop :=
  ∀ R : Fin N → Finset V, (∀ i, (R i).card = n ∧ G.IsIndepSet ↑(R i)) →
    ∃ (c : Fin m ↪ Fin N) (f : Fin m ↪ V),
      (∀ i, f i ∈ R (c i)) ∧ G.IsIndepSet (Set.range f)

theorem persist {V : Type} {G : SimpleGraph V} {n m N K : ℕ}
    (le : N ≤ K) (h : AtGraph G n m N) : AtGraph G n m K := by
  intro R hr
  let e : Fin N ↪ Fin K := ⟨fun i => ⟨i.val, lt_of_lt_of_le i.isLt le⟩,
    fun _ _ eq => Fin.ext (congrArg (fun u : Fin K => u.val) eq)⟩
  obtain ⟨c,f,hf,hs⟩ := h (R ∘ e) (fun i => hr (e i))
  exact ⟨c.trans e,f,hf,hs⟩

theorem all_lengths {k n m : ℕ} (hk : 3 ≤ k) (hm : 1 ≤ m) (hmn : m ≤ n) (N : ℕ) :
    Guarantees k n m N ↔ answer k n m ≤ N := by
  have t := problem_3_1 k n m hk hm hmn
  refine ⟨fun h => t.2 h, ?_⟩
  intro le V inst G hd
  exact persist (G := G) (n := n) (m := m) le (t.1 V G hd)

def graphValues (k n m : ℕ) : Set ℕ :=
  {r | ∃ (v : ℕ) (G : SimpleGraph (Fin v)), (∀ x, (G.neighborSet x).ncard ≤ k) ∧
    IsLeast {N : ℕ | AtGraph G n m N} r}

theorem local_exists {k n m v : ℕ} (hk : 3 ≤ k) (hm : 1 ≤ m) (hmn : m ≤ n)
    (G : SimpleGraph (Fin v)) (hd : ∀ x, (G.neighborSet x).ncard ≤ k) :
    ∃ r, IsLeast {N : ℕ | AtGraph G n m N} r := by
  let S := {N : ℕ | AtGraph G n m N}
  have ne : S.Nonempty := ⟨_,(problem_3_1 k n m hk hm hmn).1 _ G hd⟩
  exact ⟨sInf S, Nat.sInf_mem ne,fun _ h => Nat.sInf_le h⟩

theorem maximum_attained {k n m : ℕ} (hk : 3 ≤ k) (hm : 1 ≤ m) (hmn : m ≤ n) :
    IsGreatest (graphValues k n m) (answer k n m) := by
  have least := problem_3_1_fin k n m hk hm hmn
  have ub : ∀ r ∈ graphValues k n m, r ≤ answer k n m := by
    rintro r ⟨v,G,hd,hr⟩
    exact hr.2 (least.1 v G hd)
  have lo : m ≤ answer k n m :=
    ((criterion hm hmn).mp (problem_3_1 k n m hk hm hmn).1).1
  refine ⟨?_,fun _ h => ub _ h⟩
  by_contra no
  have impossible : answer k n m ≤ answer k n m - 1 := by
    apply least.2
    intro v G hd
    obtain ⟨r,hr⟩ := local_exists hk hm hmn G hd
    have hv : r ∈ graphValues k n m := ⟨v,G,hd,hr⟩
    have ne : r ≠ answer k n m := fun eq => no (eq ▸ hv)
    have bound := ub _ hv
    exact persist (G := G) (n := n) (m := m) (N := r)
      (K := answer k n m - 1) (by omega) hr.1
  omega

#print axioms persist
#print axioms all_lengths
#print axioms local_exists
#print axioms maximum_attained
end ProfileAudit
