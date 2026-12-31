/- Independent replay combining the two limits for any actual choice of positive roots.
   Append after the solver's file. No theorem outside the file and Mathlib is used. -/
namespace SavchenkoPower

theorem referee_bridge {d : ℝ} (hd : 0 < d) (ht : d < 1)
    (a : ℕ → ℝ) (ha : ∀ n : ℕ, 0 < n → 0 < a n ∧
      (∑ i ∈ range n, ((((i + 1 : ℕ) : ℝ) ^ (-1 - d)) /
        (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-1 - d))) * a n ^ (i + 1)) = 1) :
    Tendsto a atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => (n : ℝ) * ((1 - ∑ i ∈ range n, coeff d (i+1)) /
      (∑ i ∈ range n, ((i + 1 : ℕ) : ℝ) * coeff d (i + 1)))) atTop (𝓝 ((1-d)/d)) ∧
    ∃ u : ℝ, 0 < u ∧ u < (1-d)/d ∧
      (∫ x : ℝ in (0 : ℝ)..1, x ^ (-1-d) * (Real.exp (u*x) - 1)) = 1/d ∧
      Tendsto (fun n : ℕ => (n : ℝ) * (a n - 1)) atTop (𝓝 u) := by
  have ha' : ∀ᶠ n : ℕ in atTop, root d n = a n := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact ((root_spec hd hn).2.2 (a n) (ha n hn).1 (ha n hn).2).symm
  obtain ⟨u, hu, hc, hi, _, hlim⟩ := corrected_limit hd ht
  refine ⟨(root_limit hd ht).congr' ha', ratio_limit hd ht, u, hu, hc, hi, hlim.congr' ?_⟩
  filter_upwards [ha'] with n hn
  change (n : ℝ) * (root d n - 1) = (n : ℝ) * (a n - 1)
  rw [hn]

#print axioms referee_bridge
#check @normalizer_eq_zeta
#check @normalization
#check @root_spec
#check @theta_spec
#check @root_limit
#check @ratio_limit
#check @kernel_root
#check @kernel_integral
#check @corrected_limit
#check @strict_limsup
#check @not_proposed
#check @disproof
#check @referee_bridge
end SavchenkoPower
