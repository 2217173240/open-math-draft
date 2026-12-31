# Lu–Wang–Zhang Conjecture 8.13

**ENDSTATE_COMPLETE_LEAN.** [Solution_Full.lean](Solution_Full.lean#L9387) proves `DistinctSums.lu_wang_zhang : DistinctSums.Conjecture` with no hypotheses. The [original definitions](Solution_Full.lean#L42) quantify over every real ε > 0, then a single threshold N, then every n ≥ N, every 1 ≤ k < n, every sequence of support at least (1/2+ε)n and every k-set Y in ZMod n. The witness is an injection on the original indices with image Y whose pointwise sums with the given sequence are injective. The statement agrees with [the unrestricted-output conjecture](https://arxiv.org/abs/2612.44549v1). No case remains open in this formalization. See the [independent review](AUDIT_ENDSTATE.md).

## Proof interfaces

| Entry in the standalone file | Role |
| --- | --- |
| [choose_output_set](Solution_Full.lean#L61) | Every target sum has a k-set for 0 < k < n. |
| [CyclicPieces.rounding](Solution_Full.lean#L2974) | Uniform almost matching with arbitrary repeated labels and cell weights at most C/n. |
| [Reserve.many_holes](Solution_Full.lean#L4494) | Gives the original ordering when δn ≤ n−k for a fixed positive δ. |
| [BalancedFlow.dense_fractional](Solution_Full.lean#L5448) | Gives all three unit marginals and upper bound 11/K if 2000(n−K) ≤ ηn and the support is at least (1/2+η)n. |
| [Absorbers.Pool.universal_absorber](Solution_Full.lean#L8886) | For each ε gives ν, then for each α gives ξ and N. With the original support bound and sizes at least (1−ν)n, a clean bank of at most floor(αn) per class has a baseline cover and covers its sum with every zero-charge list of length at most floor(ξn). |
| [Integration.realize](Solution_Full.lean#L9151) | Applies [covers_perfect](Solution_Full.lean#L9004) on the original universal index set and returns both injections and exact images. |
| [Integration.finish](Solution_Full.lean#L9196) | Cancels both covers, packages the remainder and adds back the selected cells. |
| [Integration.almost_full](Solution_Full.lean#L9249) | Applies fractional matching and rounding to a multiset with separately enumerated copies. |
| [Integration.near_full](Solution_Full.lean#L9313) | For each ε gives δ > 0 and N. If n−k ≤ δn then every prescribed output k-set with the correct sum is attained. |
| [DistinctSums.lu_wang_zhang](Solution_Full.lean#L9387) | Selects an admissible target when needed and joins both regimes with the maximum threshold. |

There is no absorber interface mismatch. The multiset form is sufficient, even with coincident labels in the bank and remainder. The allowance is ε/8000 and the cutoff δ is its minimum with ν. This keeps the support margin at ε/2 and pays the full 2000 factor in the flow theorem. See the [derivation and development notes](WORKLOG.md) and the [self-contained paper](paper/distinct_sums.pdf).

## Reproduction and scope

Run `./verify.sh` to check the single proof, its [109 dependency reports](verification/lean.log), [finite checks](finite_checks.py) and the [paper](paper/distinct_sums.pdf). The file imports 28 Mathlib modules and contains the 63 results from the reserves bundle, four in BalancedFlow, 37 in Absorbers and five integration results. The [release checker](audit.py) checks the proof digest and every dependency report against the reviewed reference.
