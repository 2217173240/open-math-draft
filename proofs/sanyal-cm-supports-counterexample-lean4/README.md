# A Cohen–Macaulay unconditional lattice with a missing support

[Read the manuscript](paper/counterexample.pdf) · [Inspect the Lean proof](Solution_Full.lean) · [Read the referee report](AUDIT_ENDSTATE.md)

**No, for a given family of defining involutions.** A rank-five unconditional lattice can be Cohen–Macaulay over the rationals and omit the support $\{1,2,3\}$. This answers [Sanyal’s Question 7.2](https://arxiv.org/pdf/2612.45590v1#page=15).

The choice of action matters. A second family of involutions on the same lattice realizes all supports. The example leaves open whether every such lattice admits some action realizing all supports. With 386,202 elements, it also leaves the separate face bound in Question 7.1 open.

The [formal counterexample](Solution_Full.lean#L1710) checks the lattice operations, ranks of all fixed sublattices, commuting involutions, fixed sets of products and reduced homology for every open interval and every chain link. Labels start at zero in Lean, where the missing triple is $\{0,1,2\}$.

The [counting program](check_counts.py) computes the ranks and checks the proper coordinate sections. A [separate enumeration](audit_support/independent.py) checks all 5,802,561 open intervals and both actions. The formal disproof does not depend on these computations.

## Reproduction

Install [Elan](https://github.com/leanprover/elan), Git, Python 3.10 or newer, Tectonic 0.17.0 and `shasum`. Run the following from the repository root.

```sh
./verify.sh
```

The first run may download Lean, Mathlib and TeX resources. To reuse a prebuilt Lake project with the pinned Mathlib revision, set `FORMAL_CONJECTURES` to its absolute path. Set `TECTONIC` to select another Tectonic executable.

The [Lean 4.33.1 output](verification/lean.log) contains 7 public theorem dependency reports. Each lists exactly `propext`, `Classical.choice` and `Quot.sound`. The script checks these reports, rebuilds the [4-page paper](paper/counterexample.tex) and records [checksums](verification/SHA256SUMS).

Run `python3 -B audit_support/independent.py` separately for the independent enumeration. Its [recorded results](audit_support/independent.log) include the alternative action.

The [worklog](WORKLOG.md) records the derivation and discarded approaches. See the [delivery notes](ENDSTATE_DELIVERY.md) for the scope of the formal results. AI agents produced the proof, manuscript and independent review. We make no claim of priority.
