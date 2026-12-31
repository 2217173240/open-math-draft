# Distinct sums for sequences with large support in a cyclic group

[Paper](paper/distinct_sums.pdf) · [Lean source](Solution_Full.lean) · [Independent review](AUDIT_ENDSTATE.md)

For every $\varepsilon>0$ and all sufficiently large $n$, take a length-$k$ sequence in $\mathbb Z_n$ with at least $(1/2+\varepsilon)n$ distinct entries and $1\le k<n$. Every $k$-element set can be ordered so that its termwise sums with the sequence are pairwise distinct. This proves [Lu–Wang–Zhang Conjecture 8.13](https://arxiv.org/abs/2612.44549v1).

The [statement](Solution_Full.lean#L42) keeps repeated entries as separate occurrences. The [closing theorem](Solution_Full.lean#L9387) uses a reserve when many elements are missing, and a fractional matching with absorption in the near-full case.

## Reproduction

Run the following from the repository root with [Elan](https://github.com/leanprover/elan), Git, Python 3.9 or newer, Tectonic 0.17.0 and `shasum` installed.

```sh
./verify.sh
```

The first build may download Lean, Mathlib and TeX resources. To reuse a matching Lake environment, set `FORMAL_CONJECTURES` to its absolute path. The package pins Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`.

The verifier checks [109 public theorems](verification/lean.log), runs [exact checks](finite_checks.py) of 22,960 target sums and 19,140 charge-preserving partitions, and rebuilds the 13-page paper.

The [proof guide](REPORT.md) links the main lemmas. All proof components are included in the single Lean file.

The [delivery notes](ENDSTATE_DELIVERY.md) and [research log](WORKLOG.md) describe the scope and supporting checks. AI agents produced the proof, paper and independent review. No priority claim is made.
