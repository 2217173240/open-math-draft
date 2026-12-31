# A negative Hankel minor for Okada’s rational runs

[Paper](paper/okada.pdf) · [Lean source](Solution_Full.lean) · [Independent review](AUDIT_ENDSTATE.md)

[Okada’s Conjecture 8.2](https://arxiv.org/abs/2612.37252v1) fails at $(m,p,q)=(3,3,2)$. This is the same admissible slope $3/2$ used in the paper’s example. With the original zero-intercept convention the period is `ENENN`. Write $a_n$ for its connected colored grading count at surplus zero.

Select rows $0,\ldots,16$ and columns $1,\ldots,17$ of the matrix with entries $a_{i+j+1}$. The resulting minor is

$$
\det(a_{i+j+2})_{0\le i,j<17}<0.
$$

The first sixteen leading determinants of the shifted sequence are positive. The next one is negative and has 508 digits in absolute value. This disproves strict total positivity. The separate question about strict log-convexity remains open in this analysis.

## Reproduction

Run the following from the repository root with [Elan](https://github.com/leanprover/elan), Git, Python 3.9 or newer, Tectonic 0.17.0 and `shasum` installed.

```sh
./verify.sh
```

The first build may download Lean, Mathlib and TeX resources. To reuse a matching Lake environment, set `FORMAL_CONJECTURES` to its absolute path. The package pins Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`.

The verifier compares [153 Lean dependency reports](verification/lean.log) covering 115 theorems and 38 other declarations, regenerates the first 34 counts by two algorithms and checks the paper’s [executable listing](paper/check.py). A third [rational computation](verification/orthogonal.py) constructs a monic orthogonal basis for both Hankel forms. It produces an [integer vector with negative quadratic form](verification/orthogonal.log) for the shifted matrix.

The [reviewer checks](audit_support/README.md) reproduce the first-return calculation and test the endpoint conventions independently.

## Scope of the formal proof

The [literal definitions](Solution_Full.lean#L1335) use integer heights, the greatest eligible boundary and the balance at the edge assigned to each node. The [equivalence proof](Solution_Full.lean#L1923) identifies this filter with the stack computation. Lean then transfers the [negative minor](Solution_Full.lean#L2047) to the source counts and proves the [negation of the universal conjecture](Solution_Full.lean#L2061). The [integer verification](crosscheck.py) also reproduces the full decimal expansion. See the [priority record](PRIORITY.md) for coverage and limitations.

The [delivery notes](ENDSTATE_DELIVERY.md) and [research log](WORKLOG.md) describe the scope and supporting checks. AI agents produced the proof, paper and independent review. No priority claim is made.
