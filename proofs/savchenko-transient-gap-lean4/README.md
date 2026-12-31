# Finite principal radii of transient nonnegative matrices

[Three-page proof](paper/main.pdf) · [Lean source](Solution_Full.lean) · [Independent review](AUDIT_ENDSTATE.md)

Let $L$ be the finite positive intrinsic spectral radius of an infinite nonnegative matrix $M$. Let $\lambda_n$ be the supremum over **all** order-$n$ principal sections. Under transience and almost quasi-nilpotence the [formal result](Solution_Full.lean#L538) proves

$$n(L-\lambda_n)\longrightarrow+\infty.$$

This answers the [unnumbered conjecture in Savchenko’s Section 7](https://arxiv.org/pdf/2612.17583v1#page=15). A finite deletion set that leaves intrinsic radius zero gives a [uniform bound](Solution_Full.lean#L466) by a finite sum of Green-series tails. The argument covers reducible sections and requires no maximizing section. Savchenko’s Conjecture 1 on weighted summability is separate.

## Reproduction

Install [Elan](https://github.com/leanprover/elan), Git, Python 3.9 or newer, Tectonic 0.17.0 and `shasum`. From this directory run

```sh
./verify.sh
```

The first run may download the pinned Lean toolchain, Mathlib and TeX resources. Set `FORMAL_CONJECTURES` to the absolute path of an existing Lake environment with the pinned Mathlib revision, or `TECTONIC` to select a compiler.

The [verifier](verify.sh) compares all [four dependency reports](verification/lean.log) with the expected output, reruns the [integer walk tests](walk_test.py), and rebuilds [the manuscript](paper/main.tex). The 1,631 valid deletion pairs include 1,206 reducible cases. The Lean proof is independent of these finite tests.

The [referee’s additional calculations](audit_support/exact.py) test countable examples, reducible sections, unattained suprema and renewal chains through order 4,096. See [the audit](AUDIT_ENDSTATE.md#reproduction) to replay all 15 public declarations, including the 11 definitions. The normalization uses the ordinary real reciprocal of a positive intrinsic radius.

The [delivery notes](ENDSTATE_DELIVERY.md), [work log](WORKLOG.md) and [search record](PRIORITY.md) describe scope and limitations. AI agents produced the proof, manuscript and independent review. We make no claim of priority.
