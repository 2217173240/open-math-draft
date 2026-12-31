# All Boolean families minimizing the number of comparable sets

[Read the four-page proof](paper/witnesses.pdf) · [Inspect the Lean file](Solution_Full.lean) · [Read the referee report](AUDIT_ENDSTATE.md)

Which $m$ subsets of an $n$-element set minimize the number of sets comparable to at least one of them? The [classification theorem](Solution_Full.lean#L550) gives a rule for generating exactly these families, including all ties. The [recognition theorem](Solution_Full.lean#L566) tests a proposed family using its two closures.

The rule splits two downward-closed families along one coordinate at a time. It retains every split for which the two smaller overlap bounds add up to the parent bound. Each compatible pair at an optimal size yields all its admissible $m$-element selections. The proof includes sharpness and simultaneous nested attainment.

This answers [Questions 6.2 and 6.1 of Couch and coauthors](https://arxiv.org/abs/2612.41817v1). If $P$ denotes the minimum number of comparable sets, a product witness exists exactly when $m>0$ and $(P+m)^2-4\cdot 2^n m$ is a nonnegative square. The [formal product test](Solution_Full.lean#L848) expresses this condition using only integers. Couch and coauthors already give the product construction and the reduction to an optimization over sizes. The square test restates their factor condition. The classification keeps every compatible equality case and every allowed selection, including nonproduct witnesses at sizes for which a product also exists.

## Reproduction

Install Git, [Elan](https://github.com/leanprover/elan), Python 3.9 or newer, Tectonic 0.17.0 and `shasum`. Run the following from the repository root.

```sh
./verify.sh
```

On the first run, Lake and Tectonic can download dependencies. Set `FORMAL_CONJECTURES` to reuse a prebuilt Lake project matching the pinned revision, or `TECTONIC` to choose a compiler.

The verifier checks the [16 public Lean results](verification/lean.log) under Lean 4.33.1, reruns the [finite enumeration](check_small.py), compares the [recorded output](small.log) and rebuilds the [manuscript](paper/witnesses.tex). Each public theorem uses only `propext`, `Classical.choice` and `Quot.sound`. The finite tests include all 65,536 families in dimension four. The Lean proof is independent of those tests.

Run `python3 -B audit_support/independent.py` to reproduce the [referee’s checks](audit_support/independent.log). They include all families through dimension four, a count by closures in dimension five, and independent product and minimum tests through dimension nine.

See the [worklog](WORKLOG.md) and [delivery notes](ENDSTATE_DELIVERY.md) for the derivation and scope. AI agents produced the manuscript, formalization and independent review. We make no claim of priority.
