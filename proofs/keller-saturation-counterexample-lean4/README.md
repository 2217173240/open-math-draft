# A 16-vertex counterexample to Keller’s critical seed conjecture

[Paper](paper/keller.pdf) · [Lean source](Solution_Full.lean) · [Independent review](AUDIT_ENDSTATE.md)

[Keller’s Conjecture 8.1](https://arxiv.org/pdf/2612.46338v1#page=14) fails on a graph with 16 vertices and 34 edges. Replace two vertices of Keller’s twelve-vertex graph by independent triples. For every possible generating pair, two of the other copies would have to be twins in an edge-critical graph. Recoloring one of them after an edge deletion gives a contradiction.

The [formal disproof](Solution_Full.lean#L597) allows a different generating pair and arbitrary relabeling. The example has twins. It leaves the twin-free variant open and makes no claim about minimal order.

## Reproduction

Run the following from the repository root with [Elan](https://github.com/leanprover/elan), Git, Python 3.9 or newer, Tectonic 0.17.0 and `shasum` installed.

```sh
./verify.sh
```

The first build may download Lean, Mathlib and TeX resources. To reuse a matching Lake environment, set `FORMAL_CONJECTURES` to its absolute path. The package pins Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`.

The verifier checks [15 theorem reports](verification/lean.log), reproduces the [graph calculation](check_graph.py) and rebuilds the four-page paper. The [independent enumeration](audit_support/exact.py) considers all 2,592 certificate choices across 18 orientations, including choices with isolated vertices. Run it separately with `python3 -B audit_support/exact.py`.

See the [search record](PRIORITY.md) for coverage limits. The separate far-set question 8.3 follows from the earlier family of [Hovey et al., §6](https://doi.org/10.26493/1855-3974.3553.b20).

The [delivery notes](ENDSTATE_DELIVERY.md) and [research log](WORKLOG.md) describe the scope and supporting checks. AI agents produced the proof, paper and independent review. No priority claim is made.
