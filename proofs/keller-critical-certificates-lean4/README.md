# Which critical graphs occur in augmented minimal prime graph complements?

[Paper](paper/certificates.pdf) · [Lean source](Solution_Full.lean) · [Independent review](AUDIT_ENDSTATE.md)

[Keller’s Question 8.4](https://arxiv.org/abs/2612.46338v1) asks which triangle-free 4-critical graphs can occur in the augmented graph and asks for an infinite family. A [finite criterion](Solution_Full.lean#L1285) uses at most $n+1$ labels on an input of order $n$. A successful test gives a host of order at most $n+8$.

The [explicit family](Solution_Full.lean#L766) has order $6t+30$ for every $t\ge0$. Specified ring edges ensure that a suitable saturation has at least $2t+3$ twin classes. This is an existence statement about the choice of saturation.

## Reproduction

Run the following from the repository root with [Elan](https://github.com/leanprover/elan), Git, Python 3.9 or newer, Tectonic 0.17.0 and `shasum` installed.

```sh
./verify.sh
```

The first build may download Lean, Mathlib and TeX resources. To reuse a matching Lake environment, set `FORMAL_CONJECTURES` to its absolute path. The package pins Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`.

Keller uses **edge-criticality**. The full Chvátal graph mentioned in the question is vertex-critical and fails this edge-deletion test. Some proper subgraphs do satisfy it. The [independent checks](audit_support/identifications.py) distinguish the two definitions. The author’s unpublished graph6 census was unavailable and citation indexing was incomplete.

The verifier regenerates all 41 [fixed-edge witnesses](finite.py), checks the [typeset tables](check_paper.py), compares [seven Lean reports](verification/lean.log) and rebuilds the six-page paper.

The manuscript treats 8.4. The earlier family of [Hovey et al., §6](https://doi.org/10.26493/1855-3974.3553.b20) gives an unbounded far set in the separate question 8.3.

The [delivery notes](ENDSTATE_DELIVERY.md) and [research log](WORKLOG.md) describe the scope and supporting checks. AI agents produced the proof, paper and independent review. No priority claim is made.
