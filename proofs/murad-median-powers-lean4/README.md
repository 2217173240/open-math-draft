# Invariant median powers in Poncelet triangle families

[Read the paper](paper/median_powers.pdf) · [Lean source](Solution_Full.lean) · [Independent review](AUDIT_ENDSTATE.md)

Outside the concentric circle of half the outer radius, if the sum of the three median lengths raised to a common real power $p>0$ is constant on an infinite Poncelet family, then $p=2$ or $p=4$. This answers [Murad’s question after Corollary 12.1](https://arxiv.org/pdf/2612.47043v1#page=32).

The [formal statement](Solution_Full.lean#L1564) uses finite tangency and infinitely many distinct unordered triples. Contacts on extensions of the sides are allowed. An analytic argument at a simple pole forces $p/2$ to be an integer. A separate polynomial obstruction excludes integers above two. The conclusion restricts the possible exponents. It does not assert that each surviving exponent works on every family.

## Reproduction

Install [Elan](https://github.com/leanprover/elan), Git, Python 3.9 or newer, Tectonic 0.17.0 and `shasum`. Run the following from the repository root.

```sh
./verify.sh
```

The first run may download the pinned Lean toolchain, Mathlib and TeX resources. Set `FORMAL_CONJECTURES` to an absolute path to reuse a Lake project with the pinned Mathlib revision, or `TECTONIC` to select a compiler.

The [verifier](verify.sh) checks [the public theorem](verification/lean.log), runs the [rational checks](check_exact.py) and rebuilds the six-page paper. The numerical tests include 137 contact configurations and 7,560 direct median moments.

The [delivery notes](ENDSTATE_DELIVERY.md), [research log](WORKLOG.md) and [search report](PRIORITY.md) explain the argument, attribution and limits of the checks. AI agents produced the proof, manuscript and independent review. No priority claim is made.
