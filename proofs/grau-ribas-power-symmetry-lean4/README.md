# Squares and cubes suffice for power symmetry

[One-page proof](paper/main.pdf) · [Lean source](Solution_Full.lean) · [Independent review](AUDIT_ENDSTATE.md)

For an associative ring with identity, assume that whenever $a^kbc=0$ one also has $a^kcb=0$, for all $a,b,c$ and both $k=2$ and $k=3$. Then the implication holds for **every** $k\ge 2$. The same two primes work in every ring, including the zero ring.

This answers both finite intersection questions in [Grau Ribas, §11(1)](https://arxiv.org/pdf/2612.46269v1#page=12). The [addition lemma](Solution_Full.lean#L38) groups two products, reverses them at zero and applies the hypotheses on the two exponents in turn. Induction proves [the class equality](Solution_Full.lean#L53). The [finite basis theorem](Solution_Full.lean#L79) chooses the set of primes before quantifying over rings. The larger question about the lattice of ring classes remains separate.

## Reproduction

Install [Elan](https://github.com/leanprover/elan), Git, Python 3.9 or newer, Tectonic 0.17.0 and `shasum`. From this directory run

```sh
./verify.sh
```

The first run may download the pinned Lean toolchain, Mathlib and TeX resources. Set `FORMAL_CONJECTURES` to an absolute path to reuse a Lake environment with the pinned Mathlib revision. Set `TECTONIC` to select a TeX executable.

The [verifier](verify.sh) checks the [seven dependency reports](verification/lean.log) with Lean 4.33.1, runs [4,096 word traces](check.py), rebuilds [the paper](paper/main.tex) and writes [checksums](verification/SHA256SUMS). The addition lemma is axiom-free. The main equivalence uses only `propext`. The two prime statements also use `Classical.choice` and `Quot.sound`.

Run `python3 -B audit_support/exact.py` for the referee’s [independent test](audit_support/exact.log). It checks every multiplication table of sizes two through five with fixed distinct zero and unit, plus the one-element ring and several noncommutative examples.

The [research log](WORKLOG.md) and [delivery notes](ENDSTATE_DELIVERY.md) describe the derivation, checks and search limitations. AI agents produced the proof, manuscript and independent review. We make no claim of priority.
