# A period-six valuation law for shifted Hankel determinants

[Read the proof](paper/proof_han_C2.pdf) · [Inspect the Lean theorem](Solution_Full.lean#L1257) · [Read the referee report](AUDIT_ENDSTATE.md)

This repository proves [Han’s Conjecture 2.6](https://arxiv.org/abs/2612.42464v1) from the concluding list of conjectures. Let $\rho$ be any integer polynomial with constant coefficient one and

$$
\rho\equiv1-2x-x^2\pmod{16}.
$$

Define $G(x)=\prod_{j\geq0}\rho(x^{2^j})$ and $f=(G-1)/x$. For every $n\geq 1$ the Hankel determinant $H_n=\det([x^{i+j}]f)_{0\le i,j<n}$ is nonzero and

$$
\nu_2(H_n)=n-2+E(n),\qquad E(n)=(2,2,0,1,0,2)_{n\bmod 6}.
$$

The entries of the correction term start at residue zero. A nine-state recurrence computes the moments of a cubic. In a monic basis the Gram matrix splits into alternating blocks of sizes two and four modulo two. Controlling their incomplete sections modulo eight gives the six exact valuations, including the order-one case.

## Verification

Install Git, [Elan](https://github.com/leanprover/elan), Python 3.9 or newer, Tectonic 0.17.0 and `shasum`. From the repository root, run

```sh
./verify.sh
```

The first run may download the Lean toolchain, Mathlib cache and TeX resources. To reuse a prebuilt Lake environment with the pinned Mathlib revision, set `FORMAL_CONJECTURES` to its absolute path. Set `TECTONIC` to override the compiler executable.

Lean 4.33.1 checks `HanC2.han_C2` from the infinite product definition. The [4 public theorem reports](verification/lean.log) list only `propext`, `Classical.choice` and `Quot.sound`. The script rebuilds the [manuscript](paper/proof_han_C2.tex) and checks 528 exact determinants, the nine-state recurrence and a counterexample to weakening the modulus to eight. These calculations are independent of the proof.

The [independent numerical checks](audit_support/README.md) have separate replay instructions. The [worklog](WORKLOG.md) records the derivation, experiments and failed approaches. The [delivery notes](ENDSTATE_DELIVERY.md) describe the artifacts. AI agents produced the proof, manuscript and independent review. We make no claim of priority.
