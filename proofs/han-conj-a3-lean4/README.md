# A period-twelve valuation law for binary Mahler products

[Read the proof](paper/proof_han_A3.pdf) · [Inspect the Lean theorem](Solution_Full.lean#L2527) · [Read the referee report](AUDIT_ENDSTATE.md)

This repository proves [Han’s Conjecture 2.2](https://arxiv.org/abs/2612.42464v1) from the concluding list of conjectures. Let $\rho$ be any integer polynomial with constant coefficient one and

$$
\rho\equiv1+8x+2x^2-x^4\pmod{16}.
$$

Define $G(x)=\prod_{j\geq0}\rho(x^{2^j})$ and $f=G$. For every $n\geq 1$ the Hankel determinant $H_n=\det([x^{i+j}]f)_{0\le i,j<n}$ is nonzero and

$$
\nu_2(H_n)=n-4+E(n),\qquad E(n)=(3,3,3,2,0,0,1,1,0,0,2,3)_{n\bmod 12}.
$$

The entries of the correction term start at residue zero. A substitution of degree twelve reduces the lifted moments to multiples of a single vector modulo four. A monic basis in triples separates the twelve terminal cases. The theorem uses integer subtraction, so the formula also covers the first three orders.



## Verification

Install Git, [Elan](https://github.com/leanprover/elan), Python 3.9 or newer, Tectonic 0.17.0 and `shasum`. From the repository root, run

```sh
./verify.sh
```

The first run may download the Lean toolchain, Mathlib cache and TeX resources. To reuse a prebuilt Lake environment with the pinned Mathlib revision, set `FORMAL_CONJECTURES` to its absolute path. Set `TECTONIC` to override the compiler executable.

Lean 4.33.1 checks `HanA3.han_A3` from the infinite product definition. The [3 public theorem reports](verification/lean.log) list only `propext`, `Classical.choice` and `Quot.sound`. The script rebuilds the [manuscript](paper/proof_han_A3.tex) and checks 936 exact determinants, 1,300 modular comparisons and 128 moment vectors. These calculations are independent of the proof.

The [worklog](WORKLOG.md) records the derivation, experiments and failed approaches. The [delivery notes](ENDSTATE_DELIVERY.md) describe the artifacts. AI agents produced the proof, manuscript and independent review. We make no claim of priority.
