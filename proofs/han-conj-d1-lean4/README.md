# The period-eight valuation law in Han’s family I

[Read the proof](paper/proof_han_D1.pdf) · [Inspect the Lean theorem](Solution_Full.lean#L1477) · [Read the referee report](AUDIT_ENDSTATE.md)

This repository proves [Han’s Conjecture 2.8](https://arxiv.org/abs/2612.42464v1) from the concluding list of conjectures. Let $\rho$ be any integer polynomial with constant coefficient one and

$$
[x]\rho=0,\qquad \rho\equiv1-3x^2+4x^3\pmod{64}.
$$

Define $G(x)=\prod_{j\geq0}\rho(x^{2^j})$ and $f=(G-1)/x$. For every $n\geq 2$ the Hankel determinant $H_n=\det([x^{i+j}]f)_{0\le i,j<n}$ is nonzero and

$$
\nu_2(H_n)=2n-4+E(n),\qquad E(n)=(2,3,0,1,2,1,0,3)_{n\bmod 8}.
$$

The entries of the correction term start at residue zero. The first determinant vanishes and is the sole zero. The linear coefficient of the polynomial must equal zero exactly. In a basis grouped in fours, the Schur complement changes one diagonal entry by eight modulo sixteen in every other block. This accounts for the two residue classes with excess three.

## Verification

Install Git, [Elan](https://github.com/leanprover/elan), Python 3.9 or newer, Tectonic 0.17.0 and `shasum`. From the repository root, run

```sh
./verify.sh
```

The first run may download the Lean toolchain, Mathlib cache and TeX resources. To reuse a prebuilt Lake environment with the pinned Mathlib revision, set `FORMAL_CONJECTURES` to its absolute path. Set `TECTONIC` to override the compiler executable.

Lean 4.33.1 checks `HanD1.han_D1` from the infinite product definition. The [3 public theorem reports](verification/lean.log) list only `propext`, `Classical.choice` and `Quot.sound`. The script rebuilds the [manuscript](paper/proof_han_D1.tex) and checks 1,120 exact determinants from 32 signed lifts and 32 complete blocks. These calculations are independent of the proof.

The [independent numerical checks](audit_support/README.md) have separate replay instructions. The [worklog](WORKLOG.md) records the derivation, experiments and failed approaches. The [delivery notes](ENDSTATE_DELIVERY.md) describe the artifacts. AI agents produced the proof, manuscript and independent review. We make no claim of priority.
