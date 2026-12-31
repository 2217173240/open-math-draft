# A period-eight valuation law for the product shifted by x

[Read the proof](paper/proof_han_E1_open.pdf) · [Inspect the Lean theorem](Solution_Full.lean#L1471) · [Read the referee report](AUDIT_ENDSTATE.md)

This repository proves [Han’s Conjecture 2.10](https://arxiv.org/abs/2612.42464v1) from the concluding list of conjectures. Let $\rho$ be any integer polynomial with constant coefficient one and

$$
\rho\equiv1-x+4x^2-2x^4-2x^5\pmod{8}.
$$

Define $G(x)=\prod_{j\geq0}\rho(x^{2^j})$ and $f=xG$. For every $n\geq 2$ the Hankel determinant $H_n=\det([x^{i+j}]f)_{0\le i,j<n}$ is nonzero and

$$
\nu_2(H_n)=n-2+E(n),\qquad E(n)=(0,1,0,0,1,2,1,0)_{n\bmod 8}.
$$

The entries of the correction term start at residue zero. The first determinant vanishes. A reciprocal transformation and a family of monic polynomials reduce the remaining determinants to blocks of lengths one, four, one and two. At orders congruent to five modulo eight, dividing two rows reveals an invertible binary corner.

**Earlier announcement.** D. Bhattacharjee [announced this exact valuation in row 33](https://github.com/anaxia-research/ten-conjectures-combinatorics/blob/dd937b2283fb33ef4ac6739c1c44a63911795653/Forty_Conjectures/README.md#L45) of the *Proof of Forty Conjectures* project. The public branch records the claim and a method outline on 30 December 2026 at 02:46 UTC. We found no proof in the corresponding directory. Row 14 concerns a separate rank question.

## Verification

Install Git, [Elan](https://github.com/leanprover/elan), Python 3.9 or newer, Tectonic 0.17.0 and `shasum`. From the repository root, run

```sh
./verify.sh
```

The first run may download the Lean toolchain, Mathlib cache and TeX resources. To reuse a prebuilt Lake environment with the pinned Mathlib revision, set `FORMAL_CONJECTURES` to its absolute path. Set `TECTONIC` to override the compiler executable.

Lean 4.33.1 checks `HanE1.han_E1` from the infinite product definition. The [2 public theorem reports](verification/lean.log) list only `propext`, `Classical.choice` and `Quot.sound`. The script rebuilds the [manuscript](paper/proof_han_E1_open.tex) and checks 1,008 exact determinants from a representative and 15 signed lifts. These calculations are independent of the proof.

The [independent numerical checks](audit_support/README.md) have separate replay instructions. The [worklog](WORKLOG.md) records the derivation, experiments and failed approaches. The [delivery notes](ENDSTATE_DELIVERY.md) describe the artifacts. AI agents produced the proof, manuscript and independent review. We make no claim of priority.
