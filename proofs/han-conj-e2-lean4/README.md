# A quartic moment proof of Han’s Conjecture 2.11

[Read the five-page proof](paper/proof_han_E2.pdf) · [Inspect the Lean theorem](Solution_Full.lean#L1004-L1021) · [Review the verification](AUDIT_ENDSTATE.md)

For an integer polynomial $\rho$ with $\rho(0)=1$ and $\rho\equiv 1+3x+9x^2\pmod{16}$ coefficientwise, set

$$
G(x)=\prod_{k\geq 0}\rho(x^{2^k}),\qquad H_n=\det\big([x^{i+j}]\,xG(x)\big)_{0\leq i,j<n}.
$$

For every $n\geq 2$, the determinant is nonzero and

$$
\nu_2(H_n)=2n-4+\mathbf{1}_{n\equiv 1\pmod 4}.
$$

This is [Guo-Niu Han’s Conjecture 2.11](https://arxiv.org/abs/2612.42464v1) in Part E of the concluding conjectures. The proof removes a factor of four for each row after the first two. A moment identity modulo four detects precisely when the remaining determinant contributes one more factor of two.

**Earlier announcement.** D. Bhattacharjee [announced this result in row 20](https://github.com/anaxia-research/ten-conjectures-combinatorics/blob/4489536cfd2b861c784489a49f5b81e938f0051b/Forty_Conjectures/README.md#L32) of the *Proof of Forty Conjectures* project. The [earlier version of the announcement](https://github.com/anaxia-research/ten-conjectures-combinatorics/pull/3) appeared on 29 December 2026. The entry gives a method outline and says the proofs will follow. This repository makes no claim of priority. See the [publication review](PRIORITY.md).

## Reproduce the result

Install Git, [Elan](https://github.com/leanprover/elan), Python 3.9 or newer, Tectonic 0.17.0 and `shasum`. From the repository root, run

```sh
./verify.sh
```

The first run can download the Lean toolchain, Mathlib cache and TeX resources. To reuse an existing Lake project with the same Mathlib revision, set `FORMAL_CONJECTURES` to its absolute path. Set `TECTONIC` to override the compiler executable.

The kernel checks `HanE2.mahler_convergence` and `HanE2.han_E2` under Lean 4.33.1. Both depend only on `propext`, `Classical.choice` and `Quot.sound`. The script also checks 869 exact sample determinants, compares the experimental logs and rebuilds the paper. The samples play no role in the formal proof.

See the [worklog](WORKLOG.md), [delivery notes](ENDSTATE_DELIVERY.md), [TeX source](paper/proof_han_E2.tex) and [verification logs](verification/). The proof, manuscript and independent computational review were produced with AI assistance.
