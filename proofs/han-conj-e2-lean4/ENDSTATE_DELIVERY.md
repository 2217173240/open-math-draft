# ENDSTATE_COMPLETE_LEAN

**Han's Conjecture 2.11 is proved for the entire stated class.**

For every integer polynomial with constant term 1 and coefficientwise reduction \(1+3x+9x^2\) modulo 16, the binary Mahler product \(G\) satisfies, for all \(n\ge2\),
\[
 H_n(xG)\ne0,\qquad
 \nu_2(H_n(xG))=2n-4+\mathbf1_{\{n\equiv1\pmod4\}}.
\]
The source is [Guo-Niu Han, arXiv:2612.42464v1](https://arxiv.org/abs/2612.42464v1), final Conjectures section, label `conj:E2`. This is distinct from Part E's Theorem E2. The [publication review](PRIORITY.md) records D. Bhattacharjee’s earlier announcement of this formula. We make no priority claim.

## Deliverables

| File | Contents |
| --- | --- |
| [Solution_Full.lean](Solution_Full.lean) | Single-file proof with mathlib imports, genuine product convergence, and two public theorems |
| [Proof paper](paper/proof_han_E2.pdf) and [TeX](paper/proof_han_E2.tex) | Five-page mathematical proof and a counterexample to weakening the modulus to eight |
| [WORKLOG.md](WORKLOG.md) | Source checks, derivation, experiments, rejected approaches and reproduction notes |
| [verify.sh](verify.sh) | Executable verification of the experiments, Lean proof, printed dependencies and Tectonic build |
| [check.py](check.py) and [checks.txt](checks.txt) | Exact determinants, signed unit residues modulo 2, 4 and 8, and finite-section stabilization |
| [explore.py](explore.py) and [explore.txt](explore.txt) | Reproduction of the quartic moment and continuant experiments |
| [audit.py](audit.py) and [verification/](verification/) | Automated guards, final logs and SHA-256 checksums |

## Proof and verification

The decisive step is the modulo-four identity \(L(t^4P)=2L(tTP)\) for \(T=t^2(t^2-t+1)\) and every \(P\in\mathbb Z[T]\), with \(L\) the moment functional of the normalized reciprocal tail. It gives the gap polynomial squared norm 2 modulo four. A monic change of basis proves the parity pattern and the exact extra factor of two at all exceptional sizes.

The formal entry points are `HanE2.mahler_convergence` and `HanE2.han_E2`. The former proves `HasProd` using `PowerSeries.expand`. The latter includes both nonvanishing and the `padicValInt` formula. The degree of the polynomial and the size of the matrix are unbounded. Each public theorem prints exactly `[propext, Classical.choice, Quot.sound]`.

Run from this directory with

```sh
./verify.sh
```

The command passed under Lean 4.33.1 and Tectonic 0.17.0 without warnings. It checked 869 determinants across 11 polynomials up to degree 20 and sizes 2 through 80. The representative modulo eight \(1+3x+x^2\) gives \(H_5=6912\), of valuation 8 instead of 7. The formal proof uses no numerical sample.

The [README](README.md) describes the pinned Lake environment and optional paths to preinstalled dependencies.
