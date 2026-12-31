# ENDSTATE_COMPLETE_LEAN

## Result

The theorem `HanE1.han_E1` in [Solution_Full.lean](Solution_Full.lean#L1471) proves Han's [Conjecture 2.10](https://arxiv.org/abs/2612.42464) for every integer polynomial of constant coefficient one whose reduction in \((\mathbb Z/8\mathbb Z)[x]\) is \(1-x+4x^2-2x^4-2x^5\). For all \(n\ge2\) it proves both
\[
H_n(xG)\ne0\qquad\text{and}\qquad \nu_2(H_n(xG))=n-2+E(n),
\quad E(n)=(0,1,0,0,1,2,1,0)_{n\bmod8}.
\]
Here the vector is indexed from residue zero. The file defines the infinite product by `tprod` of actual `PowerSeries.expand` factors. Its separate theorem `HanE1.mahler_convergence` establishes `HasProd` in the coefficientwise topology. The statement imposes no degree bound, auxiliary law, or finite cutoff.

The proof first removes two coordinates by a reciprocal Toeplitz congruence. For the normalized moments the variable \(T=(t^2+t)^4\) produces four monic families with block lengths \(1,4,1,2\). The central truncation of the four-dimensional block requires dividing two integral rows by two. Its remaining binary corner is \(\left(\begin{smallmatrix}1&1\\1&0\end{smallmatrix}\right)\), which proves the exact excess two. All whole blocks and other truncations are covered by the same determinant calculation.

## Reproduction

Run `./verify.sh` in this directory. It recompiles the standalone Lean file from the specified Lake checkout, reproduces the exact Python fixtures, rebuilds the [six-page paper](paper/proof_han_E1_open.pdf), and audits the outputs. The [work log](WORKLOG.md) gives the algebra, line references, rejected routes, computational checks, local tool dependencies and provenance of general Lean lemmas adapted from the adjacent Han E2 project.

| Check | Verified outcome |
|---|---|
| Lean 4.33.1 | Successful compile, zero warnings |
| Public theorem dependencies | Both report exactly `[propext, Classical.choice, Quot.sound]` |
| Source restrictions | Only Mathlib imports, no forbidden declarations or shortcuts |
| Tectonic 0.17.0 | Six A4 pages, zero warnings, all pages visually reviewed |
| Independent arithmetic | 1,008 exact original determinants, representative plus 15 signed random lifts through degree 25 |

The [Lean log](verification/lean.log), [TeX log](verification/tectonic.log), [hash manifest](verification/SHA256SUMS) and [paper source](paper/proof_han_E1_open.tex) are included. The computational tests are independent of the proof. No proof obligation remains. D. Bhattacharjee [announced this exact valuation in row 33](https://github.com/anaxia-research/ten-conjectures-combinatorics/blob/dd937b2283fb33ef4ac6739c1c44a63911795653/Forty_Conjectures/README.md#L45) of the *Proof of Forty Conjectures* project. The public branch records the claim and a method outline on 30 December 2026 at 02:46 UTC. We found no proof in the corresponding directory. Row 14 concerns a separate rank question. We make no claim of priority.
