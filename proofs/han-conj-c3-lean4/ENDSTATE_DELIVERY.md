# ENDSTATE_COMPLETE_LEAN

Han's Conjecture 2.7, labelled `conj:C3` in [arXiv:2612.42464v1](https://arxiv.org/abs/2612.42464v1), is proved for every admissible polynomial and every \(n\ge1\).

For \(\rho\in\mathbb Z[x]\) with \(\rho(0)=1\) and \(\rho\equiv1-4x-4x^2\pmod{64}\), write \(G(x)=\prod_{k\ge0}\rho(x^{2^k})\), \(f=(G-1)/x\), and \(H_n=\det(f_{i+j})_{0\le i,j<n}\). Then
\[
 H_n\ne0,\qquad \nu_2(H_n)=3n-1+E(n),\qquad
 (E(0),E(1),E(2),E(3))=(1,0,2,0),\quad E(n+4)=E(n).
\]

**Main proof.** [Solution_Full.lean](Solution_Full.lean) contains the complete Lean 4.33.1 formalization. `HanC3.product_converges` proves `HasProd` for factors defined by `PowerSeries.expand`, `HanC3.shifted` proves \(Xf=G-1\), `HanC3.allowed_iff` verifies the coefficientwise hypothesis, and `HanC3.han_C3` proves nonvanishing and the exact `padicValInt 2` formula. The only imports are from mathlib. The four public theorems each report exactly `[propext, Classical.choice, Quot.sound]`, with no additional axioms or warnings.

**Proof idea.** The normalized determinant is \(D_n=2d_n-c_n\), where \(d_n\) and \(c_n\) are an integral moment determinant and its first cofactor. Two binary Hankel matrices have determinant one by parity induction. The trace identity \(\operatorname{tr}(K_m\operatorname{adj}K_m)=m\det K_m\) determines the relevant inverse entry modulo two. At even order \(n=2m\), the two block equations for an adjugate column cancel their mixed terms, giving \(D_nd_n\equiv2+2(m\bmod2)\pmod8\) with \(d_n\) odd. At odd order \(c_n\) is odd. These cases force the stated period four.

**Reproduction.** Run `./verify.sh` here. The last run passed the Lean source audit, the requested Lake compilation, the complete public dependency audit, the independent exact-arithmetic checks and the Tectonic build. The project path can be overridden with `FORMAL_CONJECTURES_DIR` and the TeX compiler with `TECTONIC`. This machine has a local Tectonic 0.17.0 executable in `.tools/`. On a different machine install Tectonic on PATH and provide the configured Lean project. The local formal-conjectures checkout was used only for its environment.

| Artifact | Contents |
|---|---|
| [Proof paper](paper/proof_han_C3.pdf) and [TeX](paper/proof_han_C3.tex) | Three pages, no TeX warnings or box diagnostics, all pages visually inspected |
| [Worklog](WORKLOG.md) | Sources, arithmetic, derivation, implementation choices, resolved issues and reproduction details |
| [Experiment](experiment.py) | Seven inputs through degree 20, exact row scaling and binary triangular factors, plus the modulus-32 sharpness check |
| [Verification script](verify.sh) | One-command build and checks |
| [Lean log](verification/lean.log), [toolchain](verification/toolchain.log) and [checksums](verification/SHA256SUMS) | Reproducible verification records |
| [Tectonic log](verification/tectonic.log), [TeX log](verification/tex.log) and [experiment log](verification/experiment.log) | Build and numerical diagnostics |

The optional Dyck-path factorization and modulus-32 illustration are in the paper and arithmetic checks. The Lean proof of the conjecture derives the binary determinants by induction and does not require these illustrations. No outstanding proof obligations remain. The source presents C3 as open, and the searches described in the worklog found no prior solution. Absolute priority cannot be established by a literature search.
