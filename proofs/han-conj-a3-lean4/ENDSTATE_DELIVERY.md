# ENDSTATE_COMPLETE_LEAN

**Han’s Conjecture 2.2 is proved in full.** The [formal theorem](Solution_Full.lean#L2527) establishes both nonvanishing and the exact valuation for every positive order and every integer polynomial with constant term 1 in the specified congruence class modulo 16. The statements and hypotheses are those of the final conjecture list in [Han, arXiv:2612.42464v1](https://arxiv.org/abs/2612.42464v1). No prior resolution was found in the sources checked. A literature search cannot exclude independent unpublished work.

The key substitution is \(Z=Y^3+Y^2\), with \(Y=x^4\). It turns the lifted moments into a single scalar multiple of a fixed vector modulo 4. A monic basis in triples then gives the twelve possible truncations. When one further column division is needed, a symmetric binary quadratic form forces that coordinate of every kernel vector to vanish.

| Artifact | Contents |
| --- | --- |
| [Solution_Full.lean](Solution_Full.lean) | Standalone Lean 4.33.1 file with the expanded infinite product and its convergence proof |
| [Proof paper](paper/proof_han_A3.pdf) and [TeX](paper/proof_han_A3.tex) | Six-page mathematical proof |
| [WORKLOG.md](WORKLOG.md) | Source audit, derivation, exploratory scripts, discarded approaches and reproduction details |
| [verify.sh](verify.sh) | Run `./verify.sh` in this directory to repeat all checks |
| [Lean output](verification/lean.log) and [tool versions](verification/toolchain.log) | Three public theorems, each depending exactly on `propext`, `Classical.choice` and `Quot.sound` |
| [Experiment log](verification/experiment.log) | 936 integer determinants, 1,300 modular comparisons and 128 lifted moment vectors |
| [Tectonic log](verification/tectonic.log) and [hashes](verification/SHA256SUMS) | Warning-free PDF build and checksums of the deliverables |

The one-command verification passed. The proof has no added axioms, placeholders, forbidden constructs or Lean warnings. The first three orders use integer subtraction in the formula. No degree or order cutoff occurs in the theorem.
