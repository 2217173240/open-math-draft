# ENDSTATE_COMPLETE_LEAN

**One affirmative result.** [Ruijie Li, arXiv 2611.32270v3](https://arxiv.org/abs/2611.32270v3), Conjectures 2.15 and F.6, pages 11 and 45. The second label repeats the same all-orders tangent-Wronskian identity.

For \(K=n+1\ge2\), \(0<s_1<\cdots<s_K\), and all \(z\in\mathbb R\), the reduced cofactor in Li's column order satisfies
\[
 Q(z;s)=(-1)^{\lfloor n/2\rfloor}2^n s_K
 \prod_{i=1}^n s_i^3
 \prod_{1\le i<j\le n}(s_i^2-s_j^2)^4
 \prod_{i=1}^n(s_i^2-s_K^2)^2\,z^{(2n+1)n}.
\]
The coefficient is nonzero on the stated cone. The origin is the only real zero. The Wronskian of the retained derivatives is nonzero at every positive argument.

## Files and verification

- [Solution_Full.lean](Solution_Full.lean) contains the entire proof. The public theorem `Li.tangent_wronskian` gives the statement on the requested domain. `Li.factorization` also applies to arbitrary real scales and \(K=1\).
- [The self-contained paper](paper/Tangent_Wronskian.pdf) has [TeX source](paper/Tangent_Wronskian.tex), [Tectonic output](verification/tectonic.log) and a regenerated engine log. Three pages, zero warnings. Regenerate with `./verify.sh`.
- Run `./verify.sh` in this directory. It checks forbidden tokens, runs the exact rational tests and runs `lake env lean` on the complete source with the pinned Mathlib environment. The run exited 0. The [version log](verification/version.txt) and [Lean log](verification/lean.log) show version 4.33.1, no compiler diagnostics, and precisely `[propext, Classical.choice, Quot.sound]` for each of six public theorems.
- [Exact tests](check.py) and [output](exact.log) record 120 passing comparisons using Taylor coefficients and rational elimination. Lean also proves the first three orders symbolically.
- [WORKLOG.md](WORKLOG.md) records the source checks, derivation, implementation, unsuccessful attempts and priority search. The [priority summary](verification/priority-summary.log) records the dated searches. The [checksums](verification/SHA256SUMS) cover the proof, paper and verification inputs.

## Correspondence to the source

| Lean lines | Mathematical content |
|---|---|
| 23–85 | Standard Gaussian density and CDF, integral representation, scaled derivatives and product rule |
| 86–164 | Simultaneous polynomial recurrences, leading coefficients and the tangent identity |
| 168–253 | Triangular row transformation and original determinant. Via `finSumFinEquiv`, rows have derivative orders \(1,\ldots,2K-1\). Columns are the full CDF block followed by the first \(K-1\) tangents. Normalization is applied to the differentiated entries. |
| 255–345 | Monic basis with the full node polynomial and two ordinary Vandermonde blocks |
| 346–475 | Signed products, exact integer parity, explicit coefficient and global formula |
| 477–543 | Nonvanishing, comparison to the unnormalized Wronskian and the ordered-scale theorem |
| 545–570 | Symbolic small orders and public theorem dependency reports |

## Priority and review limits

The live v3 source matched the supplied TeX byte for byte. All three author versions explicitly leave the general proof open. I found no previous full resolution in the sources checked. Some arXiv keyword requests, the OpenAlex citing-works list and Semantic Scholar returned HTTP 429. The arXiv ID batch, current author sources, OpenAlex and DataCite records, all applicable platform searches and the relevant competing repository trees were obtained. This is a dated search result. No priority claim is made. See the [independent audit](AUDIT_ENDSTATE.md) for the subsequent review.
