# DISPROVED_LEAN · Qi, Conjecture 12.1

**For every sufficiently large integer \(k\), the case \(m=0\) violates a derivative inequality of positive order.** More precisely, for each such \(k\) there are a finite integer \(j\ge1\) and a real \(y>0\) with \(T_{k,0}(y)>0\) and
\[
 (-1)^j\frac{d^j}{dy^j}[-\log T_{k,0}(y)]<0.
\]
This disproves the universal assertion in [Feng Qi, arXiv:2612.47060v1, §12](https://arxiv.org/abs/2612.47060v1). It also disproves the reciprocal version since the same sign fails for \(\log(1/T_{k,0})\). The result leaves Conjecture 11.8, on completely monotonic degrees, untouched.

## Evidence

- [Solution_Full.lean](Solution_Full.lean) checks the definitions, analytic steps and strict sign. The source definitions appear at lines 124 and 185–196. They use the positive \(k\) branch of the original remainder, with \(\psi=\Gamma'/\Gamma\), actual iterated derivatives, Bernoulli numbers and the specified factorials. The universal statement includes this branch. No extension to \(k=-1,0\) is needed to refute it.
- [The paper](paper/qi.pdf) and [its self-contained TeX](paper/qi.tex) give the complete argument in four pages. [Compiler output](verification/tectonic.log) and the regenerated TeX log contain no warnings. The rendered pages were inspected.
- [Run the verifier](verify.sh) with `./verify.sh` from this directory. It runs `lake env lean` on the whole proof using the pinned Mathlib environment. It also checks dependency reports and rebuilds the paper with Tectonic. The [version](verification/version.txt) and [Lean log](verification/lean.log) record Lean 4.33.1 and five public results. Each depends only on `propext`, `Classical.choice` and `Quot.sound`. The run exited successfully. [Checksums](verification/SHA256SUMS) describe the delivered proof and paper.
- [Work log](WORKLOG.md) contains the derivation, priority checks, alternative approaches, and a separate analysis of the proposed finite tuple.

## Proof map

| Lean results | Role |
|---|---|
| `tower_limit`, `poly_sum` | Secant bounds for convex approximants transfer the Euler limit for \(\log\Gamma\) to every positive-order polygamma series. |
| `scale`, `mode_bound`, `normalized_limit` | The exact expression at \(kx\) and a summable majorant give \(H(x)=6x[\coth(1/(2x))-2x]\). |
| `L_pos`, `F_smooth`, `realF_nonneg` | The factor \(H(z)/(6z)\) has positive real part. Separate principal logarithms give a holomorphic \(F\) with \(e^{-F}=H\) and \(F(x)\ge0\). |
| `positive_interval`, `Qi.smooth_at`, `limit_signs` | A sequence of arbitrarily large orders with no violation would make every signed derivative of \(F\) nonnegative. The logarithms are smooth on a fixed neighborhood for all sufficiently large members of that sequence. |
| `circle`, `vertical`, `product_le`, `obstruction` | Nonnegative Taylor coefficients force \(\lvert H(x)\rvert^3\lvert H(x+v)\rvert^4\lvert H(x+2v)\rvert^2\le1\). For \(v=i/(4\pi)\), the left side grows like a positive constant times \(x^{-3}\). |
| `Qi.eventually_violate`, `Qi.counterexample`, `Qi.disproof`, `Qi.reciprocal_counterexample` | The obstruction excludes an unbounded sequence of exceptions and gives the asserted finite witnesses and both formulations. |

## Scope

The Lean result is nonconstructive and gives no numerical threshold, witness order or argument. The supplied \(m=11\) example was checked separately in ordinary mathematics and with [exact arithmetic](finite_check.py). That numerical tuple is outside the Lean claim. The primary source and searches are documented in the work log. I found no earlier resolution in the available results, with incomplete coverage noted there. The [independent review](AUDIT_ENDSTATE.md) records the subsequent checks.
