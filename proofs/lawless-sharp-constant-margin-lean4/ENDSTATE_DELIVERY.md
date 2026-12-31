# ENDSTATE_COMPLETE_LEAN · Lawless Open Problem 4

Five-page paper · [TeX](paper/lawless.tex) · [Lean proof](Solution_Full.lean) · [Verification](verification/lean.log) · [Research and priority log](WORKLOG.md)

Both optimizations in [Lawless, arXiv 2612.43618v1](https://arxiv.org/abs/2612.43618v1), p. 31, Problem 4, are resolved. The [primary source](https://arxiv.org/src/2612.43618v1) uses \(N=m+k=n-1\), \(q=k/N\), \(p_l(w)=\sum_{j=0}^l\binom lj w^j/\binom Nj\), \(X=p_k(w/(w-1))\), \(Y=p_m(w)\). No factor \(1/n\) appears in the requested minimum.

**Sharp constant.** For the comparison of \(p_k(z/q)\) with \(1+cz\) on \(|z-1/2|\le1/2\), the greatest real constant is
\[
 c_{m,k}=\sqrt{2+\frac{2m}{k(N-1)}}-1.
\]
The orientation with the opposite serving point uses exchanged arguments. The proof replaces the preliminary 500 angular cells by three elementary bounds and a telescoping estimate. See [sharp_constant](Solution_Full.lean#L1295), including attainability on the disk and the upper bound for every real competitor.

**Exact margin.** For each \(1\le m<N\), \(k=N-m\), take \(x=\Re w\), \(D=1+\rho^2-2x\), \(A=|(w-1)^kX|^2\) after clearing and \(B=|Y|^2\) on \(|w|=\rho\). These are explicitly constructed univariate polynomials. Retain the endpoints of \([-\rho,\rho]\) and the real roots there of the nonzero polynomials
\[
 B',\quad A'D-kAD',\quad A-BD^k.
\]
Discard \(D=0\). The answer is the least of \(\sqrt{\max(B,A/D^k)}-1\) over these lists and splits. The paper proves there are at most \(2N\) candidates per split. Its reconstruction \(w=x\pm i\sqrt{\rho^2-x^2}\) covers all admissible angles, including the real endpoints. Radius zero gives zero by extension.

The [Lean construction](Solution_Full.lean#L1369) represents the squared branches by exact real polynomial arithmetic. [The pole](Solution_Full.lean#L1406), [finite nodes](Solution_Full.lean#L1484), [constant-branch argument](Solution_Full.lean#L1455), [compactness](Solution_Full.lean#L1530), [candidate attainment](Solution_Full.lean#L1597), [per-split minimization](Solution_Full.lean#L1612) and [global IsLeast theorem](Solution_Full.lean#L1647) include every \(n\ge3\) and real \(\rho\ge0\). Lean uses the equivalent derivative numerator with a factor \(D^{k-1}\) and filters to the positive denominator. It certifies the finite mathematical formula using real polynomial roots. It does not implement numerical root isolation. The paper derives the source's binomial normalization from the secants and gives the degree bound. Lean starts directly at the binomial quotient definitions.

## Reproduction

Run [./verify.sh](verify.sh) for the [100 dependency reports](verification/lean.log), [exact tests](checks.py) and [paper build](verification/tectonic.log). The original and release builds completed without warnings.

## Scope of review

The fresh source archive matches the supplied v1. The author reviews and scripts establish the uniform comparison and report approximate margins. I found no earlier complete resolution in the completed searches. [Priority details](WORKLOG.md) include the untruncated subject inventories, index checks, attribution to the Wave 9e draft, and limitations. OpenAlex returned HTTP 404 and Semantic Scholar HTTP 429. See the [independent review](AUDIT_ENDSTATE.md).
