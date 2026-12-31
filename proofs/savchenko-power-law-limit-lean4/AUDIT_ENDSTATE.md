# Independent referee report on Savchenko’s power-law question

**ENDSTATE_VERIFIED_AIRTIGHT** · 30 December 2026 · All four checks pass for the question immediately before Corollary 3. I found no public proof of the scaled positive-root limit for this law, or a direct equivalent including it. The priority finding is bounded by the searches below. **The constant, its strict upper bound, and key methods have substantial prior art.** A later bibliography should add Lew and Bar et al.

For every real \(0<\delta<1\), let \(Z=\zeta(1+\delta)\), \(f_k=k^{-1-\delta}/Z\) for \(k\ge1\), and \(f_n(z)=\sum_{k=1}^nf_kz^k\). If \(a_n\) is the unique positive solution of \(f_n(a_n)=1\), then \(a_n\to1\) and
\[
 \lim_{n\to\infty} n(a_n-1)=u_\delta
 <\frac{1-\delta}{\delta}
 =\lim_{n\to\infty} n\,\frac{1-\sum_{k=1}^n f_k}{\sum_{k=1}^n kf_k}.
\]
The constant is the unique positive solution of
\[
 \int_0^1(e^{ux}-1)x^{-1-\delta}\,dx
 =\sum_{j\ge1}\frac{u^j}{j!(j-\delta)}
 =\frac1\delta .
\]
This disproves the requested common limit at **every** eligible exponent.

> **Release note.** This report describes the original submission. The release adds the requested Lew and Bar et al. references and expands the related-work paragraph on page 2. All proof text before that paragraph and the entire Lean source are unchanged. The referee’s original input digests and the portable [release manifest](verification/SHA256SUMS) refer to their respective builds.

## 1. Source, formal statement and verification

I compared [the assigned source](https://arxiv.org/src/2612.17583v1), current TeX, [current PDF](https://arxiv.org/pdf/2612.17583) and the assignment. The two source copies and the two original PDFs respectively agree byte for byte. The unversioned download and the [live feed](https://export.arxiv.org/api/query?id_list=2612.17583) identify v1 of 10 December. See printed [p. 5](https://arxiv.org/pdf/2612.17583v1#page=5), [p. 10](https://arxiv.org/pdf/2612.17583v1#page=10) and [p. 11](https://arxiv.org/pdf/2612.17583v1#page=11).

* Lines 357–384 define the zero constant term, section through \(n\), level \(A\), displacement from the limiting root \(a\), and the exact deficit divided by the derivative at 1. The normalization \(A=a=1\) is the one used in this question. Lines 728–758 continue the normalized power family across the cases \(\delta>1,\delta=1,0<\delta<1\). The telescoping example at \(\delta=1\) is a separate illustration. The earlier logarithmically modified coefficients and the later weighted summability conjecture are different problems. Neither §7 nor Appendix A is needed here.
* [Lean lines 24–107](Solution_Full.lean#L24) implement precisely \(k=i+1\) for \(i=0,\dots,n-1\). The unshifted zeroth coefficient vanishes by the real-power convention, also proved explicitly. Summability and positivity precede the zeta identity and division by \(Z\). The full series has mass one and support at every positive integer. Its radius is 1 by the root test, although the radius need not be a separate hypothesis. The shifted tail starts at \(n+1\).
* [Lines 109–159](Solution_Full.lean#L109) prove strict increase of every nonempty section, existence by continuity up to \(1/f_1\), a root strictly above 1 by the positive deficit, uniqueness among **all** positive solutions and the corresponding nonnegative displacement characterization. The fallback in the choice is unreachable for \(n\ge1\). At \(n=1\), \(a_1=Z\) and \(\theta_1=R_1\). Lean’s totalized division and default root at \(n=0\) cannot affect any eventual assertion. No finite-section renormalization occurs.
* [Lines 163–323](Solution_Full.lean#L163) compare the tail with the integral from \(n\), getting a scaled error at most \(1/n\). The two monotonicity cases bracket power sums for every \(p>-1\). The moment indexed by \(j\) has actual order \(j+1\), tends to \(1/(j+1-\delta)\), and is bounded by the first moment. The first moment has nonzero limit \(1/(1-\delta)\). Its exact relation to the positive finite denominator proves the actual ratio limit.
* [Lines 327–554](Solution_Full.lean#L327) justify summability, continuity on bounded nonnegative intervals, strict increase, and the positive nonlinear excess over \(u/(1-\delta)\). The series has one positive crossing. The exponential test series has a single eventual summable bound for all orders. The equality at \(n\log a_n\) follows directly from the root equation. The order-limit argument tests fixed points on each side, treating negative lower test points by nonnegativity. Exponentiating after division by \(n\) first proves \(a_n\to1\). The two logarithm inequalities then give the displacement limit. Integration on \((0,1]\) uses summable integrals of termwise norms, so the value at zero and totalized integrals introduce no loophole.
* [Lines 558–613](Solution_Full.lean#L558) prove existence, uniqueness, both strict bounds and convergence, followed by the strict limsup and the exclusion of any common finite real limit. Only \(0<\delta\) and \(\delta<1\) are hypotheses in the final results. Both endpoints are excluded as in the source. At zero the normalizer diverges. At one the first-moment power estimate changes to logarithmic growth.

I inspected the shell, both Python helpers, TeX and all Lean commands before running [the private replay](audit_support/replay.log) on identical inputs. The supplied verifier acquired its own shared lock. A separate locked check appended [an independent theorem](audit_support/external_aux.lean) allowing **any** sequence satisfying the expanded normalized section equation for every positive index. It obtains both limits, so the encoding is independent of the choice and the sequence's initial value. The [elaborated statements and dependencies](audit_support/audit-lean.log) cover all 62 submitted definitions and results plus this test. All 14 public theorem reports match, with only propext, Classical.choice and Quot.sound. No forbidden declarations, custom elaboration tricks, hidden assumptions, warning suppression or diagnostics appeared. Lean was 4.33.1. No builds or edits in the prebuilt project were requested.

The [input hashes](audit_support/inputs.txt) include the Lean SHA-256 `b71006bd532417c1c16b66f5f6c735f0b770bee04bcfbf0061aea2056a23e442`. I also verified all 114 members of the solver’s evidence archive against its index, and matched four original TeX downloads independently.

## 2. Independent exact stress test

[Code](audit_support/independent.py) and [output](audit_support/independent.log) use integers and rational numbers. I enclosed a single infinite \(Z\) from 4,096 terms and integral tail bounds, then evaluated the **normalized** sections directly by interval Horner recursion. Scaled \(k^{-\delta}\) is bounded by adjacent integers checked by raising to the denominator power of rational \(\delta\). I tested \(n=1,2,3,32,256\) at five interior exponents and at the excluded endpoint 1, and repeated the finite tests for Munday–Knight’s differences of powers. The two laws gave disjoint root intervals in all 30 pairs. Omitting the normalizer makes the root less than 1 for \(n\ge2\), while normalizing each section gives exactly 1.

The limiting calculation uses a different series. Integration by parts and beta integrals give
\[
 e^{-u}(\delta F_\delta(u)-1)
 =u\int_0^1e^{-u(1-x)}x^{-\delta}\,dx-1
 =-1+\sum_{j\ge1}\frac{(-1)^{j-1}u^j}{\prod_{i=1}^j(i-\delta)} .
\]
Once successive terms decrease, the adjacent partial sums enclose the sign. I used 30 decimal places because 15 did not resolve the residual in the quadratic bound near 1. Eleven exponents from \(10^{-6}\) to \(1-10^{-6}\) pass both the sign and strict quadratic tests. For \(d=1/2\), \(0.854032656598196989784639233676<u_d<0.854032656598196989784639233677\). For \(d=15/16,\ n=256\), \(n\theta_n>0.20509>1/15\). The theorem correctly concerns limiting values, without a false finite-index bound by \(c\).

## 3. Paper and rendering

I reviewed [the complete TeX](paper/power-law.tex) and both rendered pages, [one](paper/power-law.pdf#page=1) and [two](paper/power-law.pdf#page=2).

1. Lines 30–55 establish positivity, uniqueness and the normalized equation. Lines 56–87 cancel \(Z\) only after recovering the infinite tail. The quadratic binomial coefficient is \(\tfrac12(k-1)k^{-\delta}\) after weighting. All later terms are nonnegative. The unit-interval comparison in (2) holds in both monotonicity directions, also at \(p=0\) and \(n=1\). Its normalized error vanishes. Hence \(nR_n\to c\), \(U_n/(nS_n)\to(1-\delta)/(2-\delta)\), and \(\theta_n\le R_n\) gives \(a_n\to1\). A bounded nonnegative sequence attains its limsup along a subsequence. Multiplication by \(n/S_n\) gives \(L+(1-\delta)L^2/[2(2-\delta)]\le c\), forcing \(L<c\). This confirms the preliminary obstruction argument. Lean derives the same strict limsup from its stronger exact limit.
2. Lines 89–130 expand a finite sum of exponentials. Each moment limit uses \(p=j-1-\delta>-1\). Domination by the first moment permits passage through the sum at a fixed test value. On \([0,B]\) use \(B^j/[j!(1-\delta)]\) for uniform convergence. Nonnegative termwise integration gives the finite singular integral. The positive first and second terms give strict monotonicity and strict excess at \(c\). Bracketing the actual \(v_n=n\log a_n\) at fixed arguments suffices, with no illicit substitution in a pointwise limit. Finally \(v_n\le n(a_n-1)\le a_n v_n\) proves the stated conclusion.
3. Lines 131–149 accurately identify the cited related calculations. The bibliographic extension below is advisable. The original and rebuilt Tectonic and TeX logs contain no warnings, box errors or missing characters. Both PDFs have two pages. The PDF bytes differ across build times, while the extracted text and both page rasters compare byte for byte. The equations, headings, references and footers are legible and unclipped.

## 4. Public priority

The [nine-source record](audit_support/SEARCH_RECORD.md) gives all checks, including branch and PR history, site queries, failures and recoveries. I resolved the earlier OMA listing cutoff and verified the entire 100,000-file prefix plus 27,064 additional paths at the solver’s commit. I checked fresh public heads and later changes. TrureTuring and Lean4Human prove weighted summability. Anaxia’s 27-, 32- and 40-row maps announce other results. I found no matching announcement.

The [mathematical comparison](audit_support/PRIOR_WORK.md) is material to the verdict. [Lew, Theorem 1.1](https://doi.org/10.1007/BF01205164) already proves the exact constant’s uniqueness and strict upper bound. [Munday and Knight](https://arxiv.org/abs/1411.3515) use distinct masses. [Bacher and Sportiello](https://doi.org/10.1007/s00453-015-0040-8) supply general estimates from which one can quickly derive the answer by controlling the real exponential denominator and bracketing its zero. [Bar et al.](https://arxiv.org/abs/1601.05440) have the exact critical polynomial and a limiting transform. They place the finite critical pole on the wrong side of 1 and do not prove convergence of its scaled displacement. The observed public results leave this crossing argument to be supplied. No independent novelty should be claimed for the constant, the strict inequality for that constant, or the transform method.

No search certifies global absence. The record identifies inaccessible publisher or citation variants and the alternate primary sources used. I could not identify a Savchenko GitHub manuscript collection. The scoped acceptance concerns the exact mathematical claim and the public evidence found.

## Replay

From the repository root, use the [release environment](README.md#reproduction) and run

```sh
./verify.sh
python3 -B audit_support/independent.py
cat Solution_Full.lean audit_support/external_aux.lean > audit_support/Combined.lean
proof="$PWD/audit_support/Combined.lean"
(cd "${FORMAL_CONJECTURES:-$PWD}" && lake env lean "$proof")
```

The [extended inspection log](audit_support/audit-lean.log) also contains the results of printing dependencies for internal definitions and lemmas. The [search summary](audit_support/offline.log) records the comparison of the original evidence. Raw response archives are omitted.
