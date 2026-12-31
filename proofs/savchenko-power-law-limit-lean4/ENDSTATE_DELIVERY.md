# DISPROVED_LEAN — Savchenko's power-law limit

For **every** \(0<\delta<1\) there are two distinct limits. With
\(f_k=k^{-1-\delta}/\zeta(1+\delta)\) and \(a_n\) the unique positive solution of
\(\sum_{k=1}^n f_k a_n^k=1\), one has \(a_n\to1\) and
\[
 \lim_{n\to\infty} n(a_n-1)=u_\delta
 < \frac{1-\delta}{\delta}
 =\lim_{n\to\infty} n\frac{1-\sum_{k=1}^n f_k}{\sum_{k=1}^n k f_k}.
\]
Here \(u_\delta\) is the unique positive root of
\[
 \int_0^1 (e^{u_\delta x}-1)x^{-1-\delta}\,dx
 =\sum_{j=1}^\infty \frac{u_\delta^j}{j!(j-\delta)}
 =\frac{1}{\delta}.
\]
At the proposed value the first term already gives \(1/\delta\), and every remaining term is positive. For example, \(0.854032656598<u_{1/2}<0.854032656599\), whereas the proposed value is 1.

This resolves the **unnumbered question before Corollary 3** in [Savchenko, arXiv:2612.17583v1, p. 11](https://arxiv.org/pdf/2612.17583v1#page=11). The primary TeX defines the objects on lines 357–384 and poses the question on lines 728–758. The power-law result stands independently of the other questions in that paper.

## Evidence

* [Two-page proof](paper/power-law.pdf) and [self-contained LaTeX](paper/power-law.tex). Page 1 verifies the proposed quadratic obstruction, which gives a strict limsup by itself. Page 2 derives the limit. The [Tectonic transcript](verification/tectonic.log) records the build.
* [Lean proof](Solution_Full.lean). The namespace is `SavchenkoPower`. The only assumptions on the final disproof and corrected theorem are positivity of the exponent and its strict upper bound 1. All 14 public theorems have printed dependency checks. The proofs use the prebuilt Mathlib environment.
* [Exact arithmetic](check_exact.py) with [enclosures](verification/numerical.log) for four finite roots and five limiting constants. All rounding is directed and all comparisons are integral or rational. These are supporting tests.
* [Derivations and implementation notes](WORKLOG.md) and [priority record](PRIORITY.md). The [referee report](AUDIT_ENDSTATE.md) covers the independent review.

| Lean declarations | What to verify |
|---|---|
| `normalizer_eq_zeta`, `normalization`, `full_series`, `ratio_as_tail` | The infinite normalizing series is the specified zeta value. The constant coefficient is zero, the others are positive, and their mass is 1. The finite deficit equals the infinite tail. |
| `root_spec`, `theta_spec`, `root_limit` | The Section 3 equation holds for every positive index. The root is uniquely determined and exceeds 1. Its limit is 1. |
| `ratio_limit` | The scaled ratio has the suggested limit. |
| `kernel_root`, `kernel_integral`, `corrected_limit` | Existence, uniqueness, integral identity, strict gap, and convergence of the scaled displacement for the actual root. |
| `strict_limsup`, `not_proposed`, `disproof` | Strict limsup, negation of the displayed value for the displacement and nonexistence of any common finite real limit. |

Inside each finite sum the index \(i\) ranges from 0 to \(n-1\), with \(k=i+1\). The arbitrary default of the root choice is unreachable for positive \(n\) in scope. In the limiting power series, Lean's index starts at 0 and the exponent is \(j+1\). The formal proof uses the exact limit to deduce the strict limsup. The elementary quadratic proof is separately given in the paper.

## Replay

Run `./verify.sh` from the repository root, following the [release instructions](README.md#reproduction). The [version](verification/version.txt), [Lean output](verification/lean.log) and [checksums](verification/SHA256SUMS) record the results.

## Prior work and limitations

[Munday and Knight](https://arxiv.org/abs/1411.3515) obtained the same constant equation for differences of powers. [Bacher and Sportiello](https://arxiv.org/abs/1508.05634) give the underlying truncated-moment estimates in a broader probabilistic setting. The checked sources did not explicitly answer this exact zeta-weight root question. Their calculations are significant precedents, so this delivery asserts no novelty for the constant or method. [PRIORITY.md](PRIORITY.md) distinguishes the nearby results and records the incomplete GitHub proof-directory listing, rate limits and unavailable literature endpoint.
