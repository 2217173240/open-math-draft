# ENDSTATE_COMPLETE_LEAN — Jalan Problem 1

The [paper](paper/windows.pdf) answers both questions of [2612.45509v1, p. 9](https://arxiv.org/abs/2612.45509v1). All windows are positive. Let \(b=2^k\le N<2b\) and \(S_k=\sum_{0\le j<k}(2^j+1)^{-1}\). The answer is

\[
\Delta(N)=
\begin{cases}
11/12 & N=6,\\
14/15 & N=7,\\
89/84 & 12\le N\le15,\\
S_k & 2N<3b\text{ otherwise},\\
S_{k-1}+2/(b+1) & 2N\ge3b\text{ otherwise}.
\end{cases}
\]

The upper bound \(\Phi(1)-\Phi(N)\) is attained **exactly at powers of two**, including 1. The six exceptions above concern the short formula, not the equality criterion.

## Verified scope

[Solution_Full.lean](Solution_Full.lean) proves an exact finite-data formula for every N and the equivalence at the bound. It does not need the additional numerical simplification on pp. 5–6. For \(L\ge1\) give a period \(a\) weight \(1/(L(a-1)+1)\). At \(N\ge32\) the maximum is \(1/(L+1)\) plus the maximum at \((2L,\lfloor N/2\rfloor)\). On exit the residual has fewer than 32 slots. The implementation checks all finite labelled words on all capped tuples and proves its rational output is the attained maximum over arbitrary positive tuples. This gives an unconditional algorithm independent of any unknown threshold or prior assumption.

| Lean source lines | Contents |
|---|---|
| 1–998 | Pinned MIT-licensed AFTD certificate, complete through the minimum-three bound |
| 1008–1094 | Finite words, translated windows, two-sided schedules and equivalence to natural-time schedules |
| 1095–1317 | Exact compression, doubling and weighted lifting |
| 1318–1390 | Unrestricted maximum and executable rational finite search, including the empty case |
| 1391–1607 | Series, comparison, improved cutoff and weighted recurrence |
| 1609–1733 | Evaluator, exactness, all-window equality classification and unrolled formula |

Run **./verify.sh**. The serialized final check used Lean 4.33.1 and the prescribed prebuilt Mathlib. [check.log](verification/lean.log) records 76 public theorem reports, zero warnings and only the approved dependencies. The main statements are `JalanWindows.jalan_problem_one`, `JalanWindows.compute_exact`, `JalanWindows.weighted_sharp` and `JalanWindows.bounded_residual`.

## Fast calculation and evidence

- **./evaluate.py 1000000** returns the exact rational answer and a maximizing list. An optional second integer specifies the weight scale. **./evaluate.py --check** replays the small calculation. The displayed closed-form simplification uses this separate finite computation, which is not claimed as Lean-checked.
- [finite.log](verification/numerical.log) and [residues.log](residues.log) give the Python and C++ enumerations. [The self-contained TeX](paper/windows.tex) contains executable Python listings and all earlier certificate data. The [Tectonic log](verification/tectonic.log) records a nine-page, zero-warning build.
- [WORKLOG.md](WORKLOG.md) records the derivation, evaluation of the proposed route, experiments and limitations. [Priority checks](PRIORITY.md) found earlier related results, including the weights used by Haobo Ma and Wenlin Zhang, but no prior solution of Problem 1. Citation services and part of one GitHub tree had limited coverage.
- AFTD attribution and permission are in [LICENSE-AFTD](LICENSE-AFTD), the source and the embedded TeX data. See the [independent review](AUDIT_ENDSTATE.md).
