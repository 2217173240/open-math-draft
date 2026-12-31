# Shah–Kiselev’s pinned-sum conjecture

**ENDSTATE_COMPLETE_LEAN** · Verified 30 December 2026

[Full Lean proof](Solution_Full.lean) · [Four-page paper](paper/proof_conj_predict_cp.pdf) · [LaTeX source](paper/proof_conj_predict_cp.tex) · [Combined verification log](verify.log) · [Work log](WORKLOG.md)

For every integer \(p\ge 2\) and every \(1\le k\le 2p-1\), the formalization proves
\[
 \sum_{\substack{\sigma\in\Phi_p\\ T_k(\sigma)=0}}\!\!
    \operatorname{sgn}(\sigma)\prod_{j=1}^{2p-1}(p+T_j(\sigma))^{\underline p}
   =\varepsilon(p,k)\,\mathbf c(p)\,W_p\,\in W_p\mathbb Z .
\]
Here \(W_p=\prod_{i=0}^{2p-1} i!\). The sign is \((-1)^{\lfloor(k+1)/2\rfloor}\) for even \(p\) and \((-1)^{\lfloor k/2\rfloor}\) for odd \(p\). Division by \(W_p\) gives the requested normalized formula. The definitions follow [the primary TeX source](../../ref/papers/2610.35779/OddEven15Oct26.tex#L1440), including the automatic last pin.

## What the full proof adds

Write \(\partial=d/dX\). The coefficient \(\mathbf c(p)\) is constructed from the operator on \(\mathbb Q[X]\). Lean proves for arbitrary polynomial weights \(w_i\) and argument \(f\) that
\[
 \sum_{\sigma\in S_{2p}}\operatorname{sgn}(\sigma)
  (w_{\sigma(1)}\partial^p\circ\cdots\circ w_{\sigma(2p)}\partial^p)(f)
   =\mathbf c(p)\det(\partial^{j-1}w_i)_{i,j=1}^{2p}\partial^pf .
\]
It proves existence, positivity, uniqueness even among rational scalars, and equality with the normalized permutation sum. No operator identity or positivity hypothesis is assumed. All imports are Mathlib modules. The [original file](Solution.lean) remains byte-for-byte unchanged, and each file can be checked independently.

| Declaration in namespace `ShahKiselev` | Result |
|---|---|
| [`ConjPredictCp` and `EqPredictValue`](Solution_Full.lean#L609) | The named rational identity and its expansion with both filters and both signs. |
| [`altOp` and `wronskian`](Solution_Full.lean#L646) | The primary operator and determinant for arbitrary polynomial inputs. |
| [`Expansion.critical` through `operator_identity`](Solution_Full.lean#L885) | Only the consecutive determinant orders survive, giving a natural coefficient `cNat` and integer `cInt`. |
| [`multiplier_unique`](Solution_Full.lean#L946) and [`cNat_pos`](Solution_Full.lean#L1098) | Evaluation on a monomial basis proves uniqueness. A marked term in the expansion proves strict positivity. |
| [`compose_probe_chain` through `operator_numerator`](Solution_Full.lean#L1121) | Applying the operator to \(X^p/p!\) gives the cut at position one and hence the full numerator. |
| [`numerator_integral`, `W_dvd_numerator` and `cInt_cast`](Solution_Full.lean#L1151) | The integer multiplier agrees with the permutation quotient. |
| [`int_multiplier_iff` and `positive_multiplier_unique`](Solution_Full.lean#L1192) | Exact characterization and unique existence of the positive integer multiplier. |
| [`ConjPredictCp_primary_int` and `W_dvd_pinned_numerator`](Solution_Full.lean#L1212) | The integer formula and divisibility by \(W_p\). Divisibility also covers \(p>0,\ 0\le k<2p\). |
| [`ConjPredictCp_of_multiplier`](Solution_Full.lean#L1224) | Any rational scalar satisfying the primary operator identity gives the same normalized prediction. |
| [`ConjPredictCp_operator`](Solution_Full.lean#L1232) | Positivity, operator characterization, divisibility and the expanded integer sum in one theorem. |

## Reproduce

```sh
cd /Users/duanhe/Desktop/tokenmaxxing/research/math/conjectures/c15_shah_kiselev_predict
./verify.sh
```

The verifier exited 0. It runs the exact integer [Python check](check.py), scans both Lean sources for forbidden tokens and unexpected imports, runs `lake env lean` on each absolute path from the prebuilt project, checks for diagnostics, and compares the number and content of all expected axiom reports. `LEAN_PROJECT` may select another compatible prebuilt project.

| Checked file | Lean 4.33.1 exit | Warnings | Axiom lists |
|---|---:|---:|---:|
| [`Solution.lean`](lean.log) | 0 | 0 | 8 |
| [`Solution_Full.lean`](lean_full.log) | 0 | 0 | 26 |

Every printed list is exactly `[propext, Classical.choice, Quot.sound]`. The [numerical check](check.log) independently enumerates the permutations and the two symbols at orders 2, 3 and 4. The Lean proofs do not depend on these examples.

## Paper

The paper gives an elementary cut proof, an independent construction of the positive integer coefficient and a proof of \(Q_{p,k}=\varepsilon(p,k)D_p=\varepsilon(p,k)\mathbf c(p)\Delta\). The symbol argument is presented in the paper only. The formalization proves the weighted permutation and primary operator results directly.

To rebuild with Tectonic on this machine, from this directory run

```sh
export PATH="$HOME/.cache/codex-runtimes/codex-primary-runtime/dependencies/bin/override:$PATH"
cd paper
tectonic --keep-logs proof_conj_predict_cp.tex
```

Tectonic 0.17.0 exited 0. The [TeX log](paper/proof_conj_predict_cp.log) contains no warnings, errors, overfull or underfull boxes, or unresolved references. Poppler confirmed four A4 pages. All four pages were rendered and inspected. The author field is blank. This is a local publication package, with no submission or publication made. No independent priority determination was part of this task.
