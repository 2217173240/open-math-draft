# Lean 4 Formal Proof of Shah–Kiselev's Pinned-Sum Conjecture (`ConjPredictCp`, `arXiv:2610.35779v1`)

A complete, self-contained **Lean 4.33.1 / Mathlib** formalization and companion 4-page AMS LaTeX paper proving **Conjecture `ConjPredictCp` (`EqPredictValue`)** of Kian C. Shah and Arthemy V. Kiselev (*The counts of parity-odd vs even late-growing permutations in the group $S_{2p-1}$ differ by $(-1)^p$*, `arXiv:2610.35779v1`, Oct 26, 2026).

## Main Theorem Proved (All Integers $p \ge 2$, All $1 \le k \le 2p-1$)

For every integer $p \ge 2$ and every $1 \le k \le 2p-1$:
$$
\frac{1}{W_p}\sum_{\substack{\sigma\in\Phi_p\\ T_k(\sigma)=0}} (-1)^\sigma \prod_{j=1}^{2p-1} (p + T_j(\sigma))^{\underline{p}} \;=\; \varepsilon(p,k)\,\mathbf{c}(p),
\qquad
\varepsilon(p,k) = \begin{cases} (-1)^{\lfloor (k+1)/2 \rfloor}, & p \text{ even}, \\ (-1)^{\lfloor k/2 \rfloor}, & p \text{ odd}, \end{cases}
$$
where $W_p = \prod_{i=0}^{2p-1} i!$ and $\mathbf{c}(p) \in \mathbb{Z}_{>0}$ (OEIS A392714) is the unique positive integer multiplier in the alternating weighted differential-operator Wronskian identity over $\mathbb{Q}[X]$.

## Verification Summary
- **`Solution_Full.lean` (1,271 lines)** & **`Solution.lean` (629 lines)**: import **only** `Mathlib`; zero `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`, `opaque`, or `extern`.
- **34/34 `#print axioms` reports** (8 in `Solution.lean` + 26 in `Solution_Full.lean`, including `ConjPredictCp`, `EqPredictValue`, `operator_identity`, `cNat_pos`, `W_dvd_numerator`, `W_dvd_pinned_numerator`, `ConjPredictCp_primary_int`, `ConjPredictCp_operator`) depend **strictly** on `[propext, Classical.choice, Quot.sound]`.
- **Companion Paper**: [`paper/proof_conj_predict_cp.pdf`](paper/proof_conj_predict_cp.pdf) ([TeX](paper/proof_conj_predict_cp.tex)), compiled cleanly with Tectonic (4 A4 pages, 0 warnings).
- **Audits & Worklog**: [`ENDSTATE_DELIVERY.md`](ENDSTATE_DELIVERY.md), [`AUDIT_ENDSTATE.md`](AUDIT_ENDSTATE.md), [`WORKLOG.md`](WORKLOG.md).

## Reproducing Locally
```sh
LEAN_PROJECT=/path/to/compatible-mathlib-lean-4.33.1-project ./verify.sh
```
