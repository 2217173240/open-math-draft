# Formal Proof of Han's Conjecture 2.1 (`conj:A1`, arXiv:2612.42464v1)

Complete, zero-axiom **Lean 4.33.1** formalization (Mathlib only) and publication-ready proof resolving Conjecture 2.1 (`conj:A1`) of Guo-Niu Han (*Nonvanishing of the Hankel determinants of Mahler products*, [arXiv:2612.42464v1](https://arxiv.org/abs/2612.42464), Dec 26, 2026):

For $b = 2$, any power of two $m = 2^r \ge 4$, integers $t, u \ge 1$, and any integer polynomial $\rho \in \mathbb{Z}[x]$ of arbitrary degree with $\rho(0) = 1$ and $\rho \equiv 1 + 2^{t+u} a x + 2^t c x^m \pmod{2^{t+u+1}}$ ($a, c$ odd), the Mahler product $G(x) = \prod_{k \ge 0} \rho(x^{2^k})$ satisfies
$$H_n(G) \ne 0 \quad \text{and} \quad \nu_2(H_n(G)) = t(n - 1) + u \min(\|n\|_m, \|n - 1\|_m) \qquad (\forall\, n \ge 1).$$

> **Priority Disclosure**: As of 2026-12-30, no public proof, preprint, or formalization of `conj:A1` exists on arXiv, `GuoniuHan/mahlerhankel`, `blakestone-x/math`, or `isitsolved`; note that `anaxia-research/ten-conjectures-combinatorics` (`Forty_Conjectures/README.md`, Row 10, committed 2026-12-29T21:38Z) listed a one-line announcement of an unpublished manuscript in preparation without any public proof text, LaTeX, PDF, or Lean file. This repository provides the first publicly available complete proof and Lean 4.33.1 formalization.

## Highlights
- **End-to-End Formalization ([Solution_Full.lean](Solution_Full.lean), 629 lines)**: Proves convergence of the infinite Mahler product (`HanA1.coeff_G_product`), exact 2-adic valuation and nonvanishing (`HanA1.hankel_odd_part`, `HanA1.han_conjecture_A1`), and perturbation stability (`HanA1.hankel_stability`) via residue weights and a unique dyadic permutation.
- **Zero Custom Axioms / Zero Sorry**: All 5 `#print axioms` reports depend strictly on `[propext, Classical.choice, Quot.sound]`, with 0 forbidden tokens and 0 compiler warnings under Lean 4.33.1.
- **Manuscript ([paper/proof_han_A1.pdf](paper/proof_han_A1.pdf))**: 3-page Tectonic-compiled proof (0 warnings).
- **Independent Audit ([AUDIT_ENDSTATE.md](AUDIT_ENDSTATE.md))**: Verdict `ENDSTATE_VERIFIED_AIRTIGHT` (577/577 exact determinant checks and fresh 9-platform prior-art audit on Dec 30, 2026).

## Reproduction
```bash
./verify.sh
```
