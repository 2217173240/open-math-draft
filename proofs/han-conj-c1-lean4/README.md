# Formal Proof of Han's Conjecture 2.5 (`conj:C1`, arXiv:2612.42464v1)

Complete, zero-axiom **Lean 4.33.1** formalization (Mathlib only) and publication-ready proof resolving Conjecture 2.5 (`conj:C1`) of Guo-Niu Han (*Nonvanishing of the Hankel determinants of Mahler products*, [arXiv:2612.42464v1](https://arxiv.org/abs/2612.42464), Dec 26, 2026):

For $b = 2$, $f = (G - 1)/x$ where $G(x) = \prod_{k \ge 0} \rho(x^{2^k})$, $m \in \{1, 2, 3\}$ or any power of $2$, $t, u \ge 1$, and any integer polynomial $\rho \in \mathbb{Z}[x]$ with $\rho(0) = 1$ and $\rho \equiv 1 + 2^{t+u} a x + 2^t c x^m \pmod{2^{t+u+1}}$ ($a, c$ odd),
$$\nu_2(H_n(f)) = t n + u \|n\|_m \qquad (\forall\, n \ge 1).$$

## Highlights
- **End-to-End Formalization ([Solution_Full.lean](Solution_Full.lean), 831 lines)**: Formalizes the genuine infinite Mahler product (`HanC1.product_converges`), the exact shifted series (`HanC1.f_spec`), and the universal 3-parameter valuation law (`HanC1.conj_C1`) for arbitrary-degree lifts with no $t \ge u$ restriction.
- **Zero Custom Axioms / Zero Sorry**: All 3 `#print axioms` reports depend strictly on `[propext, Classical.choice, Quot.sound]`, with 0 forbidden tokens and 0 compiler warnings under Lean 4.33.1.
- **Manuscript ([paper/proof_han_C1.pdf](paper/proof_han_C1.pdf))**: 4-page Tectonic-compiled proof (0 warnings) reducing the excess valuation to a binary Hankel matrix.
- **Independent Audit ([AUDIT_ENDSTATE.md](AUDIT_ENDSTATE.md))**: Verdict `ENDSTATE_VERIFIED_AIRTIGHT` (1,764 exact Bareiss determinant checks and fresh 9-platform prior-art audit on Dec 30, 2026).

## Reproduction
```bash
./verify.sh
```
