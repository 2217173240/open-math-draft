# Formal Proof of Han Conjecture 2.7 (`conj:C3`, arXiv:2612.42464v1)

Complete, zero-axiom **Lean 4.33.1** formalization (Mathlib only) and publication-ready proof resolving Conjecture 2.7 (`conj:C3`) of Guo-Niu Han (*Nonvanishing of the Hankel determinants of Mahler products*, [arXiv:2612.42464v1](https://arxiv.org/abs/2612.42464), Dec 26, 2026):

For $b = 2$, $f = (G - 1)/x$, and any integer polynomial $\rho \in \mathbb{Z}[x]$ of arbitrary degree with $\rho(0) = 1$ and $\rho \equiv 1 - 4x - 4x^2 \pmod{64}$,
$$H_n(f) \ne 0 \quad \text{and} \quad \nu_2(H_n(f)) = 3n - 1 + E(n) \qquad (\forall\, n \ge 1),$$
where $E(n)$ equals $1, 0, 2, 0$ for $n \equiv 0, 1, 2, 3 \pmod 4$.

## Highlights
- **End-to-End Formalization ([Solution_Full.lean](Solution_Full.lean), 777 lines)**: Proves infinite product convergence (`HanC3.product_converges`), exact shift (`HanC3.shifted`), and the universal valuation law (`HanC3.han_C3`) via parity blocks and adjugate / mod-8 quadratic-form analysis.
- **Zero Custom Axioms / Zero Sorry**: All 4 `#print axioms` reports depend strictly on `[propext, Classical.choice, Quot.sound]`, with 0 forbidden tokens and 0 warnings under Lean 4.33.1.
- **Manuscript ([paper/proof_han_C3.pdf](paper/proof_han_C3.pdf))**: 3-page Tectonic-compiled proof (0 warnings).
- **Independent Audit ([AUDIT_ENDSTATE.md](AUDIT_ENDSTATE.md))**: Verdict `ENDSTATE_VERIFIED_AIRTIGHT` (exact Bareiss checks through $n=40$ & 9-platform prior-art audit on Dec 30, 2026).

## Reproduction
```bash
./verify.sh
```
