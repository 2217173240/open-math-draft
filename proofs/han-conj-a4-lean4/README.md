# Formal Proof of Han's Conjecture 2.3 (`conj:A4`, arXiv:2612.42464v1)

Complete, zero-axiom **Lean 4.33.1** formalization (Mathlib only) and publication-ready proof resolving Conjecture 2.3 (`conj:A4`) of Guo-Niu Han (*Nonvanishing of the Hankel determinants of Mahler products*, [arXiv:2612.42464v1](https://arxiv.org/abs/2612.42464), Dec 26, 2026):

For $b = 2$ and any integer polynomial $\rho \in \mathbb{Z}[x]$ of arbitrary degree with $\rho(0) = 1$ and $\rho \equiv 1 + 6x + 6x^3 + 3x^4 \pmod 9$, the Mahler product $G(x) = \prod_{k \ge 0} \rho(x^{2^k})$ satisfies
$$H_n(G) \ne 0 \quad \text{and} \quad \nu_3(H_n(G)) = n - 1 \qquad (\forall\, n \ge 1).$$

## Highlights
- **End-to-End Formalization ([Solution_Full.lean](Solution_Full.lean), 352 lines)**: Proves convergence of the actual infinite Mahler product in `PowerSeries.WithPiTopology`, linearizes modulo $9$ to an additive lacunary series supported on $\{2\cdot 2^k, 3\cdot 2^k\}$, and proves nonsingularity over $\mathbb{F}_3$ via dyadic interval reflection (`HanA4.han_A4`).
- **Zero Custom Axioms / Zero Sorry**: `#print axioms HanA4.han_A4` depends strictly on `[propext, Classical.choice, Quot.sound]`, with 0 forbidden tokens and 0 compiler warnings under Lean 4.33.1.
- **Manuscript ([paper/proof_han_A4.pdf](paper/proof_han_A4.pdf))**: 3-page Tectonic-compiled proof (0 warnings), also proving a supplementary automatic Jacobi fraction.
- **Independent Audit ([AUDIT_ENDSTATE.md](AUDIT_ENDSTATE.md))**: Verdict `ENDSTATE_VERIFIED_AIRTIGHT` (exact Bareiss checks on 22 random/canonical high-degree lifts and fresh 9-platform prior-art audit on Dec 30, 2026).

## Reproduction
```bash
./verify.sh
```
