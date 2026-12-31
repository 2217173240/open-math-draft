# Formal Proof of Han Conjecture 2.21 (`conj:M2`, arXiv:2612.42464v1)

Complete, zero-axiom **Lean 4.33.1** formalization (Mathlib only) and publication-ready proof resolving both parts of Conjecture 2.21 (`conj:M2`) of Guo-Niu Han (*Nonvanishing of the Hankel determinants of Mahler products*, [arXiv:2612.42464v1](https://arxiv.org/abs/2612.42464), Dec 26, 2026):

For $b = 5$ and any integer polynomial $\rho \in \mathbb{Z}[x]$ of arbitrary degree with $\rho(0) = 1$:
- **Part (a)**: If $\rho \equiv 1 - 4x + x^2 + 2x^3 - 8x^4 \pmod 9$, then $\nu_3(H_n(G)) = n - 1$ for every $n \ge 1$.
- **Part (b)**: If $\rho \equiv 1 + x - 6x^2 + 8x^3 - 6x^4 \pmod{49}$, then $\nu_7(H_n(G)) = n - 1$ for every $n \ge 1$.

## Highlights
- **End-to-End Formalization ([Solution_Full.lean](Solution_Full.lean), 1,240 lines)**: Proves both `HanM2.han_M2_three` and `HanM2.han_M2_seven` for the genuine infinite Mahler product via 9-edge and 208-edge substitutions.
- **Zero Custom Axioms / Zero Sorry**: Both `#print axioms` reports depend strictly on `[propext, Classical.choice, Quot.sound]`, with 0 forbidden tokens and 0 warnings under Lean 4.33.1.
- **Manuscript ([paper/proof_han_M2.pdf](paper/proof_han_M2.pdf))**: 5-page Tectonic-compiled proof (0 warnings).
- **Independent Audit ([AUDIT_ENDSTATE.md](AUDIT_ENDSTATE.md))**: Verdict `ENDSTATE_VERIFIED_AIRTIGHT` (independent Bareiss checks & 9-platform prior-art audit on Dec 30, 2026).

## Reproduction
```bash
./verify.sh
```
