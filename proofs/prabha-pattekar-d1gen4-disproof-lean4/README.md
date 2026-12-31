# Formal Disproof of Prabha–Pattekar's Open Question $\mathrm{D1}^{\mathrm{gen}}(4)$ (arXiv:2612.27459v1)

Complete, zero-axiom **Lean 4.33.1** formalization (Mathlib only) and publication-ready disproof resolving the standalone open question $\mathrm{D1}^{\mathrm{gen}}(4)$ of Adithya Prabha and Yash Pattekar (*A sharp cut inequality and four-block bounds for Marcus's block-permanent conjecture with $2\times 2$ blocks*, [arXiv:2612.27459v1](https://arxiv.org/abs/2612.27459), Dec 16, 2026):

> *"We do not know whether $\mathrm{D1}^{\mathrm{gen}}(4)$ holds when all three quadrics have rank $\ge 3$."*

We construct an explicit exact integer counterexample in dimension $d = 100{,}003$ with three quadrics of rank $100{,}002$, yielding
$$\|\ell_e\,p_2 p_3 p_4\|^2 + \operatorname{per}\operatorname{Gram}(p_2,p_3,p_4) - \operatorname{per}\operatorname{Gram}(\ell_e^2,p_2,p_3,p_4) = -2{,}285{,}529{,}600{,}000 < 0.$$
*(Note: This disproves $\mathrm{D1}^{\mathrm{gen}}(4)$ for arbitrary quadrics; the product-of-two-linear-forms conjecture $\mathrm{D1}(m)$ for $m \ge 5$ and Marcus's block-permanent conjecture remain open.)*

## Highlights
- **End-to-End Formalization ([Solution_Full.lean](Solution_Full.lean), 511 lines)**: Matches `note.tex` verbatim (unnormalized Fischer inner product $\langle x^\alpha, x^\alpha \rangle = \alpha!$, Gram matrix, `Matrix.permanent`) and proves `PrabhaPattekar.counterexample_values` and `PrabhaPattekar.not_D1gen4`.
- **Zero Custom Axioms / Zero Sorry**: Both `#print axioms` reports depend strictly on `[propext, Classical.choice, Quot.sound]`, with 0 forbidden tokens and 0 compiler warnings under Lean 4.33.1.
- **Manuscript ([paper/proof_prabha_pattekar_D1.pdf](paper/proof_prabha_pattekar_D1.pdf))**: 2-page Tectonic-compiled disproof (0 warnings).
- **Independent Audit ([AUDIT_ENDSTATE.md](AUDIT_ENDSTATE.md))**: Verdict `ENDSTATE_VERIFIED_AIRTIGHT` (exact monomial-by-monomial Fischer inner-product check, Wick verification, and fresh 9-platform prior-art audit on Dec 30, 2026).

## Reproduction
```bash
./verify.sh
```
