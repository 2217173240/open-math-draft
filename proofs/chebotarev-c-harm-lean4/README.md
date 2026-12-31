# Formal Proof of Chebotarev's Conjecture 1 (`c:harm`, arXiv:2611.02249v1)

Complete, zero-axiom **Lean 4.33.1** formalization (Mathlib only) and publication-ready proof resolving Conjecture 1 (`c:harm`) of Pavel Chebotarev (*How the eigenvalue region of standardized Laplacians leaves the 2005 polygon*, [arXiv:2611.02249v1](https://arxiv.org/abs/2611.02249), Nov 1, 2026; also tracked unresolved in `the-omega-institute/trureturing#26086`):

For every integer $n \ge 5$, $m \ge 1$ with $2(m+1) < n$, every $2 \le j \le \lfloor n/2 \rfloor$, and every $\tau \in [\tau_m^*, 1]$, both denominators are nonzero and
$$c_j(\tau) + c_{n-j}(\tau) \le 0.$$

## Highlights
- **End-to-End Formalization ([Solution_Full.lean](Solution_Full.lean), 873 lines)**: Proves both explicit denominator nonvanishing (`Chebotarev.c_harm_full`) and the paired nonpositivity inequality (`Chebotarev.c_harm`) across the entire closed parameter domain by completing a square in the paired trigonometric numerator.
- **Zero Custom Axioms / Zero Sorry**: Both `#print axioms` reports depend strictly on `[propext, Classical.choice, Quot.sound]`, with 0 forbidden tokens and 0 compiler warnings under Lean 4.33.1.
- **Manuscript ([paper/proof_chebotarev_harm.pdf](paper/proof_chebotarev_harm.pdf))**: 5-page Tectonic-compiled proof (0 warnings) including the exact equality characterization and strictly negative endpoint derivatives.
- **Independent Audit ([AUDIT_ENDSTATE.md](AUDIT_ENDSTATE.md))**: Verdict `ENDSTATE_VERIFIED_AIRTIGHT` (direct eigenvalue perturbation verification, 348,348 evaluations across $n \le 60$, and 9-platform prior-art audit on Dec 30, 2026).

## Reproduction
```bash
./verify.sh
```
