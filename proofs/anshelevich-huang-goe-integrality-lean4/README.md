# Formal Proof of GOE Eulerian Integrality (Anshelevich–Huang, arXiv:2612.40890v1)

Complete, zero-axiom **Lean 4.33.1** formalization (Mathlib only) and publication-ready proof resolving the open integrality conjecture of Michael Anshelevich and Yi-Chieh Huang (*Gaussian Ensembles, Jack Extreme Characters, and Jack Positivity*, [arXiv:2612.40890v1](https://arxiv.org/abs/2612.40890), Dec 18, 2026):

$$a_j^{(n)}[2] = (2n-1)!!\,2^{n-1-j}\,p_j^{(n)}[2] \in \mathbb{Z}_{>0} \qquad (\forall\, n \ge 1,\; 0 \le j \le n-1).$$

## Highlights
- **End-to-End Formalization ([Solution_Full.lean](Solution_Full.lean), 606 lines)**: Proves strict positivity and integrality directly from **both** the two-term restriction recurrence **and** the full complex Jack extreme character definition (`GOE.JackExtreme.goe_integrality`), plus a closed-form ballot/binomial transform and unweighted decorated-permutation insertion model (`GOE.insertion_step`, `GOE.colored_integrality`).
- **Zero Custom Axioms / Zero Sorry**: All 10 `#print axioms` reports depend strictly on `[propext, Classical.choice, Quot.sound]`, with 0 forbidden tokens and 0 compiler warnings under Lean 4.33.1.
- **Manuscript ([paper/proof_goe_integrality.pdf](paper/proof_goe_integrality.pdf))**: 6-page Tectonic-compiled proof (0 warnings) including the combinatorial insertion model, alternating inversion formula, and companion analysis.
- **Independent Audit ([AUDIT_ENDSTATE.md](AUDIT_ENDSTATE.md))**: Verdict `ENDSTATE_VERIFIED_AIRTIGHT` (exact `fractions.Fraction` cross-check through $n=40$ and 9-platform prior-art audit on Dec 30, 2026).

## Reproduction
```bash
./verify.sh
```
