# DISPROVED_LEAN · Unrestricted four-block directional inequality

**Answer.** The standalone question \(\mathrm{D1}^{\mathrm{gen}}(4)\) following Conjecture 5.1 of [Prabha and Pattekar, arXiv:2612.27459v1](https://arxiv.org/abs/2612.27459v1) is false. This is the unrestricted alternative authorized in the task. The rank-restricted \(\mathrm{D1}(m)\) for all \(m\) remains unresolved.

## Counterexample

In dimension \(100003\) take coordinates \(u,x,y,z_1,\dots,z_{100000}\), direction \(\ell_e=u\), and \(R=\sum_i z_i^2\). Set
\[
 a=R-60xy,\qquad b=R+60x(x+y),\qquad c=R+60y(x+y).
\]
The term linear in \(R\) cancels in \(abc\), while the corresponding permanent contribution is strictly positive. The squared norm is \(49\,454\,106\,278\,400\,000\). The three-form permanent is \(49\,456\,391\,808\,000\,000\), and adjoining \(u^2\) doubles it. The gap equals **\(-2\,285\,529\,600\,000\)**.

All three forms have rank \(100002\) by their disjoint binary and identity blocks. This explains why the example falls outside the product-of-two-linear-forms hypothesis. No disproof of Marcus's block-permanent conjecture follows.

## Reproduce

Run `./verify.sh` from this directory. The script passed locally with Lean 4.33.1 and Tectonic 0.17.0. The prescribed Lean checkout supplied the existing Mathlib environment and was left unchanged.

| Artifact | What it establishes |
|---|---|
| [Solution_Full.lean](Solution_Full.lean) | The exact complex values and the negation of the universal unrestricted statement |
| [Two-page proof](paper/proof_prabha_pattekar_D1.pdf) and [TeX](paper/proof_prabha_pattekar_D1.tex) | The construction, full calculation and general parameter choice |
| [Exact check](exact_check.py) | Independent integer verification by support counting and permutation enumeration |
| [Work log](WORKLOG.md) | Source scope, mathematical derivation, exploratory data, failed approaches and reproduction steps |
| [Lean output](logs/lean.log) and [Tectonic output](logs/tectonic.log) | Both builds completed without warnings |
| [SHA-256 checksums](logs/SHA256SUMS) | Digests of the proof, independent checker, TeX and PDF |

Both `PrabhaPattekar.counterexample_values` and `PrabhaPattekar.not_D1gen4` report exactly `[propext, Classical.choice, Quot.sound]`. No additional axioms enter the formal proof. The [numerical searches](logs/search_summary.log) are independent of it. Those searches found no significant negative value in the tested low dimensions. They do not settle the unrestricted dimension range for products.
