# ENDSTATE_COMPLETE_LEAN

**Han's Conjecture 2.3 is proved for the entire stated class.** For every integer polynomial with constant term \(1\) congruent coefficientwise to \(1+6x+6x^3+3x^4\) modulo nine, and every \(n\ge1\), the ordinary Hankel determinant of the base-two Mahler product is nonzero and has \(3\)-adic valuation \(n-1\).

## Verification

Run from this directory.

```sh
./verify.sh
./verify.sh --paper
```

Both commands exited 0 on 30 December 2026. The second also rebuilds the paper using Tectonic 0.17.0 with `--keep-logs`. The compiled three-page A4 PDF has no TeX warnings or overfull or underfull boxes. All pages were rendered and inspected.

[Solution_Full.lean](Solution_Full.lean) contains one public theorem, `HanA4.han_A4`, and imports only mathlib. The compiler is Lean 4.33.1. The source scan passed. The entire Lean output was

```text
'HanA4.han_A4' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The file uses the actual coefficientwise infinite product and proves convergence. The declaration includes the exact constant coefficient and a congruence over all degrees. Its conclusion explicitly excludes a zero determinant in addition to giving the valuation. No external lemma specific to this conjecture or finite data certificate is assumed.

## Mathematical result

Modulo nine the product telescopes to
\[
 G(x)\equiv1-3\left(x+x^2+\sum_{k\ge0}x^{3\cdot2^k}\right).
\]
Dividing all but the first row by three leaves a complementary minor modulo three supported at sums in \(\{2,3,6,12,\ldots\}\). Its last supported anti-diagonal forces a reversal of a terminal interval, leaving a strictly smaller leading square. The integer zero-one determinant is therefore \(1\) or \(-1\). Lean proves the needed nonsingularity by the equivalent kernel induction.

The [paper](paper/proof_han_A4.pdf) gives the proof on page 1. Pages 2–3 additionally derive the Jacobi fraction of the shifted reduced sequence. Its diagonal coefficients have period six. The other coefficients are \(2\)-automatic signs and are never zero. This supplementary calculation is proved in the paper and tested independently in Python. The Lean theorem proves the entire requested valuation law without using the supplement.

## Files and scope

- [LaTeX source](paper/proof_han_A4.tex) and [compiler log](paper/proof_han_A4.log)
- [Executable verification](verify.sh) and [integer arithmetic checks](sanity.py)
- [Work log](WORKLOG.md) with the source audit, derivation, experimental checks, implementation notes and reproduction details

[Han's v1 paper](https://arxiv.org/abs/2612.42464v1) assumes \(\rho(0)=1\) exactly. If the constant term merely equals \(1\bmod9\) and differs from one, the constant coefficients of the finite products do not stabilize. The unnormalized product is then undefined in Han's formal setting. No prior resolution of the exact conjecture was found in the sources checked. That search cannot certify global priority.

No requested proof or verification step remains open.
