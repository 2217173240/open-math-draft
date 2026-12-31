# Han’s Conjecture 2.5

**Proved in full.** For every allowed polynomial and every positive order, the shifted Hankel determinant is nonzero and

$$
\nu_2(H_n(f)) = tn + u\min(n\bmod m,(-n)\bmod m).
$$

The v1 statement at `mahlerhankel.tex` lines 14875–14878 allows $m=3$ or any power of two. The proof includes $m=1,2$ as well as every $2^k$ with $k\ge 2$. The standing condition $\rho(0)=1$ is in the introduction at line 93. There are no degree restrictions on the additional terms and no comparison of $t$ with $u$ is required.

## Deliverables

- [Formal proof](Solution_Full.lean) — `HanC1.conj_C1` at line 811, with the actual infinite product, its convergence, and the coefficient shift.
- [Four-page paper](paper/proof_han_C1.pdf) and [LaTeX source](paper/proof_han_C1.tex).
- [Exact-integer tests](sanity.py), [verification script](verify.sh), [work log](WORKLOG.md) and [Tectonic log](paper/proof_han_C1.log).

## Proof summary

Separating the pure $x^m$ terms from the perturbation preserves the cross-products that can appear below the perturbation scale. Compensating row and column powers extract the conjectured exponent. Pairing complementary residue classes then leaves $d=\|n\|_m$ coordinates to check over $\mathbb F_2$. A symmetric quadratic form reduces their matrix to the order-$d$ Hankel matrix of the indicator of powers of two. A two-shift induction proves this matrix invertible for every $d$.

## Replay

Run `./verify.sh` from this directory. The script uses the supplied prebuilt Mathlib project, or a Lean 4.33.1 project specified through `FORMAL_CONJECTURES`. It requires Python 3, Lake and Tectonic. It checks the numerical examples, import and token restrictions, compiler version, all three axiom lists, and the rebuilt PDF and log.

The checked declarations are `HanC1.product_converges`, `HanC1.f_spec` and `HanC1.conj_C1`. Their axiom lists are exactly `[propext, Classical.choice, Quot.sound]`. The exact tests cover 10,080 determinants and confirm 30 cross-terms when $t<u$. The proof is independent of the finite tests.

**Final replay passed.** On 2026-12-30, `./verify.sh` exited 0. Tectonic 0.17.0 produced four A4 pages without warnings. All four rendered pages matched the visually inspected proof.
