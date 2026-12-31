# Han's Conjecture 2.21 in base five

Both implications are proved for every integer polynomial with constant term exactly one and every positive determinant size. The constant-term condition is Han's standing definition of a Mahler product. There is no bound on the degree and no bound on the size of the determinant.

| Coefficientwise congruence on $\rho$ | Conclusion | Lean theorem |
| --- | --- | --- |
| $\rho\equiv1-4x+x^2+2x^3-8x^4\pmod 9$ | $H_n(G)\ne0$ and $\nu_3(H_n(G))=n-1$ | [HanM2.han_M2_three](Solution_Full.lean#L1210) |
| $\rho\equiv1+x-6x^2+8x^3-6x^4\pmod{49}$ | $H_n(G)\ne0$ and $\nu_7(H_n(G))=n-1$ | [HanM2.han_M2_seven](Solution_Full.lean#L1224) |

## Proof

The [five-page paper](paper/proof_han_M2.pdf) gives the full argument and an executable finite check. The [standalone Lean source](Solution_Full.lean) imports only Mathlib and embeds both substitution tables.

1. [The product](Solution_Full.lean#L688) is the infinite product of the expansions of $\rho$ by $5^k$. Its convergence and Mahler equation are proved in the coefficientwise topology.
2. [The digit calculation](Solution_Full.lean#L777) uses the entire polynomial congruence modulo $p^2$. After a sign twist for $p=3$, the first-order term is a base-five digit sum. [Differencing both rows and columns](Solution_Full.lean#L650) extracts $p^{n-1}$ and reduces the quotient modulo $p$ to a Hankel determinant of second differences.
3. [The reduced series](Solution_Full.lean#L506) satisfies $(1+x+x^2+x^3+x^4)F=I+x^8F(x^5)$. The initial polynomial is $1+x$ over $\mathbb F_3$ and $6+2x+5x^2+x^3$ over $\mathbb F_7$.
4. The [five-step identity](Solution_Full.lean#L275) propagates divisibility through blocks. [Triangularity](Solution_Full.lean#L412) gives nonvanishing in all sizes. The [first](Solution_Full.lean#L838) and [second](Solution_Full.lean#L1176) finite checks verify every edge by kernel reduction, and [the boundary argument](Solution_Full.lean#L123) proves adjacency for the entire infinite sequence.

| Field | Vertices | Edges | Passes to closure |
| --- | ---: | ---: | ---: |
| $\mathbb F_3$ | 5 | 9 | 3 |
| $\mathbb F_7$ | 111 | 208 | 9 |

## Reproduction

Run `./verify.sh` here. It uses Python 3.8 or later, the prebuilt Lean 4.33.1 project, and Tectonic. The default Lean project is the specified local Mathlib environment. A different installation can be selected with `LEAN_PROJECT`. Tectonic is resolved from `TECTONIC`, the command path, or the local ignored tool directory.

The script checks the source restrictions, regenerates the finite data with [certificate.py](certificate.py), compares all four arrays against the Lean source, and runs the [short program printed in the paper](paper/check.py). It then runs `lake env lean` on the absolute path of the standalone source, checks the axiom reports, and rebuilds the [TeX source](paper/proof_han_M2.tex) with `tectonic --keep-logs`. Lean requires no Python data or other local imports.

The [verification transcript](verification.log) records the result. Both declarations have exactly the following dependencies.

```text
'HanM2.han_M2_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'HanM2.han_M2_seven' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Source

Guo-Niu Han, *Nonvanishing of the Hankel determinants of Mahler products*, arXiv:2612.42464v1, 26 December 2026. See the [local primary TeX](../../ref/papers/2612.42464/source/mahlerhankel.tex#L15022) for the statement, the introduction for the normalization, and Part M for the earlier digit and lifting arguments at the prime two.

## Final checks

`./verify.sh` exited successfully. Tectonic 0.17.0 produced five pages with no TeX warnings or overfull or underfull boxes. All five pages were visually inspected. The final rebuilt PDF rendered identically. No mathematical or formal proof obligations remain.
