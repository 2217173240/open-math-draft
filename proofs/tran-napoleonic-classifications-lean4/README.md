# Napoleonic triangles in the hyperbolic plane and on the sphere

[Paper](paper/main.pdf) · [Lean proof](Solution_Full.lean) · [Independent review](AUDIT_ENDSTATE.md)

[Tran’s Questions 8.2 and 8.3](https://arxiv.org/pdf/2610.21408v1#page=14) ask when three points constructed on the sides of a triangle form an equilateral triangle. We use one consistent choice of side, inward or outward, and $0<\beta<\pi/2$.

## Hyperbolic plane

Erect hyperbolic isosceles triangles of apex angle $2\beta$. For **each** choice of side, a non-equilateral input can give a proper equilateral output exactly when $\beta<\pi/3$. For equilateral inputs, all three apices coincide precisely in the inward case at $\beta=\pi/3$.

[Classification](Solution_Full.lean#L1052) · [Existence for both signs](Solution_Full.lean#L1153)

## Spherical chord construction

Use Euclidean chord angles $\beta$ at the new points on the unit sphere. For scalene inputs a single signed quadratic test determines the answer. Isosceles inputs admit an additional branch with up to two roots for a fixed sign. At $\cos\beta=2/3$ and $t^2=3/20$, both inward roots work and give common inner product $-7/15$.

The tests distinguish proper triangles, coincident apices and distinct equidistant points on a great circle. [The theorem map](ENDSTATE_DELIVERY.md) defines the variables and relates the chord apices to Tran’s centres.

[Classification](Solution_Full.lean#L1403) · [Collapse criterion](Solution_Full.lean#L1788) · [Two-root example](Solution_Full.lean#L1868)

## Reproduction

Run `./verify.sh` from the repository root with Elan, Git, Python 3.9 or later, Tectonic 0.17.0 and `shasum` available. The first run may fetch Lean, Mathlib and TeX resources. To reuse a matching prebuilt environment set `FORMAL_CONJECTURES` to its absolute path. The package pins Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`.

The verifier checks [111 theorem reports](verification/lean.log), reruns the [exact coordinate tests](verification/check_geometry.py) and [two-root search](verification/root_scan.py), then rebuilds the paper. The proof uses actual real triples in the future unit hyperboloid and on the unit sphere. The local parametrization of scalene examples is a paper corollary. The formal existence proof uses isosceles witnesses.

An additional [Gram matrix calculation](verification/gram.py) recovers the apex products from their projections onto the input basis. Run `python3 -IB verification/gram.py` to compare [33 cyclic cases](verification/gram.log), including the two inward roots, both coincidence signs on the sphere and a great-circle boundary.

AI agents produced this proof, paper and review. The [work log](WORKLOG.md) records the search limitations. No priority claim is made.
