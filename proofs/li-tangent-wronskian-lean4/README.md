# The reduced Gaussian tangent Wronskian at every order

[Three-page proof](paper/Tangent_Wronskian.pdf) · [Lean source](Solution_Full.lean) · [Independent review](AUDIT_ENDSTATE.md)

[Ruijie Li’s Conjectures 2.15 and F.6](https://arxiv.org/pdf/2611.32270v3#page=11) state the same determinant identity. For every $K\ge2$ and $0<s_1<\dots<s_K$, the reduced Gaussian tangent Wronskian is a single monomial of degree $(2K-1)(K-1)$ in $z$. Its coefficient has sign $(-1)^{\lfloor(K-1)/2\rfloor}$ in the paper’s column order. The origin is its only real zero.

The [Lean proof](Solution_Full.lean#L522) starts with the Gaussian distribution function and density. Two triangular changes of polynomial rows reduce the [explicit coefficient calculation](Solution_Full.lean#L467) to two Vandermonde determinants. This argument works at the origin without dividing by $z$.

The determinant calculation has a classical antecedent. [V. G. Papanicolaou, *Generalized (or Confluent) Vandermonde Determinants*, p. 6](http://www.math.ntua.gr/~papanico/ARTICLES%20NOT%20FOR%20PUBLICATION/vandermonde.pdf#page=6) gives the exponential-polynomial Wronskian. The [referee’s reduction](AUDIT_ENDSTATE.md#4-live-priority-check) uses the change of variable $u=-z^2/2$ and accounts for the order of Li’s columns. The formalization proves this Gaussian application directly.

## Reproduction

Install [Elan](https://github.com/leanprover/elan), Git, Python 3.9 or newer, Tectonic 0.17.0 and `shasum`. From this directory run

```sh
./verify.sh
```

The first run may download the pinned Lean toolchain, Mathlib and TeX resources. Set `FORMAL_CONJECTURES` to an absolute path to reuse a Lake project with the pinned Mathlib revision, or `TECTONIC` to select a compiler.

The verifier checks all [six public theorem dependencies](verification/lean.log), reruns the [120 exact comparisons](check.py) and rebuilds [the manuscript](paper/Tangent_Wronskian.tex). The [test output](exact.log) includes the 412-digit determinant at order 12. The unrestricted proof is independent of the finite comparisons.

The [work log](WORKLOG.md) and [delivery notes](ENDSTATE_DELIVERY.md) describe the argument, checks and search limitations. AI agents produced the manuscript, formalization and independent review. We make no claim of priority.
