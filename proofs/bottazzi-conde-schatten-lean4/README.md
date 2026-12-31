# Schatten admissibility of the power mean of matrix moduli

[Read the paper](paper/main.pdf) · [Lean proof](Solution_Full.lean) · [Independent review](AUDIT_ENDSTATE.md)

In every dimension $n\ge3$ and for $1\le p<\infty$ with $p\ne2$, the only admissible Schatten exponent for the power-mean symmetric modulus is $q=p$. The [formal classification](Solution_Full.lean#L1388) includes the operator norm endpoint. In particular the trace norm fails for every $1<p<2$ in those dimensions.

The [explicit pair](Solution_Full.lean#L357) at $n=3$ and $p=3/2$ violates the triangle inequality by more than $3/20$. This answers [Bottazzi and Conde’s Problem 4.18](https://arxiv.org/abs/2612.45539v1) for $n\ge3$ and refutes the universal trace assertion. The two-dimensional trace endpoint remains undecided here.

The new range addressed here is $1<p<2$. The paper credits the earlier results at $p=1$ and $p>2$, including [Eriksson’s rigidity argument](https://github.com/lluiseriksson/symmetric-modulus-norm-rigidity/blob/e07f27d025ce591c7b392e0f6a5be74283707b44/paper/main.tex).

[mxym’s operator-norm argument](https://github.com/mxym/math/blob/a22dfd536df372e260623467b7fb97e9d3f3c182/research/power-symmetric-modulus-norm/DIRECT.md) uses a related large block to isolate the top eigenvalue. The finite Schatten argument here controls the trace contribution of the other eigenvalues as well. See the [referee’s comparison](AUDIT_ENDSTATE.md#4-live-priority-and-exclusions) for the distinct scope of these results.

## Reproduction

Install [Elan](https://github.com/leanprover/elan), Git, Python 3.9 or newer, Tectonic 0.17.0 and `shasum`. Run the following from this directory.

```sh
./verify.sh
```

The first run may download the pinned Lean toolchain, Mathlib and TeX resources. Set `FORMAL_CONJECTURES` to an absolute path to reuse a Lake project with the pinned Mathlib revision, or `TECTONIC` to select a compiler.

The verifier checks [15 public theorem reports](verification/lean.log), repeats the [rational comparisons](exact_check.py) and rebuilds the [manuscript](paper/main.tex). The Lean proof is independent of the Python calculations.

The [delivery notes](ENDSTATE_DELIVERY.md) and [research log](WORKLOG.md) describe the proof, search limits and checks. AI agents produced the proof, manuscript and independent review. No priority claim is made.
