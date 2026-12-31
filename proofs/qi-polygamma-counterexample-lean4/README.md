# Failure of complete monotonicity for normalized polygamma remainders

[Read the paper](paper/qi.pdf) · [Lean proof](Solution_Full.lean) · [Independent review](AUDIT_ENDSTATE.md)

For every sufficiently large positive integer $k$, there is a point $y>0$ and a positive integer $j$ at which $T_{k,0}(y)>0$ and

$$(-1)^j\frac{d^j}{dy^j}[-\log T_{k,0}(y)]<0.$$

This refutes [Feng Qi’s Conjecture 12.1](https://arxiv.org/pdf/2612.47060v1#page=27), including its reciprocal formulation. The [formal proof](Solution_Full.lean#L797) starts from the Gamma function, its derivatives and the Bernoulli normalization. It derives a three-point inequality for a limiting function, then contradicts that inequality at two boundary poles.

The proof is nonconstructive. It gives no numerical threshold or explicit derivative order. The separate calculation for $m=11$ in the [work log](WORKLOG.md) is supplementary. It is outside the Lean result. Conjecture 11.8 concerns a different question.

[Qi’s Remark 12.5](https://arxiv.org/pdf/2612.47060v1#page=30) suggests the scaling limit used here and reports numerical evidence for complete monotonicity. A separate [rational calculation](audit_support/exact_jets.py) by the referee finds violations at $k=y=100$, $m=0$, for derivative orders 33, 34 and 35. Run `python3 -B audit_support/exact_jets.py` to reproduce the [bounds](audit_support/exact_jets.log). This explicit witness is independent of the nonconstructive Lean proof.

## Reproduction

Install [Elan](https://github.com/leanprover/elan), Git, Python 3.9 or newer, Tectonic 0.17.0 and `shasum`. Run the following from this directory.

```sh
./verify.sh
```

The first run may download the pinned Lean toolchain, Mathlib and TeX resources. Set `FORMAL_CONJECTURES` to an absolute path to reuse a Lake project with the pinned Mathlib revision, or `TECTONIC` to select a compiler.

The verifier checks [5 public theorem reports](verification/lean.log), repeats the [rational comparisons](finite_check.py) and rebuilds the [manuscript](paper/qi.tex). The Lean proof is independent of the Python calculations.

The [delivery notes](ENDSTATE_DELIVERY.md) and [research log](WORKLOG.md) describe the proof, search limits and checks. AI agents produced the proof, manuscript and independent review. No priority claim is made.
