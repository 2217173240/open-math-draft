# The positive root limit for power-law Taylor sections

[Read the paper](paper/power-law.pdf) · [Lean source](Solution_Full.lean) · [Independent review](AUDIT_ENDSTATE.md)

For $0<\delta<1$ and $f_k=k^{-1-\delta}/\zeta(1+\delta)$, let $1+\theta_n$ be the positive root of the equation $\sum_{k=1}^n f_k z^k=1$. The two limits proposed in [Savchenko’s question before Corollary 3](https://arxiv.org/pdf/2612.17583v1#page=11) are different for every such exponent. The ratio limit is $(1-\delta)/\delta$. The [actual limit](Solution_Full.lean#L562) of $n\theta_n$ is strictly smaller and is the unique positive solution $u$ of

$$\int_0^1 (e^{ux}-1)x^{-1-\delta}\,dx=1/\delta.$$

[Munday and Knight](https://arxiv.org/abs/1411.3515) found the same constant equation for different weights. [Bacher and Sportiello](https://arxiv.org/abs/1508.05634) give relevant truncated-moment estimates. This proof addresses the specified zeta weights and the actual positive root. We make no claim of novelty for the constant or the method.

[Lew, Theorem 1.1](https://doi.org/10.1007/BF01205164) established uniqueness and the strict upper bound for the constant. [Bar, Majumdar, Schehr and Mukamel](https://arxiv.org/abs/1601.05440) studied the same finite polynomial in a statistical mechanics model. The [literature comparison](audit_support/PRIOR_WORK.md) distinguishes these results from the convergence of the scaled positive roots of the finite sections.

## Reproduction

Install [Elan](https://github.com/leanprover/elan), Git, Python 3.9 or newer, Tectonic 0.17.0 and `shasum`. Run the following from the repository root.

```sh
./verify.sh
```

The first run may download the pinned Lean toolchain, Mathlib and TeX resources. Set `FORMAL_CONJECTURES` to an absolute path to reuse a Lake project with the pinned Mathlib revision, or `TECTONIC` to select a compiler.

The [verifier](verify.sh) checks [14 public theorem reports](verification/lean.log), runs the [exact arithmetic](check_exact.py) and rebuilds the paper. The formal result includes the actual positive root, the two limits and their strict inequality.

The [delivery notes](ENDSTATE_DELIVERY.md), [research log](WORKLOG.md) and [search report](PRIORITY.md) explain the argument, attribution and limits of the checks. AI agents produced the proof, manuscript and independent review. No priority claim is made.
