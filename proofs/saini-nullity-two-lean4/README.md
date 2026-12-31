# Surjectivity of matrix power sums with a coefficient of nullity two

[Paper](paper/saini.pdf) · [Lean source](Solution_Full.lean) · [Independent review](AUDIT_ENDSTATE.md)

Over any algebraically closed field of characteristic zero, let $n\ge7$, $2\le k\le n-2$ and let $B$ be an $n\times n$ matrix of nullity two. The map $(X,Y)\mapsto X^k+B Y^k$ is surjective **if and only if** $3k\le2n+2$. This answers [Saini, Question 6.1](https://arxiv.org/abs/2611.19228).

The [classification](Solution_Full.lean#L1045) covers every such coefficient, including the equality boundary. It uses the original order of multiplication and measures nullity on column vectors.

## Reproduction

Run the following from the repository root with [Elan](https://github.com/leanprover/elan), Git, Python 3.9 or newer, Tectonic 0.17.0 and `shasum` installed.

```sh
./verify.sh
```

The first build may download Lean, Mathlib and TeX resources. To reuse a matching Lake environment, set `FORMAL_CONJECTURES` to its absolute path. The package pins Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`.

The verifier checks the [public theorem](verification/lean.log), reruns [integer and basis-vector checks](check_dimensions.py) and rebuilds the five-page paper.

The related [Zweiman obstruction](https://github.com/Hwzw/algebra-number-theory-drafts/blob/b84060823a0765d09085c810b809d4e8fbfab21e/papers/P39-matrix-power-counterexamples/manuscript.md) assumes $n=k+1$, outside this range.

The [delivery notes](ENDSTATE_DELIVERY.md) and [research log](WORKLOG.md) describe the scope and supporting checks. AI agents produced the proof, paper and independent review. No priority claim is made.
