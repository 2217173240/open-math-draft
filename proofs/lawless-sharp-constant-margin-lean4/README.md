# A sharp disk comparison and a finite formula for the extremal margin

[Paper](paper/lawless.pdf) · [Lean source](Solution_Full.lean) · [Independent review](AUDIT_ENDSTATE.md)

For an ordered split $N=m+k$ with $m,k\ge1$, the sharp disk comparison constant is $\sqrt{2+2m/(k(N-1))}-1$. The extremal margin at a given radius is the least value on a finite set of endpoints and real polynomial roots. These resolve the two optimizations in [Lawless, Problem 4](https://arxiv.org/pdf/2612.43618v1#page=31).

The [sharp constant](Solution_Full.lean#L1295) and the [global minimum](Solution_Full.lean#L1647) include attainment. The real-root description is an exact mathematical formula. The Lean result uses real polynomial root sets. It gives no executable root finder. The paper also derives the normalization from the original integral and bounds the list by $2N$ candidates per split. The search found no verified author repository for additional material, and supplemental citation services were incomplete.

## Reproduction

Run the following from the repository root with [Elan](https://github.com/leanprover/elan), Git, Python 3.9 or newer, Tectonic 0.17.0 and `shasum` installed.

```sh
./verify.sh
```

The first build may download Lean, Mathlib and TeX resources. To reuse a matching Lake environment, set `FORMAL_CONJECTURES` to its absolute path. The package pins Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`.

The verifier checks [100 theorems](verification/lean.log), runs [exact arithmetic tests](checks.py) including 2,160 complex normalizations and 45 pole cases, and rebuilds the five-page paper.

The [delivery notes](ENDSTATE_DELIVERY.md) and [research log](WORKLOG.md) describe the scope and supporting checks. AI agents produced the proof, paper and independent review. No priority claim is made.
