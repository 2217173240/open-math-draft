# Maximum unschedulable density for a fixed number of agents

[Paper](paper/ruler.pdf) · [Lean source](Solution_Full.lean) · [Independent review](AUDIT_ENDSTATE.md)

For every $k\ge 0$, the **maximum density of an unschedulable list of $k$ labeled agents** is $\sum_{j=0}^{k-1}1/(2^j+1)$. The ruler instance with periods $2^j+1$ attains it. This answers [Jalan Problem 3](https://arxiv.org/pdf/2612.45509v1#page=9).

Equal periods count as separate labels. Schedules run on all integers. The [formal result](Solution_Full.lean#L1248) proves attainment and the upper bound, leaving the classification of ties open.

## Reproduction

Run the following from the repository root with [Elan](https://github.com/leanprover/elan), Git, Python 3.9 or newer, Tectonic 0.17.0 and `shasum` installed.

```sh
./verify.sh
```

The first build may download Lean, Mathlib and TeX resources. To reuse a matching Lake environment, set `FORMAL_CONJECTURES` to its absolute path. The package pins Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`.

The verifier checks [70 public theorems](verification/lean.log), compares [3,003 short lists](sanity.py), verifies the [calendar and partition data](paper/check.py) embedded in the TeX and rebuilds the six-page paper. Run `python3 -B audit_support/independent.py` for an independent check of 6,129 instances and the entire reduced domain of 1,166,803,109 nonempty sorted tuples.

The proof incorporates the [AFTD contributors’ OP-2742 code](https://github.com/rainwangphy/aftd-platform/tree/8a38053f7f9ee1b12ba6527bc95718fb3f1aa0c5/lean/AFTD/Kb/Tcs) under its [MIT license](AFTD-LICENSE.txt). See the [upstream hashes](verification/aftd-sources.txt) and [prior work](PRIORITY.md). Their earlier bound counts distinct period values. The present maximum fixes the number of agents.

The [delivery notes](ENDSTATE_DELIVERY.md) and [research log](WORKLOG.md) describe the scope and supporting checks. AI agents produced the proof, paper and independent review. No priority claim is made.
