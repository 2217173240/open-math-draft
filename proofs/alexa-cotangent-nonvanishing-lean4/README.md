# Nonvanishing of the signed cotangent sum at fixed points

[Paper](paper/cotangents.pdf) · [Lean source](Solution_Full.lean) · [Independent review](AUDIT_ENDSTATE.md)

[Alexa, Remark 1](https://arxiv.org/pdf/2609.00917v1#page=10) asks whether the signed cotangent sum can be zero at a fixed point of the Möbius map exchanging opposite corners of a simple quadrilateral.

At **either finite fixed point**, the sum is [nonzero whenever defined](Solution_Full.lean#L338). For counterclockwise orientation its sign is the sign of the product of the four oriented fan areas. Straight angles are allowed. At a zero area the cleared numerator still has strict sign, so the point is a pole. The point at infinity is outside the finite formula.

A convex control example has values $-7/4$ and $28/5$ at its two fixed points. The sign can change even for a convex quadrilateral.

The earlier [DeepMind formalization](https://github.com/google-deepmind/formal-papers-2026/blob/f9d1bd914e884d4f49573abc7aa3f2ba82fec413/arxiv/2609.00917/Papers/arxiv_2609_00917/MobiusInvolution.lean#L753-L785) establishes related stationarity results under a nonvanishing assumption. The result here discharges that assumption on simple quadrilaterals with defined finite sums. The statement excludes the separate polytope question.

## Reproduction

Run `./verify.sh` with Elan, Git, Python 3.10 or later, Tectonic 0.17.0 and `shasum` available. The first build may fetch Lean, Mathlib and TeX resources. To reuse a matching environment set `FORMAL_CONJECTURES` to its absolute path. Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474` are pinned.

The verifier checks [3 theorem reports](verification/lean.log), compares [the exact arithmetic](verification/checks.py) with [the reference output](verification/numerical.log) and rebuilds the 4-page paper. See [the proof map](ENDSTATE_DELIVERY.md) and [the research log](WORKLOG.md) for details, including the [priority search](PRIORITY.md). AI agents produced the proof, paper and independent review. No priority claim is made.
