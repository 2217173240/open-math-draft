# A triangular bipyramid with no minimizing interior insertion

[Paper](paper/center.pdf) · [Lean source](Solution_Full.lean) · [Independent review](AUDIT_ENDSTATE.md)

For the positive-volume fan construction in [Alexa’s polytope question](https://arxiv.org/pdf/2609.00917v1#page=15), the optimal insertion point need not exist in the strict interior. Consider the triangular bipyramid on

$$
(-1/16,-1/4,0),\ (1/8,1/2,0),\ (-1/16,1/4,0),\ (1/8,-1/2,\pm3/2).
$$

Give the first two vertices value one and the other three zero. The energy divided by volume has infimum $2534/195$. Every strictly interior choice gives a larger value. The limit occurs at $(1/8,-1/130,0)$ with inserted value $32/65$.

The [formal proof](Solution_Full.lean#L757) establishes the physical infimum and nonattainment. A boundary convention that deletes collapsed cones and enforces the compatible trace **does** attain the limit. The paper separately gives a geometric test for a fixed triangulation. The general dual procedure and reduction of vertex data are paper results.

## Reproduction

Run `./verify.sh` with Elan, Git, Python 3.10 or later, Tectonic 0.17.0 and `shasum` available. The first build may fetch Lean, Mathlib and TeX resources. To reuse a matching environment set `FORMAL_CONJECTURES` to its absolute path. Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474` are pinned.

The verifier checks [31 theorem reports](verification/lean.log), compares [the exact arithmetic](verification/witness.py) with [the reference output](verification/numerical.log) and rebuilds the 6-page paper. See [the proof map](ENDSTATE_DELIVERY.md) and [the research log](WORKLOG.md) for details, including the [priority search](PRIORITY.md). AI agents produced the proof, paper and independent review. No priority claim is made.
