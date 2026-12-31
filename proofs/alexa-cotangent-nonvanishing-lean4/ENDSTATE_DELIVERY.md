# ENDSTATE_COMPLETE_LEAN · Alexa, Remark 1

**Yes.** For a finite simple quadrilateral, at either finite fixed point of the Möbius involution exchanging opposite vertices, the signed cotangent sum is nonzero whenever all four signed fan areas are nonzero. The stronger result is
\[
 S\,N>0,\qquad
 S=\sum_i t_i,\quad t_i=2A_i,\quad
 N=\sum_i |z_{i+1}-z_i|^2\prod_{j\ne i}t_j.
\]
This holds even at collapsed fan triangles. When all terms are defined,
\(2\ell\prod_i t_i=N\). Thus the sign of \(\ell\) is the sign of \(S\prod_i t_i\).
Reversing the boundary orientation negates the answer. A zero fan area is unique when it occurs and causes a genuine pole. The point at infinity in the parallelogram case lies outside the finite fan formula.

**Deliverables** · [Four-page paper](paper/cotangents.pdf) · [TeX](paper/cotangents.tex) · [Lean](Solution_Full.lean) · [Verifier](verify.sh) · [Lean output](verification/lean.log) · [Exact checks](verification/numerical.log) · [Priority investigation](PRIORITY.md) · [Work log](WORKLOG.md)

## Correspondence with the question

* Author's source, lines 90–107 uses oriented fan areas and a strictly positive kernel. Lines 193–209 give the sum in squared-edge form. The paper explicitly allows a straight angle. [Remark 1](https://arxiv.org/pdf/2609.00917v1#page=10) is the question answered. The prior formal stationarity theorem requires both nonzero areas and nonzero sum.
* [Lean definitions](Solution_Full.lean#L15) use four complex numbers, pairwise distinctness and disjointness of both pairs of closed opposite segments, quantified over real parameters in the unit interval. No convexity, turn signs, orientation, diagonal choice, positive area, kernel membership or noncollinearity assumption occurs. The [diagonal argument](Solution_Full.lean#L62) proves the needed orientation condition, including the all-collinear exclusion.
* [Fixed](Solution_Full.lean#L39) is exactly the paper's fractional map at a finite argument, with denominator nonzero. [The proof](Solution_Full.lean#L150) excludes corners and derives the parallelogram identity. The quantified point is arbitrary. The paper verifies the map, its roots and the converse, so no branch choice is implicit.
* [Inversion and Gram computation](Solution_Full.lean#L176) transport the two original triangle turns on one diagonal through positive scale factors. Their same-sign product excludes collinear inverses and forces the sign of the numerator via equation (7) of the paper. The [three public results](Solution_Full.lean#L315) are `Alexa.numerator_sign`, `Alexa.cotSum_sign` and `Alexa.cotSum_ne_zero`. The sign of the cleared numerator is formalized even at poles. Their local blow-up and the explicit examples are proved in the paper and checked arithmetically where applicable. This is a standalone coordinate formalization of the refinement, with no dependency on the DeepMind project.
* In the convex example, \(\ell(0)=-7/4\) and \(\ell(-i/3)=28/5\). A separate convex example has a pole at which Lean's totalized division would give zero. The [exact checker](verification/checks.py) also tests crossed, collinear, nonfixed, straight-angle and reversed controls. The enumeration checks 2,008 finite fixed points.

## Verification and scope

Run `./verify.sh` as described in the [README](README.md). The verifier checks [3 theorem reports](verification/lean.log), compares [the exact arithmetic](verification/checks.py) with [the reference output](verification/numerical.log) and rebuilds the 4-page paper.

The [priority investigation](PRIORITY.md) records earlier work and source limits.
