# Antichain closure reconstruction

**Yes.** For every two finite series-parallel orders P and Q, equality of the constant-in-w specialization Φ(P;1/w,1,x,y,w) and its counterpart for Q is equivalent to order isomorphism. The surviving terms are exactly the antichains A, each weighted by x to the size of its inclusive downset and y to the size of its inclusive upset. The empty antichain contributes one.

[Four-page paper](paper/antichains.pdf) · [TeX](paper/antichains.tex) · [Lean proof](Solution_Full.lean) · [Kernel output](verification/lean.log) · [Priority audit](PRIORITY.md) · [Worklog and failed variants](WORKLOG.md)

## Proof

For a disjoint union the polynomials multiply. In an ordinal sum all nonempty antichains stay in one block. With sizes a and b this gives
\[
F_{L\oplus R}=1+y^b(F_L-1)+x^a(F_R-1).
\]
A cut is visible as the absence of a nonempty term in the rectangle of first exponent at most a and second exponent at most b. The two x ranges then recover both block polynomials.

To handle equal products of component polynomials, take U to be the maximum of the two boundaries at which one exponent is 1. Swap coordinates if needed to realize (1,U). Every nontrivial component has an ordinal cut with each side smaller than U. Consequently grading each term by Ui−j leaves at most one nonempty monomial per component per grade. Across components two terms in the same grade have first exponents equal or adjacent.

Use x=WT^U and y=1/T. A component g containing (1,U) has constant-in-T coefficient 1+cW. At W=−1/c every nonzero difference of component polynomials has a nonvanishing evaluated lowest T coefficient. Equal first exponents give different multiplicities, while adjacent ones have opposite signs. If g divides the product of the opposite components, it divides the product of their differences from g. Lowest coefficients multiply, forcing an exactly equal component. Cancellation and induction complete the reconstruction.

## Verification

Run [`./verify.sh`](verify.sh) from the repository root with the [documented prerequisites](README.md). The script checks the proof with Lean 4.33.1, compares the dependency reports and [exact counterchecks](verification/test_bridge.py) with their reference output, and rebuilds the paper using Tectonic.

The original submission check completed on 2026-12-30 at 09:56:36 UTC. All four public results in namespace AntichainClosure have [only the three permitted dependencies](verification/lean.log), with no warnings. See the [Tectonic transcript](verification/tectonic.log) and [rebuilt paper](paper/antichains.pdf).

| Lean result | Scope |
| --- | --- |
| [projection](Solution_Full.lean#L276) | Convex-subset coefficient multiset equals the antichain multiset |
| [antichain_reconstruction](Solution_Full.lean#L995) | Reconstruction and converse for these multisets |
| [antichain_formula](Solution_Full.lean#L1053) | Literal w coefficient in the nested polynomial ring equals the antichain sum |
| [george_yeats](Solution_Full.lean#L1062) | Literal w coefficient equality iff a nonempty order-isomorphism type |

The SP predicate uses disjoint and ordinal splits on finite carriers exactly as in the [source](https://arxiv.org/src/2610.23399v1). The source class starts with one point. The paper observes that adjoining the empty order is immediate. The Lean statement uses the source class.

## Priority and limits

I found no earlier public settlement of this fixed specialization in the inspected sources. [He](https://worldresearchstate.com/research/papers/WRS-P003254/v/1/) supplies the support observation for cuts in a proof using an extremum statistic. [TrureTuring #23240](https://github.com/the-omega-institute/trureturing/issues/23240) proves a different sufficient specialization. The [audit](PRIORITY.md) records coverage through 09:58:38 UTC, incomplete citation indexes, a timeout on the large OMA proofs inventory, and the difference between full path scans and selective text reads. This is provisional evidence of priority. The [independent review](AUDIT_ENDSTATE.md) records subsequent checks.
