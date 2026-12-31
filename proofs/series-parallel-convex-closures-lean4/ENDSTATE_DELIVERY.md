# ENDSTATE_COMPLETE_LEAN · Convex subsets of series-parallel posets

**Yes.** For any two finite series-parallel posets, equality of
\(\Phi(P;1,1,x,y,z)\) is equivalent to order isomorphism. This includes the empty order. The statement is the first specific three-variable question after Corollary 3.6 in [George and Yeats, arXiv:2610.23399v1](https://arxiv.org/abs/2610.23399v1), [source line 418](https://arxiv.org/src/2610.23399v1).

[Four-page paper](paper/closures.pdf) · [TeX](paper/closures.tex) · [Lean proof](Solution_Full.lean#L1196) · [Verification transcript](verification/lean.log) · [Priority record](PRIORITY.md) · [Work log](WORKLOG.md)

## What is formalized

The final theorem `ConvexSP.source_distinguishes` quantifies over two arbitrary types with finite partial orders. Its two hypotheses say precisely that the universal finite sets are series-parallel. Its conclusion compares the evaluated source polynomials in \(\mathbb Q[x,y,z]\) if and only if there exists an order isomorphism between the types. Coefficients are exact counts. No representation tree, canonical-form premise, factorization premise or size limit appears.

| Proof stage | Lean location |
|---|---|
| Interval test on the entire powerset, inclusive closures and the two extrema | [Lines 300–356](Solution_Full.lean#L300) |
| Literal five-input evaluation at \((1,1,X_0,X_1,X_2)\) | [Lines 1188–1201](Solution_Full.lean#L1188) |
| Reversible regrading, coefficient witnesses and total degree | [Lines 380–471](Solution_Full.lean#L380) |
| Actual parallel and ordinal splits, induced suborders and product bijection | [Lines 501–652](Solution_Full.lean#L501) |
| Arbitrary signed factors and equal-degree obstruction | [Lines 181–289](Solution_Full.lean#L181) |
| Crossing pair and irreducibility for any nonempty ordinal operands | [Lines 674–767](Solution_Full.lean#L674) |
| Cut realization and separate lower and upper projections | [Lines 779–925](Solution_Full.lean#L779) |
| Matching one prime at a time, gluing and induction on size | [Lines 936–1112](Solution_Full.lean#L936) |
| Transport of all statistics along an order isomorphism | [Lines 1116–1178](Solution_Full.lean#L1116) |

The proof regrades each exponent triple to \((d-c,u-c,c)\). The sum of these exponents is the number of points covered by the two closures. At a nontrivial ordinal cut of sizes \(a,b\), the full-degree crossing pair has exponents \((a-1,b-1,2)\). Any proposed factorization splits that term into two leading singleton terms with both closure exponents below the cut bounds. Such singleton terms must cancel in the product. Each occurs in both factors, forcing equal degrees. Choosing an extreme one makes its doubled exponent receive exactly one contribution, a strictly negative square. This contradicts the actual counts. The paper gives this argument directly and the Lean proof keeps arbitrary nonzero rational factor constants.

## Checks and replay

[The portable script](verify.sh) reruns the Lean proof and [exact checks](verification/counterchecks.py) and rebuilds the paper. The [Lean transcript](verification/lean.log) covers fifteen theorems. Each uses only propext, Classical.choice and Quot.sound. [The direct checks](verification/numerical.log) cover signed factors and the truncation example.

## Prior work and limitations

The broader existence question was already settled. [TrureTuring 23240](https://github.com/the-omega-institute/trureturing/issues/23240) retains the maximal count and size. [Zixuan He](https://worldresearchstate.com/research/papers/WRS-P003254/v/1/) retains the maximal count or its dual and omits size. The present specialization deletes both extremum counts and retains size. The two-coordinate extraction and cut detection are credited in the paper.

The [search record](PRIORITY.md) identifies the exact versions and times, including the 09:08–09:09 UTC closing checks. No prior full resolution of this exact projection was found. Citation-index gaps, unstable broad queries, text-index omissions and unexamined historical branch bodies limit that conclusion. See the [independent review](AUDIT_ENDSTATE.md) for a separate assessment.
