# C71 · Median powers on Poncelet triangles

**ENDSTATE_COMPLETE_LEAN**

**No.** Outside the concentric half-radius circle, an infinite family as in Murad's definition can have constant \(J_p\), for \(p>0\), only if \(p=2\) or \(p=4\). This answers the question immediately after Corollary 12.1 in [arXiv:2612.47043v1](https://arxiv.org/abs/2612.47043v1), TeX lines 2778–79.

## Deliverables

- [Standalone Lean proof](Solution_Full.lean#L1564) with public theorem `MedianPowers.median_power_classification` and [axiom report](verification/lean.log).
- [Six-page paper](paper/median_powers.pdf) and [self-contained source](paper/median_powers.tex). The [Tectonic transcript](verification/tectonic.log) records the build.
- [Work log](WORKLOG.md), [independent exact checks](check_exact.py), [check transcript](verification/numerical.log) and [preliminary test transcript](verification/wave9c.log).
- [Prior-art checks](PRIORITY.md), including version evidence, queries, actual subject-tree scans and access limitations.

## What the theorem quantifies over

The [definitions](Solution_Full.lean#L35) use the principal-axis normal form of an arbitrary nondegenerate real central conic admitting real contacts. In units of the outer radius, the conic has centre \(m\) and equation \(X^2/A+Y^2/B=1\) in coordinates relative to \(m\). Here \(A>0\), \(B\ne0\) and \(B\le A\). This covers ellipses with the major axis first, circles with \(A=B\), and hyperbolas with \(B<0\). The actual plane coordinates are \(O+Rd z\) with arbitrary centre \(O\), radius \(R>0\) and unit principal direction \(d\). The exclusion is exactly \(m=0,\ A=B=1/4\).

`Tangent` requires a finite point \((X,Y)\) satisfying the conic equation and requires both endpoints to satisfy the tangent equation there. No segment-membership condition occurs. The sides of a triangle cannot be asymptotes because the contact point must exist. `Invariant` requires an infinite set of distinct unordered triples of actual points, each with three such tangencies and the same real sum of powers of distances to midpoints. This is equivalent to the existence of an arbitrary infinite subfamily at that level. There is no smoothness, genericity, caustic placement, auxiliary identity or arithmetic restriction on the exponent in the hypotheses.

## Proof map

1. [Finite tangency and cubic pencil](Solution_Full.lean#L99). The dual equation and symmetric parametrization follow from the contact equations. The [same-vertices lemma](Solution_Full.lean#L1538) proves that equal vertex products give equal unordered triples.
2. [Rational median at a marked vertex](Solution_Full.lean#L236). The other two vertices are given by a quadratic. The distinguished squared double median has a [simple pole](Solution_Full.lean#L324) in every case outside the excluded conic.
3. [Analytic phase propagation](Solution_Full.lean#L563) and [compactness](Solution_Full.lean#L802). The limiting triangle cannot collapse entirely, and the marked vertex can be chosen so that the remaining pair is distinct. Local phase comparison and positivity give a single-valued holomorphic first summand. Pullback by the exponential at the simple pole forces \(p/2\) to be integral.
4. [Cubic moment identities](Solution_Full.lean#L1259) and [monotone recurrence](Solution_Full.lean#L982). The normalized moment is strictly decreasing in \(U\) at fixed positive \(S\) throughout the needed range, including non-geometric reflected parameters. [Reflection](Solution_Full.lean#L1433) and [surjectivity](Solution_Full.lean#L1482) give an unrestricted quadratic identity.
5. [Quadratic obstruction](Solution_Full.lean#L1114). If the moment index is at least three, the leading coefficient forces \(c>2/3\). Differentiation at the two roots forces \(P(S)\ge cS^2/2>S^2/3\) for positive \(S\), contrary to the [inequality for an actual triangle](Solution_Full.lean#L1283). This removes the draft's cyclotomic case split.
6. [Physical scaling and conclusion](Solution_Full.lean#L1548). All parts feed the single public result. The paper also illustrates extension contact with an explicit hyperbola. This illustration is independent of the Lean theorem and is not a premise.

## Validation

Run the following commands from this directory.

```sh
./verify.sh
```

The serialized verifier exited 0 under Lean 4.33.1. It acquired the prescribed directory lock, ran `lake env lean` on the absolute proof path in the requested prebuilt formal-conjectures environment and released its own lock. The only Lean output was

```text
'MedianPowers.median_power_classification' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Tectonic 0.17.0 produced six pages with zero warnings. All page renders were inspected. The scripts and [versions](verification/versions.log) record the local environment.

## Scope of verification

This is the solver’s report. See the [referee report](AUDIT_ENDSTATE.md) for the independent review. The live arXiv source and five companion PDFs were checked. I found no competing resolution. Citation indexing was incomplete, two Preprints.org landing pages returned HTTP 403, and two very large ancillary GitHub directory listings truncated. These limits are recorded in [PRIORITY.md](PRIORITY.md).
