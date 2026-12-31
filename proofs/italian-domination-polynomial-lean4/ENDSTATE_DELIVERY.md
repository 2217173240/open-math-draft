# ENDSTATE_COMPLETE_LEAN · Shao–Zhao, §9, last direction

[Eight-page proof](paper/italian.pdf) · [TeX](paper/italian.tex) · [Standalone Lean](Solution_Full.lean) · [Offline replay](verify.sh) · [Replay log](verification/lean.log) · [Worklog and priority evidence](WORKLOG.md)

**Question.** Pingping Shao and Chengye Zhao, [arXiv:2610.00108v1](https://arxiv.org/abs/2610.00108v1), [TeX line 1056](https://arxiv.org/pdf/2610.00108v1#page=29), §9, p. 29. Which nonisomorphic finite simple graphs share the same Italian domination polynomial? This is an unnumbered research direction. The authors do not assert that the ordinary domination polynomial follows.

## Answer for arbitrary graphs

Count the ordinary dominating sets of the fixed graph by their numbers of free and marked members. A member is marked if it is the sole neighbour in the set of at least one outside vertex. The table counts that member once. Let \(F_G(U,W)\) be the generating polynomial with \(U\) for free members and \(W\) for marked members.

The Italian polynomials agree exactly when \(F_G-F_H\) is divisible over the integers by \(R=(U-W)^2-W\). Thus the only invisible differences are the integer sums of translates of a single four-cell relation. For any given pair, eliminate each row \(a\ge2\) in descending order. Remove its entry \(z\) at \((a,b)\) and add \(2z,-z,z\) to \((a-1,b+1),(a-2,b+2),(a-2,b+1)\), respectively. Both final rows must vanish. This uses ordinary neighbourhood data and at most \(2^n\) candidate supports per graph.

The equivalent nonnegative certificate uses \(L=U^2+W^2\) and \(K=2UW+W\). There exist nonnegative integer tables \(P,N\) with
\[
 F_G+KP+LN=F_H+LP+KN .
\]
The signed quotient is unique. The paper bounds the possible certificate cells by \(i+2j\le n-4\). Padding is allowed and the auxiliary tables need not come from graphs.

**Nine vertices separate the invariants.** The two graphs on pp. 3–4 satisfy \(F_A-F_B=(U^2+W)R\), so their Italian counts agree at every weight, and \(D_A-D_B=-z^2-z^3\) for ordinary domination. This also proves nonisomorphism. Their ordinary domination numbers are three and two. No minimality claim is made. A second example in the paper has equal ordinary and Italian polynomials but unequal tables, with difference \(-2(U-W)^2R\).

**Component classification.** For any graph whose complement has maximum degree two or less, the paper classifies all partners among unrestricted graphs by the common order and six complement statistics. These are isolated vertices, isolated edges, degree-two vertices, four-cycles, six-cycles, and vertices with exactly two vertices at distance two. It proves recognition, sufficiency and recovery, including the small orders separately. For example the complements of \(P_n\) and \(P_{n-5}+C_5\) collide for every \(n\ge9\). This is a separate structural consequence of the general answer.

## Scope of verification

| Lean result in namespace Italian | Content |
|---|---|
| [coeff_poly](Solution_Full.lean#L37) | Exact cardinality of weight-\(k\) functions from the open-neighbourhood rule |
| [support_expansion](Solution_Full.lean#L179) | Direct support bijection and all-weight expansion |
| [collision_iff](Solution_Full.lean#L246) | Both directions of the integer criterion on arbitrary finite simple graphs |
| [nonnegative_iff](Solution_Full.lean#L315) | Both directions with two coefficientwise nonnegative tables |
| [Nine.profile_difference](Solution_Full.lean#L589) | Exact private-neighbour table difference of the two explicit graphs |
| [Nine.same_italian](Solution_Full.lean#L604) | Equality for every natural weight |
| [Nine.different_ordinary](Solution_Full.lean#L608) | Exact ordinary domination polynomial difference |
| [Nine.nonisomorphic](Solution_Full.lean#L615) | No simple graph isomorphism exists |

The two concrete graphs are defined by their nine adjacency masks. The proof checks symmetry and looplessness, proves that the 512 masks are bijective with all subsets, proves the meaning of the bit tests, and certifies an exact integer identity by kernel reduction. The base-1024 encoding is proved injective on multiplicities by a no-carry argument. The certificate trusts no enumerator, oracle or external result.

[Reproduction instructions](README.md) describe the portable tools. The verifier checks [8 theorem reports](verification/lean.log), compares [the exact arithmetic](verification/countercheck.py) with [the reference output](verification/numerical.log) and rebuilds the 8-page paper.

The quotient support bound, dense-family theorem, extra pair and minimum dominating-set sizes are mathematical or independently computed supplements. They are outside the eight Lean theorem statements. [countercheck.py](verification/countercheck.py) and [the output](verification/numerical.log) check every labelled graph up to order five, all four examples by direct ternary labels, and all complement component types through order eleven by support counts, with direct labels through order nine. At the requested boundaries, all 29 types of order seven and 46 of order eight gave distinct polynomials.

## Priority

All four citations counted by OpenAlex were matched by distinct forward records explicitly listing the source. They are Ma–Zhang's cycle formulas and Schubr's substitution, shape and reconstruction papers. Schubr's [Remark 3.3](https://doi.org/10.5281/zenodo.25646376) records a through-seven calculation. The nine-vertex example answers the separate extension question. Schubr's [reconstruction result](https://doi.org/10.5281/zenodo.25640551) addresses paths, cycles and particular unions. The marked set already appears as \(a_1(S)\) in [Beaton–Brown](https://arxiv.org/pdf/2008.06531#page=6). [He, Lemma 1](https://worldresearchstate.com/research/papers/WRS-P013817/v/1/paper.pdf#page=2) gives the forced-label observation for minimum weights on restrained supports.

The [priority log](WORKLOG.md) records the nine-platform pass, exact timestamps, immutable snapshots, full topic and branch checks, WRS page postings, citation closure and source versions. The source was still v1 at 09:36:31 UTC on 30 December 2026. No full earlier public answer was found in these checks. The reverse citation endpoint was throttled, institutional pages were not fully accessible, and two unrelated WRS records lack full text. This is a bounded priority finding. See the [completed independent review](AUDIT_ENDSTATE.md) for the later checks and citation limits.

Cabrera Martínez and Rodríguez-Velázquez call the marked members *weak defenders*. Their [2021 strong-differential theorem](https://doi.org/10.1007/s00009-021-01866-7) uses the same split to determine the minimum Italian weight. The criterion here compares the counts at every weight.
