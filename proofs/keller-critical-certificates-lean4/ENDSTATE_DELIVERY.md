# ENDSTATE_COMPLETE_LEAN · Keller Question 8.4

Both parts of [Thomas Michael Keller, arXiv:2612.46338v1, Question 8.4](https://arxiv.org/abs/2612.46338v1) are resolved in [Solution_Full.lean](Solution_Full.lean). The [six-page paper](paper/certificates.pdf) and [self-contained TeX](paper/certificates.tex) give a direct mathematical proof.

## Results

**Which graphs occur.** For a triangle-free 4-critical graph of order n, try each oriented edge xz with d(x) equal to three or four. Remove xz, completing the star to three leaves if required, allowing one fresh vertex. Require triangle-freeness, z far from x, and a coloring with x and z alike and exactly two leaf colors. Each vertex outside the star with color different from x must have a differently colored leaf with which it shares no neighbor. Existing contacts qualify. This is necessary and sufficient. The test needs at most n+1 labels. Every success yields a host on at most n+8 vertices, since one set of seven private vertices protects every remaining far vertex simultaneously.

**Infinite family.** For every natural t, put m=2t+3. The graph on 6t+30 vertices is triangle-free and edge-4-critical. Its marked center has degree four, every vertex outside the closed star satisfies the neighborhood alternative of (H), and the exceptional set is empty. Its canonical seed is exactly the edge deletion. After adding prescribed ring edges, any saturation gives a witnessing MPGC with at least 2t+3 distinct twin classes. This proves existence of suitable saturations, with no claim about every possible choice of added edges. The orders are strictly increasing. The argument addresses neither the host generation conjecture 8.1 nor the far-set bound 8.3.

## Formalization map

The definitions at lines 23–122 encode symmetric graph relations, proper colorings, triangle exclusion, chromatic number four and every edge deletion, maximal goodness by edge inclusion, connected complement via cuts, (S1)–(S3), (H), the empty-exceptional-set case of the canonical seed, and core representatives with distinct induced neighborhoods. The injective map into the augmented host preserves only edges. A saturation uses the same vertex type. The proof uses no minimum-degree assumption on isolated vertices.

| Public theorem in Keller84 | Content |
| --- | --- |
| family_critical | All edge deletions, chromatic upper and lower bounds, simplicity and triangle-freeness |
| family_seed | Marked degree, (H), empty exceptional set and canonical seed |
| infinite_family | Exact order, existence of a saturation, certificate, and twin-free core lower bound |
| certificate_criterion | Oriented occurrence if and only if the local trial succeeds |
| which_graphs | Unmarked criterion |
| finite_criterion | Equivalent trial on at most n+1 finite labels |
| small_host | A witnessing MPGC on at most n+8 vertices |

## Replay and evidence

- Run [./verify.sh](verify.sh) to regenerate the finite witnesses, check [all seven theorems](verification/lean.log), reproduce the [typeset tables](verification/tables.log) and rebuild the [six-page paper](paper/certificates.pdf).
- [WORKLOG.md](WORKLOG.md) records the derivations, a correction to the provisional P2 color row, source checks, reproductions and search limitations. The row abcz=1000 requires E1=21. The kernel checks its own 41 independently generated fixed-edge witnesses. No sampled computation substitutes for the all-parameter proof.

## Limits of the review

No earlier resolution emerged from the searches performed. Keller's 2026 graph6 archive was unavailable without author contact. OpenAlex, Semantic Scholar and MathOverflow were inaccessible for the target requests, and the supplemental flat OMA proof filename listing was truncated. The current subject subtrees, manuscript checks, scoped queries and evidence are summarized in the [work log](WORKLOG.md) and [independent review](AUDIT_ENDSTATE.md).
