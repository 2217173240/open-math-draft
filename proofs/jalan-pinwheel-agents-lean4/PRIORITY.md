# Priority and source checks for Jalan, Problem 3

> This record describes the original submission. The release includes the proof, paper and selected evidence. Local search caches and working directories are omitted. Use [the release verifier](verify.sh) for reproduction.

All checks here concern fixed **label count**, with arbitrary multiplicities,
positive integral minimum separations and an assignment at every time.
The search date is 30 December 2026 in Singapore. No earlier full solution
to this question was found in the completed checks. The searches cannot
establish absolute priority. In particular the two citation indexes below
could not supply citing records, and GitHub truncated some broad trees.

## Original statements and closest work

- [Jalan, 2612.45509v1](https://arxiv.org/abs/2612.45509v1). The live
  history checked twice showed only v1, submitted 24 December. The latest
  PDF and the TeX member of the source tarball were compared with the
  supplied versions using `cmp`, with no differences. The relevant TeX is
  [lines 101–145](https://arxiv.org/src/2612.45509v1),
  [the conditional corollary](https://arxiv.org/src/2612.45509v1)
  and [Problem 3](https://arxiv.org/src/2612.45509v1).
  The existing result for a power-of-two **window** is not the assertion
  for a fixed number of labels. The paper states the latter for up to
  three labels and conditionally when the critical horizon equals that power.
- [Jalan, 2612.00099v1](https://arxiv.org/abs/2612.00099v1), also still v1,
  Conjecture 8.1 counts different period values, and permits arbitrarily
  many agents with each value. The lower family has \(r-1+z\) labels for
  \(r\) distinct periods. As \(z\to\infty\) its last team's density tends
  to \(2^{1-r}\), whereas the last term here is \(1/(2^{r-1}+1)\).
  [AFTD's Dec 3 reduction](https://rainwangphy.github.io/aftd-platform/blog/2026-12-03-arxiv-2612-00099/)
  and [Dec 4 OP-2742](https://rainwangphy.github.io/aftd-platform/blog/2026-12-04-op-2742/)
  concern that earlier conjecture. The latter's two-sided transfer and the
  bound actually needed here are proved in our single Lean file. Its
  [public code](https://github.com/rainwangphy/aftd-platform/tree/8a38053f7f9ee1b12ba6527bc95718fb3f1aa0c5/lean/AFTD/Kb/Tcs)
  was checked at the same HEAD twice. Full tree
  and direct TCS tree have 45,758 and 18,738
  entries respectively, both untruncated. See [hashes](verification/aftd-sources.txt).
- The AFTD predicate is one-sided. Its no-two theorem has no restriction
  on the number of distinct values. Its separate threshold theorem concerns
  an infimum. The inclusive statement needed in the supplied alternative
  route appears inside
  [PinwheelCoverThresholdUpperBound.lean](https://github.com/rainwangphy/aftd-platform/blob/8a38053f7f9ee1b12ba6527bc95718fb3f1aa0c5/lean/AFTD/Kb/Tcs/PinwheelCoverThresholdUpperBound.lean#L254)
  as `all_upper`, instantiated with the three-team result at line 294.
  We inspected that argument but do not invoke it or the large five-type
  certificate. We instead replay the single scale-nine proof, keeping the
  input correction in the integer reduction.
- The [Ma–Zhang manuscript](https://doi.org/10.5281/zenodo.25610209)
  dated 24 December uses the weights \(1/(L(a-1)+1)\) after compression.
  [Section 3 of its source](https://github.com/mathesis-papers/10.5281-zenodo.25610207-sharp-density-bounds-after-compression-and-an-alternative-proof-of-aftd-and/blob/8070e50d2671485bd1d7537eb3295ee7abfeba16/manuscript/note.tex#L111)
  caps the number of distinct **added** periods. Its terminal contribution
  \(1/(2^{r-1}L)\) comes from a team of unbounded multiplicity. It does not
  give the finite-label comparison proved here. [Zixuan He](https://doi.org/10.5281/zenodo.24809160)
  also describes a distinct-period result, even though the threshold there
  is denoted by theta. For this item we inspected DataCite's extended
  description and formula. [TrureTuring PR 44276](https://github.com/the-omega-institute/trureturing/pull/44276)
  concerns the four-distinct-period classification.
- Checked the original ruler obstruction in [Kawamura–Soejima](https://arxiv.org/abs/1411.6853),
  source `patrol.tex` lines 1267–1298. Checked the insertion
  direction and bounded-period framework of
  [Kawamura–Kobayashi v3](https://arxiv.org/abs/2510.06533v3), source
  `arXivv2.tex` lines 269–299 and 357–376. The optimal unrestricted
  density result, also in [Mishra](https://arxiv.org/abs/2510.22060),
  does not by itself yield a finite-\(k\) upper bound \(S_k\).
  We also checked the [solver](https://github.com/a7kawamura/pinwheel_solver)
  and [Mishra's code](https://github.com/ahanbm/optimal-dpp). No appeal
  to the unrestricted optimal density theorem is needed.

## Checks against the nine-platform protocol

See search commands, tree log,
follow-ups, retries,
site requests, resolved data,
supplement and last checks.
Times and shas are recorded in these files. Only subject hits and counts
were retained for most trees. A zero count means no matching path or
query result for the stated search. It is not a complete content review.

1. **arXiv and web.** The API ID request,
   author query and
   topic query returned live records. The
   exact-author search found the two Jalan papers above. Web queries on
   the arXiv ID, title, fixed number of agents, ruler instance, densest
   unschedulable instance, discretized point patrolling and OP-2742 found
   indexing pages, prior unrestricted results and the distinct-period
   work above. Zenodo and DataCite were queried by exact ID and phrase.
   The phrase gave six and fourteen records including versions. The
   OpenAlex DOI lookup returned 404, its filter retry returned 429, and
   Semantic Scholar returned 429 on both the title and citations endpoints.
   Hence no zero-citation inference is justified.
2. **OEIS.** No OEIS identifier occurs in the problem, the source formulas
   or the necessary input. The conditional A-number check does not apply.
3. **GitHub repositories.** Queried the ID, quoted topic, and author
   with topic. Reviewed the four topic hits
   and their actual trees. They concern added period types, three types
   with a minimum, or fixed-visit problems. A full-name search
   returned two candidate logins. Neither first
   nor second had a public repository
   identified with these papers. Identity of those users is unconfirmed.
4. **GitHub code.** Global ID, “densest unschedulable”, “pinwheel
   covering” with “ruler”, “ruler instance” with “pinwheel”, and “finite horizons” with “pinwheel” each
   returned zero after retry. The combined scoped ID searches returned
   zero. Code search was rate-limited on some initial attempts.
5. **Left to Solve.** Queried all PR states by ID and phrase, both
   empty. The direct HTTP/1.1 API requests for the ID, pinwheel covering,
   author, pinwheel and discretized point patrolling returned respectively
   153, 1, 0, 2 and 2,138 candidates. All pages were checked by ID,
   title and relevant terms. The site tokenizes short strings broadly.
   Nothing matched the target. The statements tree
   and proposal tree were complete.
   The root recursion, proofs recursion and nonrecursive proofs catalog
   truncated, the last at 100,000 files. We therefore also ran
   scoped code search and inspected the
   content hits. The closest scheduling item
   [MO 264961](https://mathoverflow.net/questions/264961) has maximum-gap
   constraints. Other results concern geometry, tilings and binary squares.
6. **TrureTuring.** All-state issues and PRs were queried by ID and topic.
   The root recursion truncated, so checked the direct
   Blueprint combinatorics and
   Lean combinatorics trees, respectively
   12,409 and 10,712 entries, and the actual four-period subdirectory.
   The problem list and manuscript concerned four types. The other issue
   concerned fixed visits.
7. **Luminary and Hexagon.** Retrieved Luminary's paper index and sitemap
   (1,732 locations), and all seven Hexagon child sitemaps (13,792
   locations including four site pages). Queries used the same five terms
   as Left to Solve. Luminary returned no entries. Hexagon had three hits
   for “pinwheel” alone, two tiling questions and a four-real-period
   scheduling paper with lower visit requirements.
8. **blakestone-x/math.** Searched the code and directly fetched untruncated
   Algorithms, Combinatorics, Complexity-Theory, Computer-Science,
   Discrete-Mathematics, Formal-Lean, Graph-Theory, Optimization,
   Theoretical-Computer-Science and Graph-Algorithms
   subtrees. The two matching graph-algorithm folders address PSPACE
   completeness and hardness near the universal guarantee. The Optimization
   paper concerns two visits. Neither type of result gives this maximum.
9. **isitsolved and an additional archive.** Queried both code indexes
   and retrieved journal papers
   and Lean receipts directly.
   The four scoped hits concern
   [minimum-period packing](https://isitsolved.com/journal/2c2052efb131).
   No covering theorem with the requested quantifier was present. The
   separate solved-conjectures tree and
   Lean subtree returned
   unrelated surname matches only. Their “pinwheel” code search was empty.

The source audit supplied with the task already proposed the induction
and comparison. This record distinguishes verification of that proposal
from authorship of it. There has been no independent audit of this delivery.
