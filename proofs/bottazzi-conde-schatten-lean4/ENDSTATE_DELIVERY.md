# DISPROVED_LEAN

The universal trace assertion in Eriksson §6 Q1 and Bottazzi–Conde 4.18(c) is false. The full nonquadratic Schatten classification in dimensions at least three is also proved in Lean. These results do not decide the two-dimensional trace endpoint.

## Statements and proof files

Write \(M_p(X)=((|X|^p+|X^*|^p)/2)^{1/p}\) with \(|X|=(X^*X)^{1/2}\), and \(F_{p,q}(X)=\|M_p(X)\|_q\). The ambient matrices are complex. At \(p=3/2\), take

\[
X_\pm=\begin{pmatrix}0&1&0\\0&0&1024\\1&\pm15/4&0\end{pmatrix},\qquad
X_0=(X_++X_-)/2.
\]

Each endpoint lies more than \(193/2550>3/40\) below the midpoint for \(F_{3/2,1}\). The strict triangle excess exceeds \(3/20\). In fact the proof covers the full trace failure for \(n\ge3,\ 1<p<2\). More generally,

\[
Q_n(p)=\{p\}\quad(n\ge3,\ 1\le p<\infty,\ p\ne2).
\]

Thus 4.18(a) has a positive answer with exactly one component, (b) has a negative answer, and (c) fails as a universal claim. The cases \(p=1\) and \(p>2\) have prior proofs in the literature. They are included in this proof for completeness.

| Result | Location in [Solution_Full.lean](Solution_Full.lean) |
| --- | --- |
| Original positive operator modulus, powered mean and trace norm | lines 25–55 and `traceNorm_coe` at 1379 |
| Matrix functional calculus, homogeneity, spectral Jensen weights | lines 57–170 |
| Both Gram eigenbases, exact scalar powers and rational gap | lines 173–354 |
| Fixed witness and universal refutation | `endpoint_gap`, `exact_violation`, `trace_not_admissible`, `not_universally_admissible` at 357–389 |
| Isometric zero padding, finite Schatten norms, Euclidean operator norm | lines 393–533 |
| Subquadratic exclusion including infinity and trace in every dimension at least three | `necessary`, `trace_failure`, `operator_failure` at 785–840 |
| Sufficiency via Hermitian dilation and a convex unit ball | `self_admissible`, `finite_classification` at 1022–1043 |
| Superquadratic exclusions and combined finite/infinite theorems | lines 1045–1375 |
| Set including the top element, singleton and interval conclusions | `Q_eq_singleton`, `Q_interval`, `no_nondegenerate_Q_three` at 1384–1415 |

The fixed matrices and their two orientations come from the preliminary algebra search notes. I checked their Gram products and powered spectra directly. The proof of classification here uses finite diagonal order bounds from two-row Gram matrices and elementary powers, avoiding asymptotic expansions. The real functional calculus, spectral weights, zero block, homogeneity, and trace comparison are theorems in the file. No scalar formula for the witness or Schatten inequality is assumed. The paper and formal proof differ slightly in their derivation of monotonicity for powers below one, as described in [WORKLOG.md](WORKLOG.md).

## Validation

Run `./verify.sh` from this directory. See the [reproduction instructions](README.md#reproduction) for the pinned environment.

- The [Lean output](verification/lean.log) records 15 public theorems and exactly `[propext, Classical.choice, Quot.sound]` for each, with no warnings. [audit.py](audit.py) checks the public results against the actual output.
- [exact_check.py](exact_check.py) uses only rational arithmetic as a redundant check of both powered Gram matrices, the fourth-power identities, the means and the rational comparisons. See [output](verification/numerical.log).
- [Self-contained paper](paper/main.pdf), [TeX](paper/main.tex), [Tectonic output](verification/tectonic.log) and regenerated TeX log. Five pages, no warnings or bad boxes. All five rendered pages were visually checked.
- [SHA-256 checksums](verification/SHA256SUMS) cover the Lean file, TeX and PDF. The PDF creation timestamp may change upon recompilation.

This is the solver’s account. The [referee report](AUDIT_ENDSTATE.md) covers the independent audit.

## Prior work and search limits

Search date was 30 December 2026 in Singapore. I found no earlier resolution of the intermediate trace question or intermediate singleton classification in the inspected sources. This is a bounded search result, without a claim of exhaustive priority.

1. The latest [Bottazzi–Conde arXiv record](https://arxiv.org/abs/2612.45539) and API both returned v1 dated 28 December. Downloaded source matched the [source TeX](https://arxiv.org/src/2612.45539v1) byte for byte. See lines 66–109, 256–275 and 1555–1571. Author API searches and exact-title arXiv web searches identified this paper. The exact phrase query on the power-mean symmetric moduli yielded one result. The joint symmetric-modulus/Schatten search also returned Zhang's different sharp-constant problem. General web and cited-title searches found adjacent work, including the earlier [Eriksson record](https://airr.science/papers/ARR-2026-3SF00MJFXJ81ZA83/) and [Hexagon 2612.01739](https://hexagonmath.org/pdf/2612.01739v1) on arithmetic moduli. One broader arXiv API query timed out and another was rate-limited. OpenAlex and DataCite gave 404, Semantic Scholar gave 429, so I could not verify a complete citing-paper list.
2. I read [Eriksson, 14 December](https://airr.science/papers/ARR-2026-3SF00MJFXJ81ZA83/), including §6 Q1. The live AIRR PDF matched exactly. Its obstruction at \(p>2q\) leaves \(q=1,\ 1<p<2\) untreated. I read the [15 December follow-up](https://github.com/lluiseriksson/symmetric-modulus-norm-rigidity/blob/e07f27d025ce591c7b392e0f6a5be74283707b44/paper/main.tex), including §7 Q1(ii). Its current GitHub TeX matched the downloaded source. The complete 27-path source tree, recent author repositories, owner-scoped searches and AIRR linear-algebra and operator-theory lists were inspected. The follow-up explicitly leaves the intermediate trace case open. No authenticated GitHub identity for the two arXiv authors was inferred from name matches alone.
3. No OEIS identifier is involved. Global GitHub repository, code and raw search API queries included the arXiv identifier, authors, power-mean symmetric terminology and paired symmetric-modulus/Schatten terms. Exact-title misses were checked against actual directories. The [a1ua result](https://github.com/a1ua/bourin-zhang-conj87-lean4/tree/cc54d582541e1e5920c3cc413426548152fff556) gives operator failure and \(p>2q\). The [mxym proof](https://github.com/mxym/math/tree/4f932874789a131b1f911b867889d58cc6b07958/research/power-symmetric-modulus-norm) includes a related large-entry argument and direct four-dimensional operator-norm examples. It explicitly distinguishes the individual outer-norm question. Its operator obstruction does not give the intermediate trace violation. The MI-09, Carptopus and Zer0codestuff sources instead compare the arithmetic modulus of a sum with the sum of the individual arithmetic moduli.
4. I checked all-state PRs for `lefttosolve2/open-math-agents` and the direct HTTP/1.1 problems API. The five API searches returned 152, 0, 22, 37 and 1 records respectively, all within the requested page and with no exact subject match. I checked the separate statements, research, content, evidence, proofs and reductions trees. The live statements listing contained 60,193 paths, and the untruncated reductions listing 76,793. The proof directory's recursive listing truncated at 54,119 entries. Later full-list requests failed with a stream cancellation, 502 and 504. The older local tree and scoped code search supplement this incomplete listing. No exhaustive proof-directory claim is made.
5. TrureTuring issue and PR searches, the actual Blueprint, D5, Library and Problems subtrees and adjacent records were checked. Issues 38533, 38399 and 38447 concern different constants. I also checked the full OpenProblemsInNLA matrix-inequalities-and-norms subtree, including MI-09, and the separate results subtree at Zer0codestuff.
6. Luminary Oddities' sitemap, paper index and site searches returned unrelated adjacent hits. Hexagon's sitemap index and all seven components were inspected. Its arithmetic-modulus paper 2612.01739 deals with a different functional.
7. Scoped searches and actual Git trees covered blakestone-x/math (including the full Analysis and Linear-Algebra subtrees), isitsolved/journal, isitsolved/lean-receipts and 1337isnot1337/solved-conjectures. The Kelvin eigenvalue, normal-block fourth moment, Arveson–Douglas Schatten and crossed-Heinz entries were separate questions.

The release omits raw third-party responses and network logs. The verification of the mathematics can run offline once the dependencies are installed.
