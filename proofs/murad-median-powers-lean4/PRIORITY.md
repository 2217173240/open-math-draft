# Prior-art record, 30 December 2026

I found no public proof or counterexample answering the entire median question. This is a search result with the limits below. It does not establish priority.

## Primary text and companions

The [live arXiv record](https://arxiv.org/abs/2612.47043) and single-ID API response give v1, submitted on 27 December. I downloaded the unversioned source archive through the required HTTP proxy. Its SHA-256 is `58cf05484df5aa976e6a07c17ef484ef5df18495c975ae446e92df04343a069c`. Both the archive and the extracted main.tex match the supplied copy. The extracted TeX hash is `ed8ed93a263cd358ac6baff2cbd4d073c4b50d9db90bbf187452244ca9a865c3`.

The latest article still asks the question at lines 2778–79. Lines 103–14 specify the infinite family and allow side extensions. Lines 134–36 define the excluded case by its conic. The main classification concerns a different power sum. Section 12.1 transfers the quadratic and quartic invariants and rules out sixth powers of the medians. It leaves the general median question open.

The author search has 12 returned records, with the target newest. The topic search returned the Chapple–Euler paper. Each of the six current arXiv PDFs was byte-compared with the corresponding audited copy before using that copy's text. The download log gives each edition and equality check. I checked the following items.

| Source | What it establishes or discusses |
| --- | --- |
| [2603.00001v3](https://arxiv.org/abs/2603.00001v3) | Section 6 relates the sum of power-circle areas to the sum of squared medians. |
| [2603.28822v2](https://arxiv.org/abs/2603.28822v2) | Corollary 4.3 concerns squared median lengths. The symmetric polynomial framework is relevant to the pencil. |
| [2607.28653v2](https://arxiv.org/abs/2607.28653v2) | Affine averaging and quadratic median invariants for odd polygons between homothetic ellipses. |
| [2608.11208v2](https://arxiv.org/abs/2608.11208v2) | Symmetric vertex parametrization and admissible conic geometry. |
| [Tran 2611.20477v1](https://arxiv.org/abs/2611.20477v1) | Tangent lengths and invariants between circles. |

The manuscript lists *Power Circles and Power Sums of Odd-Sided Poncelet Polygons* as in preparation at lines 2909–11. I found no public copy in the web results, author search, ORCID works, Crossref title and author query or DataCite exact title search. The two Preprints.org landing pages gave HTTP 403. Crossref metadata for 202607.1243 and 202607.1485 matches the affine and symmetric papers. Direct citation probes are incomplete. OpenAlex returned HTTP 404 and Semantic Scholar HTTP 429. Initial arXiv API batch calls returned HTTP 429 or timed out, and the single-ID retry succeeded. I relied on current arXiv documents over older versions indexed by general search engines.

## Other gates

The nine-source searches used the preliminary research records as leads. This release omits local collectors and raw network responses.

| Gate | Evidence and outcome |
| --- | --- |
| OEIS | No sequence identifier is involved. |
| Global GitHub repositories and code | Identifier and keyword repository searches were empty. The REST code search with the bare numerical identifier returned six unrelated numeric datasets or notes, with its incomplete flag clear. The quoted phrase and Lean searches gave zero. Both CLI queries gave zero, so the broader REST output was inspected as well. |
| Left to Solve | Checked all-state PR searches and direct HTTP/1.1 API queries. The ID, Poncelet, median powers and author searches covered 151, 3, 1,281 and 2 result slots respectively. The three Poncelet titles concern other questions. Code search in this repository gave zero. Its statement tree covered 60,197 paths. Its large proof and reduction listings truncated at 100,000 and 60,423 entries. The local HEAD has different SHAs and supplies a supplementary 90,552-path scan only. The lib request succeeded on retry. |
| TrureTuring | All-state issues and PRs plus the actual Blueprint, Library, Problems, D5, Evidence and Golden trees were searched. All six trees were untruncated. The wider keyword hit Chouikha is about cyclic polygon area. |
| Luminary Oddities and Hexagon | Checked the live Luminary sitemap, paper index, Hexagon sitemap and all seven child maps. There were 1,732 and 13,788 locations respectively. Searches by ID, author, Poncelet and the median phrase gave no matching work. |
| blakestone-x/math | Checked the root and actual Geometry, Algebraic Geometry, Computational Geometry, Convex Geometry, Discrete Geometry, Metric Geometry, Random Geometry, Rational Geometry, Analysis and Formal Lean subtrees, among others. All requested relevant subtrees were untruncated. Geometry alone had 3,923 paths. The scoped code retry also returned zero. |
| isitsolved/journal and lean-receipts | Both full trees were untruncated, with 12,784 and 26,979 paths. The scoped searches and tree names showed no matching proof. Also checked 26,082 paths of 1337isnot1337/solved-conjectures. |

The GitHub search log, retained tree checks, supplementary subtree checks, retry log, arXiv and mirror log and catalog log preserve the successes and limitations. The initial tree runner stopped on a truncated ancillary listing. The supplemental run records truncation explicitly. A failed or incomplete query has not been counted as a negative result.
