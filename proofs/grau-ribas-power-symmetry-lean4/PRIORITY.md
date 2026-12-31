# Priority search for the two-exponent equality

**30 December 2026, Singapore.** I found no earlier resolution in the public records examined. The paper was submitted the previous day. The searches have indexing and access limits, so they cannot establish publication priority.

The search covered the sources listed below. Logs with timestamps use UTC. The Wave 9b records were leads. I queried the live services, including the subject trees and the author's own site. All identifiers below refer to the ring problem unless a different subject is stated.

## Source, author and literature

* The [current abstract](https://arxiv.org/abs/2612.46269) and Atom result showed only [v1](https://arxiv.org/abs/2612.46269v1), submitted 29 December at 09:20:54 UTC. Requests for v2 and v3 returned 404. The fresh v1 archive equals the supplied archive. The checks of its contents and of the TeX are in the work log.
* The arXiv author results and surname variant each returned eight papers, with the target newest. The category query found three relevant entries. The two companions concern [quaternion counts](https://arxiv.org/abs/2612.46262v1) and [classification at order 256](https://arxiv.org/abs/2611.19962v1). Neither supplies the universal implication. The exact phrase search found the target and a 2007 paper on Ore extensions. The wider reversible-rings search returned 16 results with the target first. An arXiv search by exact ID redirects to the abstract, so it is not a citation search. The general-web queries and result links include the title, ID, author, power symmetry, two-sided zero-product terminology and site-restricted searches. No direct solution surfaced. Earlier results on permuting zero products of a fixed number of unrestricted factors have different hypotheses.
* From the [author's home page](https://www.unioviedo.es/grau/) I followed [Research](https://www.unioviedo.es/grau/investigacion.htm), the [publication gallery](https://www.unioviedo.es/grau/articulos.html), [University of Oviedo](https://portalinvestigacion.uniovi.es/investigadores/217869/publicaciones), [ORCID](https://orcid.org/0000-0001-7954-4067) and [MathOverflow](https://mathoverflow.net/users/168671/grau-ribas). The gallery uses image links and its last item dates from 2020. The university page listed 93 publications through 2025. The ORCID data had 70 groups. ORCID's researcher URL leads back to the same home page. Zenodo's ORCID search located one unrelated software deposit and its ID search returned zero. The Stack Exchange API returned 19 questions with no next page and no target. Documat was also retrieved. I found no attributable GitHub account via the name and login variants in the search log.
* The source checks and follow-up log record incomplete services. The DOI returned 404 from OpenAlex, Crossref and DataCite. A DataCite ID text search gave zero, OpenAlex title search and Semantic Scholar returned 429, and Google Scholar returned 429. The MathOverflow profile returned 403, recovered via its API. Some arXiv Atom searches returned 429, while both the exact ID and author/category queries succeeded. The recent and monthly math.RA listings were behind the live author and abstract pages. I extracted 281 titles across three monthly pages even though the first advertised 285. Those lists omit the target too and do not establish absence. No direct citation count can be inferred.
* **OEIS** is inapplicable. The primary TeX and PDF text contain no A-number or OEIS reference. Unrelated number-sequence hits on author searches do not supply a sequence for this ring problem.

## GitHub and proof platforms

| Search | Result and evidence |
|---|---|
| Global repositories, all-state issues and pull requests | Repository queries by ID, author, reversible rings and k-symmetric rings returned zero. Additional global issues including PRs gave zero for the ID and two phrases. |
| Global code | Queries used the ID, title phrase, author with reversible rings, power-symmetric terminology, a Lean identifier and the defining monomials. Each REST query returned `incomplete_results = false`. The two ID occurrences are unrelated numerical data. The monomial hits are a transport CSV and a multiple T-values paper. No relevant hit. |
| Open Math Agents | All-state PR queries on the ID and both ring phrases were empty. Three author hits concern OEIS entries. |
| Left to Solve | The paginated search covered 4,707 results counting cross-query overlap. The six totals were 153, 19, 1,873, 48, 2,600 and 14. Per query all IDs were distinct and counts matched the advertised totals. The snapshot was 05:06:09 UTC. No target match in the returned records. Requests used direct HTTP/1.1. |
| TrureTuring | Both issue and PR queries covered all states. The four author hits were unrelated, as were the path matches in 136,097 entries. I fetched both the algebra certificates and S3 Algebra directly. The ideal-product hit counts tuples of ideals in finite commutative rings. |
| Luminary Oddities and Hexagon | Index and search records cover 1,732 Luminary sitemap locations, 855 paper links and all seven child sitemaps of Hexagon with 13,780 distinct locations. Each of the six terms used at Left to Solve also returned zero at each site. Numeric sitemap IDs alone cannot identify such a result. |
| Blakestone | Scoped search returned zero. I also checked the actual Algebra trees as described below. |
| Is It Solved | Scoped search returned zero. The journal had 12,784 paths and the Lean receipts had 26,979. The only pattern hits concern a prime race and an Erdős problem. |
| Other trees | Also screened solved-conjectures, mxym, Carptopus and KnowledgeSense. The power-symmetric modulus folder in mxym concerns matrix norms. |

### Direct Algebra checks

I resolved the root of [blakestone-x/math](https://github.com/blakestone-x/math) without recursion, located the exact Algebra child SHA, then requested its whole recursive tree. The initial branch had 1,068 paths. At 05:17:22 UTC the root was `789fcc4e28e55f040230c890ce07586a05fedd30`. The Algebra tree at `437155837dd2305edc85071a1a87969716489e80` had 1,092 entries in 110 project folders. I also traversed the entire pinned repository, filling the truncated response with direct requests for subtrees and checking the Algebra path-to-SHA mapping against the separate request. This fresh traversal covered 77,987 distinct paths independently of the earlier Wave snapshot.

At 05:18:32 UTC a newer root at `28ccb093a297b9bfbbcf0aa15df99073f249f7b3` led to Algebra at `fe43145fd4e5d12c4fc933bd00ce3e92646a07d9`, with 1,096 entries and 111 project folders. The new project concerns generalized torsion. Neither the inspected project names nor the path scan showed a related answer. These are public path and indexed code checks. They do not examine the contents of every unindexed blob.

The delivery refresh at 05:20:38 UTC resolved root `4c25638970b9bc401963fecc2fdb7dc1e0d1161c` and Algebra `2bd2eb2c56e424da24c66364a66a289a178bb3cf`. The latter was untruncated with 1,101 paths under 112 projects. The sole changed project since the preceding check concerns Brauer classes. The arXiv history still had only v1. The page had gained a link for the very same ancillary verification script in the archived source.

## Reproduction and limits

The source is available as the [versioned archive](https://arxiv.org/src/2612.46269v1). The work log identifies its SHA-256 digest. Search terms included the arXiv identifier, the author's name, the title, “power-symmetric” and “k-symmetric” with “reversible rings”. GitHub issue and pull request searches included all states. For a repository returning a truncated recursive tree, the subject tree was read independently at its recorded revision. These results describe a time-limited search. Raw search responses and local caches are omitted from the public package.

The initial optional global issue query used an unsupported CLI flag. I corrected it to `--include-prs` and retried successfully. One supplementary scoped code query was rate limited and succeeded after reset. The [independent review](AUDIT_ENDSTATE.md) reports its own checks.
