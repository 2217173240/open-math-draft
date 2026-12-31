# Bounded literature check on 30 December 2026

The search followed the workspace's nine-platform priority protocol. It found no prior solution of the specified endpoint. Negative results have limits, especially for a paper announced the previous day. No claim of exhaustive priority follows from this check.

| Platform | Query and outcome |
|---|---|
| arXiv | [Abstract](https://arxiv.org/abs/2612.46422), export API by ID, and math author listings for Khamseh, A and Safarpour, S S. All showed only v1 of this paper and neither author listing showed a later paper. The first API requests hit a timeout and a 429. A retry by ID succeeded. |
| OEIS | No sequence identifier occurs in the problem. |
| Global GitHub repositories | ID, title keywords and Ohba number. One related-sounding Alon–Tarsi project concerns a different graph parameter. |
| Global GitHub code | ID, title and source name. The ID hits were a daily research digest and three numeric coincidences. The source-name search succeeded on retry. The combined author-keyword query received HTTP 403 initially and returned no hits on retry. |
| Open Math Agents and Left to Solve | All-state PRs by ID, Ohba, Khamseh. Direct HTTP/1.1 API queries by the same terms. The two Ohba results concerned the original Ohba conjecture and its Erdős–Rubin–Taylor variant. The numeric API search had unrelated hits and was not treated as exact. |
| TrureTuring | All-state issues and PRs by ID, Ohba and Khamseh. Hits concern online colouring, Alon–Tarsi or tree problems. |
| Luminary and Hexagon | Luminary sitemap, paper and graph theory indices. Hexagon sitemap index and sitewide ID, author and Ohba queries. Only an unrelated online Ohba result appeared. |
| blakestone-x/math | Scoped GitHub code search for the ID. Zero hits after the rate limit reset. |
| isitsolved/journal and isitsolved/lean-receipts | Both repositories searched separately for the ID. Zero hits after the rate limit reset. |

Web searches used the ID, title with both authors, the two author names together with Ohba, and the exact Ohba number for complete bipartite graphs with part of size three. No citing preprint resolving the question surfaced. The search returned [Cano et al.](https://arxiv.org/abs/2403.06291) and results on other Ohba variants. The v1 primary source explicitly credits Cano et al. for the upper family. The new issue is the matching universal lower bound.

See the [independent audit](AUDIT_ENDSTATE.md) for additional evidence and limitations.
