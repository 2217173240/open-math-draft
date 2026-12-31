# Publication review for Han’s Conjecture 2.11

**Prior announcement.** D. Bhattacharjee [announced this result in row 20](https://github.com/anaxia-research/ten-conjectures-combinatorics/blob/4489536cfd2b861c784489a49f5b81e938f0051b/Forty_Conjectures/README.md#L32) of the *Proof of Forty Conjectures* project. The [earlier version of the announcement](https://github.com/anaxia-research/ten-conjectures-combinatorics/pull/3) appeared on 29 December 2026. The entry gives a method outline and says the proofs will follow. This repository makes no claim of priority.

This supplements the [referee report](AUDIT_ENDSTATE.md). The report’s original search missed the announcement. On 30 December 2026 UTC we checked the current and previous names of the closure map, its public branches and the changes in pull requests [3](https://github.com/anaxia-research/ten-conjectures-combinatorics/pull/3) and [4](https://github.com/anaxia-research/ten-conjectures-combinatorics/pull/4). The directory at commit `4489536c` contains only the README. We found no accessible full proof of E2 in those materials. The outline mentions grafting, Stern’s series and a lift modulo four. The proof here uses a quartic moment identity. We cannot compare the full arguments.

## Scope of the search on 30 December 2026

| Source | What was checked |
| --- | --- |
| [arXiv](https://arxiv.org/abs/2612.42464v1) and the web | The API returned v1. Searches used the paper identifier, Conjecture 2.11, E2, slope two, the quadratic and the title of the announced article. |
| [Author’s manuscript](https://github.com/GuoniuHan/mahlerhankel/blob/6029029c000933f10a6c16752549b6304736d0b7/mahlerhankel.pdf) | Page 274 lists the conjecture separately from Theorem E5. The [E.5 data](https://github.com/GuoniuHan/mahlerhankel/blob/6029029c000933f10a6c16752549b6304736d0b7/opencasesb2.txt#L7573-L7577) include the representative. We also searched the author’s ten companion manuscripts. |
| [OEIS](https://oeis.org/) | No sequence number is attached to E2. JSON queries for the paper ID, “Mahler Hankel” and the quadratic returned no relevant resolution. |
| GitHub repositories and code | Searched globally for `2612.42464` and `mahlerhankel`, then examined related manuscripts and the closure map directly. GitHub search did not index all relevant material. |
| [Left to Solve](https://github.com/lefttosolve2/open-math-agents) | Searched the problems API for the ID, “Mahler” and “Hankel”. Checked issues and pull requests in all states for the ID, `mahlerhankel` and “Mahler products”. |
| [TruReTuring](https://github.com/the-omega-institute/trureturing) | Checked issues and pull requests in all states for the same three expressions. |
| [Luminary Oddities](https://research.luminaryoddities.org/papers) and [Hexagon](https://hexagonmath.org/sitemap.xml) | Examined the paper index, Mahler search and all three December sitemaps. The Hankel entries concerned other problems. |
| [blakestone-x/math](https://github.com/blakestone-x/math/tree/52d1e880f47481df288e66d3feae0d245851dca0/Number-Theory) | The recursive root listing was truncated. We retrieved the complete Number-Theory subtree and examined the related Han manuscripts. They address different results, including Conjectures 2.13, 2.14, 2.19 and 2.20. |
| [isitsolved journal](https://github.com/isitsolved/journal), [Lean receipts](https://github.com/isitsolved/lean-receipts) and [solved conjectures](https://github.com/1337isnot1337/solved-conjectures) | Checked complete path listings at `344ffb66`, `6923c6a0` and `93982869`, plus a scoped Mahler code search of the first two. |

These are dated search results. They cannot establish that no other proof exists. The Lean theorem and the checks of its assumptions are independent of this bibliographic search.
