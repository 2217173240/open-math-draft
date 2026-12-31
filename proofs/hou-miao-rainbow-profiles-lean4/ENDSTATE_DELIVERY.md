# ENDSTATE_COMPLETE_LEAN

Hou and Miao, [Problem 3.1, p. 8](https://arxiv.org/pdf/2612.38967v1#page=8), asks for the exact uniform rainbow threshold on finite simple graphs of maximum degree at most \(k\). The answer here is an **exact finite recurrence** for every \(k\ge3,\ 1\le m\le n\). It can be expensive to evaluate.

[Six-page paper](paper/profiles.pdf) · [Self-contained TeX](paper/profiles.tex) · [Lean proof](Solution_Full.lean) · [Run checks](verify.sh) · [Check output](verification/lean.log) · [Derivations and priority](WORKLOG.md)

## Answer

Set \(r=m-1\). The threshold is the first \(N\) between \(m\) and \((k+1)r+1\) for which the obstruction test in equations (2)–(6) of the paper rejects. The test ranges over at most \(h\) individually labelled locations and an additive profile of \(a\) further vertices, with
\[
h+a\le\min(Nn,r(n+k)),\qquad a\ge n,\qquad N+n-2r\le h\le ka.
\]

The reduction takes out an entire independent set. For each of its vertices, a column records row memberships and the neighbour set left in the core. Sums count row sizes, degree use and the number of vertices simultaneously available to any fixed core choice and any set of indices. A Hall minimum converts these counts into the precise demands that must contain a core edge. A capacity recursion discharges these demands. Reversing the recursion and decomposing the sum creates one graph of the required degree, a distinct vertex for each column occurrence and every indexed row, including repetitions. No graphs occur in the finite test.

The support bound comes from a maximal rainbow. The second structural restriction uses the fact that every nonempty subfamily of a bad family expands by at least \(n-m+1\) vertices beyond its number of labels. Page 5 gives a quantitative saving against enumerating all hosts on \(Nn\) vertices. At \(k=n=m=d\), a pruned version takes \(2^{O(d^3\log d)}\) bit operations, whereas even for disjoint rows of a known obstructed length there are \(2^{\Omega(d^4\log d)}\) admissible labelled hosts at that order. No practical running-time guarantee is intended.

## Formal scope

| Result in RainbowProfiles | Content |
|---|---|
| [support_bound](Solution_Full.lean#L165), [expansion](Solution_Full.lean#L197), [outside_bound](Solution_Full.lean#L241) | Order and width restrictions for arbitrary obstructions |
| [discharge_iff](Solution_Full.lean#L500) | Exact realizability of all unhit demands at once |
| [profiles_iff](Solution_Full.lean#L577), [demand_iff](Solution_Full.lean#L718) | Sumset decomposition and the simultaneous Hall test |
| [lift_test](Solution_Full.lean#L820), [criterion](Solution_Full.lean#L895) | Reconstruction and equivalence to the universal guarantee |
| [problem_3_1](Solution_Full.lean#L937), [problem_3_1_fin](Solution_Full.lean#L950) | Least threshold on all finite types and on numbered vertices, with both injections explicit |

The [certificate](Solution_Full.lean#L806) uses finite profiles, size bounds, local capacities and the decreasing recurrence. The [answer](Solution_Full.lean#L931) takes the infimum of a nonempty bounded set of natural numbers. The Lean definitions use classical finite sets. [Python](verification/countercheck.py) implements the recurrence for bounded checks. The complexity comparison, shortcuts and examples are separate paper arguments.

## Evidence and limitations

- [Lean log](verification/lean.log) and [verification run](verification/lean.log) from 2026-12-30 09:29:53–09:31:39 UTC. Lean 4.33.1, exit zero, no warnings. All ten public results use only propext, Classical.choice and Quot.sound. The script calls the serialized check in the prebuilt workspace with the absolute source path.
- [Test output](verification/numerical.log) includes the independent rank comparison on 761 hosts, 480 additional demand tests and 1728 small exhaustive capacity cases. Individual degrees between incidence types fail to determine the result. The 3-regular six-by-six control on page 6 gives maximum rainbow sizes four and six with identical such degrees.
- Build script, [Tectonic output](verification/tectonic.log), engine log and PDF metadata. Six pages rendered and inspected, with zero warnings or bad boxes.
- The [work log](WORKLOG.md) records all nine sources, extra repositories, aliases, full-text and delta checks. The primary TeX remained identical at 09:31:27 UTC and White's public record was unchanged at 09:31:25. No earlier complete solution surfaced. Citation access was incomplete, including an OpenAlex 429. Indexing lag and unexamined historical branch contents preclude a priority guarantee. No independent audit or publication is claimed.
