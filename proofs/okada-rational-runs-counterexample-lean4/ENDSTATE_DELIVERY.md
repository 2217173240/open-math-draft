# Okada 8.2 · Formal correspondence repair

**DISPROVED_LEAN.** The [proof](Solution_Full.lean) identifies the literal count in [Okada’s Conjecture 8.2](https://arxiv.org/pdf/2612.37252v1#page=111) with the stack computation. The source and operational filters agree on every positive length, and the empty word contributes zero. Their counts agree for all lengths. The final statement [`Okada.okada_conjecture_false`](Solution_Full.lean#L2061) negates the assertion over all admissible triples, positive orders and independent strictly increasing row and column maps.

For \((m,p,q)=(3,3,2)\), let \(a_n\) be the literal surplus-zero connected colored count on \((ENENN)^n\). [`source_shifted_negative`](Solution_Full.lean#L2047) gives
\[
  \det(a_{i+j+2})_{0\le i,j<17}<0 .
\]
[`source_counterexample`](Solution_Full.lean#L2051) uses rows 0 through 16 and columns 1 through 17 at the admissible endpoint. Lean verifies the sign. The [paper](paper/okada.pdf#page=3) prints the 508-digit absolute value. The counterexample uses just this minor and leaves the separate strict log-convexity question open.

## Theorem map

An offset \(i\) is source edge \(i+1\). Its pre-edge and post-edge boundaries are \(i\) and \(i+1\). All source definitions can be read against the [primary TeX](https://arxiv.org/src/2612.37252v1).

| Source or proof obligation | Merged Lean file |
|---|---|
| Integer heights and balances, TeX 378–390 and 704–714 | [`height_prefix` and `balance_prefix`](Solution_Full.lean#L1311) prove the two sum and cardinality identities for every prefix. |
| Last eligible boundary and precursor, TeX 429–449 | [`LastBoundary` and `Assigned`](Solution_Full.lean#L1335) include nonnegativity through the north and strict inequality at each later boundary. [`assigned_unique`, `assigned_exists` and `assigned_east`](Solution_Full.lean#L1375) establish uniqueness, existence and the earlier positive east. |
| Fibers, roots, node endpoints, balances and surplus, TeX 635–755 | [`fiber` through `SourceTrace`](Solution_Full.lean#L1347) count occurrences, require a positive complete fiber, take its maximum, require a spanning node, compare both post-edge balances and set the integer surplus to zero. |
| Why the first root closes exactly at the end | [`slot_injective`, `slot_hit` and `fiber_full_iff`](Solution_Full.lean#L1421) identify slots by height. Each is used at its first downcrossing. [`spanning_iff_return`](Solution_Full.lean#L1528) proves both directions, excluding a singleton leaf, early returns and unfinished roots. [`return_node`](Solution_Full.lean#L1522) and [`node_balances_iff_paid`](Solution_Full.lean#L1564) justify testing every north. |
| Suspended balances and actual transitions | [`Frames`](Solution_Full.lean#L1592) certifies the tail at the pre-child boundary. [`top_owner`](Solution_Full.lean#L1647) identifies the next precursor and proves the payment guard. [`east_transition` and `north_transition`](Solution_Full.lean#L1679) handle leaves, arbitrary jumps, overspending, debt, a child's credit plus one and the separate unmerged final test. |
| Grade and color functions, TeX 330–377 | [`Colored` and `colorBox`](Solution_Full.lean#L1778) use natural grades and one-based colors bounded by the binomial coefficient. [`palette` and `chronological`](Solution_Full.lean#L1846) are equivalences. They unpack the original eight codes into all independent colored edge functions in forward order. |
| Pointwise correspondence | [`run_represents` and `final_iff_source`](Solution_Full.lean#L1900) reason directly about the original computation, including failure. [`sourceOK_iff`](Solution_Full.lean#L1939) is the equivalence on the original words. [`chronological_iff`](Solution_Full.lean#L1958) is its statement on arbitrary chronological colored functions. |
| Filtered cardinalities and rational runs, TeX 274–291, 6817–6873 and 6950–6959 | [`sourceCount_eq` and `ctdColCount_eq`](Solution_Full.lean#L1967) transport both cardinalities. [`runPower_lookup` and `period_direction_eq`](Solution_Full.lean#L2006) relate literal concatenation to the original phase. [`ratCtdColCount_eq`](Solution_Full.lean#L2032) holds for every period count. [`source_first_34`](Solution_Full.lean#L2036) transfers the checked samples. |
| Hankel matrix and quantifiers, TeX 7956–7981 | [`sourceMinor_eq`](Solution_Full.lean#L2044) transports every minor at the witness triple, preserving the shift by one. The final three results give the negative minor, the admissible counterexample and the full negation. |

## Reproduction

Run `./verify.sh` from the repository root. This checks the complete source and the [153 dependency reports](verification/lean.log) from 115 theorems and 38 additional declarations. The [controls](controls.py) verify that the original 1,284 lines and their first 65 reports remain unchanged. They also reject nine in-memory mutations of the source or transcript. The [verification log](verification/controls.log) gives the dependency counts.

The [arithmetic replay](crosscheck.py) compares the [literal, stack and divided-difference calculations](counts.py) with the [independent root decomposition](independent.py), including the 34 counts used by the minor. The [orthogonal-polynomial calculation](verification/orthogonal.py) verifies a negative quadratic form for the shifted matrix. The [first-return enumeration](audit_support/excursions.py) uses Newton identities to reproduce the determinant. Run the last program from a temporary directory so its local output file stays separate.

The [paper](paper/okada.pdf), [TeX](paper/okada.tex) and [executable listing](paper/check.py) are unchanged. See the [work log](WORKLOG.md), [independent review](AUDIT_ENDSTATE.md) and [priority record](PRIORITY.md) for scope and search limitations.
