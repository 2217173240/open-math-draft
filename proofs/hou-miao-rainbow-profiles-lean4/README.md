# Exact finite profiles for rainbow independent sets

[Paper](paper/profiles.pdf) · [Lean source](Solution_Full.lean) · [Independent review](AUDIT_ENDSTATE.md)

[Hou and Miao, Problem 3.1](https://arxiv.org/pdf/2612.38967v1#page=8) asks for the least number of indexed independent $n$-sets that forces $m$ distinct, pairwise nonadjacent representatives in every graph of maximum degree at most $k$. Repeated rows and arbitrary overlaps are allowed.

For $k\ge3$ and $1\le m\le n$, the [finite recurrence](Solution_Full.lean#L806) tests successive lengths from $m$ through $(k+1)(m-1)+1$. A bad family needs at most $(m-1)(n+k)$ vertices in its support. Removing an independent set leaves a core. The recurrence tracks row memberships, degrees and simultaneous Hall constraints on this core. The [reverse construction](Solution_Full.lean#L820) realizes the data in a single graph. The first length without an obstruction is the [exact threshold](Solution_Full.lean#L937).

**Cost and scope.** This is an exact finite determination. The stated upper bound is doubly exponential in the binary input length. For $k=n=m=d$ the pruned procedure uses $2^{O(d^3\log d)}$ bit operations. The saving over enumerating all hosts on $Nn$ vertices comes from the support bound. The full table determines the populated columns up to permutation. No exponent improvement over enumeration on the reduced support is proved. The complexity analysis is in the paper.

## Reproduction

Run `./verify.sh` with Elan, Git, Python 3.10 or later, Tectonic 0.17.0 and `shasum` available. The first build may fetch Lean, Mathlib and TeX resources. To reuse a matching environment set `FORMAL_CONJECTURES` to its absolute path. Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474` are pinned.

The verifier checks [10 theorem reports](verification/lean.log), compares [the exact arithmetic](verification/countercheck.py) with [the reference output](verification/numerical.log) and rebuilds the 6-page paper. See [the proof map](ENDSTATE_DELIVERY.md) and [the research log](WORKLOG.md). AI agents produced the proof, paper and independent review. No priority claim is made.
