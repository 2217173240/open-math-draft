# Worklog for c75

> This record describes the original submission. The release includes the proof, paper and selected evidence. Local search caches and working directories are omitted. Use [the release verifier](verify.sh) for reproduction.

## 30 December 2026, Singapore

- Read the supplied primary TeX, especially 101–146, 163–170, 183–189,
  232–237, 258–271 and 394–410. The domain is arbitrary lists of positive
  integer periods. Equality of agents means equality of labels. A schedule
  covers all integers. The stated corollary ranges over k ≥ 1, and the
  definitions also give a natural k = 0 case. Problem 1 is outside this task.
- Rechecked the latest arXiv histories, downloaded both Jalan sources and PDFs,
  and compared the Problem 3 source and PDF byte for byte with the supplied
  ones. The current source is v1. Ran the platform checks in priority/ with
  the requested routes. The OpenAlex DOI request returned 404 and Semantic Scholar
  throttled. Search evidence and limits are recorded separately.
- Read the public AFTD OP-2742 writeup and checked the actual TCS subtree at
  8a38053f7f9ee1b12ba6527bc95718fb3f1aa0c5. The project uses Lean 4.33.1.
  The header and repository licensing check found MIT for the needed slice.
  The downloaded files match the live tree's blob IDs. The closest other
  source, Ma and Zhang, studies the number of distinct *added periods*,
  allowing the last team arbitrary multiplicity. Its formula has a larger
  final term than the one for labelled agents.
- The suggested prefix identity is correct. For L = 2 the coefficient is
  2/((2-v)(2-u)), nonincreasing in position for nonincreasing u and v. The
  induction below peels off the *last* position, bounds the weighted prefix
  difference using that last coefficient, and uses nonnegativity of the full
  prefix difference. Restricting a list does not identify repeated labels.
- Simplified the no-two argument. The public proof drops a nonnegative term
  in PinwheelBoxes2742.generic. Retaining it proves that a failure with all
  periods in [3,M] has D + 1/max(9,M-1) < 30221/24480. Hence we need
  only the one scale-nine certificate. For k = n+1 ≥ 4, a largest period at
  least 2^n+1 is handled by deletion and induction. Otherwise take M = 2^n.
  At n = 3,4,5 the correction is 1/9, 1/15, 1/31, respectively, more than
  the excess of the threshold above S_(n+1). At n ≥ 6 even S_7 exceeds the
  threshold. Thus the distinct-period endpoint lemmas in the proposal are
  dispensable, as is any assertion about the critical horizon.
- Prepared assemble.py to inline the MIT source, omit unused imports and
  templates, retain the potential and add an audit directive per public
  theorem. The complete file imports Mathlib only. The final run uses
  the shared lock and never modifies the pinned project.

## Details of the argument and checks

**Prefix estimate.** Write \(E_m=\sum_{i<m}(v_i-u_i)\) and
\(w_i=L/((L-(L-1)v_i)(L-(L-1)u_i))\) for the two decreasing
reciprocal lists. For \(L\ge1\) the denominators are positive, each factor
is at most \(L\), and \(w_i\) is nonincreasing with \(w_i\ge1/L\).
Multiplication expands to the difference of the two transformed terms.
Summation by parts gives
\(w_{n-1}E_n+\sum_{i=1}^{n-1}(w_{i-1}-w_i)E_i\), at least \(E_n/L\).
The empty sum needs no last index. The verified theorem specializes to
\(L=2\), the only case needed. In Lean the induction parameter for the
lower bound on the coefficients has to remain general. This lets the last
coefficient bound the truncated list.

**Why the endpoint route can be bypassed.** I checked that the small
numbers in the proposal do work. For \(k=4,5,6\), the distinct sums from
3 through \(k+2\) are \(19/20,153/140,341/280\). If a period repeats, the
guarantees at \(k-1\) types would be \(13/12,139/120,869/720\).
Each respective pair is below \(S_k\). But the type-count theorem by
itself at \(k\) types is too weak, and an infimum alone does not assert
inclusion of its endpoint. The proof here uses neither the small-type
guarantees nor the infimum argument. In the no-two case the original
maximum gives extra information before folding, enough even at \(k=4\).

**Reduction.** In the AFTD potential proof a period \(p>9\) has weight
\(1/(p-1)\), while a period at most 9 has its usual reciprocal weight.
Let \(v\) be a largest period exceeding 18. If after deleting \(v\) the
maximum is at most 9, the resulting potential \(1/9\) absorbs both old
terms \(2/(v-1)\). Otherwise, for the two largest \(v\ge u>9\), insert
\(c=\min(u,\lceil v/2\rceil)\) in their place. Its weight absorbs
\(2/(v-1)\) and the new potential absorbs \(1/(u-1)\). A cover of the
new list lifts by ignoring \(v\) if \(c=u\), or alternating the two old
labels on consecutive visits to the new one otherwise. Thus we reduce
the number of labels while preserving failure and never decreasing
score. In the bounded range all sizes above 17 are schedulable by
cycling 18 labels. The empty list has insufficient score. At the remaining
sizes the code checks both the words and a proof that their feasible
regions plus the low-score regions exhaust the domain. No oracle supplies
the result of any finite verification.

**Formalization.** Periods are functions on finite indices, so sorting is
a permutation even at ties. The multiset reduction temporarily pairs each
period with an occurrence index and transfers schedules using an injection
into the original fiber. To transfer a one-sided schedule to all integers,
take a nested intersection of the nonempty closed sets of assignments
whose constraints hold starting at time \(-n\). Each pair of coordinates
has a discrete finite codomain. This avoids using an external periodicity
lemma. The ruler lower bound follows by picking successive slots outside
successively larger prefixes on the natural axis.

**Development issues.** Testing just the analytic part first exposed one
orientation of the impossible zero/successor label equality and a missing
generalized coefficient in the prefix induction. Both were corrected.
An initial attempt to check the dependency alone was still waiting on the
shared lock when cancelled, so no duplicate heavy check ran. Targeted
Mathlib imports improved startup and required the finite division and
rational-cast sum modules explicitly. A redundant simp argument in the
ported bag conversion was removed. Short development checks used the
pinned Lean command on files here. No built modules were written to the
project. The complete source was subsequently checked under the shared
lock, with the original decision trees present.

**Results.** The final run of `./verify.sh` succeeded, including all 70
dependency reports (62 from the adapted slice and eight in the Jalan
namespace). No Lean warnings. The source hash in the delivery note
matches the verifier's output. The wall time including lock contention
was 218.59 seconds with 99.02 seconds user CPU and 10.20 seconds system
CPU. The checked file is self-contained apart from prebuilt Mathlib.
The optional reconstruction check `python3 assemble.py --check` also
matched the pinned files and generated declarations exactly.

- `python3 sanity.py` checked a directed rest-state graph for the 3,003
  sorted lists of 0–6 labels and periods 2–9. A reachable directed cycle
  gives a periodic cover. Equal available labels can be exchanged in the
  graph. The search found 1,074 failures including the empty instance.
  It verified the small margins, prefix comparison, and compression
  inequality using exact fractions. This bounded search proves no
  unbounded claim.
- `python3 paper/pack.py` encodes the AFTD calendar masks as explicit
  words by choosing a covering index in each slot. The box trees are
  flattened in preorder. The raw JSON has SHA-256
  `ee191d695f3c087a1361ad3fc786c0d89bbcd1f6140ad561cffa94436128df4b`.
  The second implementation in `paper/check.py` checked cyclic gaps
  and both branches of every cut, with rational arithmetic directly
  on each low-score corner. It found 84,627 slots in the 910 words,
  17,706 cuts, 10,084 insufficient-score leaves and 7,639 calendar leaves.
  This replay uses the same witnesses.
- The first Tectonic pass warned about the unbreakable revision string
  in one reference. Ragged-right bibliography formatting removed the
  underfull line. The final `./paper/build.sh` run and both diagnostic
  logs were clean. I inspected all six pages rendered with Poppler.
- [PRIORITY.md](PRIORITY.md) records the latest-source checks, title and
  ID searches, direct subtrees, related public results, incomplete
  citation checks and limits of any priority inference.
