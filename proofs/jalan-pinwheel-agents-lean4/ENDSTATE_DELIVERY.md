# ENDSTATE_COMPLETE_LEAN · Jalan Problem 3

**The answer is yes.** For every \(k\ge0\), the maximum density of an
unschedulable list of \(k\) positive integer periods is
\[
                 \theta(k)=S_k=\sum_{j=0}^{k-1}\frac{1}{2^j+1}.
\]
The list \(F_k=(2^j+1)_{j<k}\) attains the maximum. This answers
[Jalan, Problem 3, page 9](https://arxiv.org/pdf/2612.45509v1#page=9),
including all \(k\ge1\) of the density corollary. The empty list has no
schedule and density zero. No bound on periods, distinct values, critical
horizons or multiplicities occurs in the conclusion. The assertion is
attainment and maximality. It does not require a classification of ties.

## Proof and artifacts

- [Six-page paper](paper/ruler.pdf) and [self-contained source](paper/ruler.tex).
  The source includes the finite data after the end of the document and
  prints a complete Python verifier in the appendix.
- [Single Lean source](Solution_Full.lean). The
  [definitions](Solution_Full.lean#L887) take a period function on
  `Fin k` and schedules on the whole integer line. Labels are indices,
  including at equal periods. [Jalan.integer_schedule_iff](Solution_Full.lean#L911)
  proves equivalence with a natural-time schedule by compactness.
  [Jalan.ruler_fails](Solution_Full.lean#L972) proves the obstruction.
  [Jalan.comparison](Solution_Full.lean#L1026) and the
  [induction](Solution_Full.lean#L1159) prove the upper bound using a
  numerical lemma that is discharged in this same file.
  [Jalan.no_two_bound](Solution_Full.lean#L1238),
  [Jalan.upper_bound](Solution_Full.lean#L1243),
  [Jalan.ruler_maximum](Solution_Full.lean#L1248) and
  [Jalan.theta_eq_S](Solution_Full.lean#L1254) are unconditional results.
  In particular the supremum in the definition of theta is an attained
  maximum by `IsGreatest`.
- [Worklog](WORKLOG.md), [priority record](PRIORITY.md),
  [license](AFTD-LICENSE.txt) and [source hashes](verification/aftd-sources.txt).

### Why the proposed induction works

In the period-two case remove its label and round each remaining period
up after division by two. A schedule of the new list lifts by inserting
the removed agent at every other integer. All prefixes of a failing
compressed list therefore fail. Strong induction bounds their reciprocal
sums by the corresponding ruler sums. Applying summation by parts to
\(f(x)=x/(2-x)\) compares the sums after lifting, since the secant slopes
are nonincreasing along the two sorted lists. This verifies the scale-two
argument in the supplied proposal.

For periods at least three the proof is shorter than the proposed split
into distinct and repeated periods. Retain the initial potential in the
AFTD integer reduction. A failure with periods between 3 and \(M\) satisfies
\[
      D(A) + \frac{1}{\max(9,M-1)} < \frac{30221}{24480},
      \qquad D(A)=\sum_i\frac1{a_i}.
\]
For \(k\ge4\), if the largest period is at least \(2^{k-1}+1\), deleting
that label and applying induction suffices. Otherwise take \(M=2^{k-1}\).
The correction dominates the excess over \(S_k\) for \(k=4,5,6\), and
\(S_7>30221/24480\). For \(1\le k\le3\), \(k/3<S_k\). This avoids using
the distinct-period classification for any small \(k\).

## Verification

Run `./verify.sh` from the repository root to check Lean, the finite data, the small examples and the PDF. The checked file’s SHA-256 is
`8a868149b364d4646f2bb36e1faf21a8c4272efdedd29db33b111a168346f304`.
The run exited 0. [All 70 public theorem reports](verification/lean.log)
passed the [dependency and diagnostic checks](verify_output.py).
There were no Lean warnings. Every dependency set was a subset of
`[propext, Classical.choice, Quot.sound]`. The final theorem uses those
three. Decidable finite propositions were checked by the kernel.
No additional project or precompiled third-party proof is imported.

The [small exact test](sanity.py) checked 3,003 sorted lists, including
the empty one, against a rest-state cycle search. See [its log](verification/numerical.log).
The separate [paper checker](paper/check.py) reads just the TeX source
and verifies 910 calendars and 17 covering trees with 10,084 score leaves
and 7,639 calendar leaves. See [certificate counts](verification/calendar.log),
[Tectonic output](verification/tectonic.log) and the [rendering comparison](audit_support/render-comparison.txt). Tectonic emitted zero warnings, and
all six rendered pages were visually inspected. Neither Python test is
assumed in the Lean proof.

## Dependency boundaries and priority

The supplied proposal already contained the prefix-comparison approach.
The public [AFTD OP-2742](https://rainwangphy.github.io/aftd-platform/blog/2026-12-04-op-2742/)
proves a result for a bound on distinct values, with arbitrary team sizes.
The integer folding potential, calendar masks, box checker and certificates
are AFTD work. We imported the **source text** of their necessary
MIT-licensed slice into the proof, with attribution, then checked it locally.
In the adapted [generic lemma](Solution_Full.lean#L854) the input potential
is carried through instead of being dropped. The full distinct-period
project was neither built nor required. The [source hashes](verification/aftd-sources.txt) and [provenance report](audit_support/provenance.log) document the adapted modules. The [TeX checker](paper/check.py) reads the bundled witnesses directly.

No previous full proof for the labelled-agent question surfaced. This search finding cannot guarantee first priority. OpenAlex and Semantic
Scholar could not supply citation lists. Some large GitHub trees were
truncated, with the affected subjects checked directly as detailed in
[PRIORITY.md](PRIORITY.md). See the [independent review](AUDIT_ENDSTATE.md). Problem 1 is outside this delivery.
