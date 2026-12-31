# Work log

## 2026-12-30 · Source and recurrence

Read both specified wave 6 audits and the local v1 source
`../../ref/papers/2612.40890v1/Jack_Extreme_Characters.tex`. The authors
are Michael Anshelevich and Yi-Chieh Huang. The definition labelled
`jec` (lines 712–714) at the identity gives a scalar basis expansion.
The corollary at lines 754–756 states the two-term recurrence verbatim.
Lines 788–792 specify the GOE scaling and conjecture. Lines 1064–1067
state the separate Jack connection positivity question. See also open
problems 1 and 4. The GOE probabilities are defined via normalized
extreme characters, independently of that connection matrix.

I generated and factored the ten rows with exact fractions. The file
`triangle.txt` records the ratios and the 60-row consistency test.
The scaled recurrence in the suggested attack drops a factor 2 on its
first term. I used the original probability recurrence, which agrees
with every entry in the source table.

## 2026-12-30 · Proof discovery

In the identity expansion, evaluate at q = −1/(2m) and set r = n−1−j.
The rising and falling factorials then leave a binomial coefficient
after multiplying the identity by a common factor. The resulting system
has diagonal 1 for m = 1,...,n. Its right side is m^n times half the
super Catalan number S(n,m). Since S(n,m+1) = 4 S(n,m) − S(n+1,m)
and S(n,0)/2 = binom(2n−1,n), this proves integrality by two inductions.
Positivity follows from the original recurrence.

## 2026-12-30 · Independent algebra and insertion model

To invert the transform, reverse each row and substitute z = t(1−t)
in its generating function. Pascal's rule evaluates the resulting
binomial series. Equation (6) in the paper is a finite alternating sum.
Expanding the recurrence for the half super Catalan numbers makes it a
sum solely of powers and binomial coefficients.

The integer needed to insert a new maximum into an entire descent
class is b(n,j) = 2(2n+1)a(n,j)/(2n+1−j). Multiplying the transform by
2(2n+1)/(n+m+1) replaces its binomial kernel by a difference of two
adjacent binomials and H(n,m) by H(n+1,m). The diagonal stays 1. This
second integrality statement yields an unweighted construction using
only the lexicographic order of the preceding decorated permutations.
The construction does depend on the rank within a descent class.

## 2026-12-30 · Lean formalization

Worked exclusively here, invoking Lean from the supplied Mathlib project.
The file uses Mathlib's natural double factorial and a rational recurrence
with explicit support. After formalizing the sum identity and the two
factorial evaluations, I factored the reverse induction into a common
back-substitution lemma for both triangular systems. The insertion rule
and positivity are also proved.

The source definition quantifies over permutations. I added the full
complex equation, proved its row is unique, and constructed characters
by expanding each monomial of permissible degree. The proof uses the
cycle type in Mathlib, in which fixed points cancel from the length.
This avoids assuming the source coefficients rational. Local Lean
runs checked the ten printed dependencies with only propext,
Classical.choice and Quot.sound.

## 2026-12-30 · Companion calculation and proof

I used the integral Jack normalization of the Macdonald theorem in the
local source. Power-sum to monomial conversion is upper triangular when
partitions are sorted by increasing lexicographic order. After checking
that orientation on small cases, I interpolated candidate Jack polynomials
and certified normalization, triangularity, degree bounds and orthogonality
identically. The shifted-basis determinant clears all denominators for
the inner-product expansion. A second degree-bounded interpolation shows
the resulting numerators have nonnegative integer coefficients through
degree 12. This checks all positive values of the second parameter.

The paper proves the shifted-basis property in all degrees for a row
source, a source (n−1,1), a column target and the diagonal. The one-box
Pieri rule reduces the (n−1,1) case to positive combinations of the
row products. The general connection-positivity assertion remains
unresolved by this work.

## 2026-12-30 · Validation

Ran the independent enumerator through size 6 and compared all 1,830
recurrence entries through size 60 with both transforms and the
alternating formula. Compiled the paper with Tectonic using retained
logs and rendered all six pages with Poppler for visual inspection.
The displayed equations and page breaks fit cleanly. The final
reproduction command is `./verify.sh`.

At 11:22 SGT the complete `./verify.sh` run exited 0 with “All checks
passed.” Lean 4.33.1 ran with warnings treated as errors. All ten
dependency lists matched exactly. The Jack check covered 137,938
positions through degree 12, and the final Tectonic build raised no
warnings or box diagnostics. Logs are under `verification/` and `paper/`.
