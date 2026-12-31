# GOE Eulerian integrality

**The all-degree integrality conjecture is proved.** For every integer
$n\ge 1$ and $0\le j<n$, the GOE number
`(2n−1)!! · 2^(n−1−j) · p(n,j)` is a strictly positive integer. The
paper also gives an unweighted decorated-permutation interpretation.

## Files

| File | Purpose |
| --- | --- |
| [Solution_Full.lean](Solution_Full.lean) | Standalone Lean 4.33.1 proof with the sole import `Mathlib` |
| [PDF](paper/proof_goe_integrality.pdf) and [LaTeX](paper/proof_goe_integrality.tex) | Six-page proof, explicit formula, insertion model and companion results |
| [verify.sh](verify.sh) | Recheck the Lean file, exact certificates and Tectonic build |
| [triangle.py](triangle.py) and [triangle.txt](triangle.txt) | Independent enumeration, scaled rows, factorizations and ratios |
| [check_ghc.py](check_ghc.py) | Exact symbolic Jack certificate using only the Python standard library |
| [WORKLOG.md](WORKLOG.md) | Source audit, derivation and validation record |

## Proof

Evaluating the normalized Jack extreme character expansion at the
identity and then at $q=-1/(2m)$ gives

$$
\sum_{j=0}^{n-1}\binom{2m+j}{n+m} a^{(n)}_j
 = m^n H(n,m),\qquad
 H(n,m)=\frac{(2n)!(2m)!}{2\,n!\,m!\,(n+m)!}.
$$

The recursion $H(n,m+1)=4H(n,m)-H(n+1,m)$ with initial value
$H(n,0)=\binom{2n-1}{n}$ proves integrality. Taking $m=1,\ldots,n$
gives a triangular system with diagonal 1 in reverse column order.
All entries are positive by the source recurrence. The adjacent-binomial
difference in equation (5) gives integral color counts for insertion.

The author list in the local v1 TeX is Michael Anshelevich and **Yi-Chieh
Huang**. The attack sketch lost a factor of 2 in the first term of the
scaled recurrence. The proof starts from the correctly stated probability
recurrence in the paper and reproduces its table.

## Formal scope

- `GOE.goe_integrality` proves the positive-natural result for the exact
  recurrence and normalization, with no extra hypotheses.
- `GOE.jack_extreme_exists` proves that the row extends to normalized
  characters for every permutation and complex parameter.
  `GOE.JackExtreme.probabilities` identifies the row of every such
  expansion, and `GOE.JackExtreme.goe_integrality` proves the result for
  the original complex character definition.
- `GOE.colored_integrality` and `GOE.insertion_step` establish the
  arithmetic for the unweighted model. The interpretation using ranks,
  the generating-function inversion and the companion proofs are given
  in the manuscript.
- The source defines the probabilities by normalized extreme characters.
  The two-parameter Jack connection matrix occurs in a different conjecture.

## Companion question

For the shifted-product conjecture labelled `ghc`, the paper proves the
claim in all degrees for a row source, source `(n−1,1)`, column target,
and equal partitions. The exact calculation checks **all pairs through
degree 12 for every positive second parameter**. Of 137,938 coefficient
positions, 44,775 are nonzero. In the two requested degrees the counts
are 241 of 726 at degree 6 and 528 of 1,575 at degree 7. No counterexample
was found. The unrestricted companion conjecture is not proved.

## Reproduction

The complete local run on 2026-12-30 exited successfully. All ten printed
axiom lists are exactly `[propext, Classical.choice, Quot.sound]`.
Tectonic emitted no warnings or box diagnostics.

Run `./verify.sh` from this directory. It expects Bash, Python 3.9 or
later, Lake with the supplied prebuilt Mathlib project and Tectonic.
Set `MATHLIB_DIR` or `TECTONIC` to use other local paths. The default
compiler lookup also recognizes the existing workspace Tectonic binaries.

The script checks the exact Lean version, forbidden tokens, the single
import and all ten dependency reports. It runs the enumeration through
size 6 and the two triangular identities and inversion through size 60,
then checks Jack coefficients through degree 12. It compiles with
`tectonic --keep-logs` and rejects warnings, bad boxes and missing glyphs.
See [Lean output](verification/lean.txt), [Jack results](verification/ghc.txt),
[compiler output](verification/tectonic.txt) and the
[TeX log](paper/proof_goe_integrality.log).
