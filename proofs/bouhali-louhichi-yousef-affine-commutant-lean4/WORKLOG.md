# Work log for the affine Bergman commutant

## Scope and provenance

I worked in the assigned directory on the full conjecture in the supplied
source by Aissa Bouhali, Issam Louhichi and Abdelrahman Yousef. I read the
complete 880-line TeX file in the consecutive ranges 1–300, 301–610,
611–880. Its SHA-256 is
`2e0ffb8ba3635f38961946d9a60c4f8c0065b68f5a192bb1c6b40839102cebc5`.
The source is at
[the arXiv source archive](https://arxiv.org/src/2612.43333v1) under `Updated_Final_Commuting_Toeplitz_Submission.tex`.
The paper's conjecture, including its right-terminating hypothesis and
almost-everywhere convention, agrees with the dispatch. A search by
arXiv ID, exact title and the keywords “right-terminating Toeplitz
operators” found [the source](https://arxiv.org/abs/2612.43333) and
related narrower problems, no prior resolution. This search cannot
certify worldwide priority.

The source's single-radial equation leaves three possibilities. Its
examples for m=1,2 and higher radial powers were checked against the
range of the proposed theorem. They do not fall under its hypotheses.
The ambient formal-conjectures checkout was used only as a read-only
Lean environment. All project files and temporary probes were made here.

## Reproduction

- The mathematical argument and full error analysis are in
  `paper/proof_bouhali_toeplitz.tex`. Its section order is the proof order.
- `python3 -B certificate.py` verifies the finite inequalities with outward
  rounding by integer arithmetic, without third-party libraries or
  floating-point decisions. The environment used Python 3.9.6.
- `python3 -B probe.py` repeats the exploratory
  polynomial scan and high-precision sums with Python 3.12.13 and
  mpmath 1.3.0. The exploratory output is not proof evidence.
- `tectonic --only-cached --keep-logs paper/proof_bouhali_toeplitz.tex`
  uses the locally available Tectonic 0.17.0 and cached TeX bundle.
  A fresh installation may need a first run without the cache flag.
- The [monolithic proof](Solution_Full.lean) is assembled from the [module sources](modules/). The formal scope is given by the hypotheses and conclusion of `Bouhali.Disk.affine_equality`.

## Derivation and discarded routes

Times below are UTC on 2026-12-30. The paper supplies all details of the
formulas in this log and fixes the sign convention for adjacent differences.

1. Around 03:37 I shifted the monomial index to x=k+1, wrote b_j for
   the conjugate Taylor coefficients and compared a single output shift q.
   The unrestricted coefficients are called A_n in the paper. The true
   entries vanish when x+n is nonpositive. The unrestricted value agrees
   at x+n=0 for x positive, but need not agree below that boundary. This
   distinction is essential. Termwise truncation of a product at its
   initial input, or extension across a negative output without the
   correction, would invalidate the argument.
2. I first considered representing the commutant by polynomial intertwiners
   on the m congruence classes and comparing products of diagonal factors
   at infinity. This would be awkward for a first backward shift and
   unnecessary. A unit difference of each bounded-symbol matrix diagonal
   tends to zero. Consequently any summable forcing gives a common
   integration constant on every congruence class. The exact initial
   differences are more informative than a leading asymptotic expansion.
3. For N>m the first new coefficient b_j at q=N-j has input
   x=max(1,m-q)<j. The uncut top mode is constant, so continuing the
   equation to x loses exactly one nonzero multiple of b_j when compared
   with the actual matrix equation. Starting at j=2 eliminates every
   coefficient b_j with j>=2, including infinite series. Initial checks
   were done for j=2 through 7 in the exploratory script. This was a
   symbolic triangular elimination, not a fit of selected Taylor values.
4. For N<m I initially tried solving successive determinants of a
   triangular system of products b_j C_(q+j). At q=0 individual products
   can cancel. Taking weighted prefix sums instead turns the full system
   into stochastic rows with strictly positive weights. A maximum-modulus
   argument followed by induction eliminates all products except the
   constant diagonal at q=0. Only N=m-1 can remain. The q=-1 test has
   a strictly positive first column and a second column of opposite signs
   in the last two rows. This excludes every b_m, with higher coefficients
   irrelevant. In particular the argument has no polynomial hypothesis.
5. For N=m+s and constant g I first tried to use only the first m-s
   zeros of the next coefficient. When m=3 and s=2 there is only one.
   Going one shift further down gives m+1 zeros, including the endpoint
   where the output is zero. Mellin convolution produces the density Z.
   Its derivative divided by a nonzero power has derivative with at most
   one zero. Rolle's theorem contradicts three vanishing moments.
6. For b_1 nonzero the q=0 equation is a difference of h(x)=x A_1(x)/(x+2).
   Its moment density K involves only three real parameters after
   normalization. The quotient involving p=t^(m+1)/S_m is strictly
   increasing by the elementary variance bound. This disposes of s=1
   and all s=2 except m=3. Handling the exceptional configuration is part
   of the universal proof, not a claim for a fixed pair.
7. The m=3 disproof track used a polynomial with arbitrary complex
   coefficients, eliminating variables exactly whenever possible.
   The q=0,1,-1 equations for the last configuration suggested two
   nonzero determinants. The mpmath probe estimates them as
   0.012719891958 and 0.000022128920. A cutoff without a tail bound
   would not prove a contradiction. I replaced the computation with a
   geometric expansion at the far endpoint for H, backward recurrences,
   a monotone bound for J and explicit summable errors for all differences.
   The certificate obtains [0.0127196747389,0.0127201007686] and
   [0.0000219801632289,0.0000222773573584], respectively, with displays
   rounded outwards. All three exceptional shifts were tested, and
   none produces a counterexample.
8. At 03:46 I built the six-page paper. A long display and math in two
   PDF bookmarks caused initial typesetting warnings. I moved the
   definition of G into running text and rewrote the headings. The
   rebuilt Tectonic log was clean. Poppler rendered all six pages and I
   inspected them for clipping, equation layout and readability.
9. Beginning around 03:48 I investigated a fully internal Lean proof.
   Mathlib in the designated checkout has general Mellin, integration and
   complex-analysis results but no ready-made Bergman-space Toeplitz
   development was located. The first compiled scalar argument establishes
   rigidity of the averaging system for unbounded m by a maximum over
   a finite row and induction on q. No finite cases are substituted for
   that induction.

10. For the Lean version, instead of using Blaschke uniqueness as a
    black box I proved integer continuation from dominated convergence.
    Let d be the starting index of a forward difference and let k ≥ d.
    The scaled difference of the moment sequence at d, of order k-d,
    has kernel k!/(k-d)! times t^d(1-t)^(k-d). Its bound d! follows
    from the binomial expansion. Comparison with the d+1 kernel gives
    convergence to zero at every interior point. Multiplication by a
    linear factor in the sequence index preserves decay because the
    extra term exactly shifts d to d+1. Subtraction and clearing
    denominators give a uniqueness principle for a finite rational
    combination of moments, even on the initial omitted rows.
    Reflection of the same kernels proves the adjacent smoothness limit.
    These lemmas and the actual matrix proofs of the high-degree bound
    and the forcing of b_j=0 for j≥2 compiled in Mellin.lean.
11. Obstructions.lean uses a different proof of the three-moment test.
    The functions integral(f), x integral(f)-integral(tf), and
    x² integral(f)-2x integral(tf)+integral(t²f), with integrals
    from 0 to x, all vanish at both ends. Consecutive applications
    of Rolle give three distinct interior zeros of f. It also proves
    strict decrease for the first convolution ratio by differentiating
    the two tail integrals. For the trace, p' is factored into an
    increasing polynomial with positive coefficients times t^m/S_m².
    The latter increases by the elementary induction
    2t S'_m ≤ (m−1) S_m. This sidesteps variance manipulations.
    By 04:05 Lean checked all 29 public theorems in these first two
    files without warnings and printed precisely the standard three
    axioms for each. These are component checks.
12. For the remaining scalar transitions the useful basis is
    W_m(x)=integral t^x/S_m, with W_m(x)-W_m(x+m)=J(x)=
    1/(x+1)-1/(x+2). Then H_n(x) is the negative sum of n successive
    W values and its unit difference is W_m(x)-W_m(x+n).
    This represents the stochastic weights, slope bounds and
    adjacent differences with the same moments. The corresponding
    integral lemmas are in Moments.lean.

13. Around 04:13 the Lean proof in Below.lean reached the matrix
    statement no_lower_degree. It derives the prefix equations from the
    cut recurrence, obtains N=m-1 and b_1 through b_(m-1) equal to zero,
    then subtracts the b_m potential. The adjacent difference of the
    remainder decreases along each residue class to zero. Its forced
    strict positivity is incompatible with the two signs of the
    potential difference. This avoids formally summing an extra series.
14. Convolution.lean proves the Fubini identity and the integrability of
    t^d times the integral from t to 1 of f(y)/y^(d+1). In particular it
    does not require that f(y)/y^(d+1) be integrable at zero. The
    moment_probe theorem computes adjacent differences of a recurrence
    by multiplying its forcing density by 1/S_m. Trace.lean applies
    this to the actual q=0 matrix equation. It proves no_linear_above for
    every m≥3 except when m=3,N=5. Constant.lean proves no_constant_above
    for every m≥3 directly from the matrix equations, using the two
    Volterra integrations. These modules all compiled without warnings
    by 04:24. The exact rational determinant proof for the last
    configuration still requires a Lean counterpart.

15. The paper certificate uses 2048 residue terms. For verification in
    the Lean kernel I derived an independent shorter estimate. Write
    P_n = -H_n, L_n = -D_n and let V be the moment array for a=0 in
    the constant-case first convolution with m=3,s=2,N=5. Then
    V(x)-V(x+3) = L_2(x)P_5(x) and 0≤V(x)≤P_2(x)P_5(x).
    The twelve nonnegative decreasing sequences in Three.lean consist
    of L_n, their products with P_n, decreasing differences
    P_n(x-1)-P_n(x), these differences times 2/(x+1), and the
    corresponding final-row terms involving 1/(x(x+1)).
    A residue sum of unit differences of any such sequence, starting
    at x, lies between zero and its value at x. This follows by
    comparison with the telescoping differences at distance three.
16. For the far-end bounds on P_n I used the rational comparison
    n/(3(x+1)) + n(3-n)/(6(x+1)(x+2)) ± 20/((x+1)(x+2)(x+3)).
    The step differences bracket L_n globally for n=2,4,5 by
    polynomial positivity, and both comparison sequences vanish at
    infinity. An exploratory algebra check with SymPy factored the six
    residuals. Lean proves all six signs directly with field arithmetic,
    normalization and positivity. No reliance on the symbolic output
    remains. Another exploratory identity, checked numerically but not
    used, was J=(H_2²+H_2')/2 for m=3. The monotonic bound was simpler.
17. Running `python3 -B box_design.py` evaluates truncation costs. At 40
    terms the final sign interval still crosses zero. The 80-term
    comparison has ample slack using initial rows 245,246,247.
    `python3 -B generate_grid.py` writes explicit integer witnesses at
    scale 10^15. Bounds.lean proves the interval operations and the
    residual enclosure. Grid.lean validates all rows by kernel reduction
    including the comparisons with the analytic tail bounds. Numeric.lean
    then proves that the five scalar equations are inconsistent. With
    the sign convention there, Cramer's rule implies 0<c<1 and the last
    pair forces c detX=detZ with 0<detX<detZ. This is a second certificate
    for the same obstruction. The generator is outside the trust base.
18. Matrix.lean introduces the actual matrix product, with rows indexed
    by x=k+1 and negative or zero indices padded by zero. Reindexing the
    two finite products proves the equivalence with the shift recurrence.
    It also checks radial moment witnesses and closure under subtraction
    of scalar multiples, needed both in the final configuration and after
    removal of the leading affine term.

19. Responses.lean proves the residue response for each of the three
    groups of rows by linearity of convergent series and telescoping.
    Exceptional.lean starts with the general matrix problem for
    m=3,N=5, subtracts the required multiple of φ to set C_3=0,
    computes the actual entries of A_1,A_2,A_0,A_(-1), and projects
    the three equations onto normalized real parts. It connects all
    five initial-value tests to the independently checked inequality
    system. Thus complex input coefficients, including those with
    nontrivial phases, are covered.
20. Affine.lean proves the positive highest-degree classification,
    subtracts the m-th analytic coefficient times φ and then the
    constant diagonal of the residual. Any remaining nonzero entry
    would have a greatest shift, contradicting the classification or
    the zero boundary at a nonpositive shift. It proves both directions
    of the affine matrix equivalence. Symbols.lean derives the moment
    hypotheses from arbitrary bounded measurable modes and proves moment
    uniqueness by real Weierstrass approximation followed by the
    fundamental lemma for smooth compactly supported test functions.
21. The first single-file compile in Fourier coordinates succeeded
    with 198 audited declarations. To remove any reliance on a reader
    translating between modes and disk functions, I added Disk.lean.
    It takes actual functions f,g on the complex plane, restricted by
    the open disk hypotheses. The point map is sqrt(t) times the
    first Fourier character on the circle of period one. The product of
    Lebesgue measure on (0,1) and normalized circle Haar measure is
    precisely r dr dθ/π in the original variables. Fourier recovery
    uses Mathlib's circle L² basis. The target coefficients are
    integrated from the Taylor series by absolute convergence.
    Finally, projection_entries computes the monomial projection
    integrals from this area measure. BergmanCommute uses equality of
    both products of those matrices at every positive input and output.
    Since the inputs to either factor are polynomials and the operators
    are bounded, this checks commutation on a dense invariant subspace.
    The theorem affine_equality states the equality of the sets of
    bounded representatives, with equality of symbols interpreted
    almost everywhere. The full single-file compile succeeded at 04:56.
22. The manuscript now includes the formal model and explains how the
    two numerical enclosures differ. Tectonic rebuilt all six pages
    without warnings and I inspected fresh renders of all pages.
    At 04:58 UTC the one-command verification passed under the exact
    requested Lean 4.33.1 environment. The final file has 6,368 lines
    and 208 public theorem dependency reports. Each report lists exactly
    propext, Classical.choice, Quot.sound. Neither the checker nor the
    TeX run emitted a warning. The independent rational check passed
    again. The exact logs and digests are under verification/.

## Build and audit map

- Run `./verify.sh` here. Its driver verify.py checks a fresh
  reconstruction of the table and the complete single-file source in
  memory. It then compiles the actual file from the supplied Lake project,
  verifies every dependency report and runs the independent arithmetic
  check and a fresh TeX build. The public verifier sets `SOURCE_DATE_EPOCH` and copies the rebuilt PDF into `paper/`.
- To regenerate the numerical witnesses and assembled source after
  modifying components, run `python3 -B generate_grid.py` and then
  `python3 -B assemble.py`. The regeneration scripts use only the Python
  standard library. The single-file proof already contains the witnesses
  and requires only Mathlib. The proof does not invoke Python or Tectonic.
- Incremental development used temporary module objects and a separate Lean environment. The release verifier checks the complete source without any of those objects.
- During development I corrected proof elaboration errors such as a
  reserved identifier, natural/integer casts, and coercions of functions.
  No linter was disabled. The only local options in the delivered proof
  increase the elaboration budget for transparent numerical reductions.
  The formal development contains no declarations of additional axioms,
  unfinished proof terms, or native decision procedures.

## End state

**ENDSTATE_COMPLETE_LEAN.** The direct set equality is proved for the
full range of m and g in the dispatch. No counterexample was found.
No formal hypothesis concerning the exceptional determinant, radial
classification, or exclusion of any degree remains. The mathematical
novelty assessment remains a literature-search result, not a proof of
priority.
