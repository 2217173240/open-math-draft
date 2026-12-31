# Research log for Han 2.2

The working directory is research/math/conjectures/c43_han_A3. All paths below are relative to it. The supplied SPEC.md is unchanged. The adjacent formal-conjectures checkout is only a Lean toolchain and library environment.

## Source audit, 30 December 2026

I inspected the local TeX at https://arxiv.org/src/2612.42464v1, especially the definitions in Part A at 422, the tools at 638, the rank and lifting argument at 1266–1405, A51 at 2937, A9 and its quadratic series at 4670, the open families at 6486 and the conjecture section at 14848. The requested label is conjecture A3 in the final list, not Method A3 for linear polynomials. The unshifted base-two product starts with 1. The excess at residues 0 to 11 is (3,3,3,2,0,0,1,1,0,0,2,3). The parameter is an arbitrary integer polynomial with constant coefficient 1 and residual polynomial 1+8x+2x²−x⁴ modulo 16. The source explicitly calls this a conjecture. I checked the arXiv record https://arxiv.org/abs/2612.42464, the author's https://github.com/GuoniuHan/mahlerhankel and public title and subject searches. I found no prior resolution. No literature check can exclude an unindexed or private result.

## Exploration and failed simplifications

The reproducible exploratory commands are python3 probe.py, python3 forms.py and python3 cert.py. They use the Python standard library. The first computes moments from the Mahler equation and takes exact modular pivots after subtracting rows and columns separated by the period. The second constructs the polynomials of a tridiagonal recurrence and evaluates their lifted pairings. The third builds the binary orbit of linear forms on shifted moments. Their role is discovery and independent checking. No bound on the index or degree enters the deduction.

1. Modulo 2 the product is 1/(1+x⁴), so the first four rows must be separated. An ordinary chain of four scalar unit grafts is obstructed by the initial even second determinant. A leading block works.
2. The parity split suggests replacing all even moments b_i=g_(2i) by the Mahler sequence for 1+2x−x². This works modulo 8 but loses the 8(g_k−g_(k−1)) correction in b_(2k+1). Its omission changes the highest required valuation, as probe.py shows at the first long gap. The two shifted determinants for the two signs of the linear coefficient also behave differently.
3. In the basis with tail (x⁴−1)x^i, divide each tail row by 2. Reduction gives four residue classes. The principal moment sequence in class 0 is the binary Motzkin sequence from A9. Its shift pairs classes 1 and 3 and pairs 2 with itself. The ordinary tridiagonal basis has diagonal and off-diagonal entries 1 in this shifted form. The successive missing pivots therefore use the repeating vector 110. Trying to work directly with a tridiagonal inverse leaves an index-dependent correction to a defective self-pairing.
4. Grouping triples gives Z=Y³+Y² with Y=x⁴. Write u_0=0, u_1=1 and u_(k+2)=X u_(k+1)−u_k. The three new monic polynomials for a shifted class are V_j=(u_(j+1)+u_j)(Z), Q_j=Y u_(j+1)(Z), R_j=Y² u_(j+1)(Z). The analogues in class 0 replace the first two by V_j+Y u_j(Z) and V_j+Y u_(j+1)(Z). This is a triangular change. Every complete group of twelve is nonsingular mod 2.
5. With M_i=b_(i−1), M_0=0 and N_i=(M_(i+2)−2M_(i+1)+M_i)/2, the apparent hard part is to show N(Y³u_j(Z)²)=N(Y⁴u_j(Z)²)=0 mod 4. Testing the powers Z^(2n) reveals a stronger invariant. The linear orbit in cert.py has 30 rows, but all required moment columns are proportional to a single vector modulo 4. The transition proof below replaces searches by exact induction.

## Derivation

For a sequence f use f(p) for the linear functional with f(Y^i)=f_i. Write f_i(p)=f(Y^i p) for a shift. Take g_i=0 at negative indices. The coefficient equation gives M_(2i)=2M_i+8(g_(i−1)−g_(i−2)), M_(2i+1)=M_(i+1)−M_i modulo 16. Thus M_i=i modulo 2 and N is integral. Modulo 4, N_(2i)=2M_i and N_(2i+1)=N_i−M_(i+1)−M_i. Applying these four rules to the rows M_0 through M_6 and N_0 through N_4 evaluated on Z^(2n) gives a multiple a of

    (0,1,2,1,0,−1,2 | 0,−1,2,0,0).

Here a(0)=1, a(2n)=a(n), a(2n+1)=2a(n) mod 4. Indeed Z^4=Z(Y²)^2+4(Y¹¹+Y¹⁰+Y⁹). For the odd transition multiply by Y⁴+2Y⁵+Y⁶ before decimating. In particular the two required zeros hold, since u_j² has only even degrees.

Writing T_i(n)=N_i(Z^n), the parity rules give T_0=0, T_1=δ_(n=0), T_3=T_4=T_2, and w=T_1+T_2 satisfies w_(2n)=δ_(n=0), w_(2n+1)=w_n. Use T_i(n+1)=T_(i+3)(n)+T_(i+2)(n) and T_(2i+1)(2n)=T_i(n)+δ_(n=0). With L_i=N_(i+1)−N_i on polynomials, the six shifts of L on p(Z) are respectively p(0), w(p), 0, 0, w(Xp), w(Xp) modulo 2. The addition formula u_(i+j+1)=u_(i+1)u_(j+1)−u_i u_j gives w(u_i)=1 for positive i by binary induction and w(u_i u_j)=min(i,j) modulo 2 by subtraction. This proves all the stated Gram pairings.

For a shifted class let d=N_1(p), e=p(1). Correct the tail x^r(Y−1)p(Y) by subtracting 2 times d x+e x³ for r=1, e+d x² for r=2, e x+d x³ for r=3. This makes all pairings with the first four columns divisible by 4. For Q_j one has e=j+1 and d=j modulo 2. The corrected Q_j in class 1 has norm 8 modulo 16. Its pairing with class 3 is 4 modulo 8, as is the class 2 norm. The class 1 V_j norm is 4 modulo 8. The contribution of the high digit is essential. The correction term evaluates to 8e since (g_k−g_(k−1)) on ((Y−1)p)² is e modulo 2. These identities are established in the Lean development through the module Correct.

The determinant argument uses a further factor of 2 in each row whose partner is truncated. A lone class 1 Q_j gets another factor of 2 in its column. For this column the remaining odd-indexed submatrix is symmetric in characteristic two and has diagonal zero except for a single 1. The quadratic form on any kernel vector forces the exceptional coordinate to vanish. The other columns are settled by the three-by-three pairing pattern above. This avoids any assumption that a lift of an inverse is integral.

## Lean development notes

The product-convergence scaffold is adapted from the adjacent project's c34_han_C3/Solution_Full.lean, with the new unrestricted polynomial congruence, coefficient identity and proof here. During development I split the proof into temporary modules for faster iteration, compiled them against the current lake environment and then consolidated them into one file. The temporary module sources, local build products and API probes were removed after the standalone build. The single file requires only the indicated mathlib imports. The checks use Lean 4.33.1 and mathlib. No code in the formal-conjectures checkout was edited.

## Completing the determinant argument

An initial plan used a Schur complement with an explicit inverse on a principal block. The symmetric correction of the exceptional coordinate is easier to see after assigning the final power of two to its column. Let the partner of a tail index (j,a,r) have the same j. For r=0 it is the index itself. For r>0 replace r by 4−r and permute the triple components by 0↦0, 1↦2, 2↦1. The extra nonzero entry of a component-2 row goes to component 2 in the mirrored class. An index is deficient exactly when its partner lies beyond the truncation. Only offsets 1,5,6,7 in the last block can be deficient.

For k=(n−4) mod 12 the deficient offsets are empty at k=0,1,4,5. They are {1} at k=2,3, {5} at k=6,11, {5,6} at k=7,10 and {5,6,7} at k=8,9. The extra column division is at offset 5 for k=6,7,10,11. These counts are 0,0,1,1,0,0,2,3,3,3,3,2 in k order. After shifting back to n they give exactly the requested E. Lean proves the shift by twelve on the full sum of row and column weights before checking the twelve remainders.

Every ordinary coordinate follows from its partner row, with any component-2 secondary term already killed by its own earlier partner. Of the deficient ones, offset 1 or 6 has diagonal 1 after the extra row division. When both 5 and 7 are deficient their two-by-two matrix has first diagonal entry 0 and both off-diagonal entries 1. Otherwise the divided column at 5 was already handled by the odd submatrix argument. The head rows force the first four coordinates to vanish before any use of the tail equations. For n=1,2,3 the explicit leading determinants are 1, 2 modulo 4, 2 modulo 4, respectively.

## Proof map and replication

The final source is Solution_Full.lean. The theorem product_converges at line 66 uses PowerSeries.expand and the coefficientwise infinite product. The theorem allowed_iff at line 104 establishes the coefficientwise meaning for all indices, including those beyond the support. The binary transition lemmas and Rec.push establish the invariant and its consequences. Rec.gram0 and Rec.gram1 give the two bases. Rec.FF11, Rec.FQ and Rec.FQpair retain the final required digits. Rec.scale proves the integer division identity entrywise. Rec.killAll and Rec.nonsing prove that the normalized determinant is odd. The monic change is implemented in changeDet, the factor exponent in costSum and the final result in han_A3 at line 2527. Integer subtraction is used in the statement to avoid truncation of n−4.

Run ./verify.sh here. The script checks the Lean version and source restrictions, invokes the exact lake env lean command from the specified project directory, compares the entire output with the three expected dependency lines, runs experiment.py and compiles paper/proof_han_A3.tex with Tectonic. It fails on any additional Lean output, unexpected public theorem, forbidden Lean token, TeX warning or box diagnostic. Set FORMAL_CONJECTURES_DIR or TECTONIC to override the local project or binary location. For the exact proof-only command use

```sh
proof="$PWD/Solution_Full.lean"
cd "${FORMAL_CONJECTURES:-$PWD}"
lake env lean "$proof"
```

The independent experiment uses seed 261242464. It takes the base representative and twelve dense lifts of degrees 14 to 25 with signed coefficients and negative leading term. Fraction-free integer elimination computes the 72 leading determinants in each case. The separately row- and column-differenced matrices use (x⁴−1)x^i after the first four monomials. Modular elimination on them is checked against exact determinants divided by 2^(n−4) for orders 4 to 16 and 61 to 72 at all four moduli 2,4,8,16. The same script independently checks all twelve invariant entries on Z^(2m) for m=0 through 127. None of these finite experiments is used as a premise in the proof.

## Verified end state, 30 December 2026

The standalone build was first run directly from the requested lake environment and then repeated by ./verify.sh. The one-command run exited successfully with Lean 4.33.1 (819816b2e0a3bf405af45ae5c7af2491d8f5bee6). There were no warnings. The only output from the proof was the dependency list [propext, Classical.choice, Quot.sound] for each of HanA3.product_converges, HanA3.allowed_iff and HanA3.han_A3. The source audit found no prohibited tokens. Tectonic 0.17.0 produced the six-page PDF with zero warnings or box diagnostics. I inspected every page rendered by Poppler, adjusted spacing and explanations, rebuilt and inspected the final six-page layout.

The arithmetic tests passed all 936 exact determinants, 1,300 modular comparisons and 128 complete moment vectors. The logs are in verification/. The eight recorded SHA-256 checks all passed. The mathematical conclusion is the full conjectured valuation and nonvanishing for every admissible polynomial and every positive order. No proof obligation remains.
