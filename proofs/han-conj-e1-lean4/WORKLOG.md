# Research record for Han, Conjecture 2.10

## Target and scope

I used the statement labelled `conj:E1` in Han's [v1 preprint](https://arxiv.org/abs/2612.42464), supplied locally as `https://arxiv.org/src/2612.42464v1`, lines 14918–14926. I read Part E at lines 10023–11188. The numerical table groups 72 examples with the same observed pattern. Eight of these satisfy the precise modulus-eight hypothesis. See the [referee review](AUDIT_ENDSTATE.md) for the distinction and the earlier announcement of the formula. A title and identifier search and the [author's repository](https://github.com/GuoniuHan/mahlerhankel) did not turn up an earlier proof in the sources I checked. This is limited evidence about priority.

The assumptions are exactly \(\rho\in\mathbb Z[x]\), \(\rho(0)=1\), \(\rho\equiv1-x+4x^2-2x^4-2x^5\bmod 8\). Let \(G=\prod_{k\ge0}\rho(x^{2^k})\), \(f=xG\) and \(H_n=\det(f_{i+j})_{0\le i,j<n}\). The target is the valuation \(n-2+E(n)\) for every \(n\ge2\), with \(E(0),\ldots,E(7)=0,1,0,0,1,2,1,0\), extended periodically. The degree of the lift is unrestricted.

## Discovery and discarded routes

1. Han's methods E1–E3 and E5 start with a reciprocal graft. His lifted one-dimensional gap method does not directly address a nullity-two middle determinant. I first explored the original form using the monic radical factor \(t(t+1)\) modulo two. As \(G\equiv1/(1+x)\) over \(\mathbb F_2\), all coefficients of \(G\) are odd. For \(d_j=(g_{j+1}+g_j)/2\) the reduced form on this radical has moments \(d_{j+1}+d_{j+2}\). The exact Schur correction for the representative uses the inverse of the first block \(\left(\begin{smallmatrix}0&1\\1&-1\end{smallmatrix}\right)\). The script `explore.py` solves its binary monic orthogonality systems with bitsets and records the corrections. This was a structural probe, with no optimization of coefficients or search for high-scoring examples.
2. The nondegenerate dimensions of the normalized form appeared at residues \(0,1,5,6\bmod8\). In the long and short gaps the leading polynomials looked respectively like \(s=t+1\) and \(z^3\) with \(z=t(t+1)\), multiplied by polynomials in \(T=z^4\). Comparing consecutive monic solutions suggested the continuants \(S_0=0,S_1=1,S_{i+2}=T S_{i+1}+S_i\). The representative gave the first three lifted entries \(2,2,0\bmod4\) in the long gap and the first \(2\bmod4\) in the short gap.
3. I switched to reciprocal moments for the proof. This removes the rank-two Schur correction and allows the polynomial in the Mahler equation to act by ordinary coefficient differences. I examined both \(t^2-t\) and \(t^2+t\), and also \(t^8+t^4\). The choice \(z=t^2+t\), \(T=z^4\) gives exact cancellations modulo four. Expanding general binomial powers introduces an avoidable correction depending on the exponent. Grouping in fours removes it because \(p(t)^4\equiv p(t^2)^2\bmod4\).
4. A tempting shortcut would infer that a monic degree-\(n\) polynomial whose first pairing occurs at \(d\ge n\) forces the principal \(n\)-minor to be odd. That inference fails in general. Moments zero below \(2n\) and one at \(2n\) give a counterexample to the shortcut with \(p=t^n\). I retained both intervening monic polynomials and propagated all four block determinants from the empty minor instead.
5. I used the existing workspace solution `https://github.com/2217173240/han-conj-e2-lean4/blob/ff040924de552ffbe5481e99261a327229f65cbd/Solution_Full.lean` for its general product, Toeplitz graft, linear functional, square substitution, continuant, degree, and valuation lemmas. Those common arguments are included directly in the final file. The normalized coefficient equations, quartic lift, gap and singleton polynomials, and integral determinant calculation here are specific to the present problem.


## Derivation and Lean map

All numbers here are exact. The six-page paper gives the argument in full. Relative line numbers below refer to `Solution_Full.lean`.

### Normalization, lines 26–378

The difference of factor \(k\) from one has order at least \(2^k\). The coefficientwise topology then gives an unordered `HasProd`, whose value is the `tprod` in `G`. The shift on indices and continuity of `PowerSeries.expand` give \(G(x)=\rho(x)G(x^2)\). For \(R=1/G=\sum r_jx^j\), the relation \(\rho R=R(x^2)\) reduces modulo eight without any degree cap.

The unit triangular Toeplitz transformation of the Hankel matrix with symbol \(R\), on both sides, gives a \(2\times2\) block of determinant \(-1\) and the negative reciprocal tail beginning at \(r_3\). The tail is even. Thus \(b_j=r_{j+3}/2\in\mathbb Z\) and \(H_{m+2}=-(-2)^mD_m\) with \(D_m=\det(b_{i+j})_{i,j<m}\). In particular the empty minor already covers \(n=2\). The residue constraints implied by the reciprocal identity are
\[
(b_0,\ldots,b_7)=(1,1,3,3,3,0,0,3),\quad
b_{2k+4}=b_{2k+3},\quad b_{2k+9}-b_{2k+8}=b_{k+3}+2b_{k+1}
\]
in \(\mathbb Z/4\mathbb Z\). To obtain the last two constraints, subtract the consecutive coefficients at indices \(2k+8,2k+9\) in the sense of the two difference equations on page 2 and reuse those equations with shifted \(k\).

### Moment identities, lines 380–746

Use \(L(t^j)=b_j\bmod4\), \(M=L\bmod2\), \(F(p)=p(t^2)\), \(J(p)=L((t-1)F(p))\). The two recurrences become \(L((t^2-t)F(p))=2p(0)\) and \(J(t^4p)=L(t^3p)+2L(tp)\). Also \(J(tp)\bmod2=M(p)-p(0)\). Substitution of \(z=t(t+1)\) gives \(L(z^2F(p))=-J(tp)\), \(L(z^3F(p))=0\). Section 2 of the paper derives
\[
M(z^j)=[j=0],\qquad B_j=M(tz^j),\qquad
B_0=1,\quad B_{2j+1}=0,\quad B_{2j+2}=B_j .
\]

The quartic lift `lift4` lets \(z^{4j}\) be replaced by \(F(z^{2j})\) modulo four. Put \(A_j=L(z^j)\). First \(A_{2j+1}=A_2=0\). Next \(J(tz^{k+2})=A_{k+2}+2B_k\) and \(J(tz^{2j+1})=0\). Using \(z^2=F(z)+2t^3\) yields \(A_{4j+4}=2B_{2j}\). For \(V_j=A_{4j+6}\) the recurrence \(V_j=-A_{2j+2}-2B_{2j}\) gives \(V_0=2,\ V_{2j+1}=0,\ V_{2j+2}=-V_j\), hence \(V_j=2B_j\). Finally \(J(z^{4j})=0\) because its shifted terms \(A_{4j+4}\) and \(2B_{4j+2}\) cancel. These identities determine the needed entries modulo four, see the table on page 4.

### The four families, lines 747–1142

Put \(U=tz^2\), \(C(p)=M(Up)\) on polynomials in \(T=z^4\). We have \(C(T^j)=B_{2j}\), \(C(p^2)=M(p)\) and \(C(Tp^2)=C(p)\). The continuant doubling formulas give \(C(S_{i+1})=1\) for every \(i\). For \(F_i=S_{i+1}+S_i\) one has \(M(F_i)=1\). For \(a=s^2,ts^2,z^2,z^6\), \(M(aT^j)=0\), so the cross terms in the square vanish modulo four. Thus \(L(ap^2)\) respectively equals \(2M(p),2M(p),0,2C(p)\). The Lean inductive predicate `Comb` only needs zero, powers and addition, since the continuants and their products use nonnegative sums of powers.

The four monic polynomials in each period are \(R_i=F_i+US_i,\ P_i=sF_i,\ W_i=F_i+US_{i+1},\ Q_i=z^3 S_{i+1}\). Their degrees are \(8i+(0,1,5,6)\), and the first nonzero binary moment occurs at \(8i+(0,4,5,7)\), respectively. The proof starts on \(z^j,tz^j\) for \(j<4\), reduces the test by a factor of \(z^4\) using the recurrences, and returns to ordinary monomials using \(t^2=z-t\). In particular
\[
 (L(P_i^2),L(tP_i^2),L(t^2P_i^2))=(2,2,0),\qquad L(Q_i^2)=2 .
\]

### Integral row division, lines 1143–1491

The monic basis change works over the integers. At any block boundary with odd determinant, the cross rectangles of the new Gram matrix are even, and its new square block is anti-triangular modulo two with ones on the anti-diagonal. Multiplication by the reversal permutation gives an odd determinant for every whole block, propagating the assertion to the next boundary. In the proper truncations of sizes \(1,2,3\) of the long block divide respectively the rows \(\{0\},\{0,1\},\{0\}\) of the new block by two, including their entries in the lower left rectangle. In the short block the only proper truncation has size one and we divide its only new row. The top right stays zero modulo two and each divided corner is invertible. The two-row middle corner is \(\left(\begin{smallmatrix}1&1\\1&0\end{smallmatrix}\right)\). The exact valuation of \(D_m\) is therefore periodic with residues \(0,0,1,2,1,0,0,1\). Equation (1) gives the requested law and nonvanishing. This argument needs no information on normalized moments modulo eight.

## Reproduction and checks

Run `./verify.sh` from this directory. It needs Python 3, a built Mathlib environment for Lean 4.33.1, Tectonic and the normal shell utilities including `shasum`. The release defaults to the pinned Lake package. Set `FORMAL_CONJECTURES` to use another matching checkout, or `TECTONIC` to supply an alternate executable. The local verification used Tectonic 0.17.0. Supply your own installation. The TeX engine may need its standard bundle cache or access to download missing packages. The verifier changes into the formal-conjectures checkout only for `lake env lean` and the version check. All generated project files stay here.

- `python3 -B explore.py` reproduces the bitset, Schur and moment diagnostics in `explore.txt`. The two signs of the quadratic and the quartic recurrences are checked from explicit binomial coefficients. The code labels the variable of the printed bitset polynomials `x`, corresponding to \(t\) in the proof.
- `python3 -B check.py` uses seed 261242464. It checks the representative and 15 signed random lifts with degree at most 25, including five degree-25 lifts. It compares the coefficient recurrence with direct finite sections, multiplies by the reciprocal, evaluates full and reduced Hankel determinants by fraction-free elimination, and checks the smallest determinants by permutation sums. There are 1,008 exact determinants of original orders 2 through 64. Normalized residue strings modulo eight varied across all 16 inputs, while their reductions modulo four agreed. The scripts supply independent sanity checks. The proofs have no finite search premise.
- `lake env lean Solution_Full.lean` is run from the requested checkout. During development I tested components in a local scratch directory and then compiled the combined standalone source with private helpers. A shell wrapper originally used the reserved zsh variable `status` after Lean ran. I corrected the wrapper and repeated the compile with a confirmed exit status. No development module is imported by the delivered file.
- `tectonic --color never --keep-logs paper/proof_han_E1_open.tex` produces the paper. I corrected two overfull lines in the references, increased the body to 12 points and rendered every page using Poppler's `pdftoppm -scale-to 1024 -png`. All six pages were checked visually.
- `python3 audit.py` checks the public theorem list, exact Lean diagnostics, source restrictions, Lean version and both TeX logs. `verification/SHA256SUMS` contains hashes for code, reproducible output fixtures, source and PDF.

## Final verification

On 2026-12-30 the release command `./verify.sh` succeeded. Lean 4.33.1 returned the following two lines and no diagnostics.

```text
'HanE1.mahler_convergence' depends on axioms: [propext, Classical.choice, Quot.sound]
'HanE1.han_E1' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Tectonic 0.17.0 produced six pages with no warnings or box diagnostics. The fixture comparisons, source audit and dependency audit passed. The theorem proves the full universally quantified conjecture. No unverified mathematical case remains.
