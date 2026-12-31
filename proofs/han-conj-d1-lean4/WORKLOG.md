# Research log for Han, Conjecture 2.8

**30 December 2026, Singapore.** The result is a proof for every permitted polynomial and all orders. The full proof is in [Solution_Full.lean](Solution_Full.lean) and the mathematical argument is in [the six-page paper](paper/proof_han_D1.pdf).

## Scope and source check

I read the supplied [TeX source](https://arxiv.org/src/2612.42464v1), lines 9415–10022 and 14900–14907. Its SHA-256 is `425f021b0d9f9035ec2351b1669b75bd9aa156ebfcbb3a45656c3076a4fd4566`. I distinguished the conjecture with label `conj:D1` from **Theorem D1** in Part D, which handles a different parity class of the perturbation.

For corroboration, I checked [arXiv:2612.42464v1](https://arxiv.org/abs/2612.42464v1) and rendered page 274 from the [author's 29 December draft](https://raw.githubusercontent.com/GuoniuHan/mahlerhankel/main/mahlerhankel.pdf). It still identifies the family-I statement as Conjecture 2.8. I looked for the paper title and the terms “Conjecture 2.8”, “family I”, “proof” and “solved”, and checked the [author's related-paper index](https://github.com/GuoniuHan/mahlerhankel/blob/main/PAPERS.md). I found no earlier resolution. The search establishes the status in the sources checked. It cannot exclude an unindexed or unpublished independent proof.

I used exactly the hypotheses \( \rho\in\mathbb Z[x]\), \(\rho(0)=1\), \([x]\rho=0\), and
\(\rho\bmod64=1-3x^2+4x^3\) as an equality of polynomials. In particular, higher terms can be arbitrary signed multiples of 64. No conditions on degree, size or sign enter the theorem. The shift is \(xf=G-1\), so the moments are \(g_{i+1}\), including \(g_1=0\).

## Research sequence

### 1. Why the first approximation did not settle the question

The mod-4 rational approximation \(G\equiv1/(1-x^2)\) predicts the factor \(4^{n-2}\). In Han's discussion of family I the odd part of the perturbation starts in degree three. The leading quadratic forms then degenerate, and treating just that approximation leaves an uncontrolled odd-size factor. Lower precision also cannot distinguish a normalized determinant congruent to 8 modulo 16 from zero. I therefore kept the original Hankel form and took differences in its monic basis.

Put \(g_{-1}=0\). The Mahler equation gives
\[
 g_{2i+1}\equiv4g_{i-1},\qquad g_{2i+2}\equiv g_{i+1}-3g_i\pmod {64}.
\]
First prove \(g_{2i}\equiv1\), \(g_{2i+1}\equiv0\bmod4\), then set
\(\ell_i=(g_{i+1}-g_{i-1})/4,\ a_i=\ell_{i+2},\ b_i=a_{i+2}-a_i\).
For \(W=t^2-1\), using the monic basis \(1,t,Wp_0,Wp_1,\ldots\) permits division of each column from the third onwards by 4 over the integers. With \(N=n-2\), this gives \(H_n=4^N D_N\). The initial two by two block is congruent to
\(\left(\begin{smallmatrix}0&-3\\-3&4\end{smallmatrix}\right)\) modulo 16 and has determinant 7 there. The Schur complement is the symmetric form
\[
 M(p,q)=b(pq)-4\{a(p)a(tq)+a(tp)a(q)\}
\]
in moment notation. Thus \(D_N\) equals 7 times the leading determinant of \(M\) modulo 16. This isolates exactly where the boundary terms enter.

### 2. Exploratory calculations and the sign choice

[explore.py](explore.py) computes the coefficient recurrence modulo 64 and eliminates complete blocks over \(\mathbb Z/16\mathbb Z\) with odd pivots. I compared both signs in \(t^4\pm t^2\). The trial polynomials used the recurrence \(U_{j+1}=T U_j-U_{j-1}\), for which the product is a sum of the \(U_k\) in steps of two. The initial data suggested that the parity blocks have length four and the pivots have period two in the block number.

With the plus sign the raw leading entry of an odd block changed between 8 and 0. With \(T=t^4-t^2\) it stayed zero, and the Schur correction was 8. The latter sign also has the useful identity \(T(y^2)=T(y)^2+2yT(y)\) for \(T(y)=y^2-y\). I used this sign and the recurrence \(Q_{j+1}=TQ_j+Q_{j-1}\) in the proof. This choice gives convenient doubling identities over the integers. The formal argument rederives every needed congruence with this recurrence.

A tempting stronger hypothesis that every transformed moment was periodic failed. For example the row at shift three in the exploratory output is irregular modulo 4. The needed data are more limited. For odd blocks only the parity of the odd-index contributions and one special coefficient of the even-index contributions enter the quadratic correction. Powers of \(y^2-y\) exposed sparse sequences \(A_k,B_k\). The last five lines of [the exploratory trace](verification/explore.txt) reproduce these transforms. The list called `a` in the exploratory code has an extra leading difference, so the paper's \(a_i\) is stored at index \(i+1\).

### 3. Proving the transformed moments for every exponent

Write \(L(y^i)=\ell_i,\ m(y^i)=b_{2i},\ d(y^i)=b_{2i+1}\). The two decimations of \(L\) are
\[
 L(p(y^2))=p(0)-p(-1),\quad L(yp(y^2))=L(p)-p(-1)\pmod4.
\]
For \(A_k=L(T^k), B_k=L(yT^k)\), expansion to first order in \(2yT\) gives the four raw recurrences on page 3 of the paper. First \(2A_k=0\) and \(2B_{2k}=2[k=0]\). Then the term \(2kB_{2k-1}\) vanishes except at \(k=1\), where it cancels \(-2^k\) modulo 4. The resulting identities are
\[
 A_{2k}=0,\quad B_{2k}=A_k-[k=0],\quad
 A_{2k+1}=A_k+2[k=0],\quad 2B_k=A_k+2[k=0].
\]
Define \(J(p)=L(yTp)\bmod2\). It satisfies \(J(1)=1,\ J(T^{2k+1})=0,\ J(T^{2k+2})=J(T^k)\). The doubling formulas imply \(J(Q_i)=[i=0]\). The three-term recurrence gives \(J(Q_iQ_j)=[i=j]\) and, for \(i<j\), \(J(TQ_iQ_j)=[i+1=j]\).

The normalized moments satisfy
\[
 d(p)\equiv L(Tp)+2p(-1)\pmod4,\qquad
 m(Tp)\equiv4\{L(Tp)-2L(yp)-p(-1)\}\pmod {16}.
\]
In particular \(m(T^{4k+2})=0\bmod16\) and \(m(T^l)=0\bmod8\) for \(l\ge2\). Thus \(m(Q_j^2)=0\bmod16\) when \(j\) is odd, by separating squares from doubled cross terms. This avoids any need to predict the irregular moments individually.

### 4. The missing correction

For \(p_{4i+k}=t^kQ_i(t^2)\), with the substitution \(y=t^2\), the parity of the entry at \((i,k),(j,l)\) is \([i=j][k+l\in\{3,5\}]\). Hence every complete block of four is invertible modulo 2. The earlier complete blocks form an invertible matrix \(A\) modulo 16. All cross columns are even, so their Schur correction is zero modulo 4.

For an odd block \(j\) its raw entry at \((j,0),(j,0)\) vanishes modulo 16, including the boundary correction. Write \(c_{ik}=M_{ik,j0}\) for \(i<j\), set \(w_{i0}=c_{i3}\) and set the other components to zero. By the entry congruences on page 5, \(Aw\equiv c\bmod4\). Expanding \(c=Aw+u\) with \(w\) even and \(4\mid u\) gives \(c^\mathsf T A^{-1}c=w^\mathsf T Aw\bmod16\). In this last expression only \(w_{j-1,0}\) contributes. It is 2 modulo 4 and the corresponding diagonal is 2 modulo 4. The result is \(8\bmod16\). The new first pivot is therefore \(0-8=8\bmod16\). This is the step that resolves the highest excess.

For \(N=4j+a\), the four leading corners for \(a=0,1,2,3\) have valuations \(0,1,2,1\) when \(j\) is even and \(0,3,2,3\) when \(j\) is odd. Their determinant calculation on page 6 uses the symmetry of the three by three corner to combine two mixed terms. Shifting back by 2 yields the required \(E\). The empty determinant equals 1 and the order-one determinant equals 0.

## Formalization and verification record

I used the local Lean 4.33.1 project as a read-only source of the toolchain and compiled Mathlib. The general expansion/convergence argument and generic monic Gram determinant calculation were adapted from the local [Han E2 formalization](https://github.com/2217173240/han-conj-e2-lean4/blob/ff040924de552ffbe5481e99261a327229f65cbd/Solution_Full.lean). This prior file treats \(xG\) and a different conjecture. The present file imports only Mathlib. There is no dependency on a sibling project or any exploratory data.

Development used temporary sections under this directory to check the algebra incrementally. The temporary module copies and compiled objects were removed after consolidation. During development I fixed a successor-index normalization in the integral division argument, made ring homomorphisms explicit where Lean selected linear maps, and used the correct direction of the inverse-transpose identity. In the paper I split an oversized equation and reflowed the reference. The final checks use only the files listed below.

| File or section | Purpose |
| --- | --- |
| [Solution_Full.lean](Solution_Full.lean), lines 1–271 | Actual infinite product, coefficientwise convergence and coefficient recurrences |
| Lines 274–641 | Decimation, modulus-four identities, monic continuants and orthogonality |
| Lines 644–892 | Residue classes of all necessary entries and the odd-block diagonal |
| Lines 895–1074 | Unit triangular basis, integer column division and first Schur complement |
| Lines 1077–1289 | Complete blocks, inverse correction and its single contributing coordinate |
| Lines 1292–1502 | All four corners, scaled congruence, valuation, shift and uniqueness of the zero |
| [explore.py](explore.py) | Recreate both sign trials, transformed moments and raw versus reduced entries |
| [check.py](check.py) | Independent direct products, integer Bareiss elimination and explicit basis checks |
| [audit.py](audit.py) | Check imports, forbidden constructs, public dependency reports, logs and PDF completeness |
| [verify.sh](verify.sh) | Run the Python checks, compile the entire proof and paper, audit and hash the results |

Reproduce from this directory with `./verify.sh`. The release defaults to the pinned Lake package and Tectonic on PATH. On other installations set `FORMAL_CONJECTURES` to the equivalent prebuilt Lean project and `TECTONIC` to the executable. Python uses the standard library. Tectonic needs its normal bundle cache or network access on first use.

The deterministic tests use seed 261242464, 32 signed lifts with degrees 4 through 25, coefficients through degree 511 and 1,120 exact integer determinants for orders 2 through 36. They also separately construct the proof's basis and test 32 complete blocks. All passed. They supply cross-checks only. The theorem uses unrestricted quantifiers over polynomials and orders.

The required standalone command was run from the specified project. [The kernel log](verification/lean.log) contains exactly three dependency lines, each listing `[propext, Classical.choice, Quot.sound]`. [Tectonic](verification/tectonic.log) produced six pages without warnings or box diagnostics. I rendered every page with Poppler and inspected the layout. The final [hash manifest](verification/SHA256SUMS) covers the source, PDF and verification scripts.
