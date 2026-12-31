# Han E2 research and verification log

**Outcome on 30 December 2026** — ENDSTATE_COMPLETE_LEAN.

The file [Solution_Full.lean](Solution_Full.lean) proves Han's entire Conjecture 2.11, including nonvanishing. The proof covers polynomials of arbitrary degree and every integer index at least two. The [paper](paper/proof_han_E2.pdf) gives a self-contained mathematical argument. The numerical experiments below have no role in any Lean hypothesis.

## 1. Source, scope and prior work

The original proof and checks used a prebuilt Lean 4.33.1 environment. This release pins the matching Mathlib revision in `lakefile.toml`.

I read the supplied TeX of [G.-N. Han, Nonvanishing of the Hankel determinants of Mahler products, arXiv:2612.42464v1](https://arxiv.org/abs/2612.42464v1) directly. The source file is `mahlerhankel.tex` and its SHA-256 is `425f021b0d9f9035ec2351b1669b75bd9aa156ebfcbb3a45656c3076a4fd4566`.

* Lines 93–99 specify integral polynomials with constant coefficient exactly 1, the infinite product and its functional equation.
* Lines 10023–11187 comprise Part E. The setting fixes the leading Hankel matrix of the shifted series, starting at index zero. I read the methods E1 through E6, including the E5 statement and proof at lines 10848–11038. E1 supplies the relevant period-four parity pattern. E5 suggests factoring out four per remaining dimension using a reciprocal series.
* Lines 14820–14932 contain the context for the target. Counting the conjectures after the section heading identifies the eleventh as label `conj:E2`, at line 14927. The source separately uses “Method E2” for a proved period-two result in Part E. The task concerns the slope-two conjecture in the final conjectures section.
* I searched for the title, arXiv identifier, “Conjecture 2.11”, “slope two”, the quadratic coefficient pattern, and combinations with Hankel, Mahler, Stern, proof and solution. Searches covered the open web and targeted arXiv, GitHub, MathOverflow, Zenodo, Preprints.org, OSF, HAL, Math Stack Exchange and ResearchGate. I found the source and related results for Stern's sequence, with no earlier resolution of this statement. Search results alone cannot establish priority. The subsequent [publication review](PRIORITY.md) identified an earlier announcement by D. Bhattacharjee.

The exact hypotheses are \(\rho\in\mathbb Z[x]\), \(\rho(0)=1\), reduction coefficientwise to \(1+3x+9x^2\) over \(\mathbb Z/16\mathbb Z\), and \(n\ge2\). The coefficients in degrees at least three may be any integer multiples of 16. With \(G=\prod_{k\ge0}\rho(x^{2^k})\), the claim is
\[
 H_n=\det([x^{i+j}]xG)_{0\le i,j<n}\ne0,\qquad
 \nu_2(H_n)=2n-4+\mathbf1_{n\equiv1\ (4)}.
\]
The product condition matters. Replacing the constant by an arbitrary integer congruent to 1 modulo 16 need not give a coefficientwise convergent product over the integers. Under the given normalization, the factor with exponent \(2^k\) is 1 through degree \(2^k-1\). Every coefficient stabilizes independently of the order in which the finite sets of factors grow.

## 2. Exact experiments

Run `python3 check.py` to reproduce [checks.txt](checks.txt). The seed is 261242464. The eleven input polynomials have degrees 2, 3, 5, 8, 11, 15, 18, 19, 20, 20, 20. The first is the representative. The other ten add 16 times independent coefficients from −5 to 5 to every nonconstant position, with a zero highest coefficient replaced by −16 in the resulting polynomial. The output records all coefficients in increasing order.

I compared two independently computed coefficient arrays through degree 159 in G. One uses direct multiplication of truncated factors, including factors past the stabilization point. The other uses the relation
\[
 g_n=\sum_{0\le j\le n,\ j\equiv n\ (2)}\rho_j g_{(n-j)/2},\qquad g_0=1.
\]
For the shifted Hankel matrix I swapped the first two rows, then performed fraction-free Bareiss elimination with exact division checked at every step. The sign of each leading determinant of size at least two is restored. A Leibniz expansion verifies the sign and value independently through size five.

All 869 determinants for \(2\le n\le80\) satisfied the law. The script computes each valuation from the actual integer before comparing it with the formula. Every line of units is the signed quotient \(H_n/2^{\nu_2(H_n)}\) reduced modulo 2, 4 or 8 in increasing order from 2 through 80. There was one distinct string modulo 2, seven modulo 4 and eleven modulo 8. Thus a common full signed unit sequence modulo 4 or 8 would fail on these data. No automaticity assumption is used.

I also tested changes by eight. For \(1+3x+x^2\) the first failure is \(H_5=6912=2^8\cdot27\), while the formula gives valuation 7. For \(1+3x+9x^2+8x^3\) it is \(H_5=-276736\), again of valuation 8. Direct permutation expansion checks both. The separate lift \(1+11x+9x^2\) did not fail through 16. The two failures suffice to rule out weakening the polynomial congruence to modulus eight.

## 3. Derivation and approaches set aside

**Reciprocal reduction.** Han's E5 classes reduce modulo 4 to \(1+x\) or \(1-x+2x^3\). The present class reduces to \(1-x+x^2\), so E5's final criterion does not apply. Its initial reciprocal operation still works. For the representative write \(U=1-3x-3x^2\). A direct calculation gives
\[
 U(x^2)-(1+3x+9x^2)U(x)=36x^3+24x^4.
\]
In particular division by \(4x^3\) gives \(9+6x\). For all lifts the first three reciprocal coefficients are fixed modulo 16. I used the coefficient recursion of \(R=G^{-1}\) to prove that \(r_{k+3}=4b_k\) over the integers for every \(k\). Multiplying the Hankel matrix by the unit triangular Toeplitz matrix of R on the left and its transpose on the right splits off the block with rows \((0,1),(1,r_1)\). The remaining block has entries \(-r_{i+j+3}\). This proves
\[
 H_{m+2}=-(-4)^mD_m,\qquad D_m=\det(b_{i+j})_{0\le i,j<m}.
\]
The Lean proof establishes this finite matrix identity by convolution, including size zero for the remaining block.

**Choice of moments.** A direct use of E1's trace and residue computation would also require controlling the changed sign of the linear coefficient and the extra \(2x\) in the normalized numerator. The reduced parity criterion alone cannot distinguish exact valuation one from higher valuations at a gap. I instead worked with an integer-polynomial moment variable \(t\) and \(L(t^j)=b_j\bmod4\). Let \(M=L\bmod2\), \(q=t^2-t+1\), \(T=t^2q\) and \(F(P)=P(t^2)\). The normalized generating series satisfies \((1-x+x^2)\sum b_jx^j=1+2x+x^3\sum b_jx^{2j}\) modulo 4. Its two coefficient relations become
\[
 L(qt^{2j}F(P))=0,\qquad L(qt^{2j+1}F(P))=L(t^jP).
\]
Modulo two, \(F(P)\) can be replaced by \(P^2\). The quartic is also the reversal of the period-four denominator coefficient in the Stern-class calculation.

Run `python3 explore.py` to reproduce [explore.txt](explore.txt). This preserves the exploratory calculations of \(L(t^rT^k)\) for \(0\le r<12\), \(0\le k<44\) and the binary continuant pairings for the first nine degrees in T. The computation applies the shift operation \(v_j\mapsto v_{j+4}-v_{j+3}+v_{j+2}\) to moment arrays. Three parity rows vanish, and the fourth row modulo 4 appears to be twice the first parity row shifted one place. I also tried organizing the whole determinant around two systems of orthogonal polynomials for the shifted and unshifted binary moments. The shifted pairing was diagonal in the tested continuants, whereas the unshifted pairing was dense. A simultaneous induction on the first nonzero moments avoids having to evaluate either full pairing matrix.

**Proof of the lift.** The parity recurrences in Section 2 of the paper show that \(A_r(k)=M(t^rT^k)\) vanishes for \(r=2,3,4\) at every index. Expanding one T then gives \(A_5=A_6=A_8\). The sequence \(C_k=A_1(k)\) satisfies \(C_0=1\), \(C_{2j+1}=C_j\), \(C_{2j+2}=0\). The critical obstacle modulo four is that squaring no longer equals substitution. Exactly
\[
 T^2=F(T)+2W,\qquad W=-t^7+2t^6-t^5.
\]
The binomial correction to \((T^j)^2\) is \(2jW F(T^{j-1})\) modulo four for \(j\ge1\). After multiplication by \(t^4T\) or \(t^4T^2\), its parity test is respectively \(A_6+A_5\) or \(A_8+A_6\), both zero. Consequently \(B_k=L(t^4T^k)\) satisfies \(B_0=2\), \(B_{2j+1}=0\), \(B_{2j+2}=-B_j\). This proves \(B_k=2C_{k+1}\) by induction. Linear extension and (2) of the paper give \(L((t^2P)^2)=2M(tP)\) for all \(P\in\mathbb Z[T]\), with doubling from the two-element field to the even residues modulo 4.

**Universal determinant step.** Define \(S_0=0,S_1=1,S_{i+2}=TS_{i+1}+S_i\). Doubling identities imply \(M(tS_{i+1})=1\) for all i. The four monic polynomials in Section 4 of the paper have degrees \(4i+r\) for \(r=0,1,2,3\), and their first nonzero moments occur in the order \(4i,4i+1,4i+3,4i+2\). This is proved simultaneously by multiplying by t and inducting on the test exponent. The third polynomial \(U_i=t^2 S_{i+1}\) has \(L(U_i^2)=2\). After replacing the matching monomial, the off-diagonal entries in its row and column at size \(4i+3\) are even. Every determinant term missing its diagonal entry uses two such factors. Thus \(D_{4i+3}=2D_{4i+2}\bmod4\). At the next size the same row pairs only with the new column modulo two. The other two steps preserve parity, starting from \(D_0=1\). This proves the full result independently of the experiments.

## 4. Lean development and verification

The machine used Lean 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, with mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The lake manifest SHA-256 is `c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9`.

For development I queried mathlib declarations with temporary Lean probes and compiled successive fragments using the checkout's Lean path. Points corrected during assembly included dependent rewriting of the nonzero exponent in `expand`, explicit reindexing of natural-number arguments before applying integer divisibility arithmetic, and the last-column embedding in the Laplace expansion. The final file has no temporary inputs or auxiliary project imports. Its only imports are mathlib modules. Standard kernel `decide` checks elementary finite-ring identities, never a bounded family of indices in the statement.

| Lean declarations | Purpose |
| --- | --- |
| `factor`, `G`, `H`, `mahler_convergence`, `mahler_eq` | Infinite product, coefficient topology, functional equation |
| `graft`, `divide_tail`, `normalize` | Exact Toeplitz congruence and integer normalization |
| `discr`, `vanish`, `M5`, `Codd`, `Ceven` | Parity recurrences |
| `liftT`, `vanishW`, `fourth` | Squaring correction and lifted moment identity |
| `doubling`, `Sone`, `normS`, `lead`, `mons` | Monic basis, moments and norms |
| `gramDet`, `lastDet`, `stepUnit`, `stepPair`, `blocks` | Determinants in every size |
| `valK`, `pow_val`, `han_E2` | Nonvanishing and the integer valuation formula |

Reproduce everything from this directory with `./verify.sh`. For Lean alone the exact invocation is

```sh
proof="$PWD/Solution_Full.lean"
cd "${FORMAL_CONJECTURES:-$PWD}"
lake env lean "$proof"
```

I ran that invocation successfully. Both public theorems report exactly `[propext, Classical.choice, Quot.sound]`. The script checks that output byte-for-line, checks the list of public theorems and proof commands, and rejects the prohibited declarations and proof shortcuts. See [the Lean log](verification/lean.log).

The Python checks use the standard library and were run with Python 3.9.6. Tectonic 0.17.0 was available as a local Apple Silicon executable, installed outside the public repository. Its SHA-256 is `b52b5a730e2b0b33087304f7720f649603953f270a6b1c88bb031e1ae01f7f9c`. The first cached-only paper trial lacked fonts. A normal Tectonic run retrieved those resources, then I reflowed the long theorem names and citation and rebuilt with no warnings. I inspected all five pages rendered by Poppler 26.11.0 at a long side of 1050 pixels. The verification script sets `SOURCE_DATE_EPOCH=1798588800` when rebuilding the PDF. A fresh machine may need to populate the Tectonic bundle cache. The optional environment variables `FORMAL_CONJECTURES` and `TECTONIC` select equivalent local installations.

I ran the full verification a second time after removing the Lean development fragments. The listed SHA-256 hashes were identical on both runs. I rendered the resulting PDF again and compared every page byte-for-byte with its reviewed PNG. All five matched.

The final logs and checksums are in [verification](verification/). The [audit script](audit.py) also checks the TeX logs for warnings, missing characters and box problems and verifies the paper page count. I removed temporary probes, duplicate Lean fragments and page rasters after verification. No fixed-size claim, search heuristic, external computation or additional mathematical hypothesis remains in the proof.
