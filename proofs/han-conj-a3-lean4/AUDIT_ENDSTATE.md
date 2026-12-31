# Han Conjecture 2.2 · independent end-state audit

> **Release note.** The independent AI referee reviewed the original solver package. The release clarifies the congruence before (17) on page 5, as recommended below. The Lean file and arithmetic code are unchanged. The release verifier uses a pinned Lake project. Network archives, working logs and page images remain outside this repository.

**ENDSTATE_VERIFIED_AIRTIGHT** · 30 December 2026 UTC

I find the full theorem proved. All four requested checks pass. The result covers every positive order and every integer polynomial in the stated congruence class with constant term exactly one. No public resolution or announcement of this particular conjecture surfaced in the specified searches. The [priority record](audit_support/PRIORITY.md) separates related proofs, README announcements and search limitations. A minor clarification of a modular calculation appears below.

| Check | Result | Evidence |
|---|---|---|
| Primary statement and Lean | Pass | [Source](Solution_Full.lean), private replay, integrity checks |
| Independent exact arithmetic | Pass | [Standalone Python](audit_support/independent.py), [results](audit_support/independent.log) |
| Mathematical proof and rendering | Pass | [TeX](paper/proof_han_A3.tex), [PDF](paper/proof_han_A3.pdf), six rendered pages |
| Public priority | Pass within the search scope | [Nine sources and supplements](audit_support/PRIORITY.md), requests, web results |

## 1. Primary statement and formal proof

I retrieved [arXiv v1](https://arxiv.org/abs/2612.42464v1) and matched the extracted `mahlerhankel.tex` byte for byte to the supplied primary TeX. Its SHA-256 is `425f021b0d9f9035ec2351b1669b75bd9aa156ebfcbb3a45656c3076a4fd4566`. I compared the definitions at lines 91–112 and 422–445, the open-family discussion at 6486 ff., and the conventions and `conj:A3` at 14820–14854 with [v1 p. 267](https://arxiv.org/pdf/2612.42464v1#page=267) and the author's [29 December draft](https://github.com/GuoniuHan/mahlerhankel/blob/6029029c000933f10a6c16752549b6304736d0b7/mahlerhankel.pdf), pp. 14, 114, 272 and 273. The tag denotes the second conjecture in the final list. The earlier theorem called Method A3 concerns linear polynomials. Han's degree and order limits describe his tests only.

I read the 2,538-line Lean file, including all private reductions. The main statement at [lines 2527–2530](Solution_Full.lean#L2527) correctly quantifies `ρ : Polynomial ℤ` with `ρ.coeff 0 = 1`, `Allowed ρ`, and `n : ℕ` with `1 ≤ n`. I checked each interface.

- Lines 40–97 use `PowerSeries.expand (2^k)`, starting at `k=0`, and the topology of coefficientwise convergence. The order of each factor minus one is at least \(2^k\). Multipliability, `HasProd`, the constant coefficient and the functional equation are proved. This excludes a vacuous default value for the infinite product.
- Lines 100–169 encode divisibility by the constant polynomial 16 and prove equivalence to congruence at **every** coefficient. The quotient polynomial survives as a multiple of 16 in the power series argument. No leading sign, degree, nonnegative-coefficient or support hypothesis is added. The constant-term equation is a separate necessary hypothesis.
- `H` is the determinant over `Fin n` with entry at coefficient `i.val + j.val`. The valuation is `padicValInt 2` on the signed determinant, with nonvanishing proved separately. The left side is cast to integers and the right side begins `(n : ℤ) - 4`. The full table at [line 2386](Solution_Full.lean#L2386), in residue order 0 through 11, is \((3,3,3,2,0,0,1,1,0,0,2,3)\). At \(n=1,2,3\) the integer results are \(0,1,1\). Natural subtraction first would incorrectly give \(3,3,2\). Order zero is excluded.
- `Rec` contains only the initial coefficient and two residue recursions derived by `recG`. Sections Moment through Lift (175–1026) prove exact evenness before division, all twelve state components by strong induction, both binary steps, the pairing functionals and the two lifted zeros. Gram through Correct (1029–1592) implement both triples, all shifts, the head corrections and the precision-16 term. No finite data or imported custom theorem enters these steps.
- Index through Nonsing (1595–2227) prove the partner involution, identify every possible deficiency, justify each integer division in `Rec.scale` and eliminate any kernel vector over `ZMod 2`. The symmetry lemma is restricted to the odd tail when the extra column exists. Degree and Count (2230–2471) prove monicity, determinant preservation by \(CHC^{\mathsf T}\), the product of all scalings, and the shift by twelve before checking the twelve base remainders. The `decide` calls on these remainders do not impose a cutoff. Lines 2474–2534 prove the small determinants, assemble the two ranges and print the dependencies.

I inspected `verify.sh`, its Python imports, the TeX and Lean before execution. I ran `./verify.sh` on a private copy under the shared directory lock, released the lock I acquired and left the prebuilt environment in place. The replay ran from 04:29:50 to 04:30:13. Lean 4.33.1 and Tectonic 0.17.0 reproduced the eight original SHA-256 digests, including the PDF, and the experiment, toolchain, Lean and both TeX logs matched byte for byte.

There are 16 Mathlib imports, 185 private theorems and three public theorems. The only option increases heartbeats. No forbidden declaration, proof hole, native shortcut, custom elaborator, diagnostic suppression or extra axiom appeared. The complete [Lean output](verification/lean.log) lists exactly `[propext, Classical.choice, Quot.sound]` for each of `HanA3.product_converges`, `HanA3.allowed_iff` and `HanA3.han_A3`. The package uses the standard Lean axioms permitted by the specification.

## 2. Independent attack

[My checker](audit_support/independent.py) imports no solver code. It multiplies the finite polynomial factors directly through the largest needed coefficient. Higher factors have constant term one and cannot affect that prefix. For order \(k+1\), it constructs an integer polynomial \(P_k\) and checks its leading coefficient \(H_k\) and all \(k\) orthogonality equations. Replacing the last column of the Hankel matrix by this combination multiplies its determinant by \(H_k\). Expansion along that column gives \(H_k\mathcal G(x^kP_k)\), so cancellation of the checked nonzero \(H_k\) certifies the next determinant. This also verifies the proposed three-term update at every step. Direct Leibniz sums cross-check orders one through six.

The run passed **2,160 exact determinants across 36 polynomials, 216 Leibniz comparisons, 1,052 full moment vectors and 496 normalized matrix prefixes**. Orders reached 148. Tests include all 16 sign choices for four coefficient perturbations, dense lifts, very large signed coefficients, powers-of-two boundaries and sparse degree 4,097 with terms immediately inside and outside the order-100 cutoff. The representative gives \(H_1=1,\ H_2=-54,\ H_3=3794\).

The moment test uses the binomial expansion of \(Y^{4m}(1+Y)^{2m}\) at \(m=0,\ldots,256\) and around 512 and 1,024. It also tests both transitions on each scalar modulo four. The independent Gram calculation uses closed binomial formulas for the \(u_j\), constructs every pairing over the integers, infers deficient rows from actual residues, checks division remainders and computes binary rank by row operations for every prefix. It reproduces the table below.

Negative controls distinguish shifts at order one and base three at order five. Changing the sign of the quartic term gives valuation 4 in place of 1 at order five. Removing \(8x\) leaves the same class modulo eight, yet at order ten \(H_{10}=1,651,200\) has valuation 9 in place of 8. The tests challenge the hypotheses and do not serve as premises in the theorem.

## 3. Proof and page audit

I read the complete TeX and visually inspected the six Poppler renders at 112 dpi. The displays, indicators, exponents, page breaks, residue tables, references and page numbers are legible and unclipped. The original and replayed [Tectonic output](verification/tectonic.log) and [TeX log](verification/tex.log) contain no warnings, box diagnostics, missing glyphs or errors.

**Page 1, (1)–(3).** Coefficient extraction from the product gives both recurrences, including \(k=0\) with negative indices zero. In \(g_{4k}\) the term \(2g_{2k-1}\) vanishes modulo 16. In \(g_{4k-2}\) the odd terms leave the indicated multiple of eight. Starting at \(M_0=0,M_1=1\) yields \(M_k\equiv k\bmod2\), hence \(g_i\equiv[4\mid i]\). Second differences are even. Substitution before halving gives \(N_{2k}\equiv2M_k\) and \(N_{2k+1}\equiv N_k-M_{k+1}-M_k\bmod4\).

**Page 2, (4)–(7).** The initial vector is \((0,1,2,1,0,-1,2\mid0,-1,2,0,0)\bmod4\). The exact discrepancy \(Z^4-Z(Y^2)^2=4(Y^{11}+Y^{10}+Y^9)\) justifies the even step after taking powers. The odd step uses shifts 4, 5, 6 with weights 1, 2, 1. The final primed indices 12 and 10 require only \(M_6,N_4\) and lower shifts. These substitutions fix and double the column respectively, so \(c_m=2^{\operatorname{popcount}(m)}\bmod4\). Modulo two, \(Z(1)=0\) and Frobenius give the stated decimation on \(T_i\). Combining the shift identity with \(T_6(2m)=0\) gives \(T_2=T_3=T_4\) by induction. The last two entries of (7) follow by shifting the preceding functionals by \(Z\).

**Page 3, (8)–(11).** The polynomial recurrence proves the addition and doubling formulas, including \(u_0=0\). The even and odd rules for \(w\) give \(\mathcal W(u_i)=1\) for \(i>0\). Subtracting the two-product identity repeatedly gives \(\min(i,j)\bmod2\), whose first and second differences give the displayed indicator pairings. Expansion of the two triples using (7) gives \(I_3\) and rows \(100,001,011\) on matching blocks and zero between blocks. Leading degrees are \(3i,3i+1,3i+2\), also at \(i=0\). Using \(u_{i+1}(2)=i+1\) gives the parity of \(e(Q_i)\). The \(T_2\) rule gives \(d(Q_i)\equiv i\). The squares of the \(u_j\) contain only even powers over the integers, which is essential when applying the two zeros modulo four.

**Pages 4–5, (12)–(17).** Applying \(\Delta=Y-1\) twice to \(M\) gives \(2N\) exactly. The three head-correction rows agree with the permutation of the head monomials under \(i\mapsto-i\bmod4\), making the corrected head entries multiples of four for \(r>0\). Every tail pairing is unchanged modulo four and opposite parities pair to multiples of eight. Since \(\tau(Y^{2k})\equiv k+1\bmod2\), differencing after squaring contributes \(8p(1)\) in (15). On the class-one diagonal the mixed term vanishes modulo 16 after multiplication by four, and the head norm contributes \(8(d^2+de)\). Together with (10)–(11) this gives \(4\bmod8\) for \(V_i\) and \(8\bmod16\) for \(Q_i\). For the three ordered class pairs summing to four, the surviving correction is \(-4(d^2+e^2)\equiv4\bmod8\).

One wording clarification is useful before (17). The raw pairing **is congruent to** \(2\mathcal L_1(p^2)\) modulo 16 by (13). In the displayed modulo-eight calculation this is sufficient. For \(p=Q_0=Y\) and the representative, the actual integers are \(-1648\) and \(-160\), differing by \(-1488\). Reading the sentence as an integer equality would be wrong. The argument and Lean use only the valid congruence.

**Pages 5–6, (18) and nonsingularity.** The correction degree is at most three. Every prefix change of basis is lower unitriangular. In offset order the partners are \(0,3,2,1,4,11,10,9,8,7,6,5\). Comparing each partner with \(k=(n-4)\bmod12\) gives the following complete list.

| \(k\) | Deficient offsets | Extra column | Extra factors |
|---|---|---|---|
| 0, 1, 4, 5 | none | none | 0 |
| 2, 3 | 1 | none | 1 |
| 6, 11 | 5 | 5 | 2 |
| 7, 10 | 5, 6 | 5 | 3 |
| 8, 9 | 5, 6, 7 | none | 3 |

A deficient row has no secondary component-2 entry. Its head and tail entries are divisible by four. In the extra column, the diagonal is divisible by eight with odd quotient, and the only other possible deficient row is even, so the cross entry is divisible by eight. Head coordinates die first. In the odd tail with the extra column, each row divisor is twice the corresponding column divisor. The restricted matrix is symmetric with a single nonzero diagonal. Even tail columns vanish on these rows, so its quadratic form kills the exceptional coordinate without assuming symmetry of the whole normalized matrix. Component-2 columns are killed by their earlier component-1 partners, removing secondary terms from the other equations. The remaining offsets 1 or 6 have unit diagonal. In the joint 5,7 case the residual two-by-two determinant is one. This proves oddness of the normalized determinant. Shifting the table by four yields precisely \(E(n)\). The three smaller orders follow directly modulo four.

## 4. Priority and reproducibility

[The full priority audit](audit_support/PRIORITY.md) includes the search times, failed requests, retries and comparisons by statement. In particular, the [Anaxia branch with 38 entries](https://github.com/anaxia-research/ten-conjectures-combinatorics/blob/46165cf3fe615707a8eafba66b97fafb7b8f9c55/Forty_Conjectures/README.md) announces other Han results. Earlier PRs 3–4 and both directory names were checked. The public fixed-prime-power automaticity result does not give this growing valuation. No required search remained blocked.


Run `./verify.sh` to check the public package. For the separate arithmetic attack, run `python3 -B audit_support/independent.py` and compare the [recorded results](audit_support/independent.log). The coordinator reran both checks. The [release manifest](verification/SHA256SUMS) covers the clarified manuscript and the portable verifier.
