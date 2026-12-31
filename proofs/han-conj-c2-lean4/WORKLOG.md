# Worklog for Han’s Conjecture 2.6

**ENDSTATE_COMPLETE_LEAN** · 30 December 2026, Singapore time

The proof covers every integer polynomial of the stated class and every order \(n\ge1\). The single-file Lean proof, the arithmetic diagnostics, the nine-state computation and the five-page paper can be checked by running `./verify.sh` in this directory. The run finished with exit code 0.

## 11:52–11:54 · Scope and source check

The source is Guo-Niu Han, [Nonvanishing of the Hankel determinants of Mahler products](https://arxiv.org/abs/2612.42464v1), 26 December 2026. The supplied TeX file is `https://arxiv.org/src/2612.42464v1`, SHA-256 `425f021b0d9f9035ec2351b1669b75bd9aa156ebfcbb3a45656c3076a4fd4566`. Relevant locations are Part C at lines 6768–9414, the methods overview at 6771–6859, the Hankel lemmas at 6889–6965, the modulo-eight arguments of C8 and C9 at 8789–9359, the relation among the methods at 9360–9374 and the open cases in Section 15 at 9375–9413. The final Conjectures section specifies its numerical checks at 14820–14837. The exact target `conj:C2` and its comment are at 14885–14891.

Theorem C2 in the body of Part C has different hypotheses. The methods C1–C3, C5, C6, C8 and C9 start with constant reduction of \(\rho\), and C4 and C7 treat reduction \(1+x\). In Section 15 Han lists 808 open polynomials with reduction \(1+x^2\), including \(1-2x-x^2\). The conjecture comment says the particular law was observed for 195 polynomials and indicates that modulus eight is insufficient. The supplied dispatch also reports a 29 December check of the author’s PDF and a nine-platform screening. I searched the web by the title and arXiv number in combination with “2.6”, “Conjecture 2.6”, “Han”, “mahlerhankel”, the polynomial, “shift”, “period six”, “mod 16” and “proof”. The results located the original paper, listings and different shifted Hankel results. I found no earlier resolution of this conjecture. Searches cannot certify absolute priority or exclude unpublished work.

The standing assumptions are
\[
 \rho\in\mathbb Z[x],\qquad \rho(0)=1,\qquad
 \rho=1-2x-x^2+16\tau,\qquad \tau\in x\mathbb Z[x].
\]
There is no degree bound. The product is \(G=\prod_{j\ge0}\rho(x^{2^j})=\sum g_kx^k\), the shifted series is \(f=(G-1)/x\), and \(H_n=\det(g_{i+j+1})_{i,j<n}\). All indices start at zero. The empty determinant is one. The desired excess at residues \(0,1,2,3,4,5\) modulo six is \(2,2,0,1,0,2\).

## 11:53–11:58 · Finding the basis and the finite calculation

### Initial reduction

Every coefficient of the product stabilizes. In the coefficientwise topology the order of the deviation of the \(j\)-th factor from one tends to infinity, since it is at least \(2^j\). Extracting the first factor gives \(G(x)=\rho(x)G(x^2)\). Thus for all \(k\ge0\)
\[
 g_{2k+1}\equiv-2g_k,\qquad g_{2k+2}\equiv g_{k+1}-g_k\pmod {16}.
\]
With \(g_0=1\) these imply \(g_{2k}\) odd and \(g_{2k+1}\) even. The suggested reduction \(\bar G=(1+x^2)^{-1}\) is correct. Only the first two rows persist in a basis beginning \(1,z,z^2-1,z(z^2-1),\ldots\) modulo two. This gives the universal factor \(2^{n-2}\) for \(n\ge2\). At \(n=1\), \(g_1\equiv-2\pmod{16}\) already gives the answer.

### Explored routes and changes of approach

* Separating even and odd indices in the original matrix gives diagonal blocks with moments \(-2g_j,-2g_{j+1}\) and cross moments \(d_j=g_{j+1}-g_j\) modulo 16. I considered a determinant of a matrix pencil for the even orders. That approach did not directly handle odd orders or control corrections after dividing out powers of two. I did not assume the finite Hankel blocks commute.
* I also computed the first coefficients of the reciprocal series using \(r_0=1,r_1=2\) and \(r_i=2r_{i-1}+r_{i-2}+[i\ {\rm even}]r_{i/2}\) for the baseline polynomial at \(i\ge2\). Its parity makes the first two coordinates simple, but its higher moments were less convenient. I returned to the original series and used the basis factor \(z^2-1\).
* In this basis the reduced binary cross moments are \(t_k=(d_{k+2}-2d_{k+1}+d_k)/2\bmod 2\). The first 48 are `100111111001100110011111100111111001111110011001`. Binary elimination with a monic unknown gave the first polynomial degrees \(0,1,3,4,6,7,9,10,\ldots\). With coefficients read from degree zero upwards, the polynomials at degrees 3, 4 and 7 are `1011`, `00011` and `01000101`. These are \(1+T,zT,z(T^2+1)\) modulo two for \(T=z^2(z+1)\). This suggested the continuants below. No optimization over samples was used.
* The two integral lifts \(z^2(z-1)\) and \(z^2(z+1)\) agree in characteristic two. Comparing the modulo-four values of \(V(z^iT^k)\) suggested the plus sign, for which the \(i=2,3\) columns agree. I first investigated direct recurrences using \(T^2=F(T)+2z^5\), where \(Fp=p(z^2)\). Expanding general powers brought in binomial correction terms. Taking the fourth power immediately eliminates them modulo eight. A trial enumeration by direct large binomial sums was stopped because it repeatedly computed the same data. Closure under two linear maps gave the complete calculation with nine rows.
* The bordered determinant in Part C and the treatment of diagonal contributions for C9 suggested working with symmetric Schur complements. For this class the mod-two matrix has zero diagonal and is symmetric. This makes every diagonal correction from the completed blocks vanish modulo eight. The first two coordinates require their own explicit correction.

The discovery calculations were first run as short Python commands. Their final reproducible versions are `experiment.py` and `states.py`. The former includes the binary linear systems, moment sequences and full determinant comparisons. The latter constructs the actual closed orbit.

### Linear forms and certificate

Define \(L(1)=0\), \(L(z^{k+1})=g_k\), \(I(p)=L(z^2p)\), \(U(p)=L(z(z-1)p)\) and \(V(p)=L(z(z-1)^2p)/2\). Parity makes \(V\) integral and \(U(p)\equiv p(1)\pmod2\). The zero at the start of \(L\) is useful because the two identities
\[
 L(Fp)\equiv-2L(p),\qquad L(zFp)\equiv L((z-1)p)\pmod{16}
\]
now have no boundary correction. In the paper the series variable is \(x\), and \(z\) denotes the moment variable.

The row for \(n\) is \(r_i(n)=L(z^i T^{4n})\bmod8\), for \(0\le i<16\). For \(r=r(n)\) let \(d_{2i}=-2r_i,\ d_{2i+1}=r_{i+1}-r_i\) in this paragraph. From \(T^8\equiv F(T^4)\pmod8\),
\[
 r_i(2n)=d_i,\qquad r_i(2n+1)=\sum_{t=0}^4\binom4t d_{i+8+t}.
\]
The largest \(d\)-index used is 27, which only needs \(r_{13},r_{14}\). The output for \(V(z^3T^{4n+3})\) uses \(r_{15}\). This explains the width. Start at the row `0165476703274121`. In breadth-first order, taking the zero digit before the one digit, the nine states have transitions
\[
 l=(0,2,2,5,5,5,8,8,8),\qquad r=(1,3,4,6,7,8,6,7,8).
\]
The full rows and all output values appear in the paper and `verification/states.log`. For \(0\le j\le3\) let \(u_i=\sum_t\binom jt r_{i+2j+t}\). The entry for \(V(z^iT^{4n+j})\bmod4\) is the even representative of \(u_{i+3}-2u_{i+2}+u_{i+1}\pmod8\), divided by two.

Set \(\delta_k=[k=0]\), \(a_k=[k+1\text{ is a power of two}]\). Marking states \(0,1,3,6\) gives \(a_n\) by the transition rules \(a_{2n}=\delta_n,\ a_{2n+1}=a_n\). The outputs prove
\[
\begin{aligned}
 V(T^k)&\equiv\delta_k,\quad
 V(zT^k)\equiv V(z^2T^k)\equiv a_k+\delta_k &&\pmod2,\\
 V(z^3T^k)&\equiv V(z^2T^k),\quad V(z^2T^{2k})\equiv2\delta_k &&\pmod4 .
\end{aligned}
\]
Closure proves identities for every exponent by binary induction. Lean checks each finite identity by ordinary kernel reduction and proves both the transition rule and its application to all exponents. It takes no computational input from Python.

## 11:58–12:11 · All-order proof and Lean construction

### Continuants

Let \(M=V\bmod2\), \(A(p)=M((z-1)p)\), \(S_0=0\), \(S_1=1\) and \(S_{i+2}=TS_{i+1}+S_i\). For \(P\in\mathbb Z[T]\) the output identities give \(M(P)=P(0)\bmod2\), \(A(zP)=A(z^2P)=0\), \(A(P^2)=M(P)\), \(A(TP^2)=A(P)\). Write \(\chi_i=[i\text{ odd}]\). Then \(M(S_i)=\chi_i\). The doubling identities
\[
 S_{2i+1}=S_{i+1}^2+S_i^2,\qquad S_{2i+2}=T S_{i+1}^2+2S_{i+1}S_i
\]
give \(A(S_{i+1})=1\) for every \(i\ge0\). The addition identity
\(S_{i+1}S_{j+1}+S_iS_j=S_{i+j+1}\) gives \(A(S_iS_j)=\chi_{\min(i,j)}\) by induction. Substituting \(TS_{i+1}=S_{i+2}-S_i\) gives \(A(TS_{i+1}S_{j+1})=[i=j]\).

Take \(B_i=S_{i+1}+S_i,\ C_i=zS_{i+1},\ D_i=z^2 S_{i+1}\). They are monic of respective degrees \(3i,3i+1,3i+2\). Their matrix under \((p,q)\mapsto A(pq)\) is
\[
 [i=j]\begin{pmatrix}1&0&0\\0&0&1\\0&1&1\end{pmatrix}.
\]
For the stronger congruence, all powers of \(T\) occurring in \(S_i\) have the same parity and its constant term is \(\chi_i\). It follows that \(V(z^3S_i^2)\equiv V(z^2S_i^2)\equiv2\chi_i\pmod4\). Lean uses simultaneous induction on the squares and the neighboring products \(T^{2k+1}S_iS_{i+1}\) to obtain this.

### Determinant reduction and gap values

Use \(1,z\) and then the pairs \(Y(p)=(z^2-1)Fp,\ zY(p)\) for the successive \(B_i,C_i,D_i\). The change is monic at each degree, hence it has determinant one on every initial section. For \(m=n-2\ge0\), write \(y_i\) for these new entries and put \(P_i=(I(y_i),I(zy_i))/2,\ W_{ij}=I(y_i y_j)/2\). These are integers. With \(J=(g_{i+j+1})_{i,j<2}\), extraction from the final \(m\) rows gives
\[
 H_n=2^m\det\begin{pmatrix}J&2P^{\mathsf T}\\P&W\end{pmatrix}.
\]
Over \(\mathbb Z/8\mathbb Z\), \(\det J=7\), \(J^{-1}=\left(\begin{smallmatrix}4&5\\5&2\end{smallmatrix}\right)\), so \(H_n/2^m\equiv7\det Q_m\), \(Q_m=W-2PJ^{-1}P^{\mathsf T}\). The pair of rows of \(P\) for \(p\) is \((-u,v),(v,-u-2v)\), with \(u=U(p),v=V(p)\). The two-by-two entries of \(W\) for \(p,q\) have diagonal \(-2V(pq),-2V(zpq)\) and both cross terms \(V((z-1)pq)\). All these formulas use (1) with precision 16 before division.

Modulo two the Gram calculation splits \(Q\) into repeating alternating invertible blocks
\[
 \begin{pmatrix}0&1\\1&0\end{pmatrix},\qquad
 \begin{pmatrix}0&0&0&1\\0&0&1&0\\0&1&0&1\\1&0&1&0\end{pmatrix}.
\]
The \(B_i\) pair starts with diagonal 2 modulo four because \(M(B_i^2)=1\). For \(p=C_i\), \(u\equiv\chi_{i+1}\) and \(v-u\equiv1\pmod2\). Its first diagonal is \(-4u+4uv-4v^2\equiv4\pmod8\) and its first cross entry is \(-2(u^2+v^2)\equiv2\pmod4\).

For a complete prefix \(H\) the next off-diagonal rectangle is \(2Y\). The new Schur complement has correction \(4Y^{\mathsf T}H^{-1}Y\). On a diagonal entry write \(w=Ht\) for a column \(w\) of \(Y\). Since \(t^{\mathsf T}Ht\) is even, the correction vanishes there modulo eight. All entries are unchanged modulo four. This applies also to the empty prefix. Inside a four-coordinate block the three-by-three complement has entries \(\left(\begin{smallmatrix}4&b&c\\b&d&e\\c&e&f\end{smallmatrix}\right)\) with \(b\equiv2\pmod4\), \(c,d,f\) even and \(e\) odd. Its first three leading determinants are each 4 modulo eight by direct expansion. Inside a two-coordinate block the one-coordinate complement is 2 modulo four. Complete blocks have odd determinant. This yields excesses \(0,1,0,2,2,2\) in the variable \(m\bmod6\), hence precisely \(2,2,0,1,0,2\) in the variable \(n\bmod6\).

### Formalization record

I reused local scaffolding for coefficientwise convergence, the valuation interface and verification from `https://github.com/2217173240/han-conj-c3-lean4`. The generic continuant doubling, induction and monic basis techniques were adapted from [the Han E2 formalization](https://github.com/2217173240/han-conj-e2-lean4). Those are proofs of other conjectures. The present file has only mathlib imports. Its specific nine-state recurrence, cubic pairings, lifted entries and Schur-complement proof are all included here.

* Lines 1–157 define the series, prove convergence via `PowerSeries.expand` and the Pi topology, split the product by continuity of expansion, prove the shift identity and convert the unrestricted polynomial hypothesis to coefficient recurrences. `Allowed` is divisibility by 16 in the polynomial ring. `allowed_iff` proves its equivalence to coefficientwise congruence for all indices.
* Lines 158–499 implement the extended sequence \(0,g_0,g_1,\ldots\), the moment forms, the halving lemma, the finite rows, the transition theorem `Rec.cert` and the output theorem `Rec.moments`. The Lean marker has the recursions needed by the proof, so no separate characterization as powers of two is necessary.
* Lines 500–721 prove the continuant identities, `Rec.gram`, `Rec.norms` and the two special norms. Lines 722–993 formalize a lower unitriangular coefficient matrix over the integers, exact row scaling, and elimination of the two-by-two corner modulo eight. Lines 994–1254 prove the binary pattern for all index pairs, the second Schur complement for an arbitrary completed prefix, the gap determinants and the exact valuation. The public statement `han_C2` at line 1257 adds \(E(n)\) before natural-number subtraction so that the formula is also correct at order one.
* A temporary `Probe.lean` checked mathlib declarations. For quick iterations I compiled the verified prefix into a local `Prefix.olean` and used a separate working tail with the same Lean binary and `LEAN_PATH` obtained from the requested project. I joined the private declarations into one file, removed all temporary modules and checked the standalone result with the exact requested command.
* During development I corrected a redundant matrix-notation import, scalar simplifications that rewrote the source polynomial before using linearity, an index-2 boundary in the initial-row induction, and rewriting of dependent conditionals. An equality substitution traversed the polynomial argument as well as its degree and caused an elaboration timeout. Congruence on the degree alone resolved it. I also removed a redundant tactic detected by the linter. No linter is disabled.

## 12:11–12:16 · Independent tests, typesetting and verification

`python3 states.py` regenerates the table, proves closure computationally and checks all output identities on its rows. `python3 experiment.py` multiplies the true dilated factors through degree 95 by descending updates. It computes 528 exact Hankel determinants using Bareiss elimination with checks on every division. There are 48 orders per input for the baseline polynomial and ten signed lifts of degrees \(5,9,13,17,19,21,23,24,25,25\). The generator is `Random(261242464)`, each nonconstant coefficient being its baseline value plus 16 times an independent integer drawn uniformly from \([-8,8]\). A zero leading coefficient is replaced with \(-16\) to realize the requested degree. No determinant value influences the selection. The script checks the coefficient recurrences and parity, builds the whole monic Gram matrix, checks its binary entries and critical lifted entries, and compares the reduced determinant to the original quotient modulo eight. These tests are independent of the formal proof.

For the sharpness check \(1-2x-x^2+8x^9\) changes \(g_9\) from 2 to 10 while preserving all lower coefficients. The baseline gives \(H_4=4100\) and \(H_5=89760\). The perturbation changes the latter to \(122560=2^6\cdot1915\), contradicting excess two at order five if the modulus were weakened to eight. It is outside the theorem’s class.

The Lean checkout is `formal-conjectures`, revision `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, with mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. I used it only as the configured environment, without editing its files. The requested compilation was

```sh
proof="$PWD/Solution_Full.lean"
cd "${FORMAL_CONJECTURES:-$PWD}"
lake env lean "$proof"
```

Lean 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, emitted precisely four dependency lines and no warnings. The public results `product_converges`, `shifted`, `allowed_iff` and `han_C2` each use exactly `[propext, Classical.choice, Quot.sound]`. No additional axioms or prohibited constructs are used. `verify.sh` checks both the source and the exact output.

The Python checks ran on 3.9.6. I used Tectonic 0.17.0, with `SOURCE_DATE_EPOCH=1798588800`. The local compiler had SHA-256 `b52b5a730e2b0b33087304f7720f649603953f270a6b1c88bb031e1ae01f7f9c`. The script accepts `TECTONIC` and `FORMAL_CONJECTURES_DIR` overrides. Poppler 26.11.0 rendered all five pages at 940 pixels on the long edge. I inspected each page, revised the exposition and inspected all pages again. The final rebuild reproduced the same PDF SHA-256.

The complete command `./verify.sh` passed. Verification records are in `verification/`. The source audit, Lean compilation, dependency check, nine-state certificate, 528 comparison cases, sharpness example and warning-free Tectonic run all succeeded. `shasum -a 256 -c verification/SHA256SUMS` checked the six recorded artifacts. No mathematical or formal verification step remains open for the stated conjecture.

## 12:18 · Clean rerun

After removing the temporary prefix, exploratory modules and page renders, I repeated `./verify.sh && shasum -a 256 -c verification/SHA256SUMS`. Both commands exited successfully. The checker again printed exactly the four expected Lean dependency lines. The final report is `ENDSTATE_DELIVERY.md`.
