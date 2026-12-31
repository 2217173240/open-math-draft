# Worklog for Han's Conjecture 2.1 (A1)

**30 December 2026, Singapore time.** Status **ENDSTATE_COMPLETE_LEAN**. The main theorem is `HanA1.han_conjecture_A1`. The proof covers all permitted parameters and polynomial degrees. This directory was already present with `SPEC.md` at dispatch. I retained that file and used this directory for every new artifact.

## 1. Target and prior work

I read Part A of the local source, lines 422–6566, and the conjecture section around lines 14788–14905. The source is `../../ref/papers/2612.42464/source/mahlerhankel.tex` relative to this directory, with SHA-256 `425f021b0d9f9035ec2351b1669b75bd9aa156ebfcbb3a45656c3076a4fd4566`. The target is `\label{conj:A1}` at line 14838. The method called A1 within Part A has a different statement.

The inputs are a polynomial $\rho\in\mathbb Z[x]$ with $\rho(0)=1$, natural numbers $m=2^r\ge4$, $t,u\ge1$, odd integers $a,c$, and the coefficientwise condition
\[
  \rho\equiv1+2^{t+u}ax+2^tcx^m \pmod{2^{t+u+1}}.
\]
The series is $G=\prod_{k\ge0}\rho(x^{2^k})=\sum g_dx^d$. The determinant of order $n\ge1$ is $H_n=\det(g_{i+j})_{0\le i,j<n}$. With $\|v\|_m=\min(v\bmod m,(-v)\bmod m)$, the target is
\[
  \nu_2(H_n)=t(n-1)+u\min(\|n\|_m,\|n-1\|_m).
\]

### What Part A supplied

* Grafting replaces a reciprocal series by its tail and shifts the determinant index. For the A8a base polynomial $1+2x^4+4x$, one graft extracts $2^{n-1}$. The reduced H-fraction has exponents repeating $2,0$, hence the residual odd orders are $0,3\bmod4$. At the other two orders the same next-digit test applies. The test uses the terms of $1/G$ of degree $8i+2$. The part with exponents divisible by four contributes nothing there, and $4\sum x^{2^k}$ contributes only at degree two. See lines 4524–4572 and the general argument starting at line 3522.
* Method A20a separates the constant coefficient and studies two shifts of the characteristic sequence of powers of two. The A19 criterion at line 2797 splits the reduced matrix by residues and uses a one-dimensional kernel for $m=3,4$. This explains the two residue classes at which the excess vanishes. For larger $m$ several residue pairs can be unbalanced at once.
* Methods A14 and A18 treat other classes by further lifts, traces and grafts. A51 and A52 reduce the laws of excess at most one to tests under additional H-fraction hypotheses. In the general $1+2x^m+4\tau$ calculation, the mod-four test on the grafted series resolves both edges of each gap. Interior indices can have larger excess, so that test alone does not give their full valuations.

### Prior-result check

I checked [Han's preprint](https://arxiv.org/abs/2612.42464), the [author's repository](https://github.com/GuoniuHan/mahlerhankel), and indexed web results for the arXiv number, title, conjecture number, power-of-two valuation and combinations of these with “proof”, “solved” and “Hankel”. I also checked the public [solved conjecture index](https://itsdavis.com/solved-conjectures/) for “Mahler products”. The repository describes extra results for G and M with the same Part A count. I found no earlier resolution of the full statement. The separate literature-search endpoint returned HTTP 403, so I relied on the original sources and ordinary web search. That evidence cannot establish worldwide priority.

The permutation on positive indices is known. After translating indices down by one it is the shifted permutation from [Johann Cigler, *A curious class of Hankel determinants*, proof of Theorem 2.1](https://arxiv.org/pdf/1803.05164#page=6). The proof here establishes it independently inside Lean. The key step for the Mahler problem is a pair of residue weights that makes every edge of this permutation attain a uniform lower bound.

## 2. Exact experiments before formalization

`python3 -B sanity.py` uses no third-party packages. It computes coefficients from
\[
  g_0=1,\qquad
  g_d=\sum_{\substack{0\le j\le d\\2\mid d-j}}\rho_j\,g_{(d-j)/2}\quad(d>0).
\]
For maximum order $b$ it takes coefficients through $2b-2$. Fraction-free Bareiss elimination yields every leading minor as the corresponding pivot. The code checks division remainders, detects a zero determinant, and checks $H_n\bmod 2^{e+1}=2^e$ with $e$ the proposed exponent. Negative determinants use Python's nonnegative remainder.

The following eight trinomials were tested at every order from one to the displayed upper limit.

| $m$ | $t$ | $u$ | $a$ | $c$ | Maximum order |
|---:|---:|---:|---:|---:|---:|
| 4 | 1 | 1 | 1 | 1 | 70 |
| 4 | 1 | 2 | 1 | 1 | 80 |
| 8 | 1 | 13 | −3 | 5 | 60 |
| 16 | 8 | 1 | 7 | −9 | 55 |
| 32 | 2 | 9 | −1 | −1 | 99 |
| 64 | 1 | 1 | 1 | −5 | 132 |
| 128 | 1 | 4 | −7 | 9 | 132 |
| 8 | 21 | 19 | −15 | −13 | 32 |

A second group uses `Random(261242464)`, 24 polynomials of degree 137, $m$ cycling through $4,8,16,32,64$, $1\le t\le7$, $1\le u\le11$, and odd $a,c$ from $[-21,21]$. Add $2^{t+u+1}\tau$ with coefficients sampled from $[-20,20]$ in positive degrees and the degree-137 coefficient of $\tau$ fixed to $-1$. Orders through 72 in the $m=64$ cases make the degree-137 term visible, and the other cases use orders through 43. The first run and final rerun both passed all 1,808 determinants. These tests guided the choice of proof, and no computational bound enters the theorem.

## 3. Routes considered and the derivation

### Approaches set aside

1. A direct determinant congruence at the input precision cannot recover an exponent larger than that precision. Dividing only by $2^{t(n-1)}$ can still leave a determinant with arbitrarily large valuation. I kept a weight at every entry before expanding the determinant.
2. A residue-block reduction after removing the first row and column gives rectangular blocks from residues $s$ and $m-s$. A proof by complementary minors would need control of the coupled nullspaces and an additional correction when the first row moves. I replaced the block count by an inequality on individual entries, keeping row zero throughout.
3. A uniform H-fraction lift or an odd/even Schur recurrence appeared to require new gap calculations for arbitrarily many digits. The support of the leading coefficients gives a direct way to rule out cancellation. I did not need a conjectured recurrence or a search for a periodic pattern.

### Coefficients

Write $p=2^t$, $q=2^{t+u}$, and $\rho=1+pcx^m+q(ax+2F)$ for some $F\in\mathbb Z[x]$. Let $T_L=\sum_{k<L}x^{2^k}$. The polynomial identity used in `product_split` is
\[
 P_L=1+p(cT_L+2U_L)(x^m)+q(aT_L+2V_L)(x)
\]
for the first $L$ factors and some integer polynomials $U_L,V_L$. Start with both errors zero. If $A=cT_L+2U_L$, $B=aT_L+2V_L$, $F_1=cx^{2^L}$ and $D=ax^{2^L}+2F(x^{2^L})$, the new factor is $1+pF_1(x^m)+qD$. The updated errors are
\[
 U_{L+1}=U_L+(p/2)AF_1,
\quad
 V_{L+1}=V_L+F(x^{2^L})+
 \frac p2(A(x^m)D+BF_1(x^m))+\frac q2BD.
\]
Both $p,q$ are even. The explicit errors account for products of arbitrarily many nonconstant terms, including those supported on multiples of $m$ when $u>t$.

Let $w(0)=0$ and $w(d)=t+u[m\nmid d]$ for $d>0$. At multiples of $m$, divide by $p$ and use $q/p=2^u$ even. The leading digit is one exactly when $d/m$ is a power of two, equivalently when $d$ is a power of two. Away from the multiples only the $q$ term contributes, and its leading digit again detects a power of two. Thus $g_d=2^{w(d)}z_d$ with $z_d$ odd exactly for zero or a power of two. This also handles all allowed coefficient perturbations.

### Permutations and the lower bound

For $N=n-1$ there is a unique permutation $\pi$ of $0,\dots,N$ fixing zero with $i+\pi(i)$ a power of two whenever $i>0$. To construct it, reflect the interval $[P-N,N]$ in the sum $P$, where $P$ is the least power of two strictly larger than $N>0$, and recurse on the smaller initial segment. For uniqueness compare two candidates and their inverses at the greatest index $i$ of disagreement. After passing to inverses if necessary, the two images must each be at most $i$ by maximality. Two different powers of two in $(i,2i]$ are impossible.

For $s_i=i\bmod m$ set $L_i=[0<s_i<m/2]$, $U_i=[m/2<s_i]$. Put $R_i=t[i>0]+uL_i$ and $C_j=uU_j$. For every pair,
\[
 R_i\le w(i+j)+C_j.
\]
For $i=0,j>0$ the inequality is strict. At positive multiples of $m$ the residues are complementary, so $L_i=U_j$. In the other positive cases $w=t+u$. When $i,j>0$ and $i+j$ is a power of two not divisible by $m$, the sum is at most $m/2$. Both indices lie strictly between zero and $m/2$, giving equality. Thus the inequality is tight on every pair of $\pi$, including $(0,0)$.

With $s=N\bmod m$, the net weight through $N$ equals $tN+uD_N$ where $D_N=\min(s,m-1-s)$. The Lean proof uses the recurrence $D_{N+1}+U_{N+1}=D_N+L_{N+1}$, including the wraparound. By direct residue arithmetic $D_N=\min(\|N\|_m,\|N+1\|_m)$.

Write $e=tN+uD_N$. Every permutation has total weight $S(\sigma)=\sum_i w(i+\sigma(i))\ge e$, with strict inequality if it moves zero. On factoring $2^e$ from the Leibniz sum, the signed term is
\[
 \operatorname{sgn}(\sigma)\,2^{S(\sigma)-e}\prod_i z_{i+\sigma(i)}.
\]
It is odd precisely for $\pi$. This proves the odd factorization, nonvanishing, the stated valuation and its stability. In particular at $n=1$ the normalized sum is $1$.

## 4. Formalization and checks

`Solution_Full.lean` is the only Lean source. It uses the pinned mathlib environment without any imports from local proof files. `prefixProduct` uses `Polynomial.expand` for substitution, `g` chooses $L=d$ in degree $d$, and `G` is `PowerSeries.mk` of those coefficients. Since $d<2^d$, `coeff_G_product` justifies that choice for all degrees. `H` is the integer matrix determinant on `Fin n` and `distMod` uses signed Euclidean remainder before conversion to a natural number. `hcong` is an `Int.ModEq` for every coefficient, including the constant coefficient and coefficients beyond degree $m$. The exact constant term is required separately.

| Lean component | Lines | Role |
|---|---:|---|
| `HanA1.coeff_G_product` | 75 | Stabilization at every $d<2^L$ |
| `HanA1.mahler_coeff` | 88 | Exact Mahler coefficient equation |
| `product_split` and `coeff_price` | 130–223 | Integral product expansion and leading digits |
| `good_exists` and `good_unique` | 234–327 | Existence and uniqueness of the permutation |
| `weight_total`, `price_bound`, `price_sharp` | 375–436 | Net weight and sharp entry inequalities |
| `score_bounds`, `term_odd`, `det_factor` | 443–550 | Leibniz terms and the extracted power |
| `HanA1.hankel_odd_part` | 554 | An odd integer witness for every order |
| `HanA1.han_conjecture_A1` | 591 | Exact `padicValInt 2` formula |
| `HanA1.hankel_stability` | 604 | Nonvanishing and equality of valuations under perturbation |

During development I used a temporary `Probe.lean` for `#check` queries against the pinned mathlib and removed it once the signatures were resolved. The main corrections were replacing a deprecated coefficient-sum lemma, simplifying a dependent conditional in the residue calculation, giving the Hankel matrix an explicit `Matrix` type for the Leibniz rewrite, and specifying the odd factor when applying the valuation lemma. No unfinished proof was used as a dependency. The initial TeX run found two line-width issues in the formalization note and bibliography. I reflowed the note and used a ragged-right bibliography, then recompiled and inspected all three page images. The final verifier's PDF rendered identically to the inspected pages.

### Reproduction

Run `./verify.sh` from here. It scans the Lean file, checks the toolchain and public theorem reports, runs Lean, checks for precisely the permitted axioms with no diagnostics, executes the exact Python calculations, and compiles and checks the TeX log and PDF. For the recorded combined output I ran `./verify.sh > logs/verification.log 2>&1`. The exit code was 0. The individual records are in `logs/` and `paper/proof_han_A1.log`. The command uses the requested existing Lake project only as its execution environment.

```text
PASS: forbidden-token scan and 5 public theorem reports.
Lean (version 4.33.1, arm64-apple-darwin24.6.0, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)
0df444a360eaa60ab8c11dca51a86af692955474
'HanA1.coeff_G_product' depends on axioms: [propext, Classical.choice, Quot.sound]
'HanA1.mahler_coeff' depends on axioms: [propext, Classical.choice, Quot.sound]
'HanA1.hankel_odd_part' depends on axioms: [propext, Classical.choice, Quot.sound]
'HanA1.han_conjecture_A1' depends on axioms: [propext, Classical.choice, Quot.sound]
'HanA1.hankel_stability' depends on axioms: [propext, Classical.choice, Quot.sound]
PASS: Lean compiled without warnings. All five dependency sets match.
PASS: 1808 exact leading Hankel determinants, 8 trinomials and 24 perturbed polynomials of degree 137.
note: Running TeX ...
note: Rerunning TeX because "proof_han_A1.aux" changed ...
note: Running xdvipdfmx ...
note: Writing `proof_han_A1.log` (9.580078125 KiB)
note: Writing `proof_han_A1.pdf` (59.0908203125 KiB)
note: Skipped writing 1 intermediate files (use --keep-intermediates to keep them)
Pages:           3
Page size:       595.28 x 841.89 pts (A4)
File size:       60509 bytes
PASS: Tectonic compiled the paper without warnings.
PASS: all checks completed.
```

The local versions of Python and Tectonic were 3.9.6 and 0.17.0. The hash underneath the Lean version is the mathlib commit. The three reported dependencies are the permitted standard Lean principles. No new axioms were declared.
