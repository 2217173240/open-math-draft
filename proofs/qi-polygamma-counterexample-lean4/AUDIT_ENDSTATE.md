# Independent referee report on Qi, Conjecture 12.1

**ENDSTATE_VERIFIED_AIRTIGHT** · 30 December 2026

The submitted Lean proof and paper disprove the conjecture. For \(m=0\), every sufficiently large positive integer \(k\) has a finite \(j\ge1\) and a point \(y>0\) where \(T_{k,0}(y)>0\) and \(D_j(-\log T_{k,0})(y)<0\), with \(D_j=(-1)^j d^j/dy^j\). The order and point may depend on \(k\). The same point and derivative violate logarithmic complete monotonicity of \(1/T_{k,0}\). No threshold is claimed.

I also obtained an **independent finite counterexample** by bounding the Taylor coefficients of the original remainder. Take \(k=y=100,\ m=0,\ j=34\). For \(f=-\log T_{100,0}\), my exact bounds give
\[
 0.982932723357\le T_{100,0}(100)\le0.982932723358,\qquad
 -0.024256935928\le \frac{100^{34}}{33!}D_{34}f(100)\le-0.024256935927.
\]
Orders 33 and 35 also fail. These are rational bounds with outward rounding. Both this calculation and the much larger \(m=11\) example fall outside the Lean theorem's numerical claims.

| Gate | Verdict | Evidence |
|---|---|---|
| Source fidelity and Lean | Pass | [Formal proof](Solution_Full.lean), [isolated replay](audit_support/replay.log) |
| Independent exact check | Pass | [Standard-library code](audit_support/exact_jets.py), [output](audit_support/exact_jets.log) |
| Paper and rendering | Pass | [TeX](paper/qi.tex), [four-page PDF](paper/qi.pdf), regenerated TeX log, [compiler log](verification/tectonic.log) |
| Priority | Pass for the specified live search | [Search findings and limitations](audit_support/PRIORITY.md), [time-stamped request ledger](audit_support/priority_ledger.txt) |

No earlier public resolution or announcement for this statement surfaced. That finding is bounded by the examined sources and times. Some secondary citation services lacked a record or limited requests. No GitHub manuscript repository could be attributed to this author. The primary PDF, TeX, author feed and relevant companion texts were accessible. The priority notes distinguish failed individual requests from the successful checks that cover the required sources.

## Source and quantifiers

I read the assignment, the supplied [original TeX](https://arxiv.org/src/2612.47060v1), the live [arXiv record](https://arxiv.org/abs/2612.47060), [source archive](https://arxiv.org/src/2612.47060) and [PDF](https://arxiv.org/pdf/2612.47060). The only submission was v1, 28 December at 17:14 UTC. The unversioned TeX extracted from the archive and the 32-page PDF matched their supplied counterparts byte for byte. The PDF checked again on 30 December at 05:54 UTC had the same hash. I inspected the primary's rendered pages 1–4, 9–10, 27–28 and 30, including the factorials and exponent placement.

| Original | Meaning and formal correspondence |
|---|---|
| TeX 56–65, 101–119, PDF pp. 1–3, (1.4)–(1.8) | \(\mathbb N=\{1,2,\ldots\}\), \(\mathbb N_0=\mathbb N\cup\{0\}\), \(k\in\{-1,0\}\cup\mathbb N,\ m\in\mathbb N_0,\ y>0\). The first two branches use the log-gamma and digamma remainders. Restriction to positive \(k\) is sufficient for refutation. Lean 124 and 185–196 implement that branch. The total definitions at Lean \(k=0\) do **not** model Qi's distinct branch there. No witness uses it. |
| TeX 147–164, PDF p. 4, Def. 1.3 | Complete monotonicity includes smoothness and order zero. Logarithmic complete monotonicity of a positive function uses orders \(j\ge1\). Lean 575–578, 809–830 require a strict positive-order failure with positive input and remainder. Smoothness at this point follows at lines 549–561. |
| TeX 78–99, 410–454, PDF pp. 2, 9–10 | The auxiliary \(h_m\), the Gamma\((2m+k+2,1)\) expectation and the \(2\pi j\) modes are relevant to the supplemental calculation. The Lean argument derives its series from \(\Gamma\) independently. |
| TeX 1267–1283, 1342–1360, PDF pp. 27–30 | Conjecture 12.1 concerns ordinary derivatives in the positive argument. The known \(k=-1,0,1,\ m=0\) cases, orders 0–2, one-mode result, and the Stieltjes assertion for \(\Phi(s)=T(s^{-1/2})\) are compatible. Remark 12.5 already suggests the limit and reports numerical evidence for its signs. The obstruction reverses that numerical expectation. |

Explicitly, \(c_{k,n}=B_{2n}(2n+k-1)!/(2n)!\) for \(n\ge1\). With \(\psi=\Gamma'/\Gamma,\ a=2m+k+2\), the checked positive branch is
\[
 T_{k,m}(y)=\frac{y^a}{c_{k,m+1}}
 \left[(-1)^{k-1}\psi^{(k)}(y)-\frac{(k-1)!}{y^k}
 -\frac{k!}{2y^{k+1}}-\sum_{n=1}^m\frac{c_{k,n}}{y^{2n+k}}\right].
\]
The range in Lean starts at zero and uses \(n=j+1\). At \(m=0\) the sum is empty and \(B_2=1/6\) gives \(c_{k,1}=(k+1)!/12\). The universal monotonicity assertion would imply the positive-\(k\) statement negated by `Qi.disproof`. This logical restriction loses no required hypothesis. Source Theorem 4.1 gives \(0<T<1\) globally. The signs are violated on a locally positive smooth branch even without relying on that theorem.

**Conjecture 11.8 is separate.** It asks for \(a-3<D_{k,m}<a-2\) for the degree of \((-1)^mR_{k,m}\) when \(m\ge2\), and also for \(m=1,\ k\ge2\). [Krasniqi, Theorem 1.1](https://arxiv.org/pdf/2610.33699#page=3) states the strict bounds for the \(m\ge2\) range under \(n=m,\ \ell=k+1\), since his \(d=2n+\ell-2=a-3\). His stated range omits \(n=1\). No inference about the logarithm of the normalized remainder follows. The \(m=0\) disproof makes no degree claim.

## Proof audit against the TeX and Lean

1. **Secants and actual derivatives.** Paper §§1–3 and Lean 27–182 use a derivative tower \(A_j'=-A_{j+1}\). Thus \(A_j''=A_{j+2}\ge0\) for the approximants. On a fixed open interval the left and right secants bound \(A_j'\). First take the sequence limit with the endpoints fixed, then bring each endpoint to the interior point. Induction needs pointwise convergence at the preceding level and differentiability of the limiting tower. No derivative convergence was silently assumed.

   For \(N\ge1\), the beta integral after \(t=Nu\) and \(N\) integrations by parts equals \(N^y N!/\prod_{q=0}^N(y+q)\). The endpoint terms vanish at each step for \(y>0\). Extension by zero gives domination by \(t^{y-1}e^{-t}\). On compact positive \(y\)-intervals the displayed log-power majorants for every derivative are integrable at both ends. Positivity allows the logarithm. The Mathlib Bohr–Mollerup sequence has exactly the displayed \(N+1\) logarithms and limit. Its harmless \(N=0\) convention changes no limit.

   Lean obtains smoothness from the complex Gamma function away from nonpositive integers, restricts to the real axis and uses Gamma positivity. The local equality \((\log\Gamma)'=\Gamma'/\Gamma\) is passed to iterated derivatives by equality of germs. The finite signed order \(k+1\) gives \(k!\sum_{q=0}^{N}(y+q)^{-k-1}\). Since \((-1)^{k+1}=(-1)^{k-1}\), the limit is precisely the original signed polygamma. Nonnegative partial sums with the one-index shift yield `HasSum`. For \(k=1\) the exponent is already 2.

2. **Scaling and convergence.** Paper (1)–(3), Lean 198–323. Extract \(k!/(kx)^{k+1}\) at \(y=kx\). The two subtractions become \(x\) and \(1/2\), and the outside factor becomes \(12xk/(k+1)\). The identity
   \[
   T_{k,0}(kx)=12x\frac{k}{k+1}(S_k(x)-x-1/2),\qquad
   S_k(x)=\sum_{q\ge0}(1+q/(kx))^{-k-1}
   \]
   holds before passage to any limit. Summability is proved for each positive \(k\). For \(\ell=\lfloor(k+1)/2\rfloor\), \(k\le2\ell\le k+1\) includes both parities. Bernoulli's inequality bounds each mode by \((1+q/(2x))^{-2}\), including \(q=0\). At fixed \(x>0\) the limit mode is \(e^{-q/x}\), the geometric ratio is below 1, and the majorant is summable. Consequently \(S=(1-e^{-1/x})^{-1}\) and \(H(x)=6x(\coth(1/(2x))-2x)=h_0(1/x)\).

3. **Complex logarithms.** Paper (4)–(5), Lean 355–548. Put \(E=e^{-1/z}\), \(L=(1+E)/(1-E)-2z\), \(H=6zL\). For \(1/z=a+ib\) with \(a>0\), \(|E|<1\) and
   \[
   \Re L=\frac{\sinh a}{\cosh a-\cos b}-\frac{2a}{a^2+b^2}>0.
   \]
   The denominators are positive. For \(p(t)=t\cosh t-\sinh t\), \(p(0)=0,\ p'(t)=t\sinh t>0\). Hence \(a\sinh a>2(\cosh a-1)\), and \(b^2\sinh a\ge2a(1-\cos b)\). This proves strictness also at \(b=0\). Separate principal logarithms of \(6,z,L\) give holomorphic \(F\) with \(e^{-F}=H\). On the positive axis \(F=-\log H\). The derivative of \((3+t^2)\sinh t-3t\cosh t\) is \(t p(t)\), proving \(H\le1\) with \(t=1/(2x)\). This supplies the order-zero sign. Restricting and using uniqueness of derivatives inductively identifies the complex derivatives with the real ones.

4. **Common interval and quantifiers.** Paper §5, Lean 304–353, 549–603 and 796–813. Negating eventual violation supplies arbitrarily large exceptions. Choosing \(s(n)\ge n\) with \(k_n=s(n)+1\) exceptional ensures \(k_n\to\infty\). At any fixed \(x>0\), \(H(x)>0\) gives the strict gap \(S(x)>x+1/2\). Choose \(0<a<x<b\) with \(S(a)>b+1/2\). Convergence at \(a\) and monotonicity of each **sum** in its positive argument make \(T_{k_n,0}(k_nu)>0\) throughout \((a,b)\) for the entire tail. One may discard the finite prefix in the paper's secant lemma. Local smoothness eliminates all issues with totalized logarithms or derivatives. The chain-rule factor \(k_n^j>0\) preserves every positive-order sign there. Pointwise log convergence, the tower lemma, and the separate order-zero bound give all signs for \(F\) at \(x\).

5. **Taylor test.** Paper §6, Lean 605–709. The open disk of radius \(c\) centered at \(c>0\) lies in the right half-plane. With \(0<r<c,\ |u|\le1\), the arguments \(c-r,c-ru,c-ru^2\) are strictly inside. The weights \(r^j D_jF(c)/j!\) are real nonnegative. The identity
   \[
   3+4\Re w+2\Re(w^2)=(1+2\Re w)^2+2(1-|w|^2)
   \]
   applies termwise to \(w=u^j\). At \(c=x+r,\ u=(1+v/r)^{-1}\) for imaginary \(v\), one has \(|u|\le1,\ r(1-u)=vu\). The last two arguments approach \(x+v,x+2v\) as \(r\to\infty\). Continuity suffices after summing. Taking moduli of the exponential gives \(|H(x)|^3|H(x+v)|^4|H(x+2v)|^2\le1\).

6. **Boundary contradiction.** Paper §7, Lean 711–794. For \(v=i/(4\pi)\), \(E(w)=1\) at \(w=v,2v\). The derivative of \(1-E\) there is \(-1/w^2\ne0\). Thus \(xH(w+x)\to-12w^3\) and \(H(x)/x\to6\). Multiplication of the preceding bound by \(x^3\) gives a positive limiting left side and zero on the right. Only \(H\) is used for these one-sided limits. There is no evaluation of a logarithm at a pole. Excluding every unbounded sequence of exceptions proves the eventual assertion. Lines 815–830 then give the negated universal statement and the reciprocal witness, using \(\log(1/T)=-\log T\) on a positive neighborhood.

## Independent finite certificate

Run `python3 -B audit_support/exact_jets.py` from the track. It imports neither solver code nor numerical libraries. For the series bridge one can independently differentiate the locally normally convergent Weierstrass logarithm of \(1/\Gamma\). After the linear correction, its \(q\ge1\) terms are \(O(q^{-2})\) locally, and differentiation at orders \(k+1\ge2\) gives the same positive polygamma series including the \(q=0\) term from \(\log y\).

Set \(Y=y(1-z)\) and \(M_p=\sum_{q\ge0}(y/(y+q))^p\). For \(|z|\le r<1\) the binomial expansions are summable by the constant \((1-r)^{-k-1}M_{k+1}\). Directly from the source,
\[
\begin{aligned}
 T_{k,m}(Y)=\frac{k!y^{2m+1}}{c_{k,m+1}}\bigg[&
 (1-z)^a\sum_{i\ge0}{k+i\choose i}M_{k+1+i}z^i
 -\frac yk(1-z)^{2m+2}-\frac12(1-z)^{2m+1}\\
 &-\sum_{j=1}^m\frac{c_{k,j}}{k!y^{2j-1}}(1-z)^{2m+2-2j}\bigg].
\end{aligned}
\]
After \(q=0,\ldots,M\), the tail lies between \(y^p/[(p-1)(y+M+1)^{p-1}]\) and \(y^p/[(p-1)(y+M)^{p-1}]\) by integral comparison. Integer floors enclose each retained term on a \(10^{-120}\) grid, with one unit added per term in the upper bound. All subsequent interval operations round outward, including division with a strictly positive denominator. With \(T_i=[z^i]T(Y)\), \(L_n=n[z^n]\,(-\log T(Y))\), the identity \(T(-\log T)'=-T'\) gives
\[
 L_n=\frac{-nT_n-\sum_{j=1}^{n-1}L_j T_{n-j}}{T_0}
     =\frac{y^n D_n(-\log T)(y)}{(n-1)!}.
\]
The two truncations \(M=400,500\) give overlapping intervals. At \(k=y=100,m=0\), signs 1–32 and 36 are positive and 33–35 are negative. Adding one to the power of \(Y\) would add 1 to \(L_{34}\) and reverse this test. Re-expanding \(\log\Phi\) with \(z=1-(1-v)^{-1/2}\) verifies positive signs through 36 in that other variable. Controls include \(k=1\), both parities, and \(m=1\) with the negative \(B_4\) normalizer.

The code also bounds \(D_{34}(-\log H)(1)/33!\) between \(-0.272392864492\) and \(-0.272392864491\) using the differential equation \((1-z)^2E'=-E\) for \(E=e^{-1/(1-z)}\) and alternating bounds for \(e^{-1}\). It independently proves that the three-point product exceeds **362873** at \(x=10^{-5}\). Indeed, integration of the exponential along a segment in the closed left half-plane gives \(|1-E(x+w)|\le x/|w|^2\) at either resonance. Then \(|H(x+w)|\ge6b(2b^2/x-3)\) with \(b=1/13,2/13\) respectively, using \(3<\pi<22/7,\ |x+w|<1\). The real factor is at least \(6x(1-2x)\).

## Status of the \(m=11\) supplement

I checked the preliminary example against [the work log](WORKLOG.md#separate-check-of-the-proposed-finite-tuple), lines 35 onward. The two supplied arithmetic scripts were inspected and run from private copies. Their outputs matched the recorded logs. They check scalar inequalities only. Neither script alone certifies a Gamma derivative. The work log labels this distinction correctly.

* Termwise factorial integrals of the positive polygamma series give the \(t^{k-1}r_m(t)\) kernel after subtraction. Pairing the Fourier coefficients of \(e^{ts}\) at its periodic jump uses the average of the two limits. Pairing gives absolute convergence, and geometric expansion on compact subdisks of \(|t|<2\pi\) gives the Bernoulli coefficients. Finite division leaves \(2(-1)^m t^{2m+2}\sum_{j\ge1}\omega_j^{-2m}/(t^2+\omega_j^2)\). This cancels the sign of \(B_{24}\). The normalized shape is \(a=k+24=10^{32}\), the weights are \(j^{-24}/\zeta(24)\), and the argument is \(ax/(2\pi)\).
* With \(b=G_a/(aJ)\), the factorization through \(U=\mathbb E[(1-b^2)/(x^2+b^2)]\) is exact. The bounds on the sine kernel and derivative use independence, \(\mathbb E q^{-1}=a/(a-1)\) and \(\mathbb E q^2=1+1/a\). For \(x>5\), the weighted \(L^1\) norm is \(<1\). The sign of the linear term in \(-\log(1+U)\) is negative. The convolution derivative has no endpoint contribution since \(u(0)=0\). The factorial bounds justify the series, its local derivative, and polynomially weighted transforms at the specified \(x\).
* The replacement error \(365/\sqrt a\) is valid without a uniform lower bound for \(b\), by the integral representation of \(\sin(bt)/b\). At \(8\pi\), modes 2 **and 4** vanish, mode 1 vanishes identically after replacement and mode 3 is positive. My independent bound peels off mode 2 in the local norm, uses \(\sqrt3/2>433/500\), starts the remaining pointwise tail at 5 and retains the convolution factorial. For local norm \(B\), the latter sum is at most \(13B^2/(1-26B/3)\).
* For \(N=10^{300},x=N/(8\pi)\), the Gamma average has shape \(N\) and **rate** \(x\). Cauchy–Schwarz with the derivative bound controls the smearing. Using \(-\log(1-z)\le4z/3\) for \(0\le z\le1/4\) bounds the square root of the exponential moment by \(e^{174}<10^{84}\). My calculation gives \(-\mathbb E w(Z)>8\cdot10^{-12}\), sufficient even for the stronger work-log margin. The factor \(\Gamma(N)x^{-N}\) is positive, as is the rescaling by \((a/(2\pi))^{N-1}\). The claimed original \(y=10^{332}/(16\pi^2)\) and derivative order \(N-1\) are correct.

I found no analytical defect in this supplemental argument. It should retain its ordinary-mathematics status. None of the five public Lean results checks the tuple.

## Reproduction and presentation

I inspected all 837 lines of [the Lean file](Solution_Full.lean) and [the verifier](verify.sh) before execution. The only imports are Mathlib modules. There are no extra hypotheses in the final disproof, introduced axioms, admitted facts, unsafe declarations, hidden executable proof generators, tactic bypasses or forbidden declarations. Each of the five public theorems has its own dependency report. Lean 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, reported exactly `[propext, Classical.choice, Quot.sound]` for each. No warnings or errors appeared.

The original replay wrapper checks the original manifest and pins the verifier and inputs. In a temporary directory below the support folder it changes only the verifier's `formal=` assignment to the approved absolute prebuilt project location. The original relative depth would be wrong in that directory. The copied verifier alone acquires the shared directory lock and its PID guard releases it. No outer lock, checkout, build, or write to the prebuilt environment was needed. Lean and TeX inputs matched byte for byte before and after. Reproduction requires the prebuilt project, Lake, cached Tectonic, Poppler and standard shell tools on the path.

To reproduce the public package from the repository root, use the [pinned environment](README.md#reproduction) and run

```sh
./verify.sh
shasum -a 256 -c verification/SHA256SUMS
python3 -B audit_support/exact_jets.py
```

The [replay log](audit_support/replay.log) records success at 05:45:20 UTC. The solver's original manifest passed before and after. The [release manifest](verification/SHA256SUMS) identifies the public files. Original and rebuilt Lean logs, TeX logs and compiler logs matched byte for byte and contained no warning, missing glyph or bad-box diagnostic. The rebuilt PDF hash differed from the distributed PDF hash. All four pairs of 103 dpi Poppler rasters matched byte for byte. I inspected all four rendered pages for the title, displays, signs, fractions, equation numbers, margins, page breaks and reference. No clipping, overlap or wrong symbol was evident. A Poppler font warning on an external source and font-encoding notices during text extraction of outside PDFs were separate from the submitted paper's clean logs.
