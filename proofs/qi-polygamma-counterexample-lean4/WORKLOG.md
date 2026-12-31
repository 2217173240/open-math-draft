# Qi, Conjecture 12.1

## 30 December 2026 — Source and priority

Read Polygamma-NR.tex, including lines 56–119, 147–171, 420–465, 1267–1358. The degree question immediately before §12 is out of scope. The target here quantifies over positive k and m = 0 among other cases, and uses ordinary derivatives in x. The sign of the logarithm, the factor B₂ = 1/6 and the two powers of x in the subtractions matter.

Before formal work I checked the nine-platform protocol. The initial checks and follow-ups included direct searches of the subject trees. Raw response archives are omitted from this release. The current [primary](https://arxiv.org/abs/2612.47060) and newest-first Feng Qi arXiv author search showed only v1, December 28, as did the public abstract opened separately and the multi-ID Atom response in the earlier Wave 9c records. My fresh single-id Atom request returned HTTP 429. Web searches for the exact ID, title words, author, "Conjecture 12.1", counterexample and logarithmic complete monotonicity produced no resolution identified here. No OEIS sequence occurs. GitHub repos and code, all-state OMA PRs and TrureTuring issues/PRs, and the direct Left to Solve API were queried. TrureTuring #45248 concerns Shuang–He–Qi and the degree question surfaced in a Left to Solve author search. Neither resolves §12. The scoped GitHub queries and the fetched, untruncated Analysis, Formal-Lean, Harmonic-Analysis, Numerical-Analysis, Number-Theory and Probability subtrees, and journal, lean-receipts and solved-conjectures path inventories, returned no pertinent match. I checked the separate journal hit about arctangent remainders in the Wave 9c data. I queried the Luminary Oddities research index and sitemap and all Hexagon sitemap components. No relevant match appeared. The GitHub global exact-ID result is marked incomplete. Two visible hits are numerical data, while the combined phrase query succeeded with zero. No definitive priority claim follows from these searches. The earlier citation index checks were incomplete as well.

The later two-ID Atom request succeeded and confirmed [v1](https://arxiv.org/abs/2612.47060v1) as the current primary. The author's [Bernoulli generator companion](https://www.preprints.org/manuscript/202611.2095) returned HTTP 403 to curl, but the public web view identified v1 of 19 November as the latest and showed the theorem on the square variable. The [degree paper](https://arxiv.org/abs/2610.33699) addresses a different assertion. The Left to Solve query on logarithmic complete monotonicity returned [Szabó's earlier paper](https://arxiv.org/abs/2411.17670) with a separate psi question. The arXiv-ID prefix and the TeX and Lean file filters gave zero GitHub code results with incomplete=false, after a rate limit on the first Lean attempt. The broader numeric code query remained incomplete on retry.

Additional tree checks covered TrureTuring Blueprint, Library and Problems, including the Yin finite-polygamma majorization, Xu–Yang–Mills exponential remainder and Zhu integer degree records. All concern different statements. At OMA commit 92b45015e2874ab9cbf63f1fff8545f9f0ec88db the flat statements and reductions trees returned 60,197 and 77,171 paths with no match for the primary ID. The extra recursive proofs listing was truncated at 54,103 paths, and the flat proofs request hit a 504 and then a cancelled stream. Direct requests for the ID-based .lean filenames under proofs, statements, and reductions at that commit each returned 404. The API, all-state PR queries, and direct ID/keyword searches above are separate checks. These results do not exclude unindexed or differently named work.

## Derivation

The proposed m = 11 argument distinguishes the first three harmonics. A simpler obstruction appears for m = 0 by considering the three points 0, i/(4π), i/(2π) on the imaginary boundary. No use of the mixture theorem is necessary. The positive-order polygamma series follows directly from Euler's log-Gamma approximants. The same elementary lemma works twice. In a tower of derivatives with alternating signs, each signed derivative is convex, so pointwise convergence to a smooth limit implies convergence of the next signed derivative by squeezing with left and right secants. For log Gamma the convexity starts at order zero since the second and later signed derivatives of the approximants are nonnegative.

At \(y=kx\) the normalized expression is
\[
 \frac{12x k}{k+1}\left(\sum_{j\ge0}(1+j/(kx))^{-k-1}-x-\frac12\right).
\]
Initially I restricted to even k. Taking ℓ = floor((k+1)/2) in Bernoulli’s inequality gives the summable bound (1 + j/(2x))^(-2) for every k ≥ 1. The real limit is H(x) = 6 x ((1 + exp(-1/x))/(1 - exp(-1/x)) - 2 x).
If complete monotonicity held for all these k, the signed Taylor coefficients of −log H would be nonnegative at every positive center.

The test 3 + 4 Re u + 2 Re u² ≥ 0 for |u| ≤ 1 works term by term in a Taylor disk, since it also holds with u replaced by u^n. Taking c = x+r and u = r/(r+iy), then sending r to infinity, gives the vertical three-point inequality with weights 3,4,2. Exponentiating gives an upper bound 1 on the product of the three absolute values raised to these powers. As x decreases to zero the first value vanishes linearly along the real axis while both others have simple poles. Taking y = 1/(4π) makes the product diverge. This use of two resonances avoids numerical differentiation, Laplace inversion and the need for an explicit derivative order.

## Strengthening and checks

I first considered detecting a wrong sign by direct high derivatives or by the uniqueness of the Laplace transform. Neither is needed. A two-point modulus estimate misses the obstruction because one boundary pole has the same absolute order as the linear decay at the origin. Using two poles makes the total exponents 6 and 3 respectively. For the analytic extension I used the positive real part of
\(L(z)=\coth(1/(2z))-2z\), which follows from the elementary real estimates in §4 of the paper. Splitting the logarithm avoids any branch assumption about the product. The order-zero sign follows separately from \(t\cosh t-\sinh t>0\) and its integral against \(t\,dt\). This made it possible to prove a strictly negative derivative **of positive order**. Local positivity of the finite remainders follows from monotonicity of the series and pointwise convergence at the left endpoint. A global positivity theorem is unnecessary.

The file Solution_Full.lean was developed in successively longer local drafts. Lean's HasSum.congr concerns finite subsets, so I transferred the summand identity by function extensionality. Initial attempts at the product-bound proof required an explicit real-to-complex cast on the iterated derivative and a separate power rewrite for \((u^2)^j=(u^j)^2\). Each displayed theorem now has a kernel dependency report. The proof uses Mathlib's Euler limit Real.BohrMollerup.tendsto_log_gamma, with the secant argument proving all the derivative limits. The paper also derives Euler's limit by dominated convergence. The source function is used literally for k positive, with Γ′/Γ, the Bernoulli coefficient, the m finite terms, and the power normalization.

The original verification used a shared lock and a prebuilt Lean 4.33.1 environment to check all five reports before compiling the four-page paper. The locked run succeeded with no Lean or TeX warnings. All four pages were rendered with pdftoppm and visually checked. The [independent review](AUDIT_ENDSTATE.md) is separate.

## Separate check of the proposed finite tuple

I reviewed the supplied Wave 9c argument and ran its exact script. The preliminary calculation was separate from the formal argument. My separate arithmetic in finite_check.py keeps a tighter bound on the normalizer and uses a different lower bound for the third sine. See [the output](verification/numerical.log). The following derivation explains the analytic checks for that tuple. These estimates are supplementary. The Lean theorem above and the paper stand independently of this calculation.

**Bridge.** Formula (1) in the paper, termwise use of the factorial integral and Tonelli give
\[
 (-1)^{k-1}\psi^{(k)}(y)=\int_0^\infty
 \frac{t^k e^{-yt}}{1-e^{-t}}\,dt .
\]
Subtract the terms of the source definition by the same factorial integral. This gives \(R_{k,m}=\int_0^\infty t^{k-1}e^{-yt}r_m(t)\,dt\) with exactly the generating remainder at lines 79–85. To check its partial fractions directly, periodically extend \(s\mapsto e^{ts}\) from \(0<s<1\). At 0 the Fourier series converges to the average of the two endpoint limits by the Dirichlet theorem for piecewise smooth functions. Its Fourier coefficients are \((e^t-1)/(t-2\pi i j)\). Pairing opposite indices gives
\[
 \frac{t}{e^t-1}-1+\frac t2
 =2t^2\sum_{j\ge1}\frac1{t^2+\omega_j^2},\quad \omega_j=2\pi j.
\]
The paired series is absolutely convergent. For \(|t|<2\pi\), expanding each fraction by the geometric series is absolutely summable on every smaller closed disk, so the Taylor coefficients are \(B_{2n}/(2n)!=2(-1)^{n-1}\sum_j\omega_j^{-2n}\). Finite geometric division valid for every \(t>0\) leaves
\(r_m(t)=2(-1)^m t^{2m+2}\sum_j\omega_j^{-2m}/(t^2+\omega_j^2)\).
Normalization cancels this sign. Substituting \(u=yt\) gives exactly the source mixture with shape \(a=k+2m+2\), and weights \(j^{-p}/\zeta(p)\) for \(p=2m+2\). All post-normalization terms are nonnegative.

**Logarithm.** For \(m=11,\ a=10^{32},\ p=24\), let \(q=G_a/a\), let \(J\) have these weights independently and put \(b=q/J\). Write \(P(x)=T_{k,m}(ax/(2\pi))\). Dividing the mixture by \(x^2/(1+x^2)\) gives \(1+U(x)\) with \(U=\mathbb E[(1-b^2)/(x^2+b^2)]\).
The factorial integrals give \(\mathbb E q=1,\ {\rm Var}(q)=1/a,\ \mathbb E q^{-1}=a/(a-1)\).
Let
\[
 u(t)=\mathbb E[(b^{-1}-b)\sin(bt)],\qquad
 h(t)=2\int_0^1\sin(st)\,ds .
\]
Then \(|u|\le \mathbb E(J/q+q)<5,\ |u'|\le 1+\mathbb E q^2<3,\ |h'|\le1\).
These follow by differentiation under the expectation with the displayed moment bounds. Integration of each sine against \(e^{-xt}\) and Fubini give transforms \(U(x)\) and \(\log(1+x^{-2})\). For \(x>5\), the weighted \(L^1\) norm of \(u\) is below 1, so \(-\log P\) is the Laplace transform of
\[
 w=h-u+\sum_{d\ge2}(-1)^d u^{*d}/d .
\]
Induction using the convolution integral gives \(|u^{*d}(t)|\le5^d t^{d-1}/(d-1)!\). Since \(u(0)=0\), for \(d\ge2\) the derivative is \(u' *u^{*(d-1)}\), bounded by \(3\cdot5^{d-1}t^{d-1}/(d-1)!\). These majorants ensure absolute transform convergence and locally uniform convergence of the series and its derivative. In particular \(|w'|\le1+3e^{5t}\).

**Sign.** For \(0\le t\le26\), replacing \(q\) by 1 in \(u\) costs at most
\(D=(26^2/2+27)/10^{16}\).
Indeed write \(\sin(bt)/b\) as the integral of \(\cos(bs)\) over \(0\le s\le t\). Its change is at most \((t^2/2)|b-1/J|\). For \(b\sin(bt)\), add and subtract \((1/J)\sin(bt)\) to bound the change by \((1+t)|b-1/J|\). Use \(\mathbb E|q-1|\le1/\sqrt a\).
Write \(A_p(d)=d^{-p}+d^{1-p}/(p-1)\) for the integral-test tail. The first mode after replacement is zero, so \(|u|\le B=A_{23}(2)+D\) locally. At \(t_*=8\pi<26\) both \(h\) and the replaced second mode vanish. The third sine is \(\sqrt3/2>4/5\). The remaining convolution terms are bounded by the geometric sum \(26 B^2/(1-26B)\) by integrating only over this interval. Thus
\[
 -w(t_*)\ge
 \frac{(8/3)(4/5)}{3^{24}(1+A_{24}(2))}
 -A_{23}(4)-D-\frac{26B^2}{1-26 B}.
\]
The first term exceeds \(755/10^{14}\) and all subtractions total less than \(50/10^{14}\).

**Derivative.** For \(N=10^{300}\), \(x=N/t_*\), let \(Z\) have gamma shape \(N\) and rate \(x\). Its mean is \(t_*\) and its standard deviation is \(t_*/\sqrt{N}\). The mean-value estimate with \(1+3(e^{5t_*}+e^{5Z})\) and Cauchy–Schwarz bounds \(|\mathbb Ew(Z)-w(t_*)|\) by
\(26[1+3(e^{5t_*}+\sqrt{\mathbb E e^{10Z}})]/\sqrt N\).
Here \(\mathbb E e^{10Z}=(1-10t_*/N)^{-N}\le e^{20t_*}\) by integrating \(1/(1-s)\le2\) for \(0\le s\le1/2\). Hence the error is less than \(2/10^{18}\), using \(e^{260}<3^{260}<10^{130}\). This leaves a strict margin greater than \(7/10^{12}\). Every fixed derivative can be passed under the integral since a polynomial times \(e^{-(x-5)t}\) is integrable, also after decreasing \(x\) slightly. The order \(N-1\) signed derivative of \(-\log P\) is \(\Gamma(N)x^{-N}\mathbb Ew(Z)<0\). Scaling back divides by the positive factor \((a/(2\pi))^{N-1}\) and gives the proposed original argument \(10^{332}/(16\pi^2)\). I found no sign or normalization error in that separate proof.
