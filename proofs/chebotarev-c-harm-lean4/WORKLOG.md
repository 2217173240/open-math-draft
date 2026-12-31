# Chebotarev's paired harmonics

## 2026-12-30 — source check and exploration

I checked the audit at `../../ref/audits/wave6_minerC_algebra_geom_20261230.md` and then the primary TeX at `../../ref/papers/2611.02249v1/edges_note.tex`, lines 76, 165–181, 212–214. The sign of the root is negative. The sum includes the index zero and has exactly \(m+1\) terms. The original coefficient has a positive sine prefactor and the imaginary part of the quotient. The two formulas for the lower threshold agree by sine addition. I read the live comments on [issue 26086](https://github.com/the-omega-institute/trureturing/issues/26086) with the requested GitHub CLI. Its earlier reduction stops at the common numerator of a cubic, after checking the rotated denominators.

Differentiating the source quotients directly in Python gave pair slopes approximately −0.00973165, −0.00717999, −0.00603636, −0.00240689, −0.00191638, −0.00162370, in the order in the task. Both summands vanish at each of the six points. Exact arithmetic and a structural check are recorded below.

## Common numerator

Let \(x=\pi/n,\ \beta=(m+1)x,\ u=jx,\ v=j\beta\). Use
\(s=\sin^2 x,\ S=\sin^2\beta,\ h=\tan x\cot u,\ y=\sin\beta\cos v,\ z=\cos\beta\sin v,\ t=y-hz\).
Put \(g=s+(2\tau-1)\sin x\cos x\tan\beta\), a nonnegative parameter vanishing at the threshold. The normalized imaginary component has coefficient \(H=(S-s+(1-S)g)/(\sin\beta\cos\beta)\).
With \(d=1-h^2,\ M=H^2+g^2\), the negative pair has a positive factor times the numerator
\[
 (t^2+2h gzt-dg^2z^2)(t^2+2hzt-dgz^2)+dH^2 z^2(t^2+dgz^2).
\]
At \(g=0\) this becomes \(t^2(y^2+(dH^2-h^2)z^2)\). The square explains the reported exceptional zeros. For the full interval, complete a square using \(g^2\le sM\), then bound the remaining quadratic using a finite sine comparison on the first lobe and elementary algebra elsewhere.

## Source transcription

The primary source has SHA-256 `45e235da64d5ed78f15b05267d44972b6bdc4b6f2479b9d4f97783e72c0be275`. The following lines are from the original TeX, including its imaginary-part macro.

```tex
c_j(\tau)=\frac2n\sin\frac{\pi p}{n}\,\Imm\frac{1-\mu^{p(j+1)}}{F(j+1)-F(1)+\tau\bigl(\mu^{p(j+1)}-\mu^p\bigr)},
where $F(k)=\sum_{s=0}^m\mu^{sk}$ and $\hat\eta(j)=\frac1n\sum_k\eta_k\mu^{jk}$. Moreover\textup, $c_{n-1}\equiv0$ and
\tau^*_m=\frac{\sin\frac{\pi m}{n}}{2\cos\frac{\pi}{n}\,\sin\frac{\pi(m+1)}{n}}
=\frac{\sin\frac{\pi m}{n}}{\sin\frac{\pi m}{n}+\sin\frac{\pi(m+2)}{n}},
\begin{conjecture}\label{c:harm}
For all $n\ge5$ and $2(m+1)<n,$ every pair sum $c_j(\tau)+c_{n-j}(\tau),$ $2\le j\le n/2,$ is nonpositive for $\tau^*_m\le\tau\le1$.
\end{conjecture}
```

## The uniform sign argument

For \(P\) as above, put \(L=1-2s\), \(k=s/S\), \(R=S(1-k)^2/(1-S)\). The two identities \(M=R+2(1-k)g+g^2/S\) and
\[
 (1-S)(sM-g^2)=s(1-s)(S-s)(1-(2\tau-1)^2)
\]
make the square completion possible. More precisely,
\[
 \begin{aligned}
 J&=d(M-g-2g^2)-h^2((1-g)^2+4sg),\\
 W&=(y+hgz)^2+Jz^2,\\
 sP&=st^2 W+gz^2\big[(dgz-2hst)^2+d^2z^2(sM-g^2)\big].
 \end{aligned}
\]
I checked the expanded identity symbolically in SymPy and proved the sign in Lean by exact ring arithmetic.

* For \(L\le3/4\) or \(S\ge1/2\), \(h^2/d\le L/3\) and a quadratic bound control \(J\). In the first case its discriminant is bounded using the concave minorant \(-89L^2/4+24L-3\) on \([1/4,3/4]\). In the second case with \(L>3/4\) the lower quadratic has nonnegative coefficients.
* In the remaining range, \(J\ge dR-h^2\). For \(v\le\pi/2\) the sine recurrence in steps of two gives \(\sin v\sin(2x)\le\sin(2u)\sin\beta\). Subtract and factor to bound \(y^2+(dR-h^2)z^2\). For \(v\ge\pi/2\), \(jh\le1\) and \(\sqrt R\ge3\beta/4\) imply \(dR>h^2\).
* No branch divides by \(t\), \(z\), or \(g\). The two positive sums of squares in the normalized denominators cover the cases \(\sin v=0\) and \(j=n/2\) directly.

## Endpoint checks

The six triples have \(t=0\). The Python check reduces a Laurent polynomial to zero modulo the applicable cyclotomic polynomial, using only integer arithmetic. When \(t=0\) the pair simplifies to
\[
 -\frac{8\sin\beta\sin x\cos x}{n}\frac{g}{M}.
\]
Its derivative at the threshold is exactly \(-16Ss(1-s)/(n\cos\beta\,R)\), strictly negative in all six cases. Direct differentiation of the source quotient gives the following decimal cross-checks.

| \(n\) | \(m\) | \(j\) | Pair derivative |
|---:|---:|---:|---:|
| 24 | 4 | 7 | −0.00973164736915 |
| 24 | 6 | 5 | −0.00717998751872 |
| 30 | 3 | 11 | −0.00603636069545 |
| 30 | 10 | 4 | −0.00240689194103 |
| 40 | 8 | 11 | −0.00191637584119 |
| 40 | 10 | 9 | −0.00162370103202 |

## Formalization and typesetting

The Lean proof starts with the original finite sum, derives the rotated quotient by telescoping and multiplication by a unit complex phase, then applies the real sign certificate. It proves both denominator nonvanishing and the required weak inequality. The paper gives the additional strictness and equality argument. The Python example check supplies no premise to Lean.

I used the prebuilt project in the requested location and ran Lean 4.33.1 on the absolute file path. The only import is Mathlib. Both public theorems compiled with exactly the three standard axioms. Tectonic was absent from the executable search path, so I used the official macOS ARM64 build of Tectonic 0.15.0 locally under the ignored tools directory. After resolving PDF bookmark diagnostics and a long display, I rendered all five A4 pages with Poppler and inspected them. The build logs and one-command checks accompany the proof.

## Final run

On 2026-12-30, `./verify.sh` exited 0. The three source hashes matched, all six exact zero checks passed, both Lean axiom reports were exactly `[propext, Classical.choice, Quot.sound]`, and Tectonic compiled five pages without warning or layout diagnostics. I rendered the rebuilt PDF again at 92 dpi. All five PNGs were byte-identical to the pages reviewed visually.
