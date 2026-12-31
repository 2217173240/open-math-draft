# A proof of Shah–Kiselev’s pinned-sum conjecture

**PROVED_LEAN_FULL_CONJECTURE** · [Standalone Lean proof](Solution.lean) · [Verification log](lean.log) · [Work log](WORKLOG.md)

For every integer \(p\ge 2\) and every \(1\le k\le 2p-1\), the signed sum restricted by \(T_k=0\) equals the full signed sum times
\[
\varepsilon(p,k)=
\begin{cases}
(-1)^{\lfloor(k+1)/2\rfloor}&p\text{ even},\\
(-1)^{\lfloor k/2\rfloor}&p\text{ odd}.
\end{cases}
\]
Division by the same \(W_p=\prod_{j=0}^{2p-1}j!\) yields the stated rational identity. The proof does not divide by the full signed sum or assume its nonvanishing.

The source is [Shah and Kiselev, arXiv:2610.35779v1](../../ref/papers/2610.35779/OddEven15Oct26.tex), `EqPredictValue`, `TabSignsP14` and `ConjPredictCp`. The proof uses the zero-based conventions of [the sibling formalization](../c13_shah_kiselev/Solution.lean). The priority of the result is outside this verification.

## Proof

Write \(n=2p\), \(D=d/dX\), and \(f_i=X^i\) for \(0\le i<n\). For a list of polynomials use the recursion
\[
C_d([])=1,\qquad C_d(a::t)=D^d(a\,C_p(t)).
\]
Only the outermost derivative has order \(d\) instead of \(p\). In each permutation of the list of weights, split the list into its first \(r\) entries \(A\) and remaining entries \(B\). Define
\[
F_r(u,v)=\sum_{\sigma\in S_n}\operatorname{sgn}(\sigma)\,C_u(A)C_v(B),
\qquad H_r=F_r(0,p).
\]

### 1. A total derivative cancels

Differentiate \(F_r(u,v)\). The product rule and commutation of \(D\) with each \(D^d\) express the result as the sum over input labels \(i\) of the same alternation with \(f_i\) replaced by \(Df_i\). The derivative of \(f_0\) is zero. For \(i>0\), pull out \(i\) from \(Df_i=i f_{i-1}\) by multilinearity. The remaining alternation has two identical inputs and vanishes by the transposition exchanging those labels. Therefore \(D F_r(u,v)=0\).

For \(0<r<n\) both lists are nonempty. Differentiating the two outer factors instead gives
\[
F_r(u+1,v)+F_r(u,v+1)=0,
\qquad F_r(p,0)=(-1)^pH_r.
\]
This is formal integration by parts inside the signed sum, with no boundary term. The consecutive input degrees are what makes it valid.

### 2. Moving the cut

For \(B=b::t\), the summand of \(F_r(p,0)\) is
\[
C_p(A)\,b\,C_p(t)=C_0(b::A)\,C_p(t).
\]
Moving \(b\) across all \(r\) letters of \(A\) costs sign \((-1)^r\). Reindexing the permutations now gives
\[
H_{r+1}=(-1)^rF_r(p,0)=(-1)^{p+r}H_r.
\]
Consequently
\[
H_{n-k}=(-1)^{p(n-k-1)+\binom{n-k}{2}} H_1.
\]
This sign equals \(\varepsilon(p,k)\). At \(k=n-1\) both signs equal \(1\). In passing from \(k+1\) to \(k\), the multiplier is \((-1)^{p+n-k-1}\). For even \(p\) it changes sign exactly when \(k\) is even, and for odd \(p\) exactly when \(k\) is odd. These are the changes of the two floor exponents.

### 3. Identifying the pin term by term

Center each label by subtracting \(p\), so the full centered list sums to \(-p\). A nonempty suffix with centered sum \(s\) has degree \(p+s\) just before the corresponding \(D^p\) and degree \(s\) just afterwards if it survives. On any block \(L\), \(C_p(L)\) has coefficient equal to the product of all its nonempty suffix weights \((p+s)^{\underline p}\), and is zero if any suffix sum is negative. This follows by induction from the monomial derivative rule. For \(H_1\) this gives the full numerator, since the first weight is undifferentiated and every surviving term has degree zero.

Take \(r=n-k\). The centered sum of \(B\) is \(T_k\). If \(T_k<0\), then \(C_p(B)=0\). If \(T_k>0\), then \(C_0(A)\) would have degree \(-T_k<0\), so it vanishes. If \(T_k=0\), the right block is constant and appending it changes none of the earlier suffix sums. The split product therefore equals the original product of falling factorials. Invalid permutations have zero weight throughout the filtered identity. This proves that \(H_{n-k}\) is exactly the pinned numerator. Together with step 2 it proves the conjecture, including its last pin.

## The symbol identity

The proposed identity \(Q_{p,k}=\varepsilon(p,k)D_p\) also follows directly. In right-to-left order let \(S_j\) be the first \(j\) variables summed. On \(\sum z_i=0\), replace each \(S_j\) for \(k<j<n\) by the negative sum of the variables after position \(j\). Reversing positions \(k+1,\ldots,n\) converts the complementary sums, in reverse order, into the relative prefixes used by \(Q_{p,k}\). The minus signs cost \((-1)^{p(n-k-1)}\) and the reversal costs \((-1)^{\binom{n-k}{2}}\).

The difference with this sign is alternating and homogeneous of degree \(\binom n2\). Each \(z_j-z_i\) divides it, so it is a constant multiple of the Vandermonde determinant. At \(z_i=2i-n-1\), \(1\le i\le n\), the coordinates are distinct with sum zero. Thus the multiple is zero. The Lean proof verifies the original weighted sums directly by steps 1–3. This additional symbol argument is given here in ordinary mathematics.

## Machine verification

Run `./verify.sh` from this directory. It runs the exact Python check and `lake env lean` against the prebuilt project. The Lean file imports only Mathlib. The following statements locate the formal argument.

| Lean declaration in `ShahKiselev` | What is checked |
|---|---|
| `mem_Phi_iff` | The filter is precisely nonnegativity of all required heights. |
| `claim_5_4` | The sibling definition of \(c(p)\) agrees with the filtered total. |
| `B_constant`, `move_many` | Differentiation cancels and transfers across a nonempty cut. |
| `cycle_B`, `step_B`, `B_predict` | Reindexing, the sign recurrence and the floor formula. |
| `split_summand`, `B_pin` | Each split contribution and the full pinned numerator. |
| `predict_numerator` | Integer identity for \(p>0\) and \(0\le k<2p\). |
| `ConjPredictCp`, `EqPredictValue` | The requested rational identity in named and expanded forms. |

Lean 4.33.1 exited with status 0 and no warnings. All eight printed axiom lists are exactly `[propext, Classical.choice, Quot.sound]`. Neither the proof nor its hypotheses depend on numerical experiments.
