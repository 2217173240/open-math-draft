# Research and verification log

**30 December 2026, Singapore • DISPROVED_LEAN for \(\mathrm{D1}^{\rm gen}(4)\).**

The permitted standalone question has a negative answer. The original inequality for products of two linear forms and Marcus's conjecture remain open in general. All research files for this task are in this directory. The supplied `SPEC.md` is unchanged.

## 1. Source, scope and background checks

I read all 727 lines of `../../ref/papers/2612.27459v1/note.tex`, including the front matter, certificate construction, counterexamples and bibliography. Its SHA-256 is `e06fe6afa2b782b5e70b4c4ae7ed96b6efbf99ec3aa43035891f4b11379f1332`. The [source paper](https://arxiv.org/abs/2612.27459v1) of Prabha and Pattekar defines the unrestricted variant in Conjecture 5.1 and explicitly asks immediately afterwards whether it holds for three quadrics of ranks at least three. Their Corollary 6.2 covers every triple containing a quadric of rank at most two.

I checked the arXiv record and searched the web for the authors, the identifier, the terms “D1”, “arbitrary quadrics”, “Fischer”, “counterexample”, “Marcus” and “block permanent”, both before and after finding the example. I also checked results indexed for the [symmetric-web approach](https://dtubbenhauer.com/blockpermanents.html), [Chollet's inequality](https://arxiv.org/abs/2612.07595) and [six quadratic blocks](https://hexagonmath.org/pdf/2612.01617v1). These concern other rank or block assumptions. I found no prior resolution of the unrestricted question. This is a search result, with no guarantee of exhaustive coverage of unpublished material. The nine-platform screening in the task description was provided by the coordinator.

In the paper's notation Theorem B uses a rank-two Takagi normal form and the parallelogram identity to deduce the sharp cut bound from the product-restricted \(\mathrm{D1}(m)\). Theorem C uses a test quadric of rank at most two, the common three-coordinate frame and five sector certificates. A negative example for unrestricted quadrics is compatible with both theorems. It cannot be fed through Theorem B to refute Marcus's claim.

## 2. Rewriting the universal inequality

I used the paper's convention that the first entry is linear. A complex Gaussian vector with independent coordinates of density \(\pi^{-1}e^{-|z|^2}\) has
\[
 {\mathbb E}Z^\alpha\overline{Z^\beta}=\alpha!\,\mathbf1_{\alpha=\beta}.
\]
For a product of linear forms, Wick pairings give the squared norm as the Gram permanent of the atoms. In particular
\[
 G_{ij}=\langle x_i,x_j\rangle\langle y_i,y_j\rangle+
         \langle x_i,y_j\rangle\langle y_i,x_j\rangle,\qquad
 c_i=2\langle x_i,e\rangle\langle y_i,e\rangle
\]
for \(p_i=\ell_{x_i}\ell_{y_i}\), and \(\|\ell_e^2\|^2=2\). For arbitrary quadrics the same Laplace expansion applies with \(G_{ij}=\langle p_i,p_j\rangle\) and \(c_i=\langle p_i,\ell_e^2\rangle\). The enlarged permanent is
\[
 2\operatorname{per}G+
 \sum_{i,j}c_i\overline{c_j}\operatorname{per}G[\hat i,\hat j].
\]
Writing \(P=\prod p_i\) and choosing \(\ell_e=u\), expand \(P=\sum_k u^kP_k\). On a second space give the degree-two polynomials their Fischer metric and choose an orthonormal basis beginning with \(u^2/\sqrt{2}\). Replace each \(p_i\) by the linear form \(L_i\) with its coordinates in this basis. Set \(Q=\prod L_i=\sum_j v^j Q_j\), where \(v\) is the first new variable. Then the exact directional gap is
\[
 \sum_k(k+1)!\|P_k\|^2-\sum_j (1+2j)\,j!\|Q_j\|^2.
\]
Indeed \(\|Q\|^2=\operatorname{per}G\) and the minor sum is \(2\|\partial_v Q\|^2\). The minor matrix is a Gram matrix, so the sum is nonnegative. Its sign alone gives no lower bound on the first sum.

I considered direct grading, normal ordering, induction by deleting a factor, and comparison of the two Gaussian moments. The source's fixed-block example gives a step of \(-4\), and the restriction to \(u=0\) can cost \(2880\) in its three-quadric example. Replacing \(c_i\overline{c_j}\) by the full derivative Gram matrix is another false strengthening. Thus direct termwise comparison and the fixed-block induction did not supply a universal proof. The useful observation was that multiplying quadrics can annihilate a nonzero tensor in their abstract symmetric square. Treating all quadrics as linear Gaussian coordinates ignores this kernel.

### The failed five-block test

In §5.3 the authors take \(a=q=R=\sum_{i=1}^r z_i^2\), with \(b,c\) squares in two further variables, all independent of \(u\). Cutting \(q\) against \(uabc\) gives \(T_0=16r^2,\ T_1=64r,\ T_2=16r^2\). The two Gram permanents are \(32r^2\) and \(64r^2\). Thus \(\Phi_5=16r(4-r)\), while the full gap is \(64r\). At \(r=5\), dropping \(T_2=400\) creates the apparent deficit of \(80\). Both \(a\) and \(q\) have rank five, also outside the product hypothesis. Truncating to \(r=2\) gives \(\Phi_5=64\) and the full gap \(128\) with the variables still independent. The authors separately report numerical infeasibility of a certificate on a different slice. Neither failure disproves an inequality for products.

## 3. Independent numerical searches

I ran the two optimization processes concurrently while investigating the formulas above. These were independent, prespecified multistarts for the requested disproof experiment. No output was used to initialize another start or to build a sequence of fixed-order proofs. Neither low-dimensional experiment found the counterexample.

- `experiments/fischer.cpp` multiplies normalized monomial coefficients, where \(z^\alpha\) is weighted by \(\sqrt{\alpha!}\). Multiplication by a variable contributes \(\sqrt{\alpha_i+1}\). At the last level the squared coefficients are weighted by \(\alpha_u+1\). A reverse pass computes the real gradient in complex coordinates. A subset recursion with a reverse pass computes both Gram permanents and their gradients.
- `experiments/search.py` fixes \(e=e_1\) by unitary invariance. Its L-BFGS-B objective is \(\log(N/(H-B))\), where \(N=\|uP\|^2\), \(B=\operatorname{per}G\), and \(H\) is the enlarged permanent. The saved normalized gap is \(1-(H-B)/N\). Each product has two independent complex atoms. The unrestricted runs instead vary every upper-triangular monomial coefficient of each quadric.
- The `eq0`, `eqS` and `free` starts use the exact equality configurations of Proposition 5.3(d) and orthogonal blocks. In dimensions too small to keep the blocks disjoint, extra directions are normalized projections into \(e^\perp\). The `phi` starts use a truncation of the common sum of squares to two variables, factored as \((z_i+{\rm i}z_j)(z_i-{\rm i}z_j)\), or one available variable in dimension two. Further blocks use unused coordinates where available. The general runs retain up to five squares. `gaussian` uses unstructured starts. `mixed` and `rank3` add unrestricted common tails and the source's rank-three example.
- Every fifth trial uses real noise. The other trials use complex noise. The prescribed perturbations range from \(10^{-5}\) to \(0.4\), with seven magnitudes for the split equality family. The base seed is 35027459, combined with order, dimension, parameterization, family index and trial index. The iteration limit is 240, with 14 correction vectors, `gtol=3e-10`, `ftol=2e-15` and `maxls=45`.
- The self-test compares the numerical evaluator against independent sparse monomial multiplication and literal permutation sums, checks five directional differences per test input, reproduces the source's \(1442,276\) example and exact zeros, and checks the rank-five triple \(1120,800,1600\) of norm and permanent values.

| Search | Orders | Dimensions | Trials per family | Starts | Function evaluations | Smallest normalized gap |
|---|---|---|---:|---:|---:|---:|
| Products | 5, 6, 7 | 2 through 6 | 32 | 2,400 | 346,738 | \(-1.4433\cdot10^{-15}\) |
| Arbitrary quadrics | 4 | 3 through 10 | 24 | 1,344 | 199,071 | \(-4.0857\cdot10^{-14}\) |

The threshold for independent candidate checking was \(-10^{-10}\). No run crossed it. The product cases returned 1,851 normal stops, 548 limit stops and one abnormal stop. The unrestricted cases returned 928 normal stops and 416 limit stops. The saved values include all stops. Small negative values of roundoff size have no evidentiary role.

### Reproduction

Run the following commands here. The first two use the archived outputs and check the implementation, respectively. The last repeats the numerical searches and writes separate results under `.tmp/rerun/`.

```sh
python3 experiments/summary.py
./experiments/rerun.sh --selftest
./experiments/rerun.sh
```

The exploratory environment used CPython 3.11.15, NumPy 2.2.6, SciPy 1.15.3, Apple Clang 17.0.0 on arm64 macOS and single-threaded BLAS. The rerun script uses `uv` to provision the two Python dependencies inside the task directory. Floating-point stopping behavior can vary between systems. `experiments/{atoms,gen}.jsonl.gz` preserve one row per run, including coordinates for successive family minima. The corresponding `.log` files record per-family minima. `logs/search_tests.log` and `logs/search_summary.log` contain the self-test and coverage check.

## 4. From a Gaussian comparison to an exact counterexample

Take the distinguished direction independent of the other variables. The gap becomes \(\|abc\|^2-\operatorname{per}\operatorname{Gram}(a,b,c)\), where \(\operatorname{Gram}\) denotes the Fischer Gram matrix. A common diffuse quadratic form \(R=\sum_{i=1}^r z_i^2\) has moments close to a linear Gaussian of the same variance after rescaling. I looked for three binary perturbations \(A,B,C\) such that \(AB+AC+BC\) vanishes on ordinary multiplication but is nonzero in the formal polynomial algebra on quadrics. For \(B=x(x+y)\) and \(C=y(x+y)\), the quotient \(-BC/(B+C)\) simplifies to the polynomial \(A=-xy\). Thus the relation is exact.

Set \(a=R+tA,\ b=R+tB,\ c=R+tC\). In the expansion of the product the \(t^2R\) term vanishes. The remaining terms have distinct degrees in the tail variables,
\[
 abc=R^3+tR^2(x^2+xy+y^2)-t^3x^2y^2(x+y)^2.
\]
The two binary norms squared are \(5\) and \(240\). The adjoint of multiplying by \(R\) is \(\sum_i\partial_i^2\), sending \(R^k\) to \(2k(r+2k-2)R^{k-1}\). The binary Gram matrix is
\[
 K=\begin{pmatrix}1&-1&-1\\-1&3&1\\-1&1&3\end{pmatrix}.
\]
With \(J\) the all-ones matrix, the two exact values are
\[
 \begin{aligned}
 \|abc\|^2 &=48r(r+2)(r+4)+40t^2r(r+2)+240t^6,\\
 \operatorname{per}(2rJ+t^2 K)&=48r^3+40r^2t^2+12rt^4+18t^6 .
 \end{aligned}
\]
The positive \(12rt^4\) on the permanent side remains despite the cancellation in the product. Setting \(\lambda=2r/t^2\) gives
\[
 \frac{D}{t^6}=222-6\lambda+\frac{20\lambda^2+36\lambda^3}{r}
                    +\frac{48\lambda^3}{r^2}.
\]
For any fixed \(\lambda>37\) this is eventually negative. This formula led directly to the integer choice \(r=100000,\ t=60\), with \(\lambda=500/9\). Other exact consistency checks included \((r,t)=(100800,60),(98304,64),(100000,64),(62500,50)\). Only the first stated witness is used in Lean.

The variables are \(u,x,y,z_1,\ldots,z_{100000}\), and \(\ell_e=u\). Each quadratic matrix is the direct sum of a zero on \(u\), a binary matrix of determinant \(-900\), and the identity of size \(100000\). The three ranks are \(100002\). In particular, no quadric in this example is a product of two linear forms.

| Quantity | Exact integer |
|---|---:|
| \(\|uabc\|^2\) | 49,454,106,278,400,000 |
| \(\operatorname{per}G\) | 49,456,391,808,000,000 |
| Sum of these two values | 98,910,498,086,400,000 |
| \(\operatorname{per}([2]\oplus G)\) | 98,912,783,616,000,000 |
| Left minus right | **−2,285,529,600,000** |

## 5. Exact and formal verification

`exact_check.py` uses only integer arithmetic. It multiplies the original polynomials as sparse dictionaries in \(u,x,y,R\). For \(R^k\), it sums over a support of size \(j\) and every ordered composition \(a_1+\dots+a_j=k\) into positive parts. Each contribution is
\(\binom rj(k!/\prod a_i!)^2\prod (2a_i)!\).
It sums all six and 24 permutations for the two permanents. This check is independent of both the radial differentiation recurrence and the compiled floating-point library.

`Solution_Full.lean` imports only Mathlib modules. It uses `MvPolynomial (Fin d) ℂ`, `IsHomogeneous 2`, the coefficient sum for the Fischer inner product, the standard vector normalization and Mathlib's `Matrix.permanent`. Both sides are compared using their real parts. The proof computes their full complex values, which are real integers.

- The monomial identity `ip_X` proves adjointness using `coeff_pderiv` and the multi-index factorial. The finite-set Laplacian lemmas keep \(100000\) variables symbolic. Binary norms are evaluated by factorial weights, and the product cancellation is a ring identity.
- `per_step` reindexes the permutation sum by `Equiv.Perm.decomposeFin`. `pad` handles the independent coordinate. `counterexample_values` proves the norm and both permanent values.
- `obstruction` instantiates the actual unit vector and three homogeneous-polynomial witnesses. `not_D1gen4` uses `Fin 100003` and removes the three distinguished coordinates from the universe. The formal claim is the negation of the unrestricted universal statement. No rank hypothesis is needed in that definition. The rank computation in §4 explains the scope.

Initial development checked Mathlib declarations in a temporary probe. I switched to targeted imports, made the finite-support sum explicit, used simplification for a dependent equality in the binary weights, and expanded the two-by-two permanent before evaluating the three-by-three one. The final Lean run emitted only the two required axiom lists. Both are exactly `[propext, Classical.choice, Quot.sound]`. The proof uses no new assumptions or numerical optimization results. Ordinary kernel-checked `decide` handles elementary finite-set and index facts.

## 6. Delivery checks

Run `./verify.sh` here. It runs the independent integer check, selects the stipulated Lean 4.33.1 environment, executes the requested command, audits the declarations and output, rebuilds the paper, checks the TeX diagnostics and writes SHA-256 checksums. The Lean checkout is used only as a working directory for `lake env lean`. For a relocated checkout set `FORMAL_CONJECTURES_DIR`. The installed environment and existing Tectonic bundle cache are used on this machine. On a fresh installation set `TECTONIC_FETCH=1` to allow bundle downloads. `TECTONIC` may point at a local executable. The script can also fetch the SHA-256-pinned 0.17.0 release on Apple Silicon if necessary.

```sh
here="$PWD"
cd /Users/duanhe/Desktop/tokenmaxxing/left-to-solve/open-math-agents/.oma/formal-conjectures
lake env lean "$here/Solution_Full.lean"
```

The first draft of the paper used manual equation tags, which caused duplicate PDF destinations. Automatic numbering fixed them. I also corrected the header rule position after rendering. The initial script's diagnostic filter matched the package description “info/warning/error” and was tightened to detect actual warning lines. The final `./verify.sh` exited successfully. Tectonic 0.17.0 emitted a two-page PDF with no warnings or box diagnostics. I rendered both pages with PDFium and inspected the final images. Logs are in `logs/`, with the exact artifact hashes in `logs/SHA256SUMS`. The proof and PDF require no numerical search to verify.
