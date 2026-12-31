# Worklog for Han's Conjecture 2.7

**30 December 2026, Singapore time.** The final status is **ENDSTATE_COMPLETE_LEAN**.
The theorem covers every positive order and every integer polynomial in the stated congruence class. The required one-command check is `./verify.sh` from this directory.

## Source, scope and prior work

I checked the setting, the methods in Part C, and the conjecture in Guo-Niu Han's [Nonvanishing of the Hankel determinants of Mahler products, v1](https://arxiv.org/abs/2612.42464v1), dated 26 December 2026. The provided TeX file is `../../ref/papers/2612.42464/source/mahlerhankel.tex` relative to this directory. Its SHA-256 is `425f021b0d9f9035ec2351b1669b75bd9aa156ebfcbb3a45656c3076a4fd4566`. The relevant ranges are lines 6768–9414 for Part C, 9375–9413 for its open cases, 14793–14837 for the conjecture conventions and 14893–14898 for `conj:C3` and the accompanying comment. The theorem called C3 in the body of Part C concerns a different class.

I searched for the exact title, `2612.42464`, `2.7`, `after a graft`, `Hankel`, `Mahler products`, `3n-1` and the polynomial in combinations. The results I found were the preprint, listings of it and work on other Hankel problems. I found no prior resolution of this conjecture. This check cannot establish absolute publication priority or exclude unpublished work. The supplied nine-platform screening was part of the task context.

The standing hypotheses are \(\rho\in\mathbb Z[x]\), \(\rho(0)=1\), and \(\rho-(1-4x-4x^2)\in64\mathbb Z[x]\). There is no degree bound. The product is \(G=\prod_{k\ge0}\rho(x^{2^k})=\sum g_jx^j\), the shift is \(f=(G-1)/x\), and \(H_n=\det(g_{i+j+1})_{0\le i,j<n}\). All arguments use \(n\ge1\), with the empty determinant equal to one when it occurs as a minor.

## 11:26–11:29. Source review and independent arithmetic

Han's C1–C3 and C6 work from the first reduction when it is nonrational. C4 and C7 remove a rational part for a different residue of \(\rho\). C5 is the pertinent graft. With \(t=2\), \(\sigma=(\rho-1)/4\), one has \(\sigma\equiv-x-x^2\pmod{16}\), hence \(\bar\sigma=x+x^2\) and \(\psi=x\). The C5 example with \(m=2\) explicitly notes that its excess-one condition fails here. C8 addresses interiors of longer gaps and C9 shows why a symmetric quadratic correction modulo eight is useful when the first gap test vanishes. The further reduction from C9 cannot be applied automatically to the grafted series. I retained the original moments instead.

**Expansion hypothesis and test.** For \(U_k=x^{2^k}+x^{2^{k+1}}\), every term involving at least three nonconstant factors is divisible by \(64\). A perturbation of \(\rho\) by \(64P\) disappears at this precision. Therefore
\[
 G-1\equiv -4\sum_k U_k+16\sum_{j<k}U_jU_k\pmod{64},\qquad
 \sum_k U_k=x+2\sum_{k\ge1}x^{2^k}.
\]
This accounts for the exceptional constant term of \(f/4\). It gives a uniform lower bound but does not by itself determine the excess.

I wrote `experiment.py` using only the Python standard library. Run `python3 experiment.py` to reproduce the following checks.

* `product_coeffs` multiplies the true dilated factors by descending coefficient updates, with exact integers. At degree 97 and below, all omitted factors are identically one at the chosen precision.
* `expansion` accumulates the linear term and each distinct pair separately. It checks the multiplicity of every dyadic exponent and comparison with the exact product modulo 64.
* The baseline and six signed lifts use `Random(261242464)` with coefficients \(64r_i-4[\,i\le2\,]\), \(r_i\) uniform on the integers from \(-16\) to \(16\) for \(i\ge1\). The requested degrees are 7, 12, 17, 19, 20 and 20. Initially the random leading coefficient at degree 19 happened to be zero. The input generator now replaces a zero leading coefficient by \(-64\) to realize the prescribed degree. This correction depends only on degree. No determinant result was used to select an input.
* `bareiss` uses exact fraction-free elimination, checks every division and handles row swaps. For \(n=1,\ldots,24\) it compares the original determinant, the row-scaled determinant and the cofactor formula independently. It also checks the parity of the relevant minor and the modulo-eight correction. These 168 tests are diagnostics only.
* `check_triangle` constructs the unit lower triangular factors of both binary matrices of order 24, verifies every entry of \(LL^{\mathsf T}\), and checks the closed-form bit test described below. The test of \(\rho=1-4x-4x^2+32x^3\) verifies the sharpness example outside the allowed class.

All seven inputs passed the final checks. No optimization over examples or extrapolation of a fitted law was used.

## 11:29–11:35. Derivation and the binary determinant proof

The product converges coefficientwise since its \(k\)th factor differs from 1 by a series of order at least \(2^k\). Extracting the first factor yields \(G(x)=\rho(x)G(x^2)\). The resulting recurrences
\[
 g_{2k+1}\equiv-4g_k,\qquad g_{2k+2}\equiv g_{k+1}-4g_k\pmod{64}
\]
imply \(g_1\equiv-4\), \(g_2\equiv-8\), and \(8\mid g_j\) for \(j\ge2\) by strong induction. Define the integral sequence and matrices
\[
 a_j=\frac{g_{j+1}+4[\,j=0\,]}8,\qquad M_n=(a_{i+j}),\quad
 d_n=\det M_n,\quad c_n=(\operatorname{adj}M_n)_{00}.
\]
The original matrix is \(8M_n-4e_0e_0^{\mathsf T}\). Removing 4 in row zero and 8 in the remaining rows and expanding the resulting first row gives
\[
 H_n=2^{3n-1}D_n,\qquad D_n=2d_n-c_n .
\]
An initial route through a half-integral corner in \(H_n/8^n\) introduced needless denominators. The integral adjugate gives exactly the cofactor needed for this formula.

Set \(t_k=a_{2k+1}\bmod2\). The two recurrences imply
\[
 t_0=1,\quad t_{2k+1}=t_k,\quad t_{2k+2}=0,\qquad
 2\mid a_{2k},\quad 4\mid a_{2k}\ (k\ge2),\quad
 a_{4k+2}\equiv2[\,k=0\,]\pmod8 .
\]
For the binary identities reduce \(g_{4k+4}\) and \(g_{4k+6}\) modulo 16. For the stronger divisibility use \(8\mid a_0\), \(a_{2k}\equiv-g_k/2\pmod8\) for \(k\ge1\), and \(16\mid g_{2k+1}\) for \(k\ge1\).

Let \(K_m=(t_{i+j})\) and \(S_m=(t_{i+j+1})\) over \(\mathbb F_2\). The crucial simplification was to determine the inverse corner by trace rather than by constructing a full inverse or a continued fraction. Since the only nonzero diagonal entry of \(K_m\) is the first, symmetry of both matrices in the trace gives
\[
 m\det K_m=\operatorname{tr}(K_m\operatorname{adj}K_m)
          =(\operatorname{adj}K_m)_{00}\quad(m\ge1).
\]
This identity also proves the odd-size induction step without assuming invertibility. At order \(2r\), the odd-odd block vanishes and both cross blocks equal \(K_r\). At order \(2r+1\), the trace identifies the determinant with its trailing \(2r\)-minor, whose cross blocks are \(S_r\) and both diagonal blocks are zero. Thus these determinants are respectively \((\det K_r)^2\) and \((\det S_r)^2\). Finally \(S_m\) splits diagonally into \(K_{\lceil m/2\rceil}\) and \(S_{\lfloor m/2\rfloor}\). Strong induction, proving the \(K\) assertion first at each size, gives both determinants equal to one. Consequently \((K_m^{-1})_{00}=m\bmod2\).

For an independent explicit triangular description, \(t_k\) is Catalan parity by the first-return recurrence. For \(s=0,1\), the two matrices have factors \(L_s L_s^{\mathsf T}\) with
\[
 (L_s)_{ij}=\binom{2i+1+s}{i-j}\bmod 2
\]
and zero entries for \(j>i\). The paper proves this by cutting a Dyck path and applying reflection. The test checks whether every bit of \(i-j\) occurs in \(2i+1+s\). A digital subtraction with a borrow and a left shift with a carry realize the test with finitely many states. This separate factorization is explanatory. The Lean proof uses the trace and block induction directly.

## 11:35–11:38. Exact excess and Lean completion

For odd \(n=2m+1\) the reduction of the trailing minor has zero diagonal blocks and both cross blocks equal to \(S_m\). Thus \(c_n\) and \(D_n\) are odd, including \(n=1\).

For even \(n=2m\) reorder the moments by parity, obtaining the blocks \(A_{ij}=a_{2(i+j)}\), \(B_{ij}=a_{2(i+j)+1}\), \(C_{ij}=a_{2(i+j+1)}\). Modulo two these are \(0,K_m,0\), respectively, so \(d=d_n\) is odd. Write the first adjugate column in even and odd coordinates \(y,z\). It satisfies
\[
 Ay+Bz=d e_0,\qquad By+Cz=0,\qquad y_0=c_n .
\]
Modulo two, \(y=0\) and \(z=K_m^{-1}e_0\), hence \(z_0\equiv m\). Multiplying on the left by \(y^{\mathsf T}\) and \(z^{\mathsf T}\) and subtracting cancels the mixed terms exactly. We obtain
\[
 c_n d=y^{\mathsf T}Ay-z^{\mathsf T}Cz\equiv-2z_0^2\pmod8 .
\]
The first form has three even factors in every summand. For the second, each off-diagonal term occurs twice with coefficient divisible by four. Only \(C_{00}\equiv2\) survives on the diagonal. It follows that
\[
 D_n d\equiv2d^2+2z_0^2\equiv
 \begin{cases}2\pmod8 & m\text{ even},\\ 4\pmod8 & m\text{ odd}.\end{cases}
\]
Because \(d\) is odd this gives the exact excess in both even classes. This also explains the precision requirement. Modulo four alone cannot distinguish a normalized determinant divisible by four from one divisible by eight. The perturbation \(32x^3\) changes \(H_2\) to \(-256\) of valuation 8, in place of the predicted 7.

### Formalization details and resolved issues

All final proof code is in `Solution_Full.lean`. The only imports are from mathlib. During development a temporary `Probe.lean` used `#check` to discover the power series, matrix, modular cast and valuation APIs. It was removed after the checks. The development loop used the configured `lake env printenv LEAN_PATH` with the same Lean binary for faster iterations, followed by clean executions of the requested `lake env lean` command.

* `tends`, `product_converges`, `initial`, `shifted` and `functional` establish the actual infinite product, its constant term, the shift, and the equation for the tail. A group-only theorem about splitting a product does not apply to the multiplicative monoid of power series. The proof uses continuity of expansion, maps the multipliable family through it, then uses `tprod_eq_zero_mul'` with a proof of tail convergence.
* `allowed_iff` equates polynomial divisibility and the coefficientwise condition. `recG` keeps the multiple of 64 as an arbitrary polynomial times the expanded product, so higher coefficients remain unrestricted.
* `Rec.eight` through `Rec.diag` prove the arithmetic statements. Explicit integer witnesses and normalizing natural-number indices before using `omega` resolved the issue that the arithmetic solver treats different function arguments as independent variables.
* `diagonalSum` cancels opposite off-diagonal terms over an additive commutative monoid. `splitFin` constructs the actual finite-index bijection. `corner`, `cross`, `shifted_det` and `binary_det` give the trace and determinant argument without any bounded order. `scaled` uses the determinant's row multilinearity over the integers.
* `rows`, `parity_column`, `form_identity`, `even_form`, `odd_form` and `correction` derive the modulo-eight formula. `residue` checks elementary scalar identities in finite residue rings by ordinary kernel reduction. `exact_excess` proves divisibility and failure at the next power for every order. `apply_val` obtains nonvanishing and the exact `padicValInt` value. `han_C3` combines the product, determinant and valuation arguments.

## 11:38 onward. Final reproduction and review

Run `./verify.sh`. For the Lean check alone the command on this machine is

```sh
cd /Users/duanhe/Desktop/tokenmaxxing/left-to-solve/open-math-agents/.oma/formal-conjectures
lake env lean /Users/duanhe/Desktop/tokenmaxxing/research/math/conjectures/c34_han_C3/Solution_Full.lean
```

The environment used Lean 4.33.1 (commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`), mathlib `0df444a360eaa60ab8c11dca51a86af692955474` and formal-conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. The pre-existing local `lakefile.toml` additions dated 3 December were left untouched. No source file was written in that checkout. The arithmetic tests used Python 3.9.6. The paper was built with Tectonic 0.17.0, using the existing local TeX bundle. Tectonic was absent from PATH, so a local macOS arm64 copy of the available compiler is in `.tools/tectonic` with SHA-256 `b52b5a730e2b0b33087304f7720f649603953f270a6b1c88bb031e1ae01f7f9c`. An installed compiler on PATH or the `TECTONIC` override also works. `FORMAL_CONJECTURES_DIR` can select an equivalent configured project.

The verifier audits the source for the prohibited tokens, checks the list of public theorems against the audit commands, and requires Lean's output to consist exactly of the four expected dependency lines. It runs the arithmetic checks and Tectonic, rejects TeX warnings and box diagnostics, and records logs and SHA-256 hashes under `verification/`. `SOURCE_DATE_EPOCH=1798588800` fixes the document timestamp. The paper source is `paper/proof_han_C3.tex`. I rendered all three pages using Poppler 26.11.0 at 110 dpi and inspected their headers, formulas, body text and footers. The one-command rebuild produced the same rendered pixels.

The final verifier exited successfully. The four public theorems each depend precisely on `[propext, Classical.choice, Quot.sound]`. Lean emitted no warnings. Tectonic emitted no warnings or box diagnostics. The experiment passed on all seven inputs and its separate modulo-32 check. No mathematical or formal proof obligation remains for the stated conjecture.
