# Work log for Han's Conjecture 2.3

**30 December 2026, Singapore time.** The universal theorem was proved and checked in Lean 4.33.1. The proof covers arbitrary polynomial degree and every positive determinant order. No finite cutoff enters the theorem.

## 1. Source and scope

I read the local TeX at `../../ref/papers/2612.42464/source/mahlerhankel.tex`, SHA-256 `425f021b0d9f9035ec2351b1669b75bd9aa156ebfcbb3a45656c3076a4fd4566`. The relevant ranges can be reproduced from this directory with

```sh
sed -n '85,105p;419,455p;2410,2608p;6486,6557p;14818,14860p' ../../ref/papers/2612.42464/source/mahlerhankel.tex
```

The introduction and Part A use an integer polynomial with constant coefficient exactly one, base two, no shift and row and column indices starting at zero. The target is `conj:A4` at lines 14855–14860 in the final conjectures section of [Han v1](https://arxiv.org/abs/2612.42464v1). Theorem A4 in Part A is a different statement. The target requires
\[
 \rho(0)=1,\qquad \rho\equiv1+6x+6x^3+3x^4\pmod 9,\qquad
 \nu_3(H_n(G))=n-1\quad(n\ge1).
\]
The congruence includes every coefficient, so coefficients of arbitrarily high degree can be nonzero multiples of nine. No bound or sign constraint is assumed. Lean uses `ρ.coeff 0 = 1` and `Int.ModEq` on all coefficients.

The proposal to allow merely \(\rho(0)\equiv1\pmod9\) does not define the same problem. For \(c=\rho(0)\) the constant coefficients of the first \(N\) factors are \(c^N\). If \(c\equiv1\bmod9\) and \(c\ne1\), then \(|c|>1\) and these integers never stabilize. Even 3-adically the ratios of consecutive terms are the constant unit \(c\ne1\). There is no such formal infinite product with Han's normalization. The weaker hypothesis is consequently absent from the theorem.

### Status and prior work

The source's Part A section `A:sec:open` explicitly leaves the excess-zero cases with an \(x^3\) contribution open. Section `A:sec:A20` already contains the first-order reduction as lemma `A:A20:lem:red`. Its Theorem A20a assumes the first-order polynomial has support contained in \(\{1,2,4\}\), which excludes this case. The preexisting local audit `../../ref/audits/wave6_minerB_mathNT_CA_20261230.md` lists `conj:A4` among the clean reserve targets. I also checked [Han's programs](https://github.com/GuoniuHan/mahlerhankel) and searched the title, arXiv identifier, conjecture number and polynomial against the public web. I found no earlier resolution of this exact statement in the sources checked. These searches cannot establish worldwide priority or exclude unpublished work.

[Cigler, A curious class of Hankel determinants](https://arxiv.org/abs/1803.05164), Theorems 1.1 and 2.1, uses a related forced reversal for pure powers of two and credits a permutation argument to Darij Grinberg. The paper cites that precedent and Han's reduction. The support here is \(\{2,3,6,12,\ldots\}\). The separate corner at 2 and the change to a progression beginning at 3 are essential.

## 2. Reduction and numerical checks

Writing \(\psi=2x+2x^3+x^4\), each pair of first-order terms contributes a multiple of nine. Thus
\[
 G\equiv 1+3S\pmod 9,\qquad S=\sum_{k\ge0}\psi(x^{2^k}).
\]
For \(T(x)=\sum_{k\ge0}x^{2^k}\), one has \(T(x^4)=T(x)-x-x^2\). This yields
\[
 S=3T(x)-x-x^2+2T(x^3)
 \equiv -x-x^2-\sum_{k\ge0}x^{3\cdot2^k}\pmod3.
\]
In particular \(S-S(x^2)=\psi\). The literal expression \(S/x^2\) has an \(x^{-1}\) term. The moment series used here is \((S-2x)/x^2\), whose coefficients are exactly \(S_{j+2}\). This convention prevents a shift error.

The initial Python computation was retained and extended in `sanity.py`. It multiplies the factors over the integers through degree 512 and independently constructs the additive series and the sparse support. The three lifts, written in ascending coefficient order, are

- `[1, 6, 0, 6, 3]`,
- `[1, -3, 0, -3, -6]`, Han's example,
- `[1, 15, -9, 6, -15, 0, 27, 0, 0, -36]`, with higher terms.

Bareiss elimination with exact division and row swaps checks the determinant congruence and valuation up to \(n=30\) on each lift. It checks the signed integer reflection recurrence through \(m=64\). All samples agreed. These finite experiments are independent diagnostics. The unbounded proof below uses no sampled values.

## 3. All-size argument

Let \(t_d\) for \(d\ge2\) indicate membership in \(\mathcal S=\{2\}\cup\{3\cdot2^k:k\ge0\}\). Set \(m=n-1\) and \(D_m=\det(t_{i+j})_{1\le i,j\le m}\), including \(D_0=1\). Each determinant row of \(H_n(G)\) except the first is divisible by three. Divide them by three. The first row modulo three is then \(1,0,\ldots,0\), and the complementary minor is \((-t_{i+j})\). Consequently
\[
 U_m=H_{m+1}(G)/3^m\in\mathbb Z,\qquad U_m\equiv(-1)^mD_m\pmod3.
\]

For \(m>0\), take the largest \(p\in\mathcal S\) with \(p\le2m\). The successor is at most \(2p\), so \(m<p\). Every other mark below \(p\) satisfies \(2d\le p+1\). The tempting stronger bound \(2d\le p\) fails at \(p=3,d=2\). The one-unit relaxation handles the exceptional pair without a separate matrix calculation.

Every row with index \(i\ge\lceil p/2\rceil\) has the unique entry at \(j=p-i\). The same holds for the columns. Each pair summing to \(p\) has at least one such index. All nonzero permutation terms must reverse the interval \([p-m,m]\), and this reversal really uses only ones. Put \(r=p-m-1\). The remaining leading square has size \(0\le r<m\), hence
\[
 D_m=(-1)^{(m-r)(m-r-1)/2}D_r.
\]
This gives exactly one nonzero permutation term for every size and proves \(D_m=\pm1\). It follows that \(3\nmid U_m\), which proves the conjecture.

### Equivalent kernel proof used by Lean

The formalization uses zero-based indices and \(w(d)=-t_d\) in \(\mathbb F_3\) for \(d\ge2\). For a kernel vector \(v\) and \(r\le j<m\), use the row \(i=p-j-2\). Its target coefficient is \(-1\). Any other nonzero contribution in column \(t\) must satisfy \(2t+p\le2j+1\) by the gap inequality.

1. If \(2j+2\le p\), no such \(t\) exists. All these middle coordinates vanish.
2. In a row \(i<r\), columns \(t\ge r\) have \(i+t+2<p\). A nonzero mark would force \(2t+2\le p\), so those terms already vanish. The first \(r\) rows restrict to the smaller kernel system. Strong induction kills the leading coordinates.
3. For every remaining \(j\), the other contributing columns satisfy \(2t+p\le2j+1\le2m-1\), hence \(2t+2\le p\) since \(p>m\). Steps 1 and 2 kill all of them. The target coordinate vanishes as well.

This avoids permutation-sign bookkeeping while preserving the full quantifier over \(m\), including the empty kernel. In the source, `pivot`, `kernel_zero` and `reduced_ne` implement these steps. The final implication uses mathlib's determinant criterion for a nontrivial kernel.

## 4. Continued-fraction investigation

A first route was to group the indices modulo three. This gives a short second determinant calculation, but introduces more matrix reindexing than the direct reflection proof in Lean. I retained this route for the explicit Jacobi coefficients. A repeating finite period for the whole coefficient pair is impossible, as explained below. No iteration over candidate automata or hill-climbing was used.

For \(A=\sum_{j\ge0}t_{j+2}x^j\), the integral moments start \(1,1,0,0,1,\ldots\). The desired series modulo three is \(-A\), changing only the initial numerator. Write \(e_s\) for the order-\(s\) determinant of the powers-of-two indicator with shift two, and \(c_s\) for shift one. Splitting by parity gives \(c_s=(-1)^{\lfloor s/2\rfloor}\) and \(e_s=c_{\lceil s/2\rceil}e_{\lfloor s/2\rfloor}\). Splitting \(D_m\) modulo three gives
\[
 D_{3s}=D_{3s+1}=(-1)^se_s,\qquad D_{3s+2}=(-1)^{s+1}e_s.
\]
Let \(a_s=e_{s-1}e_s\) for \(s\ge1\). It is the sign of the odd part modulo four, with \(a_{2s}=a_s,\ a_{2s+1}=(-1)^s\). Then \(v_n=D_{n+1}D_{n-1}/D_n^2\) gives
\[
 v_{3s}=a_s\ (s>0),\qquad v_{3s+1}=-1,\qquad v_{3s+2}=-a_{s+1}.
\]
The subsequence \(a_s\) precludes eventual periodicity. For a fixed proposed period \(T>0\), the odd parts of \(2^k+T\) and \(3\cdot2^k+T\) coincide modulo four for large \(k\), while \(a_{2^k}\ne a_{3\cdot2^k}\).

For the other Jacobi parameter I examined the penultimate monic orthogonal polynomial coefficient by replacing the last column of the moment determinant with the next moment column and negating the determinant ratio. The following reproduces that exploratory computation.

```sh
python3 -B -c 'from sanity import det, support, reflection
def alpha(n):
    if not n:
        return 0
    cols = [*range(n-1), n]
    a = [[int(support(i+j+2)) for j in cols] for i in range(n)]
    return -det(a)*reflection(n)
print([alpha(n) for n in range(65)])'
```

The formula is \(\alpha_{3s}=\alpha_{3s+2}=0,\ \alpha_{3s+1}=(-1)^{s+1}\). The paper proves it by separating the three residue classes and using two corner cofactors. Thus \(u_n=\alpha_n-\alpha_{n+1}\) repeats \(1,-1,0,-1,1,0\). The finite state rule retains \((n\bmod6,a_n,a_{n+1})\), starting at \((0,1,1)\). Its bit transitions and output signs are proved in the paper. In `sanity.py`, `jacobi` checks the binary transitions against direct odd parts, and `check_moments` reconstructs 511 moments by weighted walks. The script also compares 10,000 signs with the reflection recurrence. This supplement is a mathematical proof in the paper and an independent computational check. Only the requested valuation and nonvanishing theorem is formalized in Lean.

## 5. Lean implementation and corrections

- `mahler` uses the actual infinite product `∏'` of `Polynomial.expand ℤ (2 ^ k) ρ`, coerced to integer formal power series. `tail_order` and `has_product` prove coefficientwise convergence for every finite set of factors containing the first \(d\) indices. This rules out a fallback value for a divergent product. `hankel` is the determinant indexed by `Fin n` with entries `PowerSeries.coeff (i.val + j.val) G`.
- `split_rho` uses divisibility of every polynomial coefficient by nine. `linearize` inducts over finite products and constructs the exact polynomial error term \(9R\). The linear term with negative sign is \(x+x^2+\sum_{k<N}x^{3\cdot2^k}-x^{2^N}-x^{2^{N+1}}\). At \(N=d\) its last two terms do not reach degree \(d\). `scaled_coeff` constructs the integer quotient and its residue.
- `extract_rows` uses exact row scaling and the determinant homomorphism to `ZMod 3`. `valuation` handles nonzero integer factors before invoking `padicValInt.mul`, so the convention for the valuation of zero cannot create a vacuous proof. `HanA4.han_A4` is the sole public theorem. It concludes nonvanishing and the exact valuation together.
- A disposable Lean API probe checked available names and instances. The basic residue-ring import lacked the field instance, so the proof uses `Mathlib.Algebra.Field.ZMod`. I replaced an unavailable power-bracketing lemma with a direct induction. The first linearization draft had a redundant tactic, and arithmetic automation needed an explicit power equality and propositional case analysis. The row-scaling proof required controlled rewriting of `Fin.val`, and the valuation calculation needed the natural-to-integer cast made explicit. All diagnostics were resolved at their source. No warning suppression is used.
- The paper was typeset with Tectonic and inspected with Poppler. One revision had a long line containing two matrix definitions. I displayed the matrices separately and compiled again. The final three A4 pages were rendered and visually reviewed. Intermediate probes and renders were removed.

## 6. Reproduction and evidence

From this directory, use `./verify.sh` for the complete source audit, Lean compilation and arithmetic checks. Use `./verify.sh --paper` to rebuild the paper and inspect its log too. Both commands exited 0 on 30 December 2026. The script locates the configured sibling Lake project relative to itself. Set `FORMAL_CONJECTURES_DIR` to use an equivalent checkout elsewhere. No source file in that project was edited.

The environment was Lean 4.33.1 (commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`), mathlib v4.33.1 (manifest revision `0df444a360eaa60ab8c11dca51a86af692955474`), Python 3.9.6 and Tectonic 0.17.0. The checker rejects the requested forbidden tokens and requires this exact sole compiler line, with no warnings.

```text
'HanA4.han_A4' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The final Python output was

```text
Validated coefficient reduction through degree 512, 3 lifts at n = 1..30,
reflection determinants for m = 0..64, 10000 Jacobi v signs and 511 moments.
First 32 Jacobi v signs:
--+--+-+---+--+-+--+---+--+--+-+
```

The source files have these SHA-256 hashes. The PDF embeds its build time and can differ bytewise after a rebuild.

```text
c024154744c5858938f8ae62ee133282be9f1b30b40dd49858b79a0a0b5f4ac9  Solution_Full.lean
99cdcc84126f693dd0835bdd4baf1b5ed1563ca1201fcd09163affb6383492dc  verify.sh
6e88a8f6d4a0ffd65c069ab79497f88936068794ae69eef9c79a4636e0be1f94  sanity.py
c9a26842ceeab038a77dd9ff2ab2d309604e603af84471327c4b76ce497d16ea  paper/proof_han_A4.tex
```
