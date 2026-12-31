# ConjPredictCp work log

All paths below are relative to this directory unless specified. I used the local source and digest for the question. Priority and the five-platform search are supplied background and are not conclusions of this proof.

## Source and first checks

- Read `../../ref/papers/2610.35779/DIGEST.md` and the primary file `OddEven15Oct26.tex` in that directory, especially lines 426–456, 566–629 and 1400–1481. EqMain composes the weights in one-line order. The first entry is undifferentiated, and the rightmost derivative is removed to read off the coefficient. The companion source `../c13_shah_kiselev/source/main.tex` lines 373–397 and 563–580 gives this same convention. In the conjecture the signs extend through the last, automatic pin. I normalize both sides by the same product of factorials, as requested.
- `python3 check.py | tee check.log` enumerated all permutations for p = 2, 3, 4 with integer arithmetic. For i starting at zero the test vector is zᵢ = (−1)ⁱ(2i+1). For the signed full symbol D and every split Qₖ the checks were Qₖ = εD, D ≠ 0, DW = (full numerator)Δ and (pinned numerator) = ε(full numerator). The signed normalized vectors beginning with the total were (2, −2, −2, 2), (90, 90, −90, −90, 90, 90), and (586656, −586656, −586656, 586656, 586656, −586656, −586656, 586656). This is a check of conventions only.
- Inspected `../c13_shah_kiselev/Solution.lean` for the signed sum, suffixes, centered degrees and invalid paths. Inspected its sibling `Expansion.lean` and `Bridge.lean` for derivative and polynomial identities.

## Universal argument

Let n = 2p, with z₁,…,zₙ temporarily in the order of the right-to-left steps. On the hyperplane Σzᵢ = 0 each prefix sum Sⱼ with j > k can be replaced by minus the complementary suffix sum. Reversing positions k+1,…,n converts these sums to the successive relative prefixes in Qₖ. This gives sign (−1)^(p(n−1−k) + binom(n−k,2)). Both alternants have degree binom(n,2), and their difference with this sign is a scalar multiple of Δ. Distinct coordinates of sum zero exist over ℚ, so the scalar is zero. The zero-height constraint means that every differentiation in the outer factors hits an outer variable. Equivalently the inner and outer results can be multiplied after separate evaluation, since their degrees sum to zero and any nonzero result has nonnegative degree. Merely counting the degree of an alternant would not determine its scalar.

For formalization I use the following equivalent operator proof, avoiding any appeal to the dimension of an alternating-polynomial space. For a nonempty list l = (a,t) of weights write C_d(l) = ∂^d(a C_p(t)), with C_d([]) = 1. Set B(r,u,v) = Alt[C_u(first r) C_v(remaining n−r)] for weights 1,X,…,X^(n−1). All positions are in original left-to-right order. The Leibniz rule expresses the formal derivative of the alternation as the sum over labels i of i times the alternant with weight i replaced by X^(i−1). The i = 0 coefficient vanishes. Otherwise the input weights repeat, giving zero by transposition. Thus when 0 < r < n the two summands B(r,u+1,v) and B(r,u,v+1) cancel. Iteration gives B(r,p,0) = (−1)^p B(r,0,p). Moving the first letter of the second block to the very front costs sign (−1)^r and gives B(r+1,0,p) = (−1)^r B(r,p,0). Start at B(1,0,p), the full sum, and stop at r = n−k. The exponent Σ_{j=1}^{r−1}(p+j) equals the one from the hyperplane calculation. The parity recurrence agrees with the stated floors including the endpoint k = n−1.

## Formal derivation and checks

1. `Solution.lean` lines 20–126 use the c13 definitions `suffixProduct`, `alternate`, `total`, `falling`, `numerator`, `W`, `c`, `increments`, `passes` and `Phi`. The signed total is over all permutations internally. `invalid_zero` and `claim_5_4` prove the filtered identity. The new `T` takes a suffix of length k from the centered tail. The proof of `passes_iff` splits j into the complete length and a shorter length, and `mem_Phi_iff` converts the recursive Boolean test to the quantified height test. The centered total is −p, so the last height is minus the first zero-based degree. Nonnegativity forces that degree to be zero.
2. Lines 128–271 implement the two-block chain. I adapted `polyAlt_comp` and `iter_int_mul` from the sibling expansion. `chain_diff` distributes derivatives over the distinct labels of one list, using the unchanged-weight lemma `lower_off` off the differentiated label. `split_diff_list` takes the disjoint union of the two sets of labels. In `split_diff_perm` this union is the full set by surjectivity. `lower_alt` uses the transposition of i and i−1 and characteristic zero. Switching the order of the finite sums gives `B_constant`.
3. Lines 273–406 implement transfer of one derivative, then d derivatives, and rotation of the first r+1 positions by `Fin.cycleRange`. The rotation sends positions 0 through r−1 to 1 through r and position r to zero. All later positions are fixed. Its sign is (−1)^r. Thus B(r+1,0,p) = (−1)^(r+p) B(r,0,p). For r + k + 1 = 2p, the floor exponent at k differs modulo 2 from the exponent at k+1 by r+p. At k=2p−1 the even-p exponent is p, and the odd-p exponent is p−1, both even. `epsilon_end` and `epsilon_step` verify these parity reductions with natural-number arithmetic. `B_predict` inducts on r, decreasing k as the cut advances.
4. Lines 408–555 adapt the centered-sum and monomial evaluation from the sibling bridge. A negative total of a block gives zero by `Nat.descFactorial_eq_zero_iff_lt`, including the case where the would-be input degree is negative and truncated to zero. When the tail of a block has nonnegative sum t and the next centered letter is x ≥ −p, the degree before differentiation is p+x+t. The output has exponent x+t or is zero. In the split proof write the left block as x followed by a list of sum t, and the right sum as b. Then x+t+b=−p. If b<0 the right block vanishes. If b>0 then t=−p−x−b<0, killing the left block. If b=0, `suffix_append` factors all weights. In that case t<0 again kills both sides, and otherwise x=−p and t=0. The remaining powers of X are all 1.
5. Lines 557–620 convert the filtered numerator, identify the auxiliary k=0 pin with the full sum, and prove `predict_numerator`. The use of k=0 in `B_full` avoids repeating the monomial calculation for the unpinned chain. The integer identity has hypotheses p>0 and k<2p. In `ConjPredictCp` and `EqPredictValue` I specialize to the requested range and divide both sides by W. The expanded statement displays both filters and both floor signs.

## Dead ends and corrections

- Alternation at the critical degree proves proportionality only. It leaves the sign undetermined. Restriction to total sum zero plus reversal resolves this directly for the symbols. For Lean, differentiation of the signed sum avoids a separate multivariate coefficient-extraction development.
- The generic-weight controls in the digest were background only. No generic-weight invariance was assumed. The Leibniz calculation uses the actual derivative and the repeated-input cancellation uses consecutive monomial degrees.
- A temporary Lean declaration probe identified the list, cycle, permutation and polynomial APIs. Missing convenience lemmas for disjoint lists and list restrictions were avoided by decomposing `List.nodup_append` and using `Finset.disjoint_left`. The scratch file was removed.
- The first backwards rewrite of the iteration law needed the actual derivative and order to avoid an indeterminate function. A rewrite of the recursive suffix product initially supplied a value instead of its defining equation. In the k=0 calculation, unfolding the centered list prematurely exposed natural-number subtraction, so I proved `T p 0 σ = 0` first for an opaque list. In the empty case of `passes_iff` I had to unfold the Boolean recursion. I removed an unused simp argument and an unused import. The final file compiles with no warnings.

## Reproduction and result

Run `./verify.sh` in this directory. It writes `check.log` and `lean.log`. Its default project is `../../../../left-to-solve/open-math-agents/.oma/formal-conjectures`. `LEAN_PROJECT` can override that location for a matching installation. The direct compiler invocation from that project is

```sh
lake env lean /Users/duanhe/Desktop/tokenmaxxing/research/math/conjectures/c15_shah_kiselev_predict/Solution.lean
```

The verifier exited 0 on 2026-12-30 with Lean 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. The source scan found no `sorry`, `admit`, `axiom` or `native_decide` token. All eight `#print axioms` outputs, including both end statements, were exactly `[propext, Classical.choice, Quot.sound]`. No warning appeared. The result is **PROVED_LEAN_FULL_CONJECTURE**. The independent symbol argument and a readable proof are in [REPORT.md](REPORT.md).

SHA-256 fingerprints from `shasum -a 256` follow.

| File | SHA-256 |
|---|---|
| `Solution.lean` | `f5e28b723cc2d8aa80271cf8388e537f5b7a284260608a3f960711117a24a1a9` |
| `check.py` | `e08d0f427e2a497d29f48e4b8537916f3bdec975efe3e598e7b16125c405c1c1` |
| `OddEven15Oct26.tex` | `1548e7a51335c9c14cd6d687bca148cd1a4e4c2c4b6f3f1b21f64a5c8f5f838e` |
| `DIGEST.md` | `05caf18ba9239a39b2f077f3dc45c786fd7a2b955ea1f0a078adae036fe65370` |
| `../c13_shah_kiselev/Solution.lean` | `31c2d9055bcbd6b6cd606e6a0629681b661716ef8ee4361e61ecf07a09b9fef4` |
| `../c13_shah_kiselev/source/main.tex` | `176d130d51f850008074b26971d155938dd9cfb2fa03c617fe0ab7bb6c7256dc` |

## Primary operator and publication package · 30 December 2026

**Final verdict for this extension — ENDSTATE_COMPLETE_LEAN.** The independent [original proof](Solution.lean) is unchanged. The new [full file](Solution_Full.lean) incorporates it, with the operator construction adapted from [c13](../c13_shah_kiselev/Solution_Full.lean). I reused the polynomial derivative and matrix arguments, leaving out the unrelated valuation and modular arithmetic. The polynomial abbreviation is `Pol` so that `P p k` continues to denote the rational pinned sum. The full file has seven Mathlib imports and no local import.

### Operator construction

- `composeOp` and `altOp` implement one-line order with the rightmost operator acting first. A term of the determinant expansion at arity \(m\) has the form
  \(\det(\partial^{a_j}w_i)\,\partial^b f\), with strictly increasing nonnegative \(a_j\), \(b\ge p\), and \(\sum_j a_j+b=mp\). Differentiation raises \(b\) or one column order. Laplace expansion inserts order zero on the left. Collision gives zero, so the multiplicities remain nonnegative. At \(m=2p\) the lower bound \(\binom{2p}{2}+p=2p^2\) is sharp. Only the Wronskian term with \(b=p\) can remain. This produces `cNat` from the operator alone.
- To mark an actual occurrence, allow \(s\) extra derivatives and require \(\sum_j a_j=(m-1)p+s\), \(a_1\le s\). For \(s>0\), reduce the first \(a_j>j-1\). Such a column exists by \(m\le 2p\), decreasing it preserves order, and the new first entry is at most \(s-1\). At \(s=0\), delete the initial zero and recurse at \((m-1,p)\). The remaining orders average \(p\). At \(m=1\) every derivative can hit the weight. This proves `critical_occurrence` and hence `cNat_pos`. Testing arbitrary rational multipliers on the powers \(1,\dots,X^{2p-1}\) and \(X^p/p!\) proves uniqueness since the Wronskian there is \(W_p\ne0\).
- I used a shorter connection to the pinned proof than a second monomial expansion. Induction on a list \(L\) gives
  \(\partial^p(\mathrm{composeOp}(L)(X^p/p!))=C_p(L)\), even for the empty list. For nonempty lists omitting this outer differentiation gives precisely the cut at 1. Thus `operator_cut` and `B_full` identify the operator value with the integer numerator. Combining this with `reduced_identity` yields `numerator_integral` and `W_dvd_numerator`. The sole initial bridge error was a rewrite hidden under a lambda in the permutation summand. Applying congruence under multiplication by the sign resolved it.
- `int_multiplier_iff` and `positive_multiplier_unique` characterize the integer among all possible multipliers. `ConjPredictCp_primary_int` substitutes `numerator_integral` into `predict_numerator`. The divisibility theorem uses `dvd_mul_of_dvd_right`. `ConjPredictCp_of_multiplier` handles an arbitrary rational scalar satisfying the operator equation. `ConjPredictCp_operator` bundles the four assertions with the original filtered signed sum displayed.

### Verification and typesetting

The command `./verify.sh >verify.log 2>&1` exited 0. The verifier runs `python3 -E check.py`, checks both import lists, scans for `sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `partial`, `implemented_by` and `extern`, and checks each file with `lake env lean` from the specified prebuilt Mathlib project. The [original log](lean.log) records exit 0 and 8 reports. The [full log](lean_full.log) records exit 0 and 26 reports. No warnings occurred. Each report is exactly `[propext, Classical.choice, Quot.sound]`. In particular,

```text
'ShahKiselev.ConjPredictCp_primary_int' depends on axioms: [propext, Classical.choice, Quot.sound]
'ShahKiselev.W_dvd_pinned_numerator' depends on axioms: [propext, Classical.choice, Quot.sound]
'ShahKiselev.ConjPredictCp_of_multiplier' depends on axioms: [propext, Classical.choice, Quot.sound]
'ShahKiselev.ConjPredictCp_operator' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The [paper](paper/proof_conj_predict_cp.tex) uses the AMS article class. The initial build produced a line 8.52 pt too wide near the cut definition. I rewrote that paragraph, displayed the pin calculation and expanded the positivity argument. The final `tectonic --keep-logs proof_conj_predict_cp.tex` run in `paper/` with the bundled Tectonic 0.17.0 exited 0 without warnings. The bundle directory was `$HOME/.cache/codex-runtimes/codex-primary-runtime/dependencies/bin/override`. I checked the [TeX log](paper/proof_conj_predict_cp.log) for reference and layout errors and used Poppler `pdfinfo`, `pdftotext -layout` and `pdftoppm -scale-to 1160 -png` to confirm four A4 pages with intact displays, page numbers and references. Temporary inspection renders were removed. The PDF contains no author name. The Vandermonde argument is a separate paper proof. Neither Lean file assumes the symbol identity.

SHA-256 fingerprints of this delivery follow. A fresh PDF build can have a different timestamp.

| File | SHA-256 |
|---|---|
| `Solution.lean` | `f5e28b723cc2d8aa80271cf8388e537f5b7a284260608a3f960711117a24a1a9` |
| `Solution_Full.lean` | `07852f6dead0460511c067809f7098823bc40fcca745da1ecfb6fab8a667555b` |
| `../c13_shah_kiselev/Solution_Full.lean` | `4b1245f6cede685fe85c4580d476bae884555df880ea45797f35cc0e927a330b` |
| `verify.sh` | `a1087815e88bce458c3729470a7889aa1f008479b4b1652b6f680b2187682c0b` |
| `paper/proof_conj_predict_cp.tex` | `f5eb305ba0efcd4ccdeb97b0af5a1915df3dd7889afc8b91a8eca8dfd2f5b308` |
| `paper/proof_conj_predict_cp.pdf` | `b33455a42343adc20d0134d9fff9767f57f63e0acbbbfe504cd215ff1dc9f9c3` |
