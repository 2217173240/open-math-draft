# Independent referee report on the affine Bergman commutant

**ENDSTATE_VERIFIED_AIRTIGHT** · 2026-12-30 · [Bouhali, Louhichi and Yousef, Conjecture 3.5](https://arxiv.org/pdf/2612.43333v1#page=7)

I find a proof for **every integer \(m\ge3\) and every \(g\in H^\infty(\mathbb D)\) with \(g(0)\ne0\)**. The symbol is \(\phi(z)=z^m+|z|^2\overline{g(z)}\). Among all essentially bounded right-terminating \(f\), commutation holds exactly when \(f=\alpha\phi+\beta\) almost everywhere for some \(\alpha,\beta\in\mathbb C\). No restriction to polynomial \(g\), finitely many negative modes, biharmonic \(f\), real scalars or selected exponents enters the result.

**Scope of the verdict.** The submitted Lean theorem uses the monomial matrix of the actual projection integrals. This is a faithful formulation of the requested mathematical problem. The submitted file does not construct the Hilbert space of holomorphic \(L^2\) functions, its orthogonal projection as a continuous linear map, or a Cartesian change-of-variables theorem. I give the identifications below and separately kernel-checked the delicate representative, column and abstract operator implications. A description claiming a fully formalized construction of the concrete Bergman Hilbert space would overstate the result. I found no missing mathematical hypothesis. The live priority search found no earlier resolution or target-specific announcement. It cannot certify worldwide originality.

| Pillar | Outcome | Evidence |
|---|---|---|
| Source fidelity and Lean | Pass, with the formal boundary above | [208 dependencies](audit_support/dependencies.tsv), [fresh output](audit_support/lean.txt), [supplementary probes](audit_support/Bridge.lean) |
| Independent arithmetic | Pass, including the entire numerical grid and the last determinant | [Standalone code](audit_support/check.py), [exact interval output](audit_support/check.txt) |
| Manuscript and build | Pass, all six pages visually inspected, both logs clean | [TeX](paper/proof_bouhali_toeplitz.tex), [PDF](paper/proof_bouhali_toeplitz.pdf), [replay and page digests](audit_support/replay.txt) |
| Priority | Pass at the recorded times, with recovered failures and limits documented | [Nine-source analysis](audit_support/priority/README.md), [timestamped ledger](audit_support/priority/requests.jsonl), [web queries](audit_support/priority/web.json) |

## 1. Source and coverage

I read the assignment, the entire [primary TeX](https://arxiv.org/src/2612.43333v1), the current [author PDF](https://arxiv.org/pdf/2612.43333) and the relevant earlier author manuscripts. The [record](https://arxiv.org/abs/2612.43333) and API identify only v1, submitted December 27 at 07:43:49 UTC. The unversioned PDF and v1 were byte-identical, SHA-256 `138ff7f1e2f92f009033da4b6c576ee048951cec82237006100749182055f3aa`. The TeX member of the live v1 archive and the local primary TeX both hashed to `2e0ffb8ba3635f38961946d9a60c4f8c0065b68f5a192bb1c6b40839102cebc5`. I checked the overbars on the rendered page because text extraction can discard them.

The comparison uses the authors' definitions on pages 2–4, primary lines 134–190, 269–274 and 306–313, the radial forcing lemma at 343–491, the reduction at 569–596 and `conj:affine` at 598–606. The four-degree theorem alone leaves \(m-1,m+1,m+2\) unresolved. The submitted argument independently excludes all of them. The authors' nonconstant, nonzero highest-mode convention is for the degree analysis. Their space includes zero and constants.

### Symbols and measures

- [Lean 5711–5742](Solution_Full.lean#L5711) defines complex differentiability and a uniform bound on the open unit ball, with the value at zero required nonzero at use. Any analytic disk function may be extended arbitrarily off the disk. Its derivatives at zero are local. Natural numbers satisfying \(3\le m\) cover exactly the stated integer range.
- [Lean 5757–5822](Solution_Full.lean#L5757) uses \(t=r^2\in(0,1)\), one turn \(\theta\in\mathbb R/\mathbb Z\), and \(z=\sqrt t\,e^{2\pi i\theta}\). Writing \(\vartheta=2\pi\theta\) gives \(dt\,d\theta=r\,dr\,d\vartheta/\pi\). The puncture at zero is null. On the punctured disk this parametrization is one-to-one and onto, with Borel inverse. Thus the pushforward is normalized disk area and the completions give the same null sets. This last change of variables is mathematical.
- `BoundedDisk` requires a.e. strong measurability and an essential norm bound on the **joint pullback**. A Borel, bounded disk representative gives this immediately, including after changing it on an area-null set. Conversely, take a measurable version of the pullback, transport it through the measurable embedding of the open strip, extend and clip on the exceptional set. [Referee.bounded_representative](audit_support/Bridge.lean) proves the equivalence with a globally measurable bounded complex representative up to product-a.e. equality. `Referee.equal_area` proves the equivalence of nested `EqualAE` and product-a.e. equality under the bounded-symbol hypotheses. It replaces both functions by measurable versions before applying the converse Fubini implication. An unrestricted converse for arbitrary nonmeasurable subsets would be invalid.
- `angular` takes character \(-n\) against the slice. The a.e. bound and slice \(L^2\) membership follow from the joint hypothesis. The countable intersection over all \(n\in\mathbb Z\) is explicit in `angular_injective`. The comparison symbol there needs continuous slices, supplied for the affine target only. There is no continuity condition on \(f\). The equivalent global \(L^2\) expansion follows by angular Parseval and integration of the squared slice error, bounded by the slice norm squared. Positive radius makes \(dr\), \(r\,dr\) and squared-radius null sets correspond.
- [Lean 5440–5583](Solution_Full.lean#L5440) has an existential integer upper bound, with no lower bound. Individually bounded mode arrays can be larger than disk symbols. For example, coefficients all equal to 1 for \(n\le0\) cannot be the modes of an \(L^2\) slice. The proof maps actual bounded symbols into that larger class and recovers \(f\) from its modes. It never needs to realize every array as a bounded disk function. Moment uniqueness uses **all** valid physical entries of a diagonal starting at \(a=\max(1,1-n)\). After cancelling \(a+k+n>0\), the weighted difference has every polynomial moment zero. Weierstrass approximation and smooth test functions force a.e. zero, then the positive weight can be removed.
- [Lean 5848–6010](Solution_Full.lean#L5848) justifies the Taylor expansion under each angular integral by absolute summability at radius \(\sqrt t<1\). The modes are \(t^{m/2}\) at \(m\), \(t^{1+j/2}\overline{a_j}\) at \(-j\), and zero otherwise. In particular the conjugation reverses frequency and \(b_0=\overline{g(0)}\ne0\). The target and every affine combination have actual bounded representatives by `target_bounded` and `span_bounded`. At [6135–6157](Solution_Full.lean#L6135) the converse derives termination from a.e. equality, without assuming it on the span side. The set equality is the pullback of equality of \(L^\infty\) classes to representatives, with \(\alpha=0\) allowed.

### From the operator to coefficients and back

Put \(e_x=z^{x-1}\) for \(x\ge1\). Angular integration gives \(\langle e_x,e_y\rangle=\delta_{xy}/y\). For a holomorphic \(h=\sum_{j\ge0}h_j z^j\), circle Parseval followed by Tonelli gives \(\|h\|^2=\sum_j |h_j|^2/(j+1)\). Hence partial sums converge in the Bergman norm and these coordinates separate points. With \(P\) orthogonal projection, the \(y\)-coordinate of \(P(fe_x)\) is
\[
 y\langle fe_x,e_y\rangle
 = y\int f(z) z^{x-1}\overline{z^{y-1}}\,dA
 = y\int_0^1 t^{(x+y)/2-1} f_{y-x}(\sqrt t)\,dt .
\]
[`bergman` and `projection_entries`](Solution_Full.lean#L6054) implement the middle expression and prove the last equality with integrability and Fubini. This is the unnormalized monomial basis, so the factor \(y\) is essential. The inner-product interpretation, completeness calculation and \(\|P M_f\|\le\|f\|_\infty\) use the standard concrete Hilbert-space facts above.

If \(f_n=0\) a.e. for \(n>N\), the input-\(x\) column is supported in \([1,x+N]\cap\mathbb Z\), empty if \(x+N<1\). For \(\phi\) take \(N=m\). The code stores input first, so `product A B` represents \(T_B T_A\). Each first factor gives a polynomial. The next factor acts at its **new** input index. No infinite multiplication ambiguity, common truncation of both factors or default value of a nonsummable `tsum` enters the result. [Lean 4580–4720](Solution_Full.lean#L4580) uses integer bijections and `tsum_eq_sum` with a support proof in each direction. `bergman_iff` itself just rewrites matrix expressions, and alone would not establish operator equivalence for arbitrary matrices.

The [nine independent Lean checks](audit_support/bridge.txt) additionally prove finite column bounds, exact finite sums, termination of the target, and `Referee.operator_iff`. The latter derives equality of bounded compositions from monomial coefficients and the reverse implication for any dense system with separating dual coordinates and the given action entries. Its abstract hypotheses hold here by the preceding calculation. The concrete \(A^2\) construction and verification of that instance remain outside both files. This distinction introduces no extra assumption on \(m,g,f\).

## 2. Proof audit, including the paper

I reviewed the argument across all 6,368 lines of [the assembled proof](Solution_Full.lean). For the repetitive grid I checked its entire branch structure and all literals programmatically, along with its validation proofs. I also followed the manuscript in proof order. Ranges in the next table give paper source lines and the corresponding Lean work, which sometimes uses another argument.

| Paper lines | Lean lines | Checks |
|---|---|---|
| 32–87 | 308–389, 4573–4832, 6054–6129 | At output \(x+q\ge1\) the shift \(-j\) acting first is present only for \(j<x\). Acting second gives \((x+q)/(x+q+j+1)\). The analytic-shift term at \(x+q-m\le0\) is cut. For \(j=1,x=1\) the missing term has zero multiplier. The upper summation bound \(N-q\) follows from \(q+j\le N\), including the empty case. For a constant diagonal the uncut difference is \((j+1)D_{q+j}\). |
| 89–147 | 1–597, 1268–1523 | The half-plane uniqueness argument clears denominators on a far half-plane, divides to bounded growth and uses the divergent Blaschke sum. The adjacent estimate follows from the displayed integral of \(1-r^2\). A decaying tail subtracts the forcing and one common constant remains by adjacent smoothness. The geometric identities apply to convergent forcings. For a general weight the adjacent series should be read as the sum of differences whenever the two separate tails might diverge. The actual uses have the needed cancellation. In Lean a scaled difference is bounded by \(d!\) times the integrable density and tends to zero on the open interval. Multiplication by the index shifts the difference order as required. This proves tail uniqueness before it is used. At \(N-m\ge3\), evaluation at \(-1\) is inside the radial domain, leaving \(0=-N b_0 C_N\) after clearing denominators. |
| 149–189 | 606–757, 1420–1523, 1527–1795 | The lost term contributes \((j-x)_+/((j+1)(x+1))\) in the weighted bracket. Its first difference is \(1/((x+1)(x+2))\) exactly for \(j>x\). No later correction survives since \(j<m\). The stochastic row sums telescope to one and all entries are positive. At \(q=0\) subtract \(W_0\). For \(q>0\), the previous step forces \(b_1 C_q=0\), giving either \(W_0=0\) or \(W_0=W_1\). The strict maximum argument now has a zero anchor and includes the last two-index row. Thus a positive lower degree must be \(m-1\), with \(b_1,\ldots,b_{m-1}=0\). |
| 191–210 | 1195–1266, 1796–2014 | At \(q=-1\) only \(j=0,m\) remain. \(G\) strictly decreases by concavity of \(H\) and the nonincreasing factor \((x-1)/(x(x+1))\) from \(x=2\). The cut correction makes the other column positive at \(m-1\) and negative at \(m\). Both are valid rows even at \(m=3\). Lean subtracts the known potential, divides by \(b_0^2 C_{m-1}\ne0\) and forces opposite signs of one real part. No reality hypothesis is used. |
| 212–232 | 445–596 | For each \(j\ge2\), take \(q=N-j\), \(x_0=\max(1,m-q)<j\). Then \(x_0+q\ge m\), \(2x_0+q-m>0\), \(2x_0+q-1>0\). The top term has already become constant before continuation. The only discrepancy is \(b_j(x_0-j)C_N/(x_0+1)\). The uncut value at zero output is genuinely zero. Strong induction eliminates every higher coefficient, with no Taylor tail assumption. |
| 233–276 | 758–970, 2018–2248, 2591–2990 | The triangle integral proves that \(t^d\int_t^1 f(y)y^{-d-1}dy\) has moment \(\mathcal M f(x)/(x+d+1)\), without requiring the divided input to be integrable at zero. For \(d=m-s>0\), normalizing by successive \(b_0^k C_N\) and taking real parts produces the displayed \(v,Z\). The ratio in \(U\) decreases strictly, \(U\) grows at most logarithmically at zero and tends to zero at one. \(v\) has at most one interior zero. The extra row \(x=d\) is the identity \(0=0\), since both cut entries and \(V(d)\) vanish. This supplies \(m+1\) initial zeros and \(m\) moments. Three interior zeros of \(Z\), together with \(Z(1)=0\), would force two distinct zeros of \(v/t\) by Rolle. This includes \(m=3,s=2,d=1\). |
| 278–317 | 972–1194, 2250–2587 | Normalization fixes one real coefficient to 1. At \(q=0\), \(D_0=0\), \(h(0)=0\), and \(h(x-1)-h(x)=L_0 A_1(x)\). The representation \(h=c+\mathcal M K\) holds also at zero. The \(m-1\) moments have weight \((1-t)/S_m\). Differentiating \(K/t\) cancels the integral terms. Pairing indices bounds the mean by \((m-1)/2\) and the midpoint bounds the variance by \((m-1)^2/4\), proving \(p''>0\). The ratio derivative numerator \(2p'(1+p')+(t-p)p''\) is positive since \(p<t\). Lean instead factors \(p'\) into monotone positive factors. Two moments suffice for \(s=1\), three for \(s=2\). Only \((3,5)\) remains. |
| 319–369 | 4480–4571, 4833–5422 | Subtracting \(C_3\phi\) preserves the fifth diagonal and kills the third. The two \(q=0\) tests fix \(u,v\), \(q=1\) fixes \(c\), and \(q=3,2\) recover \(A_0,A_{-1}\). The constant in \(A_0\) cancels. At \(q=-1\), inputs 2,3,4 give two adjacent tests on the same fourth unknown. The paper uses real invertibility over \(\mathbb C\). Lean takes real parts after normalization and only needs the resulting necessary system. In Lean's signs these last equations imply \(c\det X=\det Z\), while the first three force \(0<c<1\). |
| 365–369 | 5281–5742, 5992–6158 | `matrix_affine` subtracts the \(m\)-entry times \(\phi\), then the **residual** zero-shift entry times the identity. From any remaining nonzero physical entry a greatest shift exists by integer boundedness above. A negative greatest shift is constant up to the zero boundary and thus impossible, and shifts 0 and \(m\) have already been removed. No highest degree is demanded of the zero symbol. Matrix subtraction preserves radiality and upper bounds. The reverse implication and the actual-symbol recovery both hold. |
| 371–453 | 2992–4571, 4833–4993 | I checked the two different certificates and the formal-scope description as detailed below. The formal response sums use `HasSum` with telescoping or monotone bounds. The moment arguments establish integrability before using linearity or Fubini. |

### Error bounds and independent calculation

For the paper, \(S_3=3(1-h)\) with \(h=(1-t)-(1-t)^2/3\). The tail after \(h^3\) is bounded by \(2(1-t)^4\) for \(n=2,4,5\). The displayed beta integral is correct. Since \(-H_5\) decreases, \(0\le J(x)\le |H_2(x)H_5(x)|\le4/(x+1)^2\). First and second differences of \(H_n\) are bounded by integrating \(2t^{y-1}(1-t)^j\) for \(j=1,2\). Product differences give the paper's constants \(8,24,28\), with \(|c|<1\) established before the last estimate. The omitted sum is bounded by \(100\int_{2047}^\infty(3t)^{-3}dt=100/(54\cdot2047^2)\). The script checks nonzero denominators and rounds outwards. Its 2,048 terms reproduce both positive determinants.

Lean separately proves positivity and monotonicity of twelve kernels, comparison of the three far-end trials with their step differences, and the bound on \(V\) by \(P_2P_5\). Truncated subtraction in natural-number interval arithmetic is used only after establishing the needed order. The branch table covers 0 through 247, including the three terminal rows 245–247. The residue after 80 terms is bounded by the first omitted kernel value. Kernel reduction verifies these finite comparisons. The generator has no evidentiary role in the inequalities.

My [independent check](audit_support/check.py) uses neither backward table nor residue truncation. Define \(P_n=-H_n\), \(Q_2(x)=\int_0^1t^x(-\log t)S_2/S_3\,dt\). I used
\[
 J(x)=\tfrac12(P_2(x)^2+Q_2(x)).
\]
Indeed \(P_5=P_2+1/(x+3)\). With \(a=1/(x+1)\), \(b=1/(x+3)\), the step-three differences of \(P_2,Q_2\) are \(a-b,a^2-b^2\). The right side therefore has step \((a-b)P_5\) and tends to zero. This proves the identity also mentioned as exploratory in the work log.

Each nonnegative kernel is a moment of a positive measure, products corresponding to products of variables. For the adjacent residue use \(\sum t^{3k}(1-t)=1/S_3(t)\). I divided the exact polynomial \(1-(-1/27)^L(1-t)^{6L}\) by \(S_3\), checked every coefficient of the identity and bounded the integral error by the original positive moment divided by \(27^L\). The script uses \(L=30\) for primitive integrals and 12 for residues, rational midpoint/error arithmetic and elimination by a pivot. Decimal displays round outwards.

| Quantity | Independent enclosure |
|---|---|
| \(\det T_{12}\) | [0.012719891958048, 0.012719891958049] |
| \(u\) | [0.084492682693467, 0.084492682693468] |
| \(v\) | [−2.086223069540758, −2.086223069540757] |
| \(c\) from the first three tests | [0.934807545523070, 0.934807545523071] |
| \(c\) from the last two tests | [2.673202266335089, 2.673202266335090] |
| \(\det E\) | [0.000022128776258, 0.000022128776259] |

All 992 table enclosures, 24 used residue boxes and both seeds contain the independent intervals. The script also checks 4,926 entries by composing columns for infinite geometric tails with \(m=3,4,7,13\) and upper shifts from negative through \(2m\). Cutting both legs at the original input breaks 1,278 comparisons. Controls distinguish conjugation and normalization, confirm affine commutation, reproduce the source squares for \(m=1,2\) and for higher radial powers, and exhibit the excluded \(g=0\) case. These computations test the formulas. The universal quantifiers come from the proof.

## 3. Build, integrity and presentation

I inspected `verify.sh`, `verify.py` and all executed generators and arithmetic code before the private replay. I ran the executable script at 05:10:32–57 UTC under a shared atomic directory lock, with writes denied to the prebuilt Lake project. I removed only my own lock. I used a trusted Tectonic 0.17.0 from the runtime and omitted the delivered PDF from the replay input. This matters because the supplied checker preserves an existing PDF after checking only its header. The replay regenerated it from TeX. It exited 0 with Lean 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.

| Delivered file | SHA-256 |
|---|---|
| `Solution_Full.lean` | `6079e9d09dd5bc9a84de0187219b678d1a71c023861a5fbbd7aa395fb2b8a936` |
| `paper/proof_bouhali_toeplitz.tex` | `79df7d017fba03515f66a270cc29911fd29354d15840507176ddbdd6180b8b48` |
| `paper/proof_bouhali_toeplitz.pdf` | `c7ff6e8af1d360884ebc96c48eb20d8ce455b0ff8bca74d810542bfb3e799ac7` |

- Reconstruction from the 17 modules and grid regeneration matched. I independently collected public names by namespace and source line, compared the 208 distinct directives, and matched the entire output as a multiset, without discarding unrecognized lines. All 208 report exactly `[propext, Classical.choice, Quot.sound]`. The 144 private theorems are not extra public audit targets. Three identical Lean logs came from delivery, replay and the private module build. All 24 imports are Mathlib. I found no forbidden declaration, bypass, local axiom, native decision, unresolved term, linter suppression or diagnostic. The four options change only recursion or heartbeat budgets. The extra [Bridge checks](audit_support/Bridge.lean) compiled separately with the same three dependencies and no diagnostics.
- I inspected pages 1–6 rendered with Poppler. The theorem, equations, two determinant rows, table, page breaks and references are legible, with no clipping, overlap or missing glyphs. The fresh PDF hash is `9aea77798daa92a2b3357d3d3b569430acaa515bf836a2c60240eeb6447f7079`. The changed compressed object stream differs after decompression only in the creation time, and the trailer has different IDs. All six rendered PNGs and the full layout-preserving text matched byte for byte. The delivered and fresh [engine logs](verification/tex-engine.txt) are identical. Neither those logs nor either [Tectonic transcript](verification/tectonic.txt) has a warning, error, bad box or missing character. A package description containing “warning/error” and the routine rerun after the auxiliary file changed are informational. A Poppler font warning while extracting an earlier *external* author manuscript did not arise on either proof PDF.
- [WORKLOG](WORKLOG.md) and [delivery note](ENDSTATE_DELIVERY.md) describe the actual proof, discarded approaches and verification commands. Historical exploratory decimal estimates are not interval evidence. The paper's final section correctly distinguishes the monomial formulation and the density argument.

## 4. Priority and reproduction

The [full search report](audit_support/priority/README.md) gives results, recovered failures, public links and cutoffs for all nine protocol gates, author manuscripts, Anaxia and 1337isnot1337. The closest published overclaim, [Al-Naimi–Odetallah](https://doi.org/10.47974/JIM-2309), prints an unconjugated analytic factor and does not prove the claimed unrestricted theorem. The authors give counterexamples. The [Anaxia development README](https://github.com/anaxia-research/ten-conjectures-combinatorics/blob/09ef548b00863f9a714d99cd4a54a1349fb84476/Forty_Conjectures/README.md) announced 40 results by the refresh, with proofs deferred. None concerned this target. No author-controlled GitHub PDF collection could be identified, so the latest author documents checked were the live arXiv manuscripts. No mandatory gate is counted clear on the basis of a failed HTTP request.

From the repository root, run the first two checks with ordinary Python 3.9 or newer. The standalone calculation needs no repository files. Its optional argument checks the literal Lean witnesses.

```sh
python3 -B audit_support/check.py
python3 -B audit_support/check.py Solution_Full.lean
python3 -B audit_support/inspect_proof.py
```

The original review used an isolated copy and a prebuilt Mathlib 4.33.1 environment. To repeat both Lean runs in the release package, follow the [environment instructions](README.md#reproduction) and run

```sh
./verify.sh
./audit_support/bridge.sh
```

The hashes in the table describe the original submission. The release always rebuilds the PDF. The [release status](verification/status.txt) records the rebuilt PDF hash. All six pages matched the original render byte for byte. The independent inventory script reads the release log filenames. The original [replay transcript](audit_support/replay.txt) preserves the referee’s checks. The separate probes and numerical tests are audit evidence, with no import back into the submitted proof.
