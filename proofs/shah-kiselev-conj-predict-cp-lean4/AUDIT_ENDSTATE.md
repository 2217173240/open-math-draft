# End-State Adversarial Audit: Shah–Kiselev `ConjPredictCp` (`arXiv:2610.35779v1`)

**Verdict:** `ENDSTATE_VERIFIED_AIRTIGHT`  
**Target:** `/Users/duanhe/Desktop/tokenmaxxing/research/math/conjectures/c15_shah_kiselev_predict/`  
**Audited:** 2026-12-30  

---

## 1. Verbatim Definition & Statement Alignment (`Solution_Full.lean` vs `OddEven15Oct26.tex`)

All checked against `/Users/duanhe/Desktop/tokenmaxxing/research/math/ref/papers/2610.35779/OddEven15Oct26.tex`:

| Item | Primary Source (`OddEven15Oct26.tex`) | `Solution_Full.lean` | Match |
|---|---|---|---|
| `composeOp` / `bracket` / `altOp` | Eq. `(EqMain)`: $\sum_{\sigma\in\mathbb{S}_{2p}} (-)^\sigma\, w_{\sigma(1)}\partial_x^p \circ \cdots \circ w_{\sigma(2p)}\partial_x^p$ | `composeOp p (a :: l) f = a * derivative^[p] (composeOp p l f)`; `altOp p = bracket p (2*p)` | EXACT |
| `wronskian` | Eq. `(EqMain)`: $\det(\partial_x^{i-1} w_j)_{1\le i,j\le 2p}$; monomial Wronskian $W_p = \prod_{i=0}^{2p-1} i!$ | `jetMatrix Fin.val w` has $(i,j)$-entry $\partial^j w_i$ (transpose; identical determinant); `wronskian_powers` gives $+\prod_{i=0}^{2p-1} i!$ | EXACT |
| `increments`, `passes`, `Phi`, `T` | Eq. `(EqDefPhiP)`, `(eq:filter)`: $\sigma(1)=1$, $T_k = \sum_{i=2p-k+1}^{2p} (\sigma(i)-1-p) \ge 0$ | 0-based shift `i.val - p = (i.val+1)-(p+1)`; `.tail` drops $\sigma(0)$; sum of tail equals $-\sigma(0)$, so $T_{2p-1}\ge 0$ forces $\sigma(0)=0$ | EXACT |
| `falling`, `suffixProduct`, `numerator`, `c` | Claim 5.4: $M_p(\sigma)=\prod_{j=1}^{2p-1} (p+T_j)^{\underline p}$, $W_p = \prod_{i=0}^{2p-1} i!$ | `((p:ℤ)+s).toNat.descFactorial p` vanishes whenever $s<0$ (for $p>0$), so unfiltered and `Phi p` sums agree (`claim_5_4`, `operator_claim_5_4`) | EXACT |
| `epsilon` vs `TabSignsP14` | Table `TabSignsP14` ($p=2\ldots 14$, $k=1\ldots 2p-1$) and `ConjPredictCp` period $(4,2)$ | `if p % 2 = 0 then (-1)^((k+1)/2) else (-1)^(k/2)` | EXACT (all **195/195** cells verified programmatically) |
| `cNat`, `cInt`, `operator_identity` | Universal positive integer $\mathbf{c}(p)$ in Eq. `(EqMain)` | `cNat p := (multiplier_exists p hp).choose`; `cInt p := (cNat p : ℤ)`; `altOp p w f = (cNat p : Pol) * wronskian w * derivative^[p] f` over $\mathbb{Q}[X]$ | EXACT (scope noted below) |
| `cInt_pos`, `int_multiplier_iff`, `positive_multiplier_unique` | $\mathbf{c}(p) \in \mathbb{Z}_{>0}$ uniquely determined by operator identity | Proves `0 < cInt p`, iff-characterization over $\mathbb{Z}$, `∃! a : ℤ, 0 < a ∧ ...`, and uniqueness over $\mathbb{Q}$ (`multiplier_unique`, `ConjPredictCp_of_multiplier`) | EXACT |
| `ConjPredictCp_primary_int`, `W_dvd_pinned_numerator`, `ConjPredictCp_operator` | Eq. `(EqPredictValue)` & `ConjPredictCp` ($p\ge 2$, $1\le k\le 2p-1$) | `pinnedNumerator p k = epsilon p k * cInt p * (W p : ℤ)`, `(W p : ℤ) ∣ pinnedNumerator p k` (also for $p>0, 0\le k<2p$), and full bundled theorem with explicit `Phi p` filter | EXACT |

**Scope note (non-blocking):** `OddEven15Oct26.tex` writes Eq. `(EqMain)` for smooth functions on $\mathbb{R}$; `Solution_Full.lean` formalizes the algebraic polynomial identity over $\mathbb{Q}[X]$. Both `Solution_Full.lean` and `paper/proof_conj_predict_cp.tex` state the $\mathbb{Q}[X]$ scope explicitly without overclaiming $C^\infty(\mathbb{R})$.

---

## 2. Re-Run of `./verify.sh`, Forbidden Tokens & Axiom Audit

- **Fresh execution of `./verify.sh`:** exit code **`0`** (44s, Lean `4.33.1`, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`).
- **Python exact integer check (`check.py`):** passed for $p=2,3,4$ (`P=[2,-2,-2,2]`, `P=[90,90,-90,-90,90,90]`, `P=[586656,-586656,-586656,586656,586656,-586656,-586656,586656]`), matching `TabSignsP14` and known $\mathbf{c}(p)$ values.
- **Imports:** exclusively `Mathlib.*` (7 imports in `Solution_Full.lean`).
- **Forbidden tokens:** independent grep for `sorry|admit|axiom|native_decide|unsafe|partial|extern|opaque|implemented_by` across both `Solution.lean` and `Solution_Full.lean` returned **0 hits**. *(Minor script observation: `verify.sh` omits `opaque` from its regex; independent grep confirmed clean.)*
- **Warnings / errors:** **0** in `lean.log`, **0** in `lean_full.log`.
- **Axiom lists:** **34/34** (`8` in `Solution.lean` + `26` in `Solution_Full.lean`) verified strictly equal to `[propext, Classical.choice, Quot.sound]`.

---

## 3. Paper Audit (`paper/proof_conj_predict_cp.tex` & `.log`)

- **Build log (`paper/proof_conj_predict_cp.log`):** 4 A4 pages (`24912 bytes` XDV); **0** warnings, **0** errors, **0** overfull/underfull boxes, **0** undefined/rerun notices.
- **Cross-check with `Solution_Full.lean`:** all referenced Lean names (`ConjPredictCp`, `EqPredictValue`, `ConjPredictCp_operator`) exist and match stated theorems.
- **No overclaims:**
  - Scope clearly states $\mathbb{Q}[X]$ for the operator identity and Lean formalization.
  - Explicitly notes *"The symbol proof above is separate from the formalization."*
  - Checked Vandermonde/symbol proof algebra: sign $(-1)^{p(n-k-1)+\binom{n-k}{2}}$ matches eq. `(eq:sign)`, degree $p(n-1)=\binom{n}{2}$, evaluation point $z_i=2i-n-1$ sums to $0$ and is strictly increasing, coefficient of $z_1^0 z_2^1 \cdots z_n^{n-1}$ gives $H_1/W_p=\mathbf{c}(p)$ and $1$ in $\Delta(z)$.
  - Checked `prop:operator` inductive proof: $\binom{n}{2}+p=np$, $(m-1)p+s>\binom{m}{2}$ for $s>0, m\le 2p$, and the $(m-1,p)$ reduction for $s=0, m>1$ are all airtight.
  - `pdfauthor` is blank (clean pre-submission package).

---

## 4. 9-Platform Priority Gate (Final Confirmation)

| Platform / Repo | Result | Notes |
|---|---|---|
| `github.com/blakestone-x/math` | **0 hits** | Checked top-level (493 entries), `Combinatorics/` (187), `Algebra/` (100), full `README.md` (629 KB). `A215561/late-growing-parity-1115/` addresses only the asymptotic ratio limit $A(r,b)$, not pinned $T_k=0$ sums. *(Note: GitHub recursive tree API truncates at 50,737 entries.)* |
| `github.com/isitsolved/journal` | **0 hits** | Full non-truncated tree (12,784 entries, `truncated=False`); no hits for `Shah`, `Kiselev`, `2610.35779`, `ConjPredictCp`, `EqPredictValue`, `A392714`, `late-growing`. |
| `github.com/isitsolved/lean-receipts` | **0 hits** | Full non-truncated tree (26,979 entries, `truncated=False`); no hits for target terms (`wronskian-ne-zero-iff` is unrelated). |
| `github.com/shubhamphal/oeis-a392714` | **0 hits** (different problem) | Proves $p$-adic valuation $v_p(a(p))=p-1$ on OEIS A392714; no pinned-sum / `ConjPredictCp` claim. |
| arXiv | **0 competing proofs** | Only `arXiv:2610.35779v1` itself (and predecessor papers `2605.11137`, `2610.08636`). |
| Zenodo | **0 hits** | No pinned-sum / `ConjPredictCp` record. |
| OEIS (`A392714`, `A147681`) | **0 hits** | No pinned-sum proof cited. |
| MathOverflow / Math.SE | **0 hits** | No thread proving `ConjPredictCp`. |
| Left to Solve / TruReTuring / ProofAtlas / ErdősProblems | **0 hits** | Only unrelated ratio-limit / A215561 records exist. |

---

## 5. Minor Non-Blocking Notes

1. `verify.sh` line 13 does not list `opaque` in its forbidden-token regex; independent audit grep verified 0 occurrences of `opaque` in both `Solution.lean` and `Solution_Full.lean`.
2. `blakestone-x/math` recursive tree API is truncated at 50,737 entries; priority check covered top-level listing, `Combinatorics/`, `Algebra/`, `README.md`, `A215561/late-growing-parity-1115/`, and web search.
3. Operator identity is proved over $\mathbb{Q}[X]$ (explicitly stated in both Lean and TeX).

**Final Verdict:** `ENDSTATE_VERIFIED_AIRTIGHT`
