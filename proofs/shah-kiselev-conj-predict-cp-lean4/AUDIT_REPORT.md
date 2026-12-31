# Adversarial Referee & Lean 4 Audit Report: Shah–Kiselev `ConjPredictCp` (`arXiv:2610.35779v1`)

- **Target:** `/Users/duanhe/Desktop/tokenmaxxing/research/math/conjectures/c15_shah_kiselev_predict/Solution.lean`
- **Primary Source:** `/Users/duanhe/Desktop/tokenmaxxing/research/math/ref/papers/2610.35779/OddEven15Oct26.tex` (arXiv:2610.35779v1, 2026-10-26)
- **Audit Date:** 2026-12-30
- **Verdict:** **`VERIFIED_AIRTIGHT`**

---

## 1. Primary Source Faithfulness (`OddEven15Oct26.tex` vs `Solution.lean`)

Every definition, index bound, sign convention, and quantifier was checked verbatim against `OddEven15Oct26.tex` (lines 46–52, 420–650, 1400–1484, 1695–1775) and independently cross-verified by exhaustive Python enumeration for $p \in \{1, 2, 3, 4\}$ and full regex verification of `TabSignsP14` ($2 \le p \le 14$, $1 \le k \le 2p-1$).

| Object | Primary Source (`OddEven15Oct26.tex`) | `Solution.lean` (`namespace ShahKiselev`) | Match? |
|---|---|---|---|
| Ambient group & sign | $\sigma \in \mathbb{S}_{2p}$ with $\sigma(1)=1$, sign $(-)^\sigma = (-1)^{\#\text{inversions}}$ (`FootPermutPhoto`, l. 424; `RemParityVsShift`, l. 556) | `Perm (Fin (2*p))`, Mathlib `Perm.sign σ` (inversions parity); `mem_Phi_iff` enforces $0 \le T_{2p-1} = -\sigma(0)$, forcing $\sigma(0)=0$ | **EXACT** |
| Centered increments & height $T_k$ | $T_k := \sum_{i=N-k+1}^{N}(\sigma(i)-1-p)$, $N=2p$, $1 \le k \le N-1$ (`eq:filter`, l. 580) | `T p k σ := ((increments p σ).drop ((increments p σ).length - k)).sum` (0-based tail of length $2p-1$, last $k$ entries) | **EXACT** |
| Set $\Phi_p$ | $\sigma \in \mathbb{S}_{2p}$ with $\sigma(1)=1$ and $T_k \ge 0$ for all $1 \le k \le 2p-1$ (`EqDefPhiP`, l. 466) | `Phi p` filtered by `passes (increments p σ)`; proved iff `∀ j, 1 ≤ j → j ≤ 2*p-1 → 0 ≤ T p j σ` (`mem_Phi_iff`) | **EXACT** |
| Falling factorials $E_k^{\underline{p}}$ | $E_k = T_k + p$, $E_k^{\underline{p}} = E_k!/(E_k-p)!$ (l. 636, 1405; `claim:closedform` in `2611.39941`) | `falling p s := ((p : ℤ)+s).toNat.descFactorial p`; `invalid_zero` zeroes out any path with $T_k < 0$ ($p > 0$) | **EXACT** |
| Wronskian $W_p$ | $W = \prod_{k=0}^{2p-1} k!$ (l. 441) | `W p := ∏ i ∈ Finset.range (2*p), i.factorial` ($W_p \ne 0$ proved directly) | **EXACT** |
| Normalization $\mathbf{c}(p)$ | `c(σ,p)` divided by $W_p$ (see Table `tab:phi3`: $123456 \mapsto 9000 = 311040000/34560$, $\mathbf{c}(3)=90$; prose l. 1405 omits `/ W_p`, minor source typo) | Both unnormalized `predict_numerator` (over $\mathbb{Z}$) and normalized `ConjPredictCp` / `EqPredictValue` (divided by `W p` over $\mathbb{Q}$) | **EXACT** (and cleaner than prose l. 1405) |
| Sign ornament $\varepsilon(p,k)$ | `TabSignsP14` (l. 1458–1470): period 4 in $k$, period 2 in $p$ | `epsilon p k := if p % 2 = 0 then (-1)^((k+1)/2) else (-1)^(k/2)` | **EXACT** — all 13 rows ($p=2\dots 14$, all $1 \le k \le 2p-1$) match verbatim |
| Quantifiers ($p, k$) | **All integers $p \ge 2$** (no primality restriction!) and **all $1 \le k \le 2p-1$** (`ConjPredictCp`, l. 1476–1480; `EqPredictValue` prints $1 \le k \le 2p-2$) | `ConjPredictCp (p k : ℕ) (hp : 2 ≤ p) (_hk₁ : 1 ≤ k) (hk₂ : k ≤ 2*p-1)`; `predict_numerator` holds even for `p ≥ 1`, `0 ≤ k < 2*p` | **EXACT** (full conjecture, no hidden `p` prime hypothesis) |

---

## 2. Adversarial Formal Proof & Kernel Audit

### 2.1 Forbidden-Token & Metaprogramming Scan
- `grep` over `Solution.lean` (629 lines) confirmed **ZERO** occurrences of:
  `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`, `extern`, `opaque`, `implemented_by`, `set_option`, `macro`, `elab`, `syntax`, `attribute`, `instance`, `local`.
- Imports strictly limited to standard Mathlib: `Mathlib.GroupTheory.Perm.Fin`, `Mathlib.Data.List.FinRange`, `Mathlib.Algebra.Polynomial.Derivative`, `Mathlib.Tactic.Ring`.

### 2.2 Re-Execution of `./verify.sh`
- Command: `cd /Users/duanhe/Desktop/tokenmaxxing/research/math/conjectures/c15_shah_kiselev_predict/ && ./verify.sh`
- Exit status: **`0`**, zero errors, zero warnings.
- Lean version: `Lean (version 4.33.1, arm64-apple-darwin24.6.0, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)`.
- Verified `#print axioms` output — all 8 declarations strictly `[propext, Classical.choice, Quot.sound]`:
  - `ShahKiselev.mem_Phi_iff`
  - `ShahKiselev.claim_5_4`
  - `ShahKiselev.B_constant`
  - `ShahKiselev.B_predict`
  - `ShahKiselev.B_pin`
  - `ShahKiselev.predict_numerator`
  - `ShahKiselev.ConjPredictCp`
  - `ShahKiselev.EqPredictValue`

### 2.3 Mathematical Core Integrity (Adversarial Stress Test)
Attempted to break every single step of the proof:
1. **`lower_alt` (l. 180–199):** For `i.val = 0`, multiplier is `0`. For `i.val > 0`, `j := ⟨i.val - 1, _⟩ ≠ i` satisfies `lower i i = X^(i.val-1) = lower i j`. Swapping `i, j` fixes `lower i` and flips `Perm.sign`; since `Pol = Polynomial ℚ` has `2 ≠ 0`, `polyAlt F (lower i) = 0`. Airtight.
2. **`polyAlt_comp` (l. 147–158):** Uses left-translation bijection `Equiv.mulLeft τ`; `sign(τ) ∈ {±1}` cancels cleanly. No sign-inversion bug.
3. **`chain_diff` → `split_diff_list` → `split_diff_perm` → `B_constant` (l. 201–268):** Leibniz rule on `l.Nodup`, disjoint union of `l.take r` and `l.drop r`, Fubini sum swap, apply `lower_alt`. Holds unconditionally for all `n, p, r, u, v : ℕ`. Airtight.
4. **`move_one` / `move_many` (l. 270–295):** Requires `0 < r < n` so both blocks are nonempty (`chain_succ`). Gives `B n p r d v = (-1)^d * B n p r 0 (v+d)`. Airtight.
5. **`cycle_take` / `cycle_drop` / `split_rotate` / `cycle_B` / `step_B` (l. 299–357):** `i.cycleRange` sends `j < r ↦ j+1`, `r ↦ 0`, `j > r ↦ j`, with sign `(-1)^r` (`Fin.sign_cycleRange`). Correctly rotates slot `0` across the `r` slots of block 1 to become the head of block 2, matching `chain p 0 (w 0 :: tail) = w 0 * chain p p tail`. Works cleanly through `r = 2p - 1` (`r + 1 = 2p`, empty right block `chain p p [] = 1`). Gives `B (2p) p (r+1) 0 p = (-1)^(r+p) * B (2p) p r 0 p`. Airtight.
6. **`epsilon_end` / `epsilon_step` / `B_predict` (l. 359–386):** Induction on `r` with invariant `r + k = 2*p`:
   - Base `r = 1, k = 2p - 1`: `epsilon p (2p-1) = 1` (even `p`: exponent `p` even; odd `p`: exponent `p-1` even).
   - Step `r → r+1` (`k+1 → k`): `(-1)^(r+p) * epsilon p (k+1) = epsilon p k`. Verified both algebraically and for all $p \in [2,14]$ in Python.
   - No off-by-one error at either endpoint (`k = 2p - 1` or `k = 0`).
7. **`chain_monomials` / `split_monomials` / `split_summand` (l. 446–549):**
   - For `x ≥ -p` and `x + t.sum + b.sum = -p`:
     - `b.sum = 0` and `t.sum ≥ 0` forces `x = -p` and `t.sum = 0`, so all leftover powers of `X` are `X^0 = 1`, and `suffix_append` factors the suffix product cleanly.
     - `b.sum = 0` and `t.sum < 0` zeroes both sides (`suffix_negative`).
     - `b.sum < 0` zeroes the right block; `b.sum > 0` forces `t.sum < 0`, zeroing the left block.
   - Negative-height truncation in `toNat` is harmless because `p > 0` forces `descFactorial p = 0`. Airtight.
8. **`B_pin` / `pinned_zero` / `B_full` / `predict_numerator` (l. 553–601):**
   - Completely **non-circular**: `B_full` equates `B (2*p) p 1 0 p` to `B (2*p) p (2*p) 0 p = pinnedNumerator p 0 = numerator p` using `B_predict` and `B_pin` without assuming `c p ≠ 0` or dividing by `numerator p`.
   - `ConjPredictCp` and `EqPredictValue` divide only by `W p ≠ 0`. Airtight.

### 2.4 Independent Python Cross-Check
Verified directly from the 1-based paper definition (`σ ∈ S_{2p}`, `σ(1) = 1`, `T_k = ∑_{i=N-k+1}^N (σ(i)-1-p)`) vs `Solution.lean`'s 0-based full-`S_{2p}` definition:
- `p=1`: `c=1, W=1`, all 1 pinned sum exact.
- `p=2`: `c=2, W=12`, all 3 pinned sums exact (`[-2, -2, +2]`).
- `p=3`: `c=90, W=34560`, all 5 pinned sums exact (`[+90, -90, -90, +90, +90]`).
- `p=4`: `c=586656, W=125411328000`, all 7 pinned sums exact (`[-c, -c, +c, +c, -c, -c, +c]`).
- `TabSignsP14`: all 13 rows (`p = 2..14`, `k = 1..2p-1`) matched `epsilon(p, k)` with 0 mismatches.

---

## 3. Five-Platform Priority & Rules 1–3 Verification (2026-12-30)

| Platform / Check | Query Performed | Result |
|---|---|---|
| **Web / arXiv API** | `search_web` + `export.arxiv.org/api/query` for `2610.35779`, `au:Kiselev AND au:Shah`, `ConjPredictCp`, `EqPredictValue` | `arXiv:2610.35779` still at **v1** (2026-10-26). Later joint paper `2611.39941v2` (2026-12-18) treats permutation group algebra / $p$-adic valuation (Conj. 8.6), **not** `ConjPredictCp`. OEIS `A392714` (updated 2026-12-05) has no proof/mention of `ConjPredictCp`. **0 prior art.** |
| **`lefttosolve2/open-math-agents`** | `gh api search/issues` + `search/code` for `2610.35779`, `ConjPredictCp`, `EqPredictValue`, `TabSignsP14`, `Kiselev`, `A392714`, `2610.08636`, `2611.39941`, `2605.11137`, `Shah`, `Wronskian` | **0 hits** for `2610.35779`, `ConjPredictCp`, `EqPredictValue`, `Kiselev`, `A392714`. Only related item is closed/unmerged PR `#95997` for the earlier paper `arxiv-2610.08636`. **0 prior art.** |
| **`the-omega-institute/trureturing`** | `gh api search/issues` + `search/code` for `2610.35779`, `ConjPredictCp`, `EqPredictValue`, `TabSignsP14`, `Shah–Kiselev`, `A392714`, `2610.08636`, `2611.39941`, `2605.11137` | **0 hits** for `2610.35779`, `ConjPredictCp`, `EqPredictValue`, `TabSignsP14`. Existing issues (`#14723`/`#14744` for `2610.08636` Conj. 3.1; `#37804`/`#37836` for `2611.39941` Conj. 8.6; `#22115`/`#22169` for `2605.27305`) concern distinct conjectures. **0 prior art.** |
| **`research.luminaryoddities.org`** | Full fetch of `/papers` A–Z index (~340 KB) + `/list/math/{enumerative-algebraic-combinatorics,mathematical-physics,number-theory}` + `search_web` | **0 hits** for `2610.35779`, `2610.08636`, `2611.39941`, `2605.11137`, `kiselev`, `shah`, `wronskian`, `late-growing`, `a392714`, `conjpredict`, `eqpredict`. **0 prior art.** |
| **`hexagonmath.org`** | Sitemaps `2610-0.xml` (87 KB valid XML), `2611-0.xml`, `2612-{0,1,2}.xml` + direct HTTP check of `/2610.35779` & `/2610.35779v1` + `search_web` | **0 sitemap hits**; both `/2610.35779` and `/2610.35779v1` return **HTTP 404**. **0 prior art.** |

- **Rule 1 (Genuinely Open, No Prior Art):** **PASS** (0 prior proofs/PRs/posts across all 5 platforms as of 2026-12-30).
- **Rule 2 (Clean, Self-Contained, Lean 4 Kernel-Verified):** **PASS** (standalone `Solution.lean`, Lean 4.33.1 exit 0, zero warnings, standard axioms only, full documentation & reproducible `verify.sh`).
- **Rule 3 (Full Universal Standalone Conjecture):** **PASS** (proved for ALL integers $p \ge 2$ — NOT restricted to primes — and ALL $1 \le k \le 2p-1$; integer form even covers $p \ge 1$, $0 \le k < 2p$).

---

## 4. Final Referee Verdict

**`VERIFIED_AIRTIGHT`** — No bugs, sign errors, off-by-one indexing mismatches, circularities, forbidden proof shortcuts, or prior-art collisions were found.
