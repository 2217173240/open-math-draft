# End-State Referee Audit — Anshelevich–Huang GOE Eulerian Integrality (`c25_anshelevich_goe`)

**Audit Date:** 2026-12-30  
**Auditor Role:** Adversarial Zero-Trust Mathematical & Formal Verification Referee  
**Primary Source:** `arXiv:2612.40890v1` (`Jack_Extreme_Characters.tex`), Michael Anshelevich & Yi-Chieh Huang (Texas A&M University), *Gaussian Ensembles, Jack Extreme Characters, and Jack Positivity*, published 2026-12-18.  
**Target Directory:** `/Users/duanhe/Desktop/tokenmaxxing/research/math/conjectures/c25_anshelevich_goe/`

---

## Pillar 1 — Verbatim Statement & Definition Fidelity

Read [Jack_Extreme_Characters.tex](file:///Users/duanhe/Desktop/tokenmaxxing/research/math/ref/papers/2612.40890/Jack_Extreme_Characters.tex) around the relevant definitions/propositions/open problems and read [Solution_Full.lean](file:///Users/duanhe/Desktop/tokenmaxxing/research/math/conjectures/c25_anshelevich_goe/Solution_Full.lean) in full (lines 1–606).

| Object / Statement | `Jack_Extreme_Characters.tex` (verbatim) | `Solution_Full.lean` | Verdict |
|---|---|---|---|
| Permutation length $l(\sigma)$ | Line 196: $l(\sigma)=n-\#\,\mathrm{cycle}(\sigma)$ (including fixed points; verified by Remark at line 683: $l(e)=0$). | `permLength σ := σ.cycleType.sum - σ.cycleType.card`. Fixed points contribute equally to $n$ and $\#\,\mathrm{cycle}(\sigma)$ and cancel; every nontrivial cycle has length $\ge 2$, so no `ℕ` underflow. | **EXACT MATCH** |
| Normalized character | Line 200: "A normalized character satisfies $\chi(e)=1$." | `∀ j < n, τ j 1 = 1` in `JackExtreme`. | **EXACT MATCH** |
| Jack extreme character expansion ($\alpha=2$) | Definition `\ref{jec}` (lines 714–716): $q^{l(\sigma)}=\sum_{j=0}^{n-1}p_j^{(n)}[2]\bigl(\prod_{k=1}^{n-j-1}(1+2kq)\bigr)\bigl(\prod_{l=1}^{j}(1-lq)\bigr)\tau_j^{(n)}[2](\sigma)$. | `complexBasis n j q := (∏ i ∈ range (n - 1 - j), (1 + 2 * (i + 1) * q)) * (∏ i ∈ range j, (1 - (i + 1) * q))`; `JackExtreme` quantifies over all `q : ℂ` and `σ : Equiv.Perm (Fin n)`. | **EXACT MATCH** (strictly stronger: proves integrality for *any* complex solution $(u,\tau)$, hence *a fortiori* for the paper's Jack-positive extreme characters) |
| Recurrence for $p_j^{(n)}[2]$ | Corollary (lines 765–766): $p_0^{(1)}[\alpha]=1$, $p_j^{(n)}[\alpha]=\frac{\alpha(n-j)}{j+\alpha(n-j)}p_{j-1}^{(n-1)}[\alpha]+\frac{j+1}{j+1+\alpha(n-j-1)}p_j^{(n-1)}[\alpha]$ for $n\ge2$, $0\le j\le n-1$, with $p_{-1}^{(n)}=p_n^{(n)}=0$. At $\alpha=2$: $\frac{2(n-j)}{2n-j}p_{j-1}^{(n-1)}+\frac{j+1}{2n-1-j}p_j^{(n-1)}$. | `def p : ℕ → ℕ → ℚ` (lines 20–29): `p 0 _ = 0`, `p 1 j = if j = 0 then 1 else 0`, and for `n+2`: conditional `if j = 0 then 0 else 2*(n+2-j)/(2*(n+2)-j) * p (n+1) (j-1)` plus `(j+1)/(2*(n+2)-1-j) * p (n+1) j` when `j < n+2`, else `0`. | **EXACT MATCH** |
| Definition of $a_j^{(n)}[2]$ | Line 790: $a_j^{(n)}[2]=(2n-1)!!\,2^{n-1-j}p_j^{(n)}[2]$. (Note: the printed table header at line 801 labels columns `1..10`, i.e. 1-indexed $j+1$.) | `def a (n j : ℕ) : ℚ := ((2 * n - 1)‼ : ℚ) * 2 ^ (n - 1 - j) * p n j`. | **EXACT MATCH** |
| Conjecture / Open Problem 1 | Line 793: "$a_j^{(n)}[2]\in\mathbb{N}$"; Line 1455: "1. Prove that $a_j^{(n)}\in\mathbb{N}$ and give a combinatorial interpretation." | `GOE.goe_integrality (n j : ℕ) (hn : 1 ≤ n) (hj : j < n) : ∃ k : ℕ, 0 < k ∧ a n j = (k : ℚ)` and `GOE.JackExtreme.goe_integrality : ∃ k : ℕ, 0 < k ∧ ((2 * n - 1)‼ : ℂ) * 2 ^ (n - 1 - j) * u j = k`. | **EXACT MATCH** |

### Soundness, Non-Circularity & Forbidden-Token Audit of `Solution_Full.lean`

- **Forbidden tokens:** `grep` for `\b(sorry|admit|axiom|unsafe|implemented_by|extern|native_decide|partial|opaque|sorryAx)\b` returned **zero hits** (`NO_FORBIDDEN_TOKENS`).
- **Sole import:** `import Mathlib`.
- **Axioms** (from [verification/lean.txt](file:///Users/duanhe/Desktop/tokenmaxxing/research/math/conjectures/c25_anshelevich_goe/verification/lean.txt), Lean 4.33.1; parent coordinator independently running `lake env lean`): all 10 printed theorems (`jack_row`, `triangular`, `jack_integrality`, `goe_integrality`, `colored_integrality`, `insertion_step`, `jack_row_unique`, `jack_extreme_exists`, `JackExtreme.probabilities`, `JackExtreme.goe_integrality`) depend **solely** on `[propext, Classical.choice, Quot.sound]`.
- **Line-by-line proof inspection:**
  - `halfSuper n m = (2n-1)!! * 2^(n-1) * (2m)! / (m! * (n+m)!)` equals $\frac{(2n)!(2m)!}{2\,n!\,m!\,(n+m)!}$ for all $n\ge1, m\ge0$.
  - `halfSuper_zero` proves `halfSuper (n+1) 0 = (2n+1).choose (n+1) ∈ ℤ`.
  - `halfSuper_step` proves `halfSuper n (m+1) = 4 * halfSuper n m - halfSuper (n+1) m` for $n\ge1$, and `halfSuper_int` inducts on `m` (generalizing `n`) to prove integrality in the subring `integers = (Int.castRingHom ℚ).range`.
  - `special_basis`, `factorial_identity`, `special_term` handle both $n-1-j \le s$ and $n-1-j > s$ (both sides vanish) without division by zero or `ℕ` underflow.
  - `triangular` substitutes $q = -1/(2(s+1))$ into `IsJackRow` and establishes $\sum_{j=0}^{n-1} a_j^{(n)} \binom{2m+j}{n+m} = m^n H(n,m)$ for all $m = s+1 \ge 1$.
  - `back_substitution` uses strong induction on `s = n - 1 - j` with `m = s + 1`: $K(m,i)=0$ for $m+i<n$ ($i<j$), $K(m,j)=1$, and $K(m,i)\in\mathbb{Z}$ for all $m,i$.
  - `jack_extreme_exists` proves the recurrence row extends to complex normalized characters satisfying `JackExtreme` (and explicitly does *not* overclaim a Lean formalization of Jack positivity of $\tau$).
  - `jack_row_unique` proves uniqueness via triangular evaluation at $q = 1/(j+1)$ ($j=0,\dots,n-1$).
  - `colored_integrality` and `insertion_step` prove the exact arithmetic underlying the unweighted insertion model via the ballot transform $\binom{2m+j}{n+m}-\binom{2m+j}{n+m+1}$.
- **No hidden hypotheses, no circularity, no vacuousness.**

---

## Pillar 2 — Independent Python Brute-Force Cross-Check (`fractions.Fraction`)

Executed an independent Python 3 script using exact `fractions.Fraction` arithmetic (no reuse of project scripts) across $n = 1, \dots, 40$.

- **Exact match with Anshelevich–Huang printed table ($n=1..10$):**
  - $n=1$: `[1]`
  - $n=2$: `[2, 2]`
  - $n=3$: `[4, 18, 5]`
  - $n=4$: `[8, 108, 126, 14]` *(Note: the prompt's audit query wrote `144`; the actual paper table at line 808 and the recurrence both give `126`.)*
  - $n=5$: `[16, 550, 1701, 816, 42]`
  - $n=6$: `[32, 2580, 17314, 21450, 5148, 132]`
  - $n=7$: `[64, 11564, 150722, 386776, 241670, 32318, 429]`
  - $n=8$: `[128, 50456, 1192140, 5606860, 7163260, 2559024, 203918, 1430]`
  - $n=9$: `[256, 216486, 8857085, 70679744, 161756700, 118442128, 26163748, 1299480, 4862]`
  - $n=10$: `[512, 918660, 63050778, 810044898, 3056104552, 3977832856, 1821293640, 262356104, 8381204, 16796]`
- **All checks PASSED for $n = 1, \dots, 40$:**
  - $a_j^{(n)}[2] \in \mathbb{Z}_{>0}$ for every $1 \le n \le 40$, $0 \le j < n$.
  - Row sums: $\sum_j p_j^{(n)} = 1$, $\sum_j a_j^{(n)} = n^n$, $\sum_j 2^{j+1} a_j^{(n)} = (2n)!/n!$.
  - Closed forms from paper: $a_0^{(n)}=2^{n-1}$, $a_1^{(n)}=n(\binom{2n-1}{n}-2^{n-1})$, $a_{n-2}^{(n)}=\frac{6}{(n+1)(n+2)}\binom{2n}{n}2^n-(n+3)C_n$, $a_{n-1}^{(n)}=C_n$.
  - Basis expansion $\sum_j p_j^{(n)} B_{n,j}(q) = 1$ at 6 distinct rational points $q$.
  - Binomial transform (3) for $m = 1, \dots, n+2$.
  - Colored count integrality $b_j^{(n)} = \frac{2(2n+1)}{2n+1-j} a_j^{(n)} \in \mathbb{Z}_{>0}$, ballot transform (5) for $m=1,\dots,n+2$, and insertion recurrence (4).
  - Explicit alternating inversion formula (6) for every $0 \le r < n$.
  - Integer sum formula for $H(n,m)$ for $n \le 15, m \le 11$.
  - Paper's rational $S_n$ descent formula $\sum_{\sigma\in S_n, \mathrm{des}(\sigma)=j} \prod_{w=2}^n \frac{2(2w-1)}{2w-1-d_w(\sigma)} = a_j^{(n)}$ verified for $n = 1, \dots, 7$.
  - Unweighted decorated-permutation insertion construction simulated directly for $n = 1, \dots, 5$ (exact counts `[len(by_j[j])] == a[n]` and zero collisions/duplicates).

---

## Pillar 3 — Manuscript & PDF Audit

- **Files present:** [proof_goe_integrality.tex](file:///Users/duanhe/Desktop/tokenmaxxing/research/math/conjectures/c25_anshelevich_goe/paper/proof_goe_integrality.tex) (15,515 bytes), [proof_goe_integrality.pdf](file:///Users/duanhe/Desktop/tokenmaxxing/research/math/conjectures/c25_anshelevich_goe/paper/proof_goe_integrality.pdf) (85,595 bytes, PDF 1.5, 6 pages), [proof_goe_integrality.log](file:///Users/duanhe/Desktop/tokenmaxxing/research/math/conjectures/c25_anshelevich_goe/paper/proof_goe_integrality.log) (7,772 bytes).
- **Log inspection:** Scan for `Warning`, `Error`, `Overfull`, `Underfull`, `Missing character`, `Undefined`, `! ` returned **zero hits**. Output: `proof_goe_integrality.xdv (6 pages, 100920 bytes)`.
- **Visual inspection:** Rendered all 6 pages of `proof_goe_integrality.pdf` via `read_file`; layout is crisp, balanced, readable, with no clipped equations, overlapping text, or missing glyphs.
- **Mathematical audit of manuscript beyond Lean:**
  - Sections 1–2 match `Solution_Full.lean` verbatim.
  - Section 3 (unweighted insertion model): descent-preserving/increasing gap counts ($j+1$ and $n-j$) and uniqueness of parent deletion are mathematically correct. *(Editorial observation: the model is an exact unweighted combinatorial interpretation with weight 1 per object, though the color congruence depends on lexicographic rank within the descent class rather than a purely local permutation statistic.)*
  - Section 4 (alternating inversion via $U_b(t(1-t))=\frac{1}{(1-2t)(1-t)^b}$ and integer sum for $H(n,m)$): mathematically correct and independently verified numerically.
  - Sections 5–6 (companion `ghc` conjecture): independently algebraically checked the product rule, Cauchy specialization for $\lambda=(n)$, one-column target $\mu=(1^n)$, diagonal $\lambda=\mu$, Pieri argument for $\lambda=(n-1,1)$, and Vandermonde determinant $D(y)=\prod_{i=1}^{n-1}\prod_{k=1}^{n-i}(i+ky)$; all checks exact. The `verification/ghc.txt` counts (241/726 at $n=6$, 528/1575 at $n=7$, total 44,775/137,938 through $n=12$) match the manuscript.
  - **Scope honesty:** Section 4 explicitly states which results are formalized in Lean vs. separate mathematical arguments, and Section 6 explicitly states that the unrestricted `ghc` conjecture remains open. No overclaiming found.

---

## Pillar 4 — Fresh Live 9-Platform Priority Gate (2026-12-30)

All queries run live on `2026-12-30` (~03:34–03:36 UTC) under the specified proxy settings.

1. **arXiv API (`id_list=2612.40890` & `au:Anshelevich AND all:Jack`) + `search_web`:** Only `2612.40890v1` (published `2026-12-18T20:17:08Z`, authors Michael Anshelevich, Yi-Chieh Huang; no v2 revision, no follow-up paper). Web search shows only the original arXiv paper and aggregators. **CLEAN.**
2. **Live OEIS JSON:**
   - `1,2,2,4,18,5,8,108,126,14` → `NO_RESULTS`
   - `2,18,108,550,2580,11564` → `NO_RESULTS`
   - `2,18,126,816,5148,32318` → `NO_RESULTS`
   - `5,126,1701,17314,150722` → `NO_RESULTS`
   - `18,108,550,2580,11564` → `NO_RESULTS`
   - `4,18,5,8,108,126,14` → `NO_RESULTS`
   - `108,550,2580,11564` → `NO_RESULTS`
   - `1701,17314,150722,1192140` → `NO_RESULTS`
   - `Jack extreme character`, `2612.40890`, `Yi-Chieh Huang` → `NO_RESULTS`
   - `Anshelevich` → 3 unrelated sequences (`A000984`, `A001861`, `A299296`).
   - `GOE Eulerian` → 6 unrelated sequences (`A133736`, `A142240`, `A403638`, `A007318`, `A008277`, `A000255`).
   - **CLEAN.**
3. **Global `gh search repos`:**
   - `2612.40890`, `GOE Eulerian`, `Jack extreme character` → 0 repos.
   - `Anshelevich` → 2 unrelated repos (`sebthedoc/anshelevich-shapley-pos`, `joshmalek/Algorithm-examples`, both Elliot Anshelevich / game theory).
   - **CLEAN.**
4. **Global `gh search code`:**
   - `2612.40890` → 15 results; top 10 inspected (arXiv RSS mirrors, homepage listing, `Matthew-Eucaristo/math-problems` lead tracker, `paperlane`, `arxiv-plug-in-for-mixi2`, one numeric coincidence). Checked `Matthew-Eucaristo/math-problems/docs/leads.json` directly: only lists open leads `M25` (Conjecture 1 / `ghc`) and `L68` (Milne summation), **no solution**.
   - `Jack_Extreme_Characters` → 1 result (`qkwang98/Arxivs`, source mirror of `2612.40890`).
   - `Yi-Chieh Huang` → 17 results; top 10 inspected (mirrors/RSS/unrelated authors).
   - *Rate-limit disclosure:* Subsequent `gh search code` queries (`GOE Eulerian`, `JackExtreme`, `2612.40890 --limit 30`, and scoped `blakestone-x/math` code queries) hit GitHub HTTP 403 secondary code-search rate limit; mitigated by direct API/raw checks of target repos below. **No competing solution found.**
5. **`lefttosolve2/open-math-agents` (PRs `--state all`) & `lefttosolve.com`:**
   - Latest 100 PRs: 0 matches for `2612`, `40890`, `anshelevich`, `huang`, `jack`, `eulerian`, `goe`.
   - Search PRs: PR #257097 (`[batch] Formalize GOE moments and the convex-hull inequality`) inspected — it formalizes **Ledoux's even GOE trace moment recurrence** (`mo-403309`) and Tilli's convex-hull inequality (`mo-321556`), unrelated to Anshelevich–Huang. All other hits unrelated.
   - `lefttosolve.com/api/problems` (`anshelevich`, `2612.40890`, `GOE+Eulerian`, `Jack+extreme`, `Yi-Chieh`, `super+Catalan`): only unrelated problems (e.g. `g-price-of-stability-undirected-constant`). **CLEAN.**
6. **`the-omega-institute/trureturing` (issues & PRs `--state all`):** 0 hits in search/recent 50 issues and 50 PRs. **CLEAN.**
7. **`research.luminaryoddities.org` & `hexagonmath.org`:**
   - `research.luminaryoddities.org/all-research`: 0 results for `anshelevich`, `2612.40890`, `GOE Eulerian`; 1 unrelated result for `Jack extreme` (*Monotone ratios of averages of Schur functions*).
   - `hexagonmath.org`: 0 results for `anshelevich`, `2612.40890`; `/2612.40890` returns 404. **CLEAN.**
8. **`blakestone-x/math`:** Inspected directory listing, all 6 index files (`README.md`, `RESEARCH-CATALOG.md`, `SCOREBOARD.md`, `RESEARCH_LEDGER.md`, `RELEASE-INDEX.md`, `KELVIN-RESEARCH-INDEX.md`), and the READMEs of `eulerian-expansion`, `Binomial-Eulerian-interlacing`, and `Eulerian-matrix-powers` (all concern Mao–Wang's Eulerian matrix square / real-rootedness, unrelated). `Random-Matrices`, `Random-Matrix-Theory`, `Representation-Theory` contain unrelated Dec 2026 papers. **CLEAN.**
9. **`isitsolved/journal` & `isitsolved/lean-receipts`:** 0 issues and 0 PRs in both repos. **CLEAN.**

---

## Overall Verdict

The formal Lean 4 proof (`Solution_Full.lean`) matches Anshelevich–Huang's `arXiv:2612.40890v1` definitions and Open Problem 1 statement verbatim (both the recurrence and the complex normalized Jack extreme character expansion), contains zero forbidden tokens or hidden hypotheses, is independently corroborated by exact rational arithmetic through $n=40$ (and $S_n$ formula through $n=7$, insertion model through $n=5$), has a warning-free 6-page compiled PDF matching the formal scope honestly, and passes the fresh 9-platform priority gate on 2026-12-30 with no prior proof found (modulo documented GitHub code-search secondary rate limit on 3 secondary queries).

ENDSTATE_VERIFIED_AIRTIGHT
