# End-State Referee Audit: `c30_han_A4`

- **Audit date:** 2026-12-30 (UTC ~03:40–03:49)
- **Role:** Adversarial, zero-trust Mathematical, Formal Verification & Priority Referee Auditor
- **Target directory:** `/Users/duanhe/Desktop/tokenmaxxing/research/math/conjectures/c30_han_A4/`
- **Primary conjecture:** Guo-Niu Han, *Nonvanishing of the Hankel determinants of Mahler products*, `arXiv:2612.42464v1` (`mahlerhankel.tex`, lines 14855–14860, `\label{conj:A4}`) and Dec 29, 2026 GitHub revision (`2612.42464_dec29/mahlerhankel.pdf`, p. 273, **Conjecture 2.3**)
- **Statement audited:** For $b = 2$, $G(x) = \prod_{k \ge 0} \rho(x^{2^k}) = \sum_{d \ge 0} g_d x^d$ with $\rho \in \mathbb{Z}[x]$ of arbitrary degree satisfying $\rho(0) = 1$ and $\rho \equiv 1 + 6x + 6x^3 + 3x^4 \pmod 9$, the unshifted Hankel determinant $H_n(G) = \det(g_{i+j})_{0 \le i,j < n}$ satisfies $H_n(G) \ne 0$ and $\nu_3(H_n(G)) = n - 1$ for every $n \ge 1$.

---

## Pillar 1 — Verbatim Statement & Definition Fidelity (`Solution_Full.lean`): **PASS**

Read [Solution_Full.lean](file:///Users/duanhe/Desktop/tokenmaxxing/research/math/conjectures/c30_han_A4/Solution_Full.lean) in full (lines 1–352, 14,989 bytes).

### Alignment with Han's `mahlerhankel.tex` & Dec 29 PDF (p. 273)
- **Conjecture wording verified verbatim:**
  - `mahlerhankel.tex` lines 14855–14860: `If $\rho\equiv1+6x+6x^3+3x^4\pmod9$, then $\nu_3(H_n)=n-1$ for every $n\ge1$.`
  - Dec 29 PDF p. 273 (Conjecture 2.3): identical statement; Part A ($b=2$, $f=G$); remarks that $\rho = 1 - 3x - 3x^3 - 6x^4$ is open in Section 13 of Part A (`A:sec:open`, line 6549) and Theorem A20a (`A:th:A20a`, line 2417) does not apply.
- **Conventions verified:** `mahlerhankel.tex` abstract (line 71), Introduction eq. `intro:eq:G` (lines 93–97), and Part A Setting eq. `A:eq:G` (lines 426–431) all specify $\rho \in \mathbb{Z}[x]$ with $\rho(0) = 1$, $b = 2$, $G(x) = \prod_{k \ge 0} \rho(x^{2^k})$, and $H_n(G) = \det(g_{i+j})_{0 \le i,j \le n-1}$ (unshifted, 0-indexed).
- **Lean theorem signature (`HanA4.han_A4`, lines 337–340):**
  ```lean
  theorem han_A4 (ρ : ℤ[X]) (h₀ : ρ.coeff 0 = 1)
      (hρ : ∀ d, ρ.coeff d ≡ (1 + 6 * X + 6 * X ^ 3 + 3 * X ^ 4 : ℤ[X]).coeff d [ZMOD 9])
      (n : ℕ) (hn : 1 ≤ n) :
      hankel (mahler ρ) n ≠ 0 ∧ padicValInt 3 (hankel (mahler ρ) n) = n - 1
  ```
  - Arbitrary-degree $\rho \in \mathbb{Z}[X]$ (including negative coefficients; `[ZMOD 9]` is `Int.ModEq 9` over all $d \in \mathbb{N}$).
  - Exact $\rho(0) = 1$ hypothesis (required for product convergence; if $\rho(0) = 1 + 9c$ with $c \ne 0$, the constant terms fail to stabilize).
  - Explicitly asserts `hankel (mahler ρ) n ≠ 0`, ruling out Mathlib's junk value `padicValInt 3 0 = 0` at $n = 1$.

### Definition & Proof Audit (Line-by-Line)
- **`mahler` (line 143):** Genuine infinite product `∏' k : ℕ, (expand ℤ (2 ^ k) ρ : PowerSeries ℤ)` in `PowerSeries.WithPiTopology` (coefficientwise convergence). `tail_order` (lines 154–164) proves `(d : ℕ∞) < (1 - expand ℤ (2 ^ k) ρ).order` for all $k \ge d$; `has_product` (lines 167–185) proves `HasProd` to `PowerSeries.mk fun d => (initial ρ d).coeff d`; `coeff_mahler` (lines 187–188) extracts the limit via `HasProd.tprod_eq`. Valid including $d = 0$.
- **`hankel` (line 147):** `(Matrix.of fun i j : Fin n => PowerSeries.coeff (i.val + j.val) G).det` — exact unshifted $n \times n$ integer Hankel determinant.
- **Modulo-9 telescoping (lines 190–257):** `split_rho` rewrites $\rho = 1 - 3(X + X^3 - X^4) + 9\tau$ (exact: $-3+9=6$, $3=3$). `linearize` proves by induction on $N$ that `initial ρ N = 1 - 3 * linearPart N + 9 * R` where `linearPart N = X + X^2 + ∑_{k<N} X^{3·2^k} - X^{2^N} - X^{2^{N+1}}`. `lacunary_coeff` and `coeff_linearPart` verify `(linearPart d).coeff d = -digit d`, where `digit d = -1` iff `marked d` ($d \in \{1, 2\} \cup \{3 \cdot 2^k : k \ge 0\}$), else `0`. `scaled_coeff` extracts $g_d = 3 z_d$ with $z_d \equiv w(d) \pmod 3$ for all $d > 0$.
- **Row extraction & residue reduction (lines 261–297):** `extract_rows` divides row $i \ge 1$ by $3$ (leaving row $0$ untouched), factors out $3^m$, reduces mod $3$ (row $0$ becomes $(1, 0, \dots, 0)$, complementary $m \times m$ minor is `reduced m`), and expands along row $0$ via `Matrix.det_succ_row_zero`.
- **Nonsingularity of `reduced m` (lines 24–140):**
  - `dyadic_interval`: for $m \ge 2$, $\exists a,\, m < 3 \cdot 2^a \le 2m$. Verified by induction.
  - `pivot`: for $m > 0$, produces $p \in (m, 2m]$ with $w(p) = -1$ and $2d \le p + 1$ for every other marked $d \le 2m$ (handles $m=1, p=2$ and adjacent pair $2, 3$ explicitly).
  - `kernel_zero`: strong induction on $m$ with $r = p - m - 1 < m$. Checked every index bound: for $r \le j < m$, $i = p - j - 2$ satisfies $0 \le r \le i < m$ and $i + j + 2 = p$; for $t \ne j$ with $w(i + t + 2) \ne 0$, `gap` implies $2t + p \le 2j + 1$. First kills `middle` ($r \le j < m$ with $2j + 2 \le p$) vacuously, then kills `first` ($j < r$) by IH (since $i < r, r \le t < m \implies i + t + 2 < p \implies 2t + 2 < p$), then kills remaining $j \ge r$ via `reflect`.
  - `reduced_ne`: converts determinant vanishing over the field `ZMod 3` to a nonzero kernel vector via `Matrix.exists_mulVec_eq_zero_iff` and derives contradiction.
- **3-adic valuation (lines 299–310):** `valuation` proves `3^m * u ≠ 0 ∧ padicValInt 3 (3^m * u) = m` whenever `(u : ZMod 3) ≠ 0`.
- **Forbidden-token scan:** Regex scan for `\b(sorry|admit|axiom|native_decide|unsafe|partial|opaque|extern|sorryAx|implemented_by|set_option|unsafeCast|lcProof)\b` returned `[]` (0 hits).
- **Public surface:** Only `mahler`, `hankel`, and `han_A4` are non-private. Only Mathlib imports. Includes `#print axioms han_A4`.
- **Lean compilation:** Per audit protocol, `lake env lean` is run independently by the parent coordinator to avoid Lake lock contention.

---

## Pillar 2 — Independent Python Brute-Force Cross-Check: **PASS**

Ran an independent Python script (separate implementation from `sanity.py`) using exact integer Mahler product expansion and exact Bareiss integer determinant evaluation:
1. Base representative $\rho = 1 + 6x + 6x^3 + 3x^4$ for $n = 1, \dots, 35$: **PASS** ($H_n \ne 0$ and $\nu_3(H_n) = n - 1$).
2. Han's open example $\rho = 1 - 3x - 3x^3 - 6x^4$ for $n = 1, \dots, 35$: **PASS** ($H_n \ne 0$ and $\nu_3(H_n) = n - 1$).
3. 20 random high-degree polynomials $\rho \in 1 + 6x + 6x^3 + 3x^4 + 9x\mathbb{Z}[x]$ with degrees $5 \le \deg(\rho) \le 25$ and negative coefficients in $[-108, 108]$ (seeded `Random(20261230)`), tested up to $n = 28$ (first 10) and $n = 22$ (next 10): **PASS** (100% match, exact integer determinants).
4. Sharpness perturbations modulo $9$ (adding $+3$ or $+6$ to a single coefficient $d \in \{1, 2, 3, 4, 5\}$): 9/10 fail within $n \le 20$ (e.g., $d=1, +3$ fails at $n=2$ with $H_2 = -72, \nu_3 = 2$; $d=2, +3$ fails at $n=2$ with $H_2 = -27, \nu_3 = 3$; $d=3, +3$ fails at $n=3$ with $H_3 = 729, \nu_3 = 6$; $d=4, +6$ fails at $n=3$ with $H_3 = 594, \nu_3 = 3$).
5. Supplementary Proposition 2 ($J$-fraction of $A(x) = 1 + \sum_{k \ge 0} x^{3 \cdot 2^k - 2}$ over $\mathbb{Z}$): verified exact bottom-up continued-fraction power-series equality over $\mathbb{Z}$ through $x^{80}$: **PASS**.

---

## Pillar 3 — Manuscript & PDF Audit: **PASS**

Inspected [proof_han_A4.tex](file:///Users/duanhe/Desktop/tokenmaxxing/research/math/conjectures/c30_han_A4/paper/proof_han_A4.tex), [proof_han_A4.log](file:///Users/duanhe/Desktop/tokenmaxxing/research/math/conjectures/c30_han_A4/paper/proof_han_A4.log), and all 3 rendered pages of [proof_han_A4.pdf](file:///Users/duanhe/Desktop/tokenmaxxing/research/math/conjectures/c30_han_A4/paper/proof_han_A4.pdf) (68,389 bytes, Dec 30 11:20).

- **Log check:** Zero errors, zero warnings, zero overfull/underfull boxes, zero missing characters. (Only grep hit for `warning|error` is the package description line `Package: infwarerr ... Providing info/warning/error messages`.)
- **Visual inspection (pages 1–3):** Clean 3-page A4 layout, crisp typography, all equations numbered and referenced properly, no clipping or overlap.
- **Consistency with Lean:**
  - Page 1 Theorem 1 proves the exact same universal statement as `HanA4.han_A4` via the same telescoping reduction modulo 9 and outer anti-diagonal interval reversal ($D_m = (-1)^{(m-r)(m-r-1)/2} D_r$). Note $(m-r)(m-r-1)/2 \equiv \lfloor (m-r)/2 \rfloor \pmod 2$ matches `sanity.py`.
  - Pages 2–3 Proposition 2 derives the reduced $J$-fraction over $\mathbb{Z}$; verified line-by-line (including $3s < 3s+1$ ensuring $CZ = -Y_0 \mathbf{e}_0$ holds for all $0 \le i \le s$, cofactor signs $(C^{-1})_{0s} = (-1)^s e_s / c_{s+1}$, $-c_s/c_{s+1} = (-1)^{s+1}$, and non-periodicity argument) and checked in Python through $x^{80}$.
- **Minor editorial note (non-blocking):** Theorem 1 cites `arXiv:2612.42464v1` (277 pp.), whereas Han's Dec 29 GitHub draft (283 pp.) contains the identical Conjecture 2.3 on p. 273. Both remain open.

---

## Pillar 4 — Fresh Live 9-Platform Priority Gate (2026-12-30 ~03:40 UTC): **PASS (Clean)**

All queries run live on Dec 30, 2026 with `ALL_PROXY=socks5h://127.0.0.1:7890` (`gh`) and `HTTP_PROXY`/`HTTPS_PROXY=http://127.0.0.1:7890` (`curl`):

| # | Platform | Live Check & Result |
|---|---|---|
| 1 | arXiv API | `2612.42464v1` only (`2026-12-26T01:37:43Z`, 277 pp.). No v2; no citing preprints matching `2612.42464` or `"mahler products" AND hankel`. |
| 2 | Live OEIS JSON | `2612.42464`, `mahlerhankel`, `1-3x-3x^3-6x^4`, `1+6x+6x^3+3x^4`: all `null`. (`6x^3+3x^4` hits unrelated `A189234`; `3*2^k` hits `A029744`.) |
| 3 | Global `gh search repos` | `2612.42464`: 0. `mahlerhankel`: only `GuoniuHan/mahlerhankel` (`2026-12-29T17:04:42Z`). `HanA4`/`han_A4`: only unrelated exam/handout repos. |
| 4 | Global `gh search code` | `2612.42464`: 24 hits (only `blakestone-x/math` other Han conjectures + RSS/feed mirrors). `6x^3+3x^4`: 5 unrelated hits. `conj:A4`: 4 unrelated hits (`2609.36045`, `open-math-swarm`). |
| 5 | `lefttosolve2/open-math-agents` & `lefttosolve.com/api/problems` | Issues/PRs: `2612.42464` = 0, `mahlerhankel` = 0, `GuoniuHan` = 0; 5 `A20a` hits verified unrelated (`mo-108852`, `mo-446574`, `oeis-a324863`, `oeis-a005310`, `Erdos1052`). API: 0 hits for all keywords. |
| 6 | `the-omega-institute/trureturing` | `2612.42464` = 0, `mahlerhankel` = 0, `A20a` = 0, `GuoniuHan` = 0. |
| 7 | `research.luminaryoddities.org` & `hexagonmath.org` | Luminary `/all-research?q=`: `2612.42464` = 0, `guoniu` = 0, `mahler` = 1 unrelated (Phan convolution `LO-2026-0606`), `hankel` = 13 unrelated (`LO-2026-0483` is Sobolewski–Ulas binary digit sums). `hexagonmath.org/sitemap/2612-{0,1,2}.xml`: all clean. |
| 8 | `blakestone-x/math` (latest commits through `2026-12-30T03:39:27Z`) | Inspected all 7 `Number-Theory/Han-*` READMEs (`Conjecture 2.13`, `2.14`, `2.19`, `2.20`, `Remark 4.1`, `SternClass Conjecture 3.7`, `All-Fixed-Prime-Powers` periodic CF automaticity) + latest 40 commits: **none** touch `conj:A4` / Conjecture 2.3 / $b=2$, $p=3$, $\rho \equiv 1+6x+6x^3+3x^4 \pmod 9$. |
| 9 | `isitsolved/journal`, `isitsolved/lean-receipts`, & **`GuoniuHan/*`** | `isitsolved/journal` (latest `2026-12-29T23:37:20Z`) & `isitsolved/lean-receipts` (latest `2026-12-29T18:48:41Z`): full recursive tree checks clean for `2612.42464`/`mahler`/`hankel`/`mod9`/`han-`. **`GuoniuHan/mahlerhankel` (commit `6029029c`, `2026-12-29T17:04:41Z`):** `mahlerhankel.pdf` git blob SHA `d2a3c2f160ee30692f1865a3b6fad5cdef3c76ba` (2,196,682 bytes, byte-identical to local `2612.42464_dec29/mahlerhankel.pdf`) adds only Theorems G5 and M4 — **Conjecture 2.3 remains open, and `1 - 3x - 3x^3 - 6x^4` is still listed in `opencasesb2.txt`**. Checked `GuoniuHan/{m4mod9,m5sternclass,m7prime,m8algo,m9congr,m10hdeg}` `.tex` files: all clean for `conj:A4` / `1+6x+6x^3+3x^4` / `1-3x-3x^3-6x^4` / `A20a`. |

Additional clean checks: **Zenodo** (`2612.42464` = 0, `mahlerhankel` = 0), **MathOverflow** (`mahler hankel` = 0), **HAL** (only Bugeaud–Han–Wen–Yao 2016 IMRN), **OSF** (`title=mahler` = 0).

---

## Final Verdict

All four pillars pass with zero mathematical, formalization, manuscript, or priority defects. Note that `lake env lean` compilation verification is handled independently by the parent coordinator per audit instructions.

ENDSTATE_VERIFIED_AIRTIGHT
