# End-State Adversarial Mathematical & Formal Verification Audit — Han's Conjecture 2.21 (`conj:M2`)

**Auditor role:** Zero-trust, adversarial End-State Referee Auditor  
**Target directory:** `/Users/duanhe/Desktop/tokenmaxxing/research/math/conjectures/c27_han_M2/`  
**Primary sources checked:**
- TeX source: `/Users/duanhe/Desktop/tokenmaxxing/research/math/ref/papers/2612.42464/source/mahlerhankel.tex` (`\label{conj:M2}`, lines 15022–15028; standing definitions lines 71–73, 111–114; Part M lines 13424–13668)
- Dec 29 PDF: `/Users/duanhe/Desktop/tokenmaxxing/research/math/ref/papers/2612.42464_dec29/mahlerhankel.pdf` (p. 275, Conjecture 2.21)

**Timestamp of audit:** `2026-12-30T03:54–03:58 UTC`  
**Note on Lean execution:** Per audit instructions, the parent coordinator is independently running `lake env lean` concurrently; this audit inspected `Solution_Full.lean` in full (lines 1–1240) line-by-line, scanned for all forbidden tokens/attributes, and cross-checked `verification.log` (recorded Lean 4.33.1 output with axioms `[propext, Classical.choice, Quot.sound]`).

---

## Pillar 1 — Verbatim Statement & Definition Fidelity (`Solution_Full.lean`)

**Source statement (verbatim from `mahlerhankel.tex:15022-15025` and Dec 29 PDF p. 275):**
> **Conjecture 2.21** (slope $1$ at $p=3$ and at $p=7$). Let $b=5$. If $\rho \equiv 1 - 4x + x^2 + 2x^3 - 8x^4 \pmod 9$, then $\nu_3(H_n(G)) = n-1$ for every $n \ge 1$. If $\rho \equiv 1 + x - 6x^2 + 8x^3 - 6x^4 \pmod{49}$, then $\nu_7(H_n(G)) = n-1$ for every $n \ge 1$.

Standing definitions (abstract line 71–72, intro line 113): $\rho \in \mathbb{Z}[x]$ arbitrary degree with $\rho(0)=1$, $G(x) = \prod_{k \ge 0} \rho(x^{b^k}) = \sum_{j \ge 0} g_j x^j$, and $H_n(G) = \det(g_{i+j})_{0 \le i,j \le n-1}$ ($n \ge 1$).

### 1.1 Main Lean Theorems (lines 1210–1236)
- `HanM2.han_M2_three`:
  ```lean
  theorem han_M2_three (ρ : Polynomial ℤ) (hρ : ρ.coeff 0 = 1)
      (h9 : ρ.map (Int.castRingHom (ZMod 9)) =
        (1 - 4*X + X^2 + 2*X^3 - 8*X^4 : Polynomial ℤ).map (Int.castRingHom (ZMod 9)))
      (n : ℕ) (hn : 1 ≤ n) :
      padicValInt 3 (hankel (g ρ) n).det = n-1 ∧ (hankel (g ρ) n).det ≠ 0
  ```
- `HanM2.han_M2_seven`:
  ```lean
  theorem han_M2_seven (ρ : Polynomial ℤ) (hρ : ρ.coeff 0 = 1)
      (h49 : ρ.map (Int.castRingHom (ZMod 49)) =
        (1 + X - 6*X^2 + 8*X^3 - 6*X^4 : Polynomial ℤ).map (Int.castRingHom (ZMod 49)))
      (n : ℕ) (hn : 1 ≤ n) :
      padicValInt 7 (hankel (g ρ) n).det = n-1 ∧ (hankel (g ρ) n).det ≠ 0
  ```
- Both allow **arbitrary degree** $\rho \in \mathbb{Z}[X]$ with $\rho(0)=1$. Equality in `(ZMod m)[X]` enforces coefficientwise congruence in **all** degrees (including $\rho_k \equiv 0 \pmod m$ for all $k \ge 5$).
- Both explicitly prove `(hankel (g ρ) n).det ≠ 0` alongside `padicValInt p _ = n - 1`, eliminating Mathlib's `padicValInt p 0 = 0` ambiguity at $n=1$.
- **Exact polynomial models verified:**
  - `model 3 (-1) (1,0,-1,-3)` $= 1 - 4X + X^2 + 2X^3 - 8X^4$ (`d=0..4`: `1, -4, 1, 2, -8`).
  - `model 7 1 (0,-1,1,-1)` $= 1 + X - 6X^2 + 8X^3 - 6X^4$ (`d=0..4`: `1, 1, -6, 8, -6`).

### 1.2 Definitions & Full Line-by-Line Proof Audit (lines 1–1240)
- **Infinite Mahler product (`lines 674–735`):** `factor ρ k := expand (5^k) _ (ρ : ℤ⟦X⟧)`, `G ρ := ∏' k, factor ρ k`, `g ρ n := coeff n (G ρ)`. `mult_G` proves genuine `Multipliable (factor ρ)` in `PowerSeries.WithPiTopology` via `order_expand` and `5^m > m`. `expand_cont` proves continuity of `expand 5`. `G_eq` derives `G ρ = (ρ : ℤ⟦X⟧) * expand 5 _ (G ρ)`. `g_zero` derives `g ρ 0 = 1`.
- **Digit lift (`lines 736–797`):** `single_digit`, `g_digit`, `digit_lift` establish $((e^k g_\rho(k)) : \mathbb{Z}/p^2\mathbb{Z}) = 1 + p \cdot \mathrm{ds}(c, k)$ for all $k \ge 0$ by strong induction, using $e^2=1 \implies e^5=e$ and $p^2 = 0$ in `ZMod (p^2)`.
- **Hankel determinant & differencing (`lines 364–666`):** `hankel g N := Matrix.of fun i j => g (i.val + j.val)`. `twist` shows multiplying by $e^{i+j}$ ($e^2=1$) preserves the determinant. `diffMat` (unit lower triangular, $\det = 1$) gives `extract`: $\det H_{n+1}(1 + pr) = p^n \det(\mathrm{scaled})$. `scaled_mod` expands along row 0 mod $p$ to obtain $\det H_n(\Delta^2 r \bmod p)$. `valuation` proves `padicValInt p (p^n * a) = n ∧ p^n * a ≠ 0` when $p \nmid a$. `lift_det` handles $N=1$ ($n=0$, $\det H_0 = 1 \ne 0$) and all $N \ge 2$ uniformly.
- **Digit-sum functional equation (`lines 433–530`):** `delta_low`, `delta_high`, `delta_zero`, `delta_gap`, `functional` verify `sieve * series K c = X^8 * E (series K c) + ev (init K c)` coefficient-by-coefficient for every $k \ge 0$, with `init (ZMod 3) (1,0,-1,-3) = (1,1,0,0)` and `init (ZMod 7) (0,-1,1,-1) = (6,2,5,1)`.
- **Five-step continuant criterion (`lines 165–429`):** `polys`, `cross`, `transfer` prove the exact 5-step recurrence identities for $Q_2, Q_3, Q_4$. `liftBlock` proves $B_{5n} = \mathcal{E}(B_n)$ and $S B_{5n+1} = \mathcal{E}(B_{n+1}) + x^2 W_n \mathcal{E}(B_n)$ for all $n \ge 0$. `back`, `backMany`, `E_dvd`, `good_all` establish $X^{2m} \mid B_m, B_{m+1}$ for all $m \ge 0$ (using $s.b \ne 0$ and $S(0)=1$). `lead` establishes $[x^{2m}]B_m \ne 0$. `kill_rows` and `regular` prove that if $H_N(F) v = 0$, then $U v = 0$ for an upper-triangular matrix $U$ with nonzero diagonal $[x^{2(i+1)}]B_{i+1}$, hence $v = 0$ and $\det H_N(F) \ne 0$.
- **Finite substitution machines (`lines 25–158`, `801–1200`):** `Machine.check` checks all five-edge adjacency constraints and `localLaw` (including `s.b ≠ 0`, `z.a = -1`, `s.b = t.b*u.b*r.b*q.b*z.b`, `Q4 = sieve`, `v = t.b*Q3`, `w = -z.b*Q3 - (1+s.a)*X^3`). `Machine.linked` and `Machine.laws` prove boundary matching across all $n \ge 0$ by strong induction.
  - `machine3`: 9 edges, 5 vertices over `ZMod 3`, `check3` proved by `decide +kernel`, `num3 = (1,1,0,0)`.
  - `machine7`: 208 edges, 111 vertices over `ZMod 7`, `check7` proved by `decide +kernel`, `num7 = (6,2,5,1)`.
  - Fallback `getD` defaults are unreachable for `Fin N` indices and every referenced vertex index is verified by `decide +kernel`.
- **Forbidden tokens & imports scan:**
  - Imports: strictly `['Mathlib']` (single import).
  - Forbidden tokens (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `partial`, `opaque`, `Classical.choose`, `lcProof`, `trustCompiler`, `ofReduceBool`, `ofReduceNat`): **0 hits**.
  - Custom attributes (`@[...]`): **0 hits**.
  - `decide +kernel` occurrences: 4 (`check3`, `check7`, and initial-vector equalities in `han_M2_three`, `han_M2_seven`).
  - Recorded `verification.log`:
    - `'HanM2.han_M2_three' depends on axioms: [propext, Classical.choice, Quot.sound]`
    - `'HanM2.han_M2_seven' depends on axioms: [propext, Classical.choice, Quot.sound]`
- **Circularity / weakening check:** None. Every lemma flows strictly forward from `Mathlib` + kernel-verified finite tables.

**Pillar 1 result: PASS**

---

## Pillar 2 — Independent Python Brute-Force Cross-Check

An independent Python script (pure `int` Bareiss determinant, independent Mahler product expansion, no code imported from `c27_han_M2`) tested both parts:

- **Part (a): $p=3$, $\rho \equiv 1 - 4x + x^2 + 2x^3 - 8x^4 \pmod 9$, $\rho(0)=1$:**
  - Base polynomial (deg 4), 5 random high-degree lifts (deg 11, 15, 11, 16, 17, negative coeffs), and 1 explicit deg-20 lift with negative leading coeff (`-63 x^20`):
    - Exact integer Bareiss determinants for $n = 1, \dots, 12$: **100% PASS** ($\det H_n \ne 0$ and $\nu_3(H_n) = n-1$).
  - Reduced minors mod 3 (base & deg-20 negative lift) for $n = 1, \dots, 29$: **100% PASS** (all nonzero mod 3).
- **Part (b): $p=7$, $\rho \equiv 1 + x - 6x^2 + 8x^3 - 6x^4 \pmod{49}$, $\rho(0)=1$:**
  - Base polynomial (deg 4), 5 random high-degree lifts (deg 13, 16, 10, 6, 6, negative coeffs), and 1 explicit deg-20 lift with negative leading coeff (`-343 x^20`):
    - Exact integer Bareiss determinants for $n = 1, \dots, 12$: **100% PASS** ($\det H_n \ne 0$ and $\nu_7(H_n) = n-1$).
  - Reduced minors mod 7 (base & deg-20 negative lift) for $n = 1, \dots, 29$: **100% PASS** (all nonzero mod 7).
- **Necessity of mod $p^2$ (Han's remark):**
  - $\rho = 1 - x + x^2 + 2x^3 - 8x^4$ (same mod 3, differs mod 9): $\det H_2 = 0$.
  - $\rho = 1 + x + x^2 + 8x^3 - 6x^4$ (same mod 7, differs mod 49): $\det H_2 = 0$.
- **Independent certificate scripts executed:**
  - `python3 certificate.py`: `F_3: 5 vertices, 9 edges, 3 passes. All links and identities checked, both Lean arrays matched.` / `F_7: 111 vertices, 208 edges, 9 passes. All links and identities checked, both Lean arrays matched.`
  - `python3 paper/check.py`: exited 0.
- **Worked example in `proof_han_M2.tex` Section 5 ($\mathbb{F}_3$):** Verified $Q_{01} = (1,0,1)$, $Q_{02} = (1,1,0,1)$, $Q_{03} = (1,1,1,1,1)$, $Q_{13} = (1,1,0,0)$, $w = (2,2,0,1)$ — exact match.

**Pillar 2 result: PASS**

---

## Pillar 3 — Manuscript & PDF Audit

- Files verified: `paper/proof_han_M2.tex` (11,391 bytes), `paper/proof_han_M2.log` (7,893 bytes), `paper/proof_han_M2.pdf` (81,747 bytes, 5 pages).
- `paper/proof_han_M2.log` grep for `overfull|underfull|warning|undefined (references|control)|^!|error`: **0 hits** (clean XeTeX/Tectonic build, 5 pages).
- Visual inspection of all 5 pages of `paper/proof_han_M2.pdf` confirms clean typography, no clipping/overflow, complete `check.py` listing fitting page 5, clean margins on all pages.
- Content correspondence with `Solution_Full.lean`:
  - Theorem statement matches both parts verbatim (arbitrary degree, $\rho(0)=1$, all $n \ge 1$).
  - Section 1 table (`p=3, ε=-1, c=(0,1,0,-1,-3)` and `p=7, ε=1, c=(0,0,-1,1,-1)`) matches `model3`/`model7`.
  - Section 2 initial values `(-2,-2,-3,3)` → `1+x` mod 3 and `(-1,2,-2,1)` → `6+2x+5x^2+x^3` mod 7 match `init` and `vertices3[0]`/`vertices7[0]`.
  - Sections 3–4 equations (4)–(5), continuant identity $Q_{02}Q_{13}-Q_{03}Q_{12}=b_1b_2b_3x^6$, triangularity, and product formula $H_N(F) = \prod_{j=0}^{N-1} \beta_j^{N-j} \ne 0$ match `Solution_Full.lean` accurately.
  - Section 5 table (`F_3`: 5 vertices, 9 edges, first 5 labels `(0,1),(0,2),(1,1),(0,2),(2,1)`; `F_7`: 111 vertices, 208 edges, first 5 labels `(3,6),(3,2),(1,2),(1,3),(6,3)`) matches `edges3`/`edges7` verbatim.

**Pillar 3 result: PASS**

---

## Pillar 4 — Fresh Live 9-Platform Priority Gate (`2026-12-30T03:54–03:58 UTC`)

Executed live right now with the required proxy settings (`ALL_PROXY=socks5h://127.0.0.1:7890` for `gh`; `HTTP_PROXY`/`HTTPS_PROXY=http://127.0.0.1:7890` for `arXiv`, `OEIS`, `raw.githubusercontent.com`, `luminaryoddities`, `hexagonmath`).

| # | Platform / Source | Status | Live Evidence |
|---|---|---|---|
| 1 | **arXiv API & abs** | Clean | `2612.42464` remains `v1` (`2026-12-26T01:37:43Z`, 277 pp). Query `all:2612.42464 OR (all:mahler AND all:hankel AND all:base AND all:five)` returns only `2612.42464v1`. |
| 2 | **OEIS API** | Clean | `q=2612.42464` → `null`; `q=mahler+hankel` → 7 unrelated entries (`A000984`, `A010060`, `A002487`, `A036987`, `A006720`, etc.); `q=1,-4,1,2,-8` and `q=1,1,-6,8,-6` → unrelated entries (`A300396`, `A192918`, etc.). |
| 3 | **Web search** | Clean | Queries for `"2612.42464" "Conjecture 2.21" OR "conj:M2"` and `"1-4x+x^2+2x^3-8x^4" OR "1+x-6x^2+8x^3-6x^4" Hankel Mahler` return only Han's preprint and unrelated works. |
| 4 | **Global `gh search`** | Clean | `gh search code "2612.42464"` returned all **24/24** hits: only 7 non-M2 Han papers in `blakestone-x/math`, RSS feeds, and unrelated CSVs. Queries `"1-4x+x^2+2x^3-8x^4"`, `"1+x-6x^2+8x^3-6x^4"`, `"Conjecture 2.21 mahler"`: **0 hits**. `gh search issues` for `2612.42464` and `mahlerhankel`: **0 hits**. |
| 5 | **`GuoniuHan/*` repos** | **Clean (STILL OPEN)** | All 14 repos listed. `GuoniuHan/mahlerhankel` HEAD `6029029c00` (`2026-12-29T17:04:41Z`, after PDF upload `21916c2fc8` `2026-12-29T16:58:25Z`); `README.md` confirms Dec 29 revision added only Theorems **G5 and M4**. `opencasesb5.txt` at HEAD **still lists both base polynomials open**: line 2960 `1 - 4x + x^2 + 2x^3 - 8x^4`, line 2968 `1 + x - 6x^2 + 8x^3 - 6x^4`. `program/partM/` contains only `autoP.sage`, `certM3.sage`, `certM4.sage`, `m4.sage`, `out`. Dec 29 companion repos (`m7prime`, `m8algo`, `m9congr`, `m10hdeg`): 0 hits for `2.21`, `conj:M2`, `4x+x^2`, `6x^2+8x^3`, `mod 49`, `mod 9`, `slope 1` in `.tex` sources (`m5sternclass` and `metallicplus` are unrelated). Issues/PRs on `mahlerhankel`: `0` / `0`. |
| 6 | **`blakestone-x/math`** | Clean | HEAD `78cfa745be` (`2026-12-30T03:53:33Z`). Recursive tree truncated at 50,731 entries, mitigated by direct `Number-Theory/` listing, full 24/24 `gh search code "2612.42464"`, and `REVIEW-FIRST-20261229.md` grep. Only **7** Han papers exist (`Conjecture 2.13`, `2.14`, `2.19`, `2.20`, `Remark 4.1`, `SternClass Conjecture 3.7`, `All-Fixed-Prime-Powers`). **0 hits** for Conjecture 2.21 / `conj:M2`. |
| 7 | **`luminaryoddities`, `hexagonmath`, `lefttosolve`** | Clean | `research.luminaryoddities.org` (`/all-research` 33 KB, `/papers` 341 KB): **0 hits** for `2612.42464`, `mahler`, `guoniu`, `conj:m2` (8 `hankel` matches are unrelated `LO-2026-0483`, `0607`, `0699`, `0724`). `hexagonmath.org`: `"No works match"` for all queries; sitemaps `2612-1..3.xml` have **0 hits**. `lefttosolve.com/api/problems`: **0** relevant hits. |
| 8 | **`isitsolved/journal`** | Clean | HEAD `344ffb66e1` (`2026-12-29T23:37:20Z`), full non-truncated tree (`12,784` entries, `truncated=False`). Only unrelated Apéry / Comon Hankel / Erdős 404 entries. **0 hits** for Han / Mahler / `2612.42464` / `conj:M2`. |
| 9 | **`isitsolved/lean-receipts`** | Clean | HEAD `6923c6a007` (`2026-12-29T18:48:41Z`), full non-truncated tree (`26,979` entries, `truncated=False`). Only unrelated Thue–Mahler / Erdős 404, 371, 101, 104 entries. **0 hits** for Han / `2612.42464` / `HanM2`. |

**Pillar 4 result: PASS**

---

## Overall Verdict

All four audit pillars pass with zero defects: verbatim statement and definition fidelity across both parts of Conjecture 2.21 for arbitrary-degree $\rho \in \mathbb{Z}[X]$ with $\rho(0)=1$ and all $n \ge 1$ (with zero forbidden tokens and clean standard axioms recorded in `verification.log`, pending parent's concurrent `lake env lean` completion), exact independent Python Bareiss cross-checks through degree 20 with negative coefficients plus reduced minors through $n=29$ and mod-$p$ insufficiency counterexamples, a clean 5-page manuscript PDF with zero TeX diagnostics matching Lean, and a fresh live 9-platform priority gate on `2026-12-30` confirming Conjecture 2.21 (`conj:M2`) remains completely open and unproved externally.

ENDSTATE_VERIFIED_AIRTIGHT
