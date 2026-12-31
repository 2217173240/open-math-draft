# Adversarial End-State Audit: `c34_han_C3` (Han Conjecture 2.7 / `\label{conj:C3}`)

**Auditor role:** Zero-trust Mathematical & Formal Verification Referee  
**Audit timestamp:** 2026-12-30 (~03:50–04:02 UTC)  
**Target directory:** `/Users/duanhe/Desktop/tokenmaxxing/research/math/conjectures/c34_han_C3/`  
**Primary sources:**
- TeX: `/Users/duanhe/Desktop/tokenmaxxing/research/math/ref/papers/2612.42464/source/mahlerhankel.tex` (lines 93–114, 14873, 14893–14898)
- Dec 29 PDF: `/Users/duanhe/Desktop/tokenmaxxing/research/math/ref/papers/2612.42464_dec29/mahlerhankel.pdf` (p. 273)

---

## Pillar 1 — Verbatim Statement & Definition Fidelity (`Solution_Full.lean`)

**Result: PASS**

`Solution_Full.lean` (777 lines, read in full) was audited line-by-line against both the primary TeX source and p. 273 of the Dec 29 PDF.

1. **Verbatim conjecture match:**
   - Paper (`\label{conj:C3}`, Conjecture 2.7, Part C: $b=2$, $f=(G-1)/x$):
     > *If $\rho \equiv 1 - 4x - 4x^2 \pmod{64}$, then $\nu_2(H_n) = 3n - 1 + E(n)$ for every $n \ge 1$, where $E(n)$ equals $1, 0, 2, 0$ for $n \equiv 0, 1, 2, 3 \pmod 4$.*
   - Standing conventions: $\rho(x) \in \mathbb{Z}[x]$ of arbitrary finite degree with $\rho(0)=1$; $G(x) = \prod_{k \ge 0} \rho(x^{2^k})$; $f(x) = (G(x)-1)/x$; $H_n(f) = \det(f_{i+j})_{0 \le i,j < n}$.
   - Lean theorem `HanC3.han_C3`:
     ```lean
     theorem han_C3 (ρ : Polynomial ℤ) (h0 : ρ.coeff 0 = 1) (hρ : Allowed ρ)
         (n : ℕ) (hn : 1 ≤ n) :
         H (f ρ) n ≠ 0 ∧ padicValInt 2 (H (f ρ) n) = 3*n - 1 + E n
     ```
2. **Definition audit:**
   - `factor ρ k := expand (2 ^ k) (by positivity) (ρ : PowerSeries ℤ)` — genuine substitution $x \mapsto x^{2^k}$ (no truncation, no degree bound).
   - `G ρ := ∏' k : ℕ, factor ρ k` — genuine infinite product in `PowerSeries.WithPiTopology`; `product_converges` proves `HasProd (factor ρ) (G ρ)`.
   - `f ρ := PowerSeries.mk fun k => coeff (k + 1) (G ρ)` — exact coefficient shift; `shifted` proves `X * f ρ = G ρ - 1`.
   - `H F n := (Matrix.of fun i j : Fin n => coeff (i.val + j.val) F).det` — exact zero-based Hankel determinant.
   - `E n := if n % 4 = 0 then 1 else if n % 4 = 2 then 2 else 0` — exact values `(1, 0, 2, 0)` on `n % 4 = 0, 1, 2, 3`.
   - `Allowed ρ := (64 : Polynomial ℤ) ∣ ρ - (1 - 4 * Polynomial.X - 4 * Polynomial.X ^ 2)` — `allowed_iff` proves equivalence with `∀ i, ρ.coeff i ≡ (1 - 4*X - 4*X^2).coeff i [ZMOD 64]`, forcing `64 ∣ ρ.coeff i` for all `i ≥ 3`.
   - `3*n - 1 + E n` in `ℕ`: safe from underflow because `hn : 1 ≤ n` implies `3*n ≥ 3`.
   - `padicValInt 2 (H (f ρ) n)` exactness: proved in `apply_val` via `padicValInt_dvd_iff` from both `(2 : ℤ)^(b+e) ∣ H` and `¬ (2 : ℤ)^(b+e+1) ∣ H`, plus explicit `H ≠ 0`.
3. **Proof-structure audit (zero circularity, zero weakening):**
   - `functional` proves $G(x) = \rho(x) G(x^2)$ via continuity of `expand 2` and `tprod_eq_zero_mul'`.
   - `recG` extracts the exact mod-64 recurrences for odd/even indices with an arbitrary quotient polynomial $P \in \mathbb{Z}[x]$.
   - `Rec.eight`, `Rec.four`, `Rec.normalize`, `Rec.binary`, `Rec.same`, `Rec.off`, `Rec.diag` verify every divisibility and congruence witness cleanly (`a_j = (g_{j+1} + 4[j=0])/8`, `t_k = a_{2k+1} mod 2`).
   - `diagonalSum`, `corner`, `tail_det`, `cross`, `shifted_det`, `binary_det` prove $\det K_m = \det S_m = 1$ in $\mathbb{F}_2$ and $(\operatorname{adj} K_m)_{00} = m \bmod 2$ by strong induction without assuming invertibility or bounding $m$.
   - `scaled` proves $H_{m+1}(f) = 2^{3(m+1)-1}(2d_{m+1} - c_{m+1})$ over $\mathbb{Z}$ via row scaling (`4` on row 0, `8` on rows $1..m$, product $4 \cdot 8^m = 2^{3m+2} = 2^{3(m+1)-1}$) and row-0 multilinearity.
   - `Rec.odd_det` gives $D_{2m+1} \equiv 1 \pmod 2$.
   - `rows`, `parity_column`, `form_identity`, `even_form`, `odd_form`, `correction`, `residue`, `exact_excess` prove $D_{2m} d_{2m} \equiv 2d_{2m}^2 + 2z_0^2 \pmod 8$ with $d_{2m}$ odd and $z_0 \equiv m \pmod 2$, yielding exact valuation $1$ ($m$ even) or $2$ ($m$ odd).
4. **Static hygiene & axiom audit:**
   - Forbidden tokens (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`, `opaque`, `extern`, `implemented_by`, `lcProof`, `run_tac`, `elab`, `macro`, `syntax`, `attribute [`, `set_option debug`): **0 hits**.
   - `decide` audit: all 14 occurrences are standard kernel `decide` on tiny `ZMod 2`/`ZMod 4`/`ZMod 8` scalar identities or numeric facts.
   - Imports: 8 standard Mathlib imports only.
   - Public declarations: only `factor`, `G`, `f`, `H`, `E`, `product_converges`, `shifted`, `Allowed`, `allowed_iff`, `han_C3`.
   - `verification/lean.log` confirms all 4 public theorems report strictly `[propext, Classical.choice, Quot.sound]`.
   - `shasum -a 256 -c verification/SHA256SUMS`: all 5 files **OK**.
   - Note: independent live `lake env lean` execution is being run directly by the parent agent per assignment.

---

## Pillar 2 — Independent Python Brute-Force Cross-Check

**Result: PASS**

Independently implemented Mahler product expansion, functional equation check $G(x) = \rho(x) G(x^2)$, exact integer Bareiss determinant algorithm with pivoting, and exact 2-adic valuation (separate from `experiment.py`):

| Test suite | Degree | Range $n$ | Max $\lvert H_n \rvert$ digits | Status |
|---|---:|---:|---:|---|
| Base $\rho = 1 - 4x - 4x^2$ | 2 | 1..40 | 140 | PASS |
| Sparse neg lift $1 - 4x - 4x^2 - 64x^{20}$ | 20 | 1..26 | 86 | PASS |
| Sparse pos lift $1 - 4x - 4x^2 + 64x^{20}$ | 20 | 1..26 | 88 | PASS |
| 12 random signed lifts (`Random(20261230)`, coeffs $\pm 64 \cdot [0..5]$) | 2..19 | 1..24 | 267 | PASS (12/12) |

Additional independent checks:
- Exact normalization $H_n = 2^{3n-1}(2d_n - c_n)$ and mod-8 law $D_n d_n \equiv 2 + 2(m \bmod 2) \pmod 8$ for $n = 1..19$: **PASS**.
- Base values: $H_1=-4$ ($\nu_2=2$), $H_2=-128$ ($\nu_2=7$), $H_3=-9984$ ($\nu_2=8$), $H_4=1642496$ ($\nu_2=12$).
- Paper auxiliary claims:
  - Graft expansion mod 16 through $x^{64}$: **PASS**.
  - Catalan parity $C_n \bmod 2 = t_n$ for $n=0..68$: **PASS**.
  - Triangular factorization $L_s L_s^{\mathsf T} \equiv (t_{i+j+s}) \pmod 2$ for $s=0,1$, size $32 \times 32$: **PASS**.
  - Reflection binomial parity $\binom{2i+s}{i-r} - \binom{2i+s}{i-r-1} \equiv \binom{2i+1+s}{i-r} \pmod 2$ for $s=0,1$: **PASS**.
- Mod-32 sharpness: $\rho = 1 - 4x - 4x^2 + 32x^3$ gives $(g_1, g_2, g_3) = (-4, -8, 48)$ and $H_2 = -256$, $\nu_2(H_2) = 8 \ne 7$: **PASS**.

---

## Pillar 3 — Manuscript & PDF Audit

**Result: PASS**

- `paper/proof_han_C3.tex` (226 lines, read in full) accurately reflects the theorem statement, proof architecture, and Lean formalization (`HanC3.han_C3`, `Lean 4.33.1`). Explanatory remarks (graft expansion, Dyck-path factorization, mod-32 sharpness) are clearly separated and independently verified.
- `paper/proof_han_C3.pdf` exists (65,950 bytes, 3 pages), SHA-256 verified against `verification/SHA256SUMS`.
- All 3 pages were visually inspected via image render: clean layout, legible typography, crisp formulas, no overlaps, clipping, or defects.
- **Log location note:** `paper/proof_han_C3.log` is not left in `paper/` because `verify.sh` moves it to `verification/tex.log`. Both `verification/tex.log` (195 lines) and `verification/tectonic.log` (6 lines) show **0 warnings, 0 errors, 0 overfull/underfull hbox/vbox diagnostics**.

---

## Pillar 4 — Fresh Live 9-Platform Priority Gate (2026-12-30 ~03:55–04:01 UTC)

**Result: CLEAR (no prior proof, disproof, or formalization of Conjecture 2.7 / `conj:C3` / $1-4x-4x^2$ found)**

| # | Platform / Repo | Live Query / HEAD Checked | Finding |
|---|---|---|---|
| 1 | **arXiv** (`export.arxiv.org/api`) | `id_list=2612.42464`; `mahler AND hankel` | Still `2612.42464v1` (2026-12-26T01:37:43Z); no v2 or newer Mahler–Hankel paper. |
| 2 | **`GuoniuHan/*` (all 14 repos)** | Live Atom HEADs + READMEs (`mahlerhankel` HEAD `6029029c000933f10a6c16752549b6304736d0b7`, 2026-12-29T17:04:41Z; `m10hdeg` `a7abac43`, `m5sternclass` `34075e47`, `m7prime` `371662d2`, `m8algo` `a422dc08`, `m9congr` `af948fb9`, `metallicplus` `0a2623c8`, etc.) | Dec 29 `mahlerhankel.pdf` p. 273 still lists Conjecture 2.7 as open. No companion repo resolves `conj:C3`. |
| 3 | **`blakestone-x/math`** | HEAD `78cfa745be15267cfc63ef09c4b8a35d704886dc` (2026-12-30T03:53:33Z); full 629 KB README + latest 20 Atom commits | **0 hits** for `2612.42464`, `guoniu`, `42464`, `1-4x`, `4x^2`, `conj:c3`, `han_c3`, `graft`, `conjecture 2.7`. (The 1 hit for `mahler` is unrelated: Erdős 604.) |
| 4 | **`isitsolved/journal` & `isitsolved.com`** | HEAD `344ffb66e19a27eca5ea1bb35bc1cc1ab9ee75b1` (2026-12-29T23:37:20Z); README + live site + sitemap | `isitsolved.com` lists **Conjecture 3.2** of `2612.42464` (posed 2026-12-29), **NOT Conjecture 2.7 / `conj:C3`**. 0 hits in `journal` README. |
| 5 | **`isitsolved/lean-receipts` & `leanverified.com`** | HEAD `6923c6a007ced06c223a46aab54a821712c59ce8` (2026-12-29T18:48:41Z); README + live site | **0 hits** for `2612.42464`, Han, Mahler, or Hankel. |
| 6 | **Zenodo** (`zenodo.org/api/records`) | `2612.42464`, `mahlerhankel`, `conj:C3`, `"Conjecture 2.7" mahler` | No matching record for Conjecture 2.7 / `2612.42464`. |
| 7 | **Hugging Face** (`api/datasets`, `api/papers`) | `mahler hankel`, `2612.42464` | 0 datasets, 0 papers. |
| 8 | **Crossref / HAL / OSF / StackExchange (MathOverflow)** | Live API queries for `2612.42464`, `mahler hankel`, Han | 0 matching results for Conjecture 2.7 / `conj:C3`. |
| 9 | **General Web Search** (`search_web`) | `2612.42464`, `conj:C3`, `1-4x-4x^2` Mahler Hankel, `mathoverflow`/`zulip`/`zenodo` | Only arXiv:2612.42464 itself and unrelated hits. |

*Honest coverage limits:* Unauthenticated `api.github.com` returned HTTP 403 rate limit (GitHub was instead checked live via `git ls-remote`, Atom commit feeds, raw READMEs, and HTML pages); `OpenAlex` and `Semantic Scholar` returned HTTP 429; `DBLP` returned HTTP 202 anti-bot challenge (not bypassed); `zbMATH` returned HTTP 404 on the queried endpoint. No reachable source contained any prior resolution of Conjecture 2.7 (`conj:C3`).

---

## Overall Verdict

All four pillars pass cleanly with zero mathematical, formal, build, or priority defects.

ENDSTATE_VERIFIED_AIRTIGHT
