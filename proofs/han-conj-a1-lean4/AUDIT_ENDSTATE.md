# End-State Adversarial Referee Audit: `c29_han_A1` (Han's Conjecture 2.1 / `conj:A1`)

- **Auditor**: Independent Adversarial Zero-Trust Referee
- **Audit timestamp**: 2026-12-30T03:45Z
- **Target directory**: `/Users/duanhe/Desktop/tokenmaxxing/research/math/conjectures/c29_han_A1/`
- **Primary source TeX**: `/Users/duanhe/Desktop/tokenmaxxing/research/math/ref/papers/2612.42464/source/mahlerhankel.tex` (`\label{conj:A1}`, lines 14838–14841; definition of $G$ line 96; definition of $H_n$ line 148; class A8a line 558)
- **Primary Dec 29 PDF**: `/Users/duanhe/Desktop/tokenmaxxing/research/math/ref/papers/2612.42464_dec29/mahlerhankel.pdf` (pp. 272–273, Conjecture 2.1)

---

## Pillar 1: Verbatim Statement, Definition & Line-by-Line Lean 4 Fidelity — **PASS**

### Exact Primary Statement (`conj:A1`, Conjecture 2.1)
> Let $m \ge 4$ be a power of $2$, let $t, u \ge 1$, and let $\rho \equiv 1 + 2^{t+u} a\,x + 2^t c\,x^m \pmod{2^{t+u+1}}$ with $a$ and $c$ odd. Then $\nu_2(H_n) = t(n-1) + u \min(\|n\|_m, \|n-1\|_m)$ for every $n \ge 1$.

With $b = 2$, $f = G = \prod_{k\ge 0} \rho(x^{2^k}) \in \mathbb{Z}[[x]]$, $\rho \in \mathbb{Z}[x]$ with $\rho(0) = 1$, $H_n = \det(g_{i+j})_{0\le i,j < n}$, and $\|n\|_m = \min(n \bmod m, (-n) \bmod m)$ (residues in $[0, m-1]$).

### Formal Statement Verification (`Solution_Full.lean`, lines 1–629, read in full)
| Component | Lean Definition / Theorem | Exact Match? | Notes |
|---|---|---|---|
| Infinite Mahler product $G(x)$ | `prefixProduct ρ L = ∏ k ∈ range L, expand ℤ (2^k) ρ`, `g ρ d = (prefixProduct ρ d).coeff d`, `G ρ = PowerSeries.mk (g ρ)` | **YES** | `coeff_G_product` proves exact stabilization for every `d < 2^L`; `mahler_coeff` proves `G(x) = ρ(x) G(x²)`. |
| Unshifted Hankel determinant $H_n(G)$ | `H ρ n = Matrix.det (fun i j : Fin n => g ρ (i.val + j.val))` | **YES** | Exact `n × n` integer matrix determinant, unshifted. |
| Distance to nearest multiple $\|n\|_m$ | `distMod m n = min (n % m) ((-(n : ℤ) % (m : ℤ)).toNat)` | **YES** | `dist_simplify` verifies equality with `min (n % m) (m - n % m)` using Euclidean `Int.emod` (0 when `m ∣ n`, `m - (n % m)` otherwise). |
| Parameters & hypotheses | `ρ : ℤ[X]`, `hzero : ρ.coeff 0 = 1`, `hm : m = 2^r`, `hm4 : 4 ≤ m`, `ht : 1 ≤ t`, `hu : 1 ≤ u`, `ha : Odd a`, `hc : Odd c`, `hcong : ∀ i, ρ.coeff i ≡ (1 + C (2^(t+u)*a) * X + C (2^t*c) * X^m).coeff i [ZMOD 2^(t+u+1)]`, `hn : 1 ≤ n` | **YES** | Arbitrary degree `ρ`, arbitrary signed `a, c : ℤ`, arbitrary signed perturbation coefficients, arbitrary `n ≥ 1`. Zero hidden assumptions. |
| Non-vacuity of `padicValInt 2` | `hankel_odd_part` proves `∃ z : ℤ, Odd z ∧ H ρ n = 2^(t*(n-1) + u*min (distMod m n) (distMod m (n-1))) * z` | **YES** | `Odd z` excludes `z = 0`, proving `H ρ n ≠ 0` for **every** `n ≥ 1` (including `n = 1` where exponent is `0`, eliminating Mathlib's `padicValInt 2 0 = 0` junk-value risk). `hankel_stability` also explicitly asserts `H ρ' n ≠ 0`. |
| Main theorem | `han_conjecture_A1` | **YES** | Exact verbatim conclusion via `hankel_odd_part` + `valuation_odd_part`. |

### Line-by-Line Proof Soundness Check
1. **Coefficient stabilization (`coeff_step`, `coeff_extend`, `coeff_stable`, `coeff_G_product`, `prefix_shift`, `mahler_coeff`, `g_zero`)**: Sound.
2. **Two-precision product split (`dyadic_digit`, `product_split`, `dyadic_div`, `odd_digit`, `coeff_price`)**: Checked algebraically for `t = 1, u = 1` boundary case; `2 * p' = 2^t` and `2 * q' = 2^(t+u)` hold for all `t, u ≥ 1`, all cross-terms carry at least one extra factor of `2` into `C 2 * U` (inside `expand ℤ m`) or `C 2 * V` (outside). For `m ∣ d` (`d > 0`), `dyadic_div` accurately uses `m = 2^r`. For `m ∤ d`, the `expand ℤ m` term has coefficient `0`, leaving `2^(t+u) * (a * (dyadicSum d).coeff d + 2 * V.coeff d)`. Sound.
3. **Dyadic permutation existence & uniqueness (`existence_nat`, `good_exists`, `dyadic_gap`, `edge_forced`, `good_symm`, `forced_at`, `good_unique`)**: Reflection involution on `[p - N, N]` with `N < p = 2^(l+1) ≤ 2N` and strong induction on `[0, p - N - 1]` works for all `N ≥ 0`. Uniqueness compares `σ` and `σ.symm` at the largest index of disagreement; passing to inverses if needed forces `σ(i), τ(i) ≤ i`, yielding two distinct powers of two in `(i, 2i]`, contradiction. Sound.
4. **Residue weights & telescoping total (`low`, `high`, `gap`, `residue_next`, `gap_dist`, `gap_step`, `weight_total`, `complementary`, `price_bound`, `price_sharp`)**: Exact check at `m ∣ i+j` (`low m i = high m j` via `0` or `m`), at `i = 0` (strict inequality for `j > 0` using `t ≥ 1`), and at `i, j > 0, i + j ∈ D, m ∤ i + j` (uses `m = 2^r` so `i + j ≤ m / 2`, hence `0 < i, j < m / 2`, `low = 1`, `high = 0`). `gap m N = min (N % m) (m - 1 - N % m) = min (distMod m (N+1)) (distMod m N)` verified on both `N % m + 1 = m` and `< m`. Sound.
5. **Leibniz determinant valuation (`score_bounds`, `odd_prod`, `odd_sign`, `odd_sum_unique`, `term_odd`, `det_factor`, `hankel_odd_part`, `valuation_odd_part`, `han_conjecture_A1`, `hankel_stability`)**: Non-negative subtraction guaranteed by `score_bounds`. Every permutation except the unique `Good σ` yields an even summand. Sound and non-circular.

### Forbidden Token & Axiom Audit
- Extended grep scan for `\b(sorry|sorryAx|admit|axiom|native_decide|unsafe|partial|opaque|extern|implemented_by|set_option|macro|elab|syntax|lcProof|trustCompiler|debug\.|OfReduceBool|Lean\.ofReduceBool)\b`: **CLEAN (0 hits)**.
- Recorded `logs/lean.log` (Lean `4.33.1`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`): all 5 public theorems (`coeff_G_product`, `mahler_coeff`, `hankel_odd_part`, `han_conjecture_A1`, `hankel_stability`) depend solely on `[propext, Classical.choice, Quot.sound]`, zero warnings/errors. *(Parent coordinator is running an independent `lake env lean` check in parallel.)*

---

## Pillar 2: Independent Python Brute-Force Cross-Check — **PASS**

Executed an independent script (NOT reusing `sanity.py`) that:
- Expands the truncated Mahler product $\prod_{2^k \le 2n_{\max}} \rho(x^{2^k})$ directly (and independently cross-checks every coefficient against the recurrence $G(x) = \rho(x) G(x^2)$).
- Computes exact integer Hankel determinants via `fractions.Fraction` Gaussian elimination (independent of Bareiss elimination in `sanity.py`), verifying `det.denominator == 1` and `det != 0`.
- Tested **all 27 combinations** of `m ∈ {4, 8, 16}`, `t ∈ {1, 2, 3}`, `u ∈ {1, 2, 3}` with random high-degree `ρ` (true degree in `[max(m, 16), 25]`, signed coefficients, odd signed `a, c ∈ {-7, ..., 7}`), plus 2 stress cases (`m=16, t=1, u=3, deg=25, n=1..35` and `m=4, t=1, u=1, deg=25`, coefficients up to `±80000`, `n=1..20`).

Results:
- **29/29** random high-degree cases, **577/577** exact determinants verified with zero mismatches and zero zeros.
- Counterexamples confirming necessity of `m` being a power of 2: `m = 3` fails at `n = 5` (`ν_2 = 7` vs `5`), `m = 5` fails at `n = 17` (`ν_2 = 18` vs `17`), `m = 6` fails at `n = 9` (`ν_2 = 11` vs `10`).
- Recorded `sanity.py` log also reports: `PASS: 1808 exact leading Hankel determinants, 8 trinomials and 24 perturbed polynomials of degree 137.`

---

## Pillar 3: Manuscript & PDF Audit — **PASS**

- `paper/proof_han_A1.tex` (210 lines) and `paper/proof_han_A1.pdf` (`60509` bytes, 3 pages, A4, `tectonic` + `xdvipdfmx`).
- `paper/proof_han_A1.log`: **0 warnings, 0 errors, 0 overfull/underfull boxes, 0 missing characters, 0 undefined references**.
- Visually inspected all 3 rendered pages: clean, legible, properly typeset, no clipping or overflow.
- Content matches `Solution_Full.lean` accurately:
  - Theorem 1 matches `han_conjecture_A1` + nonvanishing from `hankel_odd_part`.
  - Lemma 2 matches `coeff_price`; Lemma 3 matches `good_exists` + `good_unique`; Section 3 matches `price_bound` + `price_sharp`; Section 4 matches `weight_total` + `gap_dist` + `hankel_odd_part`.
  - Example `m = 8, n = 12` independently verified: reflection intervals `[5, 11], [4, 4], [1, 3]`, `min(‖12‖_8, ‖11‖_8) = 3`, `score(π) = 11t + 3u` (`17` for `t=1, u=2`).
  - Han class A8a note matches `mahlerhankel.tex:558` (`ρ ≡ 1 + 2x^4 (mod 4)`, `ν_2(H_n) = n - 1 + [n ≡ 2, 3 (4)]`).
  - Citation `arXiv:2612.42464v1 (2026)` matches the live arXiv version (still v1 on Dec 30).

---

## Pillar 4: Fresh Live 9-Platform Priority Gate (2026-12-30 ~03:40–03:45 UTC)

| # | Platform / Source | Live Status (Dec 30, 2026) | Hit on `conj:A1` / `Conjecture 2.1`? |
|---|---|---|---|
| 1 | **arXiv** (`export.arxiv.org`) | Only `2612.42464v1` (2026-12-26T01:37:43Z) | **NO** |
| 2 | **GitHub — `GuoniuHan/*`** | `mahlerhankel` pushed `2026-12-29T17:04:42Z` (draft 283-pp. PDF; `Conjecture 2.1` still red/open on p. 273; `PAPERS.md` lists M1–M10, none addressing `conj:A1`). Sibling repos `m5sternclass`, `m7prime`, `m8algo`, `m9congr`, `m10hdeg` (Dec 29) cover different problems. | **NO** |
| 3 | **GitHub — `blakestone-x/math`** | Live head `e0bf97e` (`2026-12-30T03:33:50Z`). Contains `Han-MahlerProducts-*` dirs for Conjectures `2.13`, `2.14`, `2.19`, `2.20`, `Remark 4.1`, fixed prime-power automaticity, and `Han-SternClass-Conjecture37`. None cover `conj:A1` / `min(‖n‖_m, ‖n-1‖_m)`. | **NO** |
| 4 | **GitHub — `isitsolved/journal` & `lean-receipts` & `isitsolved.com`** | `isitsolved.com/posed` lists `arXiv:2612.42464` conjectures (`p7423`–`p7453`) as open tasks (note `p7428` is Part D's Conj. 2.1, not Part A's `conj:A1`). Zero matches in `journal`, `lean-receipts`, or latest 100 `api/reports`. | **NO** |
| 5 | **GitHub — global search & `anaxia-research/*`** | **CRITICAL FINDING — SEE BELOW.** `anaxia-research/ten-conjectures-combinatorics` (`Forty_Conjectures/README.md`, Row 10) lists `2612.42464, conjecture A1`. No proof text, code, or Lean file published. | **UNPUBLISHED CLAIM ONLY (no proof/code/Lean)** |
| 6 | **alphaXiv** (`alphaxiv.org/abs/2612.42464`) | HTTP 200; `leanFormalization: null`, `communityNotes: []`, `links: []`. | **NO** |
| 7 | **OEIS / Zenodo / HAL** | OEIS: 0 hits; Zenodo (`"2612.42464"`, `"mahlerhankel"`): 0 hits; HAL: 0 hits. | **NO** |
| 8 | **MathOverflow / Math.SE / Crossref / HuggingFace / Semantic Scholar** | MO: 0; MSE: 0; Crossref: no citing paper; HF datasets: `[]`; S2 API: HTTP 429 (rate-limited). | **NO** *(S2 rate-limited)* |
| 9 | **Web (`search_web`) / `itsdavis.com/solved-conjectures/` / `luminaryoddities.com`** | Web search returns only `arXiv:2612.42464`. `itsdavis.com`: no entry for `2612.42464`/Han Mahler products. `luminaryoddities.com`: no match. | **NO** |

### ⚠️ Mandatory Priority Disclosure (`anaxia-research/ten-conjectures-combinatorics`)
- **Repository**: `https://github.com/anaxia-research/ten-conjectures-combinatorics`
- **File**: `Forty_Conjectures/README.md` (originally `Fifty_Conjectures/README.md`, commit `ebc5d0c` at **`2026-12-29T21:38:36Z`**, merged PR #3 at `2026-12-29T21:42:20Z`; renamed in PR #4 commit `4489536` at `2026-12-30T01:48:01Z`; latest unrelated branch push `155e010` at `2026-12-30T03:36:24Z` adds a period-27 `p=3` law for `xG`).
- **Row 10 verbatim**:
  > `| 10 | 2612.42464, conjecture A1 | The 2-adic valuation law for Hankel determinants of the Mahler products with m a power of 2. | Residue-class splitting and the peel lemma for powers of two. |`
- **Exact nature of the entry**: A **one-line closure-map announcement** for an **article in preparation** (*Proof of Forty Conjectures*, D. Bhattacharjee, sequel to alphaXiv DOI `10.83249/hqgw-aa71`). The README explicitly states: *"The full proofs will appear in the article, and the programs that support them will be added to this folder with it."* **NO proof text, PDF, LaTeX, Lean formalization, or verification script exists publicly** anywhere in that repository, in `creelie/*`, on alphaXiv, arXiv, or Zenodo as of `2026-12-30T03:45Z`.
- **Note on `ENDSTATE_DELIVERY.md`**: `ENDSTATE_DELIVERY.md` did not mention this Dec 29 closure-map announcement; it should be updated to disclose it transparently before any external submission or priority claim.
- **Impact on verdict**: Because no proof, preprint, or formal artifact has been published for Row 10, this does **not** establish a prior published proof and does not affect the mathematical or formal validity of this work. However, external write-ups must avoid claiming no prior announcement exists and must transparently note `anaxia-research`'s unpublished Row 10 announcement alongside the fact that `c29_han_A1` is (to our live check) the first complete, publicly verifiable Lean 4 + manuscript proof.

---

## Summary
- **Pillar 1 (Verbatim Fidelity & Lean 4 Audit)**: Airtight. Exact statement, genuine Mahler product, non-vacuous odd-factor theorem, zero forbidden tokens, standard axioms only.
- **Pillar 2 (Independent Python Brute-Force)**: Passed (`29/29` random high-degree cases up to degree 25, `577/577` exact `Fraction`-elimination determinants, plus non-power-of-2 counterexamples for `m = 3, 5, 6`).
- **Pillar 3 (Manuscript & PDF)**: Passed (`3` pp., `0` warnings/errors/overfull/underfull/missing chars, matches Lean, verified example `m=8, n=12`).
- **Pillar 4 (Live 9-Platform Priority Gate)**: Zero published proofs, preprints, or Lean formalizations exist; **one unpublished closure-map announcement** found (`anaxia-research/ten-conjectures-combinatorics`, `Forty_Conjectures/README.md` Row 10, `2026-12-29T21:38:36Z`, no proof/code/Lean published). Disclose transparently in `ENDSTATE_DELIVERY.md`.

ENDSTATE_VERIFIED_AIRTIGHT
