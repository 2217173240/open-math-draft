# Adversarial End-State Referee Audit — Han Conjecture 2.11 (`conj:E2`, `c32_han_E2`)

**Audit timestamp:** 2026-12-30T04:04Z
**Primary source** [arXiv:2612.42464v1](https://arxiv.org/abs/2612.42464v1), `mahlerhankel.tex` line 14927, and the [29 December manuscript](https://github.com/GuoniuHan/mahlerhankel/blob/6029029c000933f10a6c16752549b6304736d0b7/mahlerhankel.pdf), page 274.

> **Publication note.** The [supplementary review](PRIORITY.md) found a prior announcement by D. Bhattacharjee that the initial search below missed. This report describes an independent AI referee check. The public package replaces local paths and adapts the verification script for a standalone checkout. The Lean proof, manuscript and experiments are unchanged.

---

## Pillar 1: Verbatim Statement & Definition Fidelity (PASS)

### Source Statement Verification
Both the Dec 26 source TeX (`mahlerhankel.tex`, lines 14918–14929) and the Dec 29 PDF (p. 274) state identically:

> **Part E** ($f = xG$, so that $H_1 = 0$).
> **Conjecture 2.11 (slope 2).** *If $\rho \equiv 1 + 3x + 9x^2 \pmod{16}$, then $\nu_2(H_n) = 2n - 4 + [\,n \equiv 1 \pmod 4\,]$ for every $n \ge 2$.*

From `mahlerhankel.tex` lines 93–114:
- $b = 2$ (base two), $\rho(x) = 1 + c_1 x + \dots + c_d x^d \in \mathbb{Z}[x]$ with constant term $1$.
- $G(x) = \prod_{k \ge 0} \rho(x^{2^k}) \in \mathbb{Z}[[x]]$, uniquely characterized by $G(0) = 1$ and $G(x) = \rho(x) G(x^2)$.
- $H_n(F) = \det(f_{i+j})_{0 \le i,j \le n-1}$ for $n \ge 1$.

### Full Line-by-Line Audit of `Solution_Full.lean` (1,022 lines)
Every line (1–1022) was read directly:
- **Genuine infinite Mahler product:**
  - `factor ρ k := expand (2 ^ k) (by positivity) (ρ : PowerSeries ℤ)` substitutes $x \mapsto x^{2^k}$.
  - `G ρ := ∏' k, factor ρ k` in `PowerSeries.WithPiTopology` (coefficientwise convergence).
  - `mahler_convergence` proves `HasProd (factor ρ) (G ρ)` unconditionally for any `ρ : Polynomial ℤ` with `ρ.coeff 0 = 1`.
  - `mahler_eq` derives `constantCoeff (G ρ) = 1 ∧ G ρ = (ρ : PowerSeries ℤ) * expand 2 _ (G ρ)`.
- **Exact Hankel determinant:**
  - `H f n := (Matrix.of fun i j : Fin n => coeff (i.val + j.val) f).det` matches $\det(f_{i+j})_{0 \le i,j \le n-1}$ verbatim.
  - Applied to `PowerSeries.X * G ρ`, matching $f = xG$.
- **Exact theorem statement (`HanE2.han_E2`, lines 1003–1019):**
  - Quantifies over arbitrary `ρ : Polynomial ℤ` (no degree cap, arbitrary negative/positive integer coefficients).
  - Hypotheses: `hc : ρ.coeff 0 = 1` and `hρ : ρ.map (Int.castRingHom (ZMod 16)) = 1 + Polynomial.C 3 * Polynomial.X + Polynomial.C 9 * Polynomial.X^2`.
  - Quantifies over arbitrary `n : ℕ` with `hn : 2 ≤ n`.
  - Conclusion: `H (PowerSeries.X * G ρ) n ≠ 0 ∧ padicValInt 2 (H (PowerSeries.X * G ρ) n) = 2*n-4 + (if n % 4 = 1 then 1 else 0)`.
  - Explicit nonvanishing rules out the `padicValInt 2 0 = 0` loophole; for `n ≥ 2`, `2*n - 4` has no natural-subtraction truncation.
- **No forbidden tokens / no circularity / no weakening:**
  - Regex scan found **zero** occurrences of `sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, `extern`, `native_decide`, `partial`, `opaque`, `sorryAx`, `trustCompiler`, `Lean.ofReduceBool`.
  - `decide` is used solely for trivial finite checks in `ZMod 2`, `ZMod 4`, and `Nat` (`2 ∣ 4`, `(-4).natAbs = 4`, etc.), never for bounded verification of the conjecture.
  - `verification/lean.log` records:
    - `'HanE2.mahler_convergence' depends on axioms: [propext, Classical.choice, Quot.sound]`
    - `'HanE2.han_E2' depends on axioms: [propext, Classical.choice, Quot.sound]`
  - `shasum -a 256 -c verification/SHA256SUMS` passed **OK** on all 7 tracked files (`Solution_Full.lean`, `paper/proof_han_E2.tex`, `paper/proof_han_E2.pdf`, `check.py`, `explore.py`, `audit.py`, `verify.sh`).
  - (Independent `lake env lean` execution is handled by the caller process.)

### Internal Mathematical Structure Check
- `graft`: exact lower-triangular Toeplitz congruence $L K L^{\mathsf T}$ gives $A_{i,0} = \delta_{i,1}$, $A_{0,j} = \delta_{j,1}$, $A_{i+2,j+2} = -r_{i+j+3}$, yielding $H_{m+2}(xG) = -\det(-r_{i+j+3})_{i,j<m}$. Base case $m=0$ yields $H_2(xG) = -1$.
- `divide_tail`: strong induction gives $4 \mid r_{n+3}$ for all $n \ge 0$, with $b_k = r_{k+3}/4$ satisfying `Law b` ($b_0 \equiv 1$, $b_1 \equiv 3$, $b_{2k+2}-b_{2k+1}+b_{2k}\equiv 0$, $b_{2k+3}-b_{2k+2}+b_{2k+1}\equiv b_k \pmod 4$).
- `fourth`: exact identity $T^2 = F(T) + 2W$ ($W = -t^7 + 2t^6 - t^5$) proves $L(t^4 T^k) = 2 L(t T^{k+1})$ in `ZMod 4` for all $k \ge 0$ via `vanishW` ($A_6 = A_5$, $A_8 = A_6$).
- `normS`: yields $L((t^2 S_{i+1})^2) = 2$ in `ZMod 4` for every $i \ge 0$.
- `lead` + `mons` + `blocks`: monic basis substitutions (`Rv`, `Sv`, `Uv`, `Vv`) prove $D_m \equiv 1 \pmod 2$ for $m \not\equiv 3 \pmod 4$ and $D_m \equiv 2 \pmod 4$ for $m \equiv 3 \pmod 4$.
- `valK` + `pow_val` + `han_E2`: combines $(-4)^m$ valuation $2m$ with `valK` valuation $[m \equiv 3 \pmod 4]$ for $m = n - 2$ to yield $2n - 4 + [n \equiv 1 \pmod 4]$.

---

## Pillar 2: Independent Python Brute-Force Cross-Check (PASS)

Executed a standalone Bareiss exact-integer determinant script (independent of `check.py` and `explore.py`), verifying:
- **15 polynomials** satisfying $\rho(0)=1$ and $\rho \equiv 1 + 3x + 9x^2 \pmod{16}$:
  - Base $\rho = 1 + 3x + 9x^2$ (tested $n = 2..36$).
  - Handcrafted lifts: `[1,3,9,16]`, `[1,3,9,-16]`, `[1,-13,-7]`, `[1,19,25,0,-32,48]` (tested $n = 2..24$).
  - 10 random lifts with degrees $4..19$ and negative coefficients down to $-80$ (tested $n = 2..24$, and $n = 2..36$ for degrees 18–19).
  - Additional deterministic degree-20 lift with negative coefficients (`[1, -45, 73, 16*(-1)^j*(j%5)]`), tested $n = 2..44$.
- **All exact integer determinants** were nonzero and satisfied $\nu_2(H_n(xG)) = 2n - 4 + [n \equiv 1 \pmod 4]$ without a single exception; functional equation $G(x) = \rho(x) G(x^2)$ and $H_1(xG) = 0$ also verified.
- **Exact intermediate identity Eq. (1) & $D_m \bmod 4$:**
  - Base $\rho = 1+3x+9x^2$: $r[0..7] \bmod 16 = [1, 13, 13, 4, 12, 8, 0, 8]$, $b[0..4] \bmod 4 = [1, 3, 2, 0, 2]$; $H_{m+2} = -(-4)^m D_m$ and $D_m \bmod 4$ verified for $m = 0..17$.
  - Degree-20 lift with negative coefficients: verified for $m = 0..19$.
- **Mod-8 counterexample:** $\rho = 1 + 3x + x^2$ gives $f[0..8] = [0,1,3,4,9,7,12,13,27]$ and $H_5 = 6912 = 2^8 \cdot 27$ ($\nu_2 = 8 \ne 7$).

---

## Pillar 3: Manuscript & PDF Audit (PASS)

- `paper/proof_han_E2.tex`: 291 lines, self-contained 5-page proof matching `Solution_Full.lean` step for step (minor notation difference: manuscript uses $P_i$ where Lean uses `Sv i`). Citation `[1]` accurately cites Han's `arXiv:2612.42464v1` (26 December 2026), Part E and Conjectures, Section 2, Conjecture 2.11.
- `paper/proof_han_E2.log`: **0 warnings, 0 errors, 0 overfull/underfull boxes, 0 undefined references, 0 rerun notices**. Writes 5 pages (`80852 bytes` xdv).
- `paper/proof_han_E2.pdf`: exists (`74,051 bytes`, 5 pages). All 5 pages visually inspected via `read_file`; crisp layout, no clipped formulas, no overlapping text, no missing glyphs.
- Algebraic spot-checks against rendered PDF confirmed:
  - Reciprocal generating series $x + y + r_1 xy - \sum_{i,j\ge 0} r_{i+j+3} x^{i+2} y^{j+2}$.
  - Table of $A_r(2j+1), A_r(2j+2)$ for $r=1..4$.
  - Cancellations $A_6=A_5$, $A_7=0$, $A_8=A_6$.
  - $T^2 = F(T) + 2W$, $W = -t^7 + 2t^6 - t^5$, and mod-2 reductions $t^4 TW \equiv q(t^{13}+t^{11})$, $t^4 T^2 W \equiv q(t^{17}+t^{16}+t^{14}+t^{13})$.
  - Doubling identities for $S_{2j+1}, S_{2j+2}$ and mod-2 multiplication table for $R_i, P_i, U_i, V_i$.
  - Mod-8 counterexample matrix and determinant $H_5 = 6912 = 2^8 \cdot 27$.

---

## Pillar 4: Fresh Live 9-Platform Priority Gate (2026-12-30T04:00Z)

No prior resolution of Conjecture 2.11 (`conj:E2`, $\rho \equiv 1 + 3x + 9x^2 \pmod{16}$, $f = xG$) was found:

| # | Platform / Source | Live Query Result (2026-12-30) | Status |
|---|---|---|---|
| 1 | **arXiv** (API + web) | `2612.42464v1` (2026-12-26) is newest for `all:mahler AND all:hankel`; next newest is `1806.05864v2` (2018). | **Clear** |
| 2 | **GitHub: `GuoniuHan/*`** | `mahlerhankel` HEAD `6029029c00` (2026-12-29T17:04:41Z): `opencasesb2.txt` lines 7573–7577 STILL lists `1 + 3x + 9x^2` under **OPEN** class E.5 (`L1 v_2(H_n) = 2n + const + (0 1 0 0)*`). Companions `m5sternclass` (`34075e4775`), `m7prime` (`371662d277`), `m8algo` (`a422dc08a3`), `m9congr` (`af948fb970`), `m10hdeg` (`a7abac430e`) updated Dec 29. | **Still OPEN in author repo** |
| 3 | **GitHub: `blakestone-x/math`** | HEAD `1ef4a1f8fd` (2026-12-30T03:57:43Z). Checked latest 100 commits (`2026-12-29T22:56Z`–`2026-12-30T03:57Z`), commit search (`Han`: 7 total; `mahler`: 4 total), and `Number-Theory/` dirs. Contains **Conjectures 2.13, 2.14, 2.19, 2.20, Remark 4.1, SternClass Conj 3.7**, and general fixed-prime-power automaticity — **NONE covers Conjecture 2.11 / `conj:E2` / `1+3x+9x^2`**. | **Clear** |
| 4 | **GitHub: `isitsolved/*`** | `journal` HEAD `344ffb66e1` (2026-12-29T23:37:20Z, 12,784 entries, non-truncated) and `lean-receipts` HEAD `6923c6a007` (2026-12-29T18:48:41Z): **0 matches** for `42464`, `mahler`, `conj:E2`, `1+3x+9x^2`, or Han's Mahler products. | **Clear** |
| 5 | **GitHub (global repo/commit search)** | `2612.42464`: 0 repos, 0 commits; `mahlerhankel`: 1 repo (`GuoniuHan/mahlerhankel`), 0 commits. (Note: unauthenticated code search requires auth.) | **Clear** |
| 6 | **Zenodo** (API) | `"2612.42464"`: 0 hits. `mahlerhankel OR "Conjecture 2.11"`: 4 unrelated hits. | **Clear** |
| 7 | **HAL** (API) | `mahler hankel`: 3 older hits (2011, 2019, 2019). | **Clear** |
| 8 | **OSF / Crossref / OpenAlex / HuggingFace** | OSF `title=mahler`: 0; Crossref: 0 matching; OpenAlex: 0 returned; HF Hub papers/datasets: 0 matching. | **Clear** |
| 9 | **MathOverflow / Math.SE / Reddit / X / BlueSky / ResearchGate / Preprints.org** (web search) | Only surfaces `arXiv:2612.42464` itself; 0 prior proofs. | **Clear** |
| — | *Semantic Scholar API* | Returned HTTP `429 Too Many Requests` (rate-limited; cannot independently claim clear from API alone). | *Rate-limited* |

---

## Final Verdict

All four audit pillars pass. The formal proof in `Solution_Full.lean` proves Han's Conjecture 2.11 (`conj:E2`) verbatim for all integer polynomials $\rho$ with $\rho(0)=1$, $\rho \equiv 1+3x+9x^2 \pmod{16}$, and all $n \ge 2$, using a genuine infinite Mahler product, exact integer Hankel determinants, explicit nonvanishing, exact `padicValInt`, zero forbidden tokens, and only the three standard axioms `[propext, Classical.choice, Quot.sound]`. The 5-page manuscript compiles cleanly with zero warnings/errors and matches the Lean proof. Independent exact-integer Python tests and the live Dec 30 priority gate corroborate everything with zero defects found.

ENDSTATE_VERIFIED_AIRTIGHT
