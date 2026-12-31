# End-State Referee Audit — `c24_chebotarev_harm` (Chebotarev `c:harm`, arXiv:2611.02249v1 Conjecture 1)

**Audit date:** 2026-12-30 (UTC)  
**Target directory:** `/Users/duanhe/Desktop/tokenmaxxing/research/math/conjectures/c24_chebotarev_harm/`  
**Primary source TeX:** `/Users/duanhe/Desktop/tokenmaxxing/research/math/ref/papers/2611.02249v1/edges_note.tex`  
**Primary source SHA-256:** `45e235da64d5ed78f15b05267d44972b6bdc4b6f2479b9d4f97783e72c0be275` (matches `WORKLOG.md` exactly)  
**Scope checked:** Full 4-pillar adversarial zero-trust audit (statement/sign-convention fidelity & full Lean inspection, independent Python brute-force & direct matrix perturbation cross-check, manuscript/PDF/log audit, and fresh live 9-platform priority gate on Dec 30, 2026).

---

## Pillar 1 — Verbatim Statement, Sign-Convention Fidelity & Full Lean Audit

**Result: PASS**

### 1a. Verbatim comparison against `edges_note.tex`

From `edges_note.tex`:
- Line 76: $\mu = e^{-2\pi i/n}$, $g_s = \frac{1}{n}(1 - \mu^s)$, $\lambda_k = g_1 + \dots + g_k$.
- Line 161: `Fix $1\le m$ with $2(m+1)<n,$ put $p=m+1,$ let $\nu_m=-e^{-i\pi p/n}$ be the outward normal of $[\lambda_m,\lambda_{m+1}],$ and let $d_m(z)=\Ree(\bar\nu_m(z-\lambda_m))$`
- Lines 171–177 (Theorem `t:thresh`):
  $$c_j(\tau) = \frac{2}{n}\sin\frac{\pi p}{n}\,\operatorname{Im}\frac{1-\mu^{p(j+1)}}{F(j+1)-F(1)+\tau(\mu^{p(j+1)}-\mu^p)}, \quad F(k)=\sum_{s=0}^m \mu^{sk},$$
  $$\tau_m^* = \frac{\sin\frac{\pi m}{n}}{2\cos\frac{\pi}{n}\,\sin\frac{\pi(m+1)}{n}} = \frac{\sin\frac{\pi m}{n}}{\sin\frac{\pi m}{n}+\sin\frac{\pi(m+2)}{n}}.$$
- Lines 212–214 (Conjecture `c:harm`):
  > For all $n\ge5$ and $2(m+1)<n,$ every pair sum $c_j(\tau)+c_{n-j}(\tau),$ $2\le j\le n/2,$ is nonpositive for $\tau^*_m\le\tau\le1$.

From `Solution_Full.lean` (lines 544–563, 795–869):
- `mu (n : ℕ) : ℂ := Complex.exp (-2 * (π : ℂ) * Complex.I / (n : ℂ))` — **exact** match to $\mu = e^{-2\pi i/n}$.
- `F (n m k : ℕ) : ℂ := ∑ r ∈ Finset.range (m + 1), mu n ^ (r * k)` — **exact** match to $\sum_{s=0}^m \mu^{sk}$ ($m+1$ terms, $r=0,\dots,m$).
- `denominator (n m k : ℕ) (τ : ℝ) : ℂ := F n m k - F n m 1 + (τ : ℂ) * (mu n ^ ((m+1)*k) - mu n ^ (m+1))` — **exact** match to $F(k)-F(1)+\tau(\mu^{pk}-\mu^p)$ with $p=m+1$.
- `c (n m j : ℕ) (τ : ℝ) : ℝ := 2 / (n : ℝ) * sin (π * ((m : ℝ)+1) / (n : ℝ)) * ((1 - mu n ^ ((m+1)*(j+1))) / denominator n m (j+1) τ).im` — **exact** match including sign convention.
- `tauStar (n m : ℕ) : ℝ := sin (π * (m : ℝ) / (n : ℝ)) / (2 * cos (π / (n : ℝ)) * sin (π * ((m : ℝ)+1) / (n : ℝ)))` — **exact** match. Its denominator is strictly positive for $n\ge 5$, $m\ge 1$, $2(m+1)<n$ since $\pi/n \in (0,\pi/5]$ and $\pi(m+1)/n \in (0,\pi/2)$.

### 1b. Domain hypotheses & edge cases
- `c_harm_full` and `c_harm` quantify over `(n m j : ℕ) (τ : ℝ)` with hypotheses:
  `(hn : 5 ≤ n) (hm : 1 ≤ m) (hp : 2*(m+1) < n) (hj : 2 ≤ j) (hj' : j ≤ n/2) (hτ : τ ∈ Set.Icc (tauStar n m) 1)`.
- Exact match to Section 4 & Conjecture `c:harm`: $m\ge 1$ is fixed in line 161 of `edges_note.tex`; `j ≤ n/2` in `ℕ` equals $j \le \lfloor n/2\rfloor$; `n - j` has no `Nat.sub` truncation since $j \le n/2 < n$; `Set.Icc (tauStar n m) 1` includes both closed endpoints $\tau = \tau_m^*$ and $\tau = 1$.
- Both even-$n$ midpoint $j = n/2$ (where $n-j = j$) and odd-$n$ cases are covered.

### 1c. Full line-by-line inspection of `Solution_Full.lean` & trust base
- Read lines 1–873 in full. Structure: real polynomial certificate (`discrim`, `broad_bound`, `broad`, `remainder`, `pair_sign`), angular bounds (`sine_step`, `sine_comparison`, `tangent_comparison`, `first_lobe`, `sin_half_bound`, `later_lobes`), coordinate bridge (`shift`, `height`, `slope`, `shape`, `magnitude`, `angular_bounds`, `real_pair`), complex rotation (`phase`, `geom_rotate`, `rotate_denom`, `real_component`, `im_component`, `quotient`, `rotated_components`), and final theorems (`c_harm_full`, `c_harm`).
- No division-by-zero / Lean `x / 0 = 0` loophole: `c_harm_full` explicitly proves `denominator n m (j+1) τ ≠ 0 ∧ denominator n m (n-j+1) τ ≠ 0` alongside `c n m j τ + c n m (n-j) τ ≤ 0`.
- Single import: `import Mathlib` (line 1).
- Only `set_option`: `set_option maxHeartbeats 2200000` (line 14).
- Forbidden-token scan (`sorry|admit|axiom|native_decide|unsafe|partial|implemented_by|extern|sorryAx|opaque|lcProof|run_cmd|elab|macro|meta|trustCompiler|debug.|Classical.choose_spec`): **CLEAN (0 hits)**.
- `sources.sha256`: all 3 hashes match (`Solution_Full.lean: OK`, `endpoint.py: OK`, `paper/proof_chebotarev_harm.tex: OK`).
- `lean.log` (Lean 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`): zero warnings/errors, and both public theorems depend only on the standard three axioms:
  - `'Chebotarev.c_harm_full' depends on axioms: [propext, Classical.choice, Quot.sound]`
  - `'Chebotarev.c_harm' depends on axioms: [propext, Classical.choice, Quot.sound]`
- Independent `lake env lean` execution is handled by the parent coordinator per instructions; static inspection of `Solution_Full.lean`, `verify.sh`, and `lean.log` finds zero suspect tactics or hidden assumptions.

---

## Pillar 2 — Independent Python Brute-Force & Direct Matrix Perturbation Cross-Check

**Result: PASS**

1. **Proposition `p:five` ($n=5, m=1$) exact match:**
   - $\tau_1^* = 0.381966011250105 = (3-\sqrt{5})/2$ (diff `5.55e-17`)
   - $c_1(\tau_1^*) = 2.74\times 10^{-17}$, $c_1(0) = +0.223606797749979 > 0$, $c_1(1) = -0.138196601125011 < 0$
   - $c_2(0) = c_2(1) = -0.223606797749979 = -\sqrt{5}/10$
   - $c_3(0) = -0.361803398874990 = -(5+\sqrt{5})/20$, $c_3(1) = -0.223606797749979 = -\sqrt{5}/10$
   - $c_4(0.3) = -9.25\times 10^{-17}$
2. **Direct matrix eigenvalue perturbation check of Theorem `t:thresh` sign convention** (pure-Python shifted inverse iteration on $\frac{1}{n}N_m(\tau\mathbf{1}\pm t\eta)$ with $\eta_k = \cos(2\pi jk/n)$, $t=10^{-4}$):
   - $(n,m) = (5,1), (7,2), (8,2), (9,2), (10,3)$ across $\tau \in \{0.1, \tau_m^*, 0.7\}$ and $j \in \{1, 2, \lfloor n/2\rfloor\}$: max error `1.05e-08`, confirming outward-normal sign convention ($d_m > 0$ means moving outside $S_n$; $c_j + c_{n-j} \le 0$ means inward/tangent).
   - Even $n,m$ identity $c_{n/2}(\tau) = \frac{1}{2}c_1(\tau)$ verified for $n=6,8,10,12,16$.
3. **Brute-force scan over $n = 5..60$** (all $m\ge 1$ with $2(m+1)<n$, all $2\le j\le \lfloor n/2\rfloor$, $\tau$ sampled at $\tau_m^*$, $\tau_m^*+10^{-9}$, 19 interior grid points, and $1.0$):
   - Scanned **15,834** $(n,m,j)$ triples, **348,348** evaluations.
   - Equivalence of the two formulas for $\tau_m^*$ verified to `< 1e-14` everywhere; $0 < \tau_m^* < 1$ everywhere.
   - Minimum denominator modulus: `3.117746e-01` (well away from zero).
   - Maximum pair sum $c_j(\tau) + c_{n-j}(\tau)$: `+9.775088e-17` (floating-point roundoff at exact zero `(18, 6, 9, tau_6^*)`).
   - All **6** exceptional zeros cited in the paper (`(24,4,7), (24,6,5), (30,3,11), (30,10,4), (40,8,11), (40,10,9)`) are confirmed as exact $t=0$ zeros with strictly negative endpoint derivative; for $41\le n\le 60$ there are **8 additional** non-alternating zeros (`(42,7,13), (42,12,8), (48,6,17), (48,16,7), (56,12,15), (56,14,13), (60,10,19), (60,18,11)`), all of which also satisfy the exact equality criterion (12) and the exact derivative formula $-16Ss(1-s)/(nER) < 0$ (relative error $\le 5.13\times 10^{-8}$). Note the paper accurately labels the six $n\le 40$ cases *"Six further examples"*, not *"the only six"*.
   - Re-ran `python3 -I endpoint.py`: exit 0, all 6 cyclotomic reductions in $\mathbb{Z}[X]/(\Phi_{2n}(X))$ and derivative checks passed identically.

---

## Pillar 3 — Manuscript, TeX Log & PDF Audit

**Result: PASS**

- `paper/proof_chebotarev_harm.pdf` exists (`76,545` bytes, `5` pages confirmed by both `read_file` extraction and `proof_chebotarev_harm.log`).
- `paper/proof_chebotarev_harm.log` & `paper/build.log`: **0** warnings, **0** errors, **0** overfull/underfull boxes, **0** undefined references, **0** missing characters (the sole grep match on `warning|error` is the benign package description line `Package: infwarerr ... Providing info/warning/error messages`).
- Mathematical & Lean correspondence audit of `paper/proof_chebotarev_harm.tex`:
  - Definitions, domain hypotheses, rotation identities (6)–(7), square completion (8), Lemma 2 (`large`, including concave minorant $-89L^2/4+24L-3$ with endpoint values $1.609375, 2.484375 > 0$), Section 4 small-case bounds (9)–(10) and $v \ge \pi/2$ bound ($27/64 > 4/3.1^2$), and Section 5 equality/derivative formulas (11)–(12) all match `Solution_Full.lean` and were independently verified numerically to machine precision (max residual: $M$ id `2.13e-14`, `Mbound` `4.86e-17`, `cert` `1.11e-16`, `pair` `2.78e-16`).
  - Honest scope distinction: Section 5 clearly states that `Solution_Full.lean` proves the weak inequalities and nonvanishing (Theorem 1), while strict refinements and the six examples are separate consequences of the displayed identities.
  - Prior-work credit: Ref. `[2]` accurately cites `https://github.com/the-omega-institute/trureturing/issues/26086#issuecomment-6604804987` for the rotated denominators and common numerator.

---

## Pillar 4 — Fresh Live 9-Platform Priority Gate (2026-12-30T03:33–03:36Z)

**Result: PASS — NO PRIOR PROOF OR SETTLEMENT OF `c:harm` FOUND**

| # | Platform | Method | Result |
|---|---|---|---|
| 1 | arXiv API + `search_web` | `id_list=2611.02249`, `all:Chebotarev AND all:Laplacian`, `abs/2611.02249`, full TeX download of `2612.39068v1` | `2611.02249` remains at **v1 only** (2026-11-01). New paper `arXiv:2612.39068v1` (Chebotarev & Manjunath, 2026-12-23, *"The eigenvalue region of standardized Laplacians of order five and its boundary realizations"*) was downloaded and inspected: its TeX (`lambda5F.tex`) cites `2611.02249v1` only for the $(n,m)=(5,1)$ cap conjecture, **not** `c:harm`. No prior proof found via `search_web`. |
| 2 | Live OEIS JSON | `oeis.org/search?q=standardized+Laplacian&fmt=json` | Only unrelated sphere-Laplacian entry (`A396369`). No relevant entry. |
| 3 | Global `gh search repos` | `"2611.02249"`, `"Chebotarev Laplacian"`, `"standardized Laplacian"` | `[]`, `[]`, `[]` (0 repos). |
| 4 | Global `gh search code` | `"2611.02249"`, `"c:harm"`, `"tauStar" "Chebotarev"`, `"2005 polygon" "Laplacian"` | Hits are only bibliographic catalogs/RSS feeds (`Javiops/open-lemma`, `ehijano/rss_fetch`, `AccelerateHumanity/open-math-swarm`, `pragyaangaur/paperlane`, `Matthew-Eucaristo/math-problems`) and `LeeMarshall1113/ai-math-results` (`polygon-n4`, i.e. $n=4$). Inspected `Javiops/open-lemma/.../2611.02249.json` — abstract catalog only. No proof of `c:harm`. |
| 5 | `lefttosolve2/open-math-agents` | PRs & issues `--state all` for `2611.02249`, `Chebotarev`, `standardized`, `Laplacian` | 0 matches for `2611.02249`, `Chebotarev` (Chebotarev density only), or `c:harm`. |
| 6 | `the-omega-institute/trureturing` | PRs `--state all` + issues `#26086` and `#27022` in full (with all comments) | **0 PRs** matching. Issue **`#26086`** (`OPEN`, updated `2026-12-20T15:52:04Z`) is `c:harm`, with 3 comments; its sole terminal (`#issuecomment-6604811959`, 2026-11-03) is **`unresolved`** (stopped at the auxiliary cubic Bernstein reduction `#issuecomment-6604804987`, properly cited in the manuscript). Issue **`#27022`** (`OPEN`, updated `2026-12-20T15:48:18Z`, 0 comments) is a **different** assertion (Section 5 alternating-chord global exterior arc after Proposition 10). |
| 7 | `research.luminaryoddities.org`, `hexagonmath.org`, `lefttosolve.com` | Proxied API/HTML queries (`luminaryoddities`, `hexagonmath`); direct `curl --http1.1` full client-side filter (`lefttosolve.com/api/problems`) | `luminaryoddities`: `total:0` for `2611.02249`, `standardized Laplacian`, `2005 polygon`; `Chebotarev` returns only Fourier-minor papers. `hexagonmath`: `"No works match those fields."` for `2611.02249` and `standardized Laplacian`. `lefttosolve.com`: **0** matches across all 194 (`q=2611.02249`), 100/495 (`q=standardized+Laplacian`), 20 (`q=Chebotarev`), and 2 (`q=2005+polygon`) returned items (only `formal-conjectures` `mo-462681` Chebotarev density & unrelated stats/Laplacian entries). |
| 8 | `blakestone-x/math` | `gh api repos/blakestone-x/math/git/trees/HEAD?recursive=1` (used because `gh search code --repo` returned HTTP 403 rate limit) | 0 strict matches (`chebotarev\|2611.02249\|2611-02249\|standardized\|2005-polygon\|c_harm\|c-harm\|paired-harmonic`). |
| 9 | `isitsolved/journal` & `isitsolved/lean-receipts` | `gh api .../git/trees/HEAD?recursive=1` | 0 strict matches in both repositories. |

---

## Final Summary

All four audit pillars pass with zero defects: the Lean formalization (`Solution_Full.lean`) matches Chebotarev's verbatim statement, sign conventions, and closed domain hypotheses exactly with zero forbidden tokens and only the three standard axioms `[propext, Classical.choice, Quot.sound]`; independent Python brute-force over $n=5..60$ (348,348 evaluations) and direct matrix eigenvalue perturbation confirm every sign and coefficient including Proposition `p:five` and all exceptional zeros; the 5-page manuscript PDF compiles cleanly with zero diagnostics and matches the formal proof; and the fresh live 9-platform priority gate on 2026-12-30 confirms no prior proof or settlement of `c:harm` (with `trureturing #26086` remaining `unresolved` and properly cited, `#27022` targeting a distinct assertion, and `arXiv:2612.39068v1` addressing only $n=5, m=1$).

ENDSTATE_VERIFIED_AIRTIGHT
