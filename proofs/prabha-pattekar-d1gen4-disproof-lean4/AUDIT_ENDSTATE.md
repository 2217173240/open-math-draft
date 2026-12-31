# End-State Referee Audit — `c35_prabha_pattekar_D1`

**Audit date:** 2026-12-30 (UTC)
**Audited target:** Disproof of $\mathrm{D1}^{\mathrm{gen}}(4)$ from Prabha–Pattekar, *A sharp cut inequality and four-block bounds for Marcus's block-permanent conjecture with $2\times 2$ blocks*, `arXiv:2612.27459v1` (2026-12-16).
**Auditor role:** Adversarial zero-trust mathematical & formal verification referee.

---

## 1. Rule 1 & Rule 3 — Standalone Open Question & Scope Verification

Verified verbatim against [note.tex](file:///Users/duanhe/Desktop/tokenmaxxing/research/math/ref/papers/2612.27459v1/note.tex):

- **Conjecture 5.1 (`\label{conj:D1}`, lines 343–347):**
  > For every $d$, every unit vector $e\in\mathbb{C}^d$ and all products of two linear forms $p_2,\dots,p_m$ on $\mathbb{C}^d$,
  > $$\|\ell_e\,p_2\cdots p_m\|^2+\operatorname{per}\operatorname{Gram}(p_2,\dots,p_m)\ \ge\ \operatorname{per}\operatorname{Gram}(\ell_e^2,p_2,\dots,p_m),$$
  > that is, $\mathrm{D1}_e(p_2,\dots,p_m)\ge 0$. We write $\mathrm{D1}^{\mathrm{gen}}(m)$ for the same statement with $p_2,\dots,p_m$ arbitrary quadrics.
- **Standalone open question (line 348):**
  > $\mathrm{D1}^{\mathrm{gen}}(2)$ and $\mathrm{D1}^{\mathrm{gen}}(3)$ hold (Proposition~\ref{prop:D1props}(a)). $\mathrm{D1}(4)$ holds, in the stronger form in which only one of $p_2,p_3,p_4$ is required to have rank $\le 2$ (Corollary~\ref{cor:D14}). **We do not know whether $\mathrm{D1}^{\mathrm{gen}}(4)$ holds when all three quadrics have rank $\ge 3$**, and for $m\ge 5$ the conjecture is unresolved.
- **No implicit dimension or rank restriction:** $d$ is explicitly universally quantified (`For every $d$`). Moreover, line 367 (`prop:D1props(b)`) explicitly observes that $\mathrm{D1}^{\mathrm{gen}}(m)$ implies $\|q_2\cdots q_m\|^2 \ge \operatorname{per}\operatorname{Gram}(q_2,\dots,q_m)$ via adjoining an orthogonal direction $e=e_{d+1}$, and line 408 (`rem:H1gen`) speculates that keeping $T_2$ "is what saves $\mathrm{D1}^{\mathrm{gen}}(4)$" — refuted by this counterexample.
- **All three witness quadrics have rank $100002 \ge 3$:** in coordinates $(u,x,y,z_1,\dots,z_{100000})$, the symmetric matrices of $a = R - 60xy$, $b = R + 60(x^2+xy)$, $c = R + 60(y^2+xy)$ are each $0 \oplus I_{100000} \oplus B_j$ with $2\times 2$ blocks
  $$B_a = \begin{pmatrix}0 & -30\\-30 & 0\end{pmatrix},\quad B_b = \begin{pmatrix}60 & 30\\30 & 0\end{pmatrix},\quad B_c = \begin{pmatrix}0 & 30\\30 & 60\end{pmatrix},$$
  all having $\det B_j = -900 \ne 0$. Hence $\operatorname{rank}(a)=\operatorname{rank}(b)=\operatorname{rank}(c)=100002 \ge 3$.
- **Authorization:** Matches `SPEC.md` Rule 3 explicitly permitting resolution of the standalone open question $\mathrm{D1}^{\mathrm{gen}}(4)$.

**Verdict (Rule 1 & 3):** **PASS**

---

## 2. Pillar A — Formal Verification Audit (`Solution_Full.lean`)

Read [Solution_Full.lean](file:///Users/duanhe/Desktop/tokenmaxxing/research/math/conjectures/c35_prabha_pattekar_D1/Solution_Full.lean) in full (511 lines) and compared every definition line-by-line against `note.tex`:

| Concept | `note.tex` definition | `Solution_Full.lean` definition | Match |
|---|---|---|---|
| Linear form | $\ell_v(z) = \sum_i v_i z_i$ (l. 104) | `def ell e := ∑ i, C (e i) * X i` (l. 32) | Exact |
| Unit vector | $\langle e,e\rangle = \sum_i e_i\overline{e_i} = 1$ (l. 104) | `(∑ i, e i * conj (e i)) = 1` (l. 41) | Exact |
| Fischer pairing | $\langle f,g\rangle = \sum_\alpha \alpha!\,f_\alpha \overline{g_\alpha}$ (l. 106) | `weight m = ∏ i, (Nat.factorial (m i) : ℂ)`; `fischer p q = (AddMonoidAlgebra.coeff p).sum fun m a => a * weight m * conj (coeff m q)` (l. 25–30) | Exact |
| Normalization checks | $\langle z_1^2,z_1^2\rangle = 2$ (l. 161), $\langle z_1z_2,z_1z_2\rangle = 1$ (l. 311), $\|\ell_e^2\|^2 = 2$ (l. 179) | `2! = 2`, `1!·1! = 1`, `square_norm : fischer (X t ^ 2) (X t ^ 2) = 2` (l. 466) | Exact |
| Gram matrix | $\operatorname{Gram}(u_1,\dots,u_n)_{ij} = \langle u_i, u_j\rangle$ (l. 105) | `def gram v := Matrix.of fun i j => fischer (v i) (v j)` (l. 35) | Exact |
| Permanent | $\operatorname{per} G = \sum_\sigma \prod_i G_{i\sigma(i)}$ (l. 168) | Mathlib `Matrix.permanent` | Exact |
| Statement `D1gen4` | Conj. 5.1 with arbitrary quadrics (l. 343–347) | `∀ d e, ‖e‖² = 1 → ∀ a b c, IsHomogeneous 2 → (gram ![ell e ^ 2, a, b, c]).permanent.re ≤ (fischer (ell e * (a * b * c)) (ell e * (a * b * c))).re + (gram ![a, b, c]).permanent.re` (l. 40–46) | Exact |

Key checks:
- **No normalization/factorial discrepancy:** `fischer` uses unnormalized $\alpha!$ weights identically to `note.tex`. `counterexample_values` proves the exact **complex** equalities (not merely `.re`), so comparing `.re` in `D1gen4` is lossless.
- **No circularity or hidden assumptions:** all helper lemmas (`ip_X`, `ip_rad`, `lap_one/two/three`, `rad_norm_*`, `norm_split`, `product_id`, `per_step`, `pad`, `gram_small`, `per_small`, `counterexample_values`, `obstruction`, `not_D1gen4`) are proved directly from Mathlib definitions.
- **Forbidden-token scan:** zero matches for `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`, `opaque`, `extern`, `implemented_by`, `csimp`, or `decide!`.
- **Live Lean 4.33.1 re-compilation** (run in `/Users/duanhe/Desktop/tokenmaxxing/left-to-solve/open-math-agents/.oma/formal-conjectures`):
  - Exit status: `0`, **zero warnings**, **zero errors**.
  - Exact stdout:
    ```
    'PrabhaPattekar.counterexample_values' depends on axioms: [propext, Classical.choice, Quot.sound]
    'PrabhaPattekar.not_D1gen4' depends on axioms: [propext, Classical.choice, Quot.sound]
    ```

**Verdict (Pillar A):** **PASS**

---

## 3. Pillar B — Independent Mathematical & Exact Arithmetic Verification

1. **Symbolic monomial-by-monomial Fischer inner product** (pure Python over $\mathbb{Z}[t]$, independent of radial Laplacian recurrence) verified identically for $r = 1, 2, 3, 4$:
   - $\|uabc\|^2 = 48r(r+2)(r+4) + 40t^2 r(r+2) + 240t^6$
   - $\operatorname{Gram}(a,b,c) = 2rJ + t^2\begin{pmatrix}1 & -1 & -1\\-1 & 3 & 1\\-1 & 1 & 3\end{pmatrix}$
   - $\operatorname{per}\operatorname{Gram}(a,b,c) = 48r^3 + 40r^2t^2 + 12rt^4 + 18t^6$
   - $\operatorname{per}\operatorname{Gram}(u^2,a,b,c) = 2\operatorname{per}\operatorname{Gram}(a,b,c)$
   - $D = 288r^2 + 384r + 80rt^2 - 12rt^4 + 222t^6$
2. **Wick / Gaussian-moment verification** of $\mathbb{E}[|R|^2] = 2r$, $\mathbb{E}[|R^2|^2] = 8r(r+2)$, $\mathbb{E}[|R^3|^2] = 48r(r+2)(r+4)$, $\|x^2+xy+y^2\|^2 = 2! + 1!1! + 2! = 5$, $\|x^2y^2(x+y)^2\|^2 = 4!2! + 4(3!)^2 + 2!4! = 240$: exact match.
3. **Explicit witness $(r, t) = (100000, 60)$, $d = 100003$** (independently re-computed by manual 6-term $3\times 3$ permanent expansion and by re-running `exact_check.py`):
   - `G = [[203600, 196400, 196400], [196400, 210800, 203600], [196400, 203600, 210800]]`
   - $\|uabc\|^2 = 49\,454\,106\,278\,400\,000$
   - $\operatorname{per} G = 49\,456\,391\,808\,000\,000$
   - $\|uabc\|^2 + \operatorname{per} G = 98\,910\,498\,086\,400\,000$
   - $\operatorname{per}\operatorname{Gram}(u^2,a,b,c) = 98\,912\,783\,616\,000\,000$
   - **Gap:** $-2\,285\,529\,600\,000 < 0$.
4. **Checksum integrity:** `shasum -a 256 -c logs/SHA256SUMS` — all 4 files (`Solution_Full.lean`, `exact_check.py`, `paper/proof_prabha_pattekar_D1.tex`, `paper/proof_prabha_pattekar_D1.pdf`) reported `OK`.

**Verdict (Pillar B):** **PASS**

---

## 4. Pillar C — Manuscript & PDF Audit

- Inspected [proof_prabha_pattekar_D1.tex](file:///Users/duanhe/Desktop/tokenmaxxing/research/math/conjectures/c35_prabha_pattekar_D1/paper/proof_prabha_pattekar_D1.tex), [tectonic.log](file:///Users/duanhe/Desktop/tokenmaxxing/research/math/conjectures/c35_prabha_pattekar_D1/logs/tectonic.log), and [.tmp/paper/proof_prabha_pattekar_D1.log](file:///Users/duanhe/Desktop/tokenmaxxing/research/math/conjectures/c35_prabha_pattekar_D1/.tmp/paper/proof_prabha_pattekar_D1.log).
- Build output: 2 pages (`54052` bytes), **0 errors**, **0 warnings**, **0 overfull/underfull diagnostics**.
- Visually inspected both rendered pages of [proof_prabha_pattekar_D1.pdf](file:///Users/duanhe/Desktop/tokenmaxxing/research/math/conjectures/c35_prabha_pattekar_D1/paper/proof_prabha_pattekar_D1.pdf): clean layout, no clipping/overflow, legible equations.
- **Honest scoping:** Title, abstract/intro, conclusion, and [ENDSTATE_DELIVERY.md](file:///Users/duanhe/Desktop/tokenmaxxing/research/math/conjectures/c35_prabha_pattekar_D1/ENDSTATE_DELIVERY.md) all explicitly scope the disproof to $\mathrm{D1}^{\mathrm{gen}}(4)$ and state that the product-restricted $\mathrm{D1}(m)$ and Marcus's block-permanent conjecture remain open.

**Verdict (Pillar C):** **PASS**

---

## 5. Pillar D — Fresh Live 9-Platform Priority Gate (2026-12-30 UTC)

| # | Platform | Method | Findings | Prior resolution of $\mathrm{D1}^{\mathrm{gen}}(4)$? |
|---|---|---|---|---|
| 1 | **arXiv** | Live API (`id_list=2612.27459`, `all:2612.27459`, `Prabha AND Pattekar`, `Fischer AND quadric AND permanent`, latest `block-permanent`) | Only `2612.27459v1` (2026-12-16) and unrelated `2612.37998v1` (chromatic symmetric functions) | **No** |
| 2 | **Zenodo** | Live API (`2612.27459 OR Prabha Pattekar`) | Only original certificate record `25304198` (2026-12-16) and unrelated records | **No** |
| 3 | **GitHub (`gh search repos/code`)** | Live `gh` queries for `2612.27459` (all 50 hits across 11 repos enumerated), `D1gen`, `D1_gen`, `block-permanent`, `marcus permanent` | Only citations/formalizations of `2612.27459` (`lefttosolve2/open-math-agents`, `rainwangphy/aftd*`, `Dugongue/MathProofs`, `desenyon/SolvedMath`, `silverdavi/lieb-rank4-cubic-marcus`, plus unrelated matches). Note: follow-up narrow queries (`D1 gen 2612.27459`, etc.) hit GitHub secondary rate limit 403 after the full 50-hit repo listing had already completed. | **No** |
| 4 | **`lefttosolve2/open-math-agents`** | Live `gh search code` + `gh api` + raw file read | Only `reductions/minc-marcus-block-permanent-inequality.R1.H2.R1.lean` (formalizes the $(3,2)$ case of `2612.27459`). No match in `problems/`. | **No** |
| 5 | **`trureturing` (`www.trureturing.org`)** | Live homepage + full `sitemap.xml` (4,567 URLs) + web search | 0 matches for `2612.27459`, `Prabha`, `Pattekar`, `D1gen`, or `block-permanent`. | **No** |
| 6 | **`blakestone-x/math`** | Live `gh search code` (`2612.27459`, `Prabha`) | 0 hits for `2612.27459`; 4 hits for `Prabha` are all `Prabhakar` (unrelated). | **No** |
| 7 | **`isitsolved`** | Live `gh search code` on `isitsolved/journal` + `papers/` listing + web search | 0 hits for `2612.27459`, `D1gen`, or Marcus block-permanent; 1 `Prabha` hit is `Prabhakaran` (crypto). (`isitsolved.org/.com/.ai` returned HTTP 000 directly.) | **No** |
| 8 | **Luminary Research Archive** (`research.luminaryoddities.org/papers`) | Live full index scan | 0 hits for `2612.27459`, `Prabha`, `Pattekar`, `D1gen`, `block-permanent`, `Fischer`; 2 `Marcus` hits are Marcus–Spielman–Srivastava (unrelated). | **No** |
| 9 | **Other trackers (`clopen.solutions/OP-00141/`, `papex.org`, `ChaloupeMusic/lean-proof-index`)** | Live fetch & CSV grep | 0 matches for `2612.27459`, `Prabha`, `Pattekar`, or `D1^{gen}(4)`. | **No** |

*(Additional check: `zxcipo753/block-permanent-dominance-orders-two-four` README confirms Wu–Peng prove Marcus's inequality for block sizes $a\in\{2,4\}$, unrelated to $\mathrm{D1}^{\mathrm{gen}}(4)$.)*

**Verdict (Pillar D):** **PASS** (no prior resolution of $\mathrm{D1}^{\mathrm{gen}}(4)$ found as of 2026-12-30 UTC).

---

## Final Verdict

All four audit pillars and Rules 1–3 pass unconditionally. The Lean 4.33.1 disproof of Prabha–Pattekar's standalone open question $\mathrm{D1}^{\mathrm{gen}}(4)$ matches the source paper's exact Fischer inner product and permanent definitions, uses only `[propext, Classical.choice, Quot.sound]`, is independently verified in exact integer/polynomial arithmetic, is cleanly presented in a 0-warning 2-page PDF with honest scoping, and has no prior resolution across the checked platforms.

ENDSTATE_VERIFIED_AIRTIGHT
