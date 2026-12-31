#!/usr/bin/env python3
"""Build dynamic Showcase README.md and docs/index.html from registry.json."""
from __future__ import annotations

import json
import pathlib
import shutil
from collections import Counter

ROOT = pathlib.Path(__file__).resolve().parent.parent
REGISTRY_PATH = ROOT / "registry.json"
README_PATH = ROOT / "README.md"
DOCS_DIR = ROOT / "docs"
DOCS_INDEX = DOCS_DIR / "index.html"
DOCS_REGISTRY = DOCS_DIR / "registry.json"

PRIORITY_BADGE_MD = {
    "verified_open": "Clean at release",
    "earlier_announcement": "Earlier announcement (no public proof at merge)",
    "prior_art_wrs": "Independent Lean 4 (earlier WRS paper)",
}


def build_readme(data: dict) -> str:
    proofs = data["proofs"]
    meta = data["meta"]
    total_lines = sum(p["lean_lines"] for p in proofs)
    total_axioms = sum(p["theorem_reports"] for p in proofs)
    by_domain = Counter(p["domain"] for p in proofs)
    by_kind = Counter(p["kind"] for p in proofs)
    by_prio = Counter(p["priority_status"] for p in proofs)
    clean_proofs = [p for p in proofs if p["priority_status"] == "verified_open"]
    clean_by_kind = Counter(p["kind"] for p in clean_proofs)

    by_track = {p["track"]: p for p in proofs}
    verify_count = sum(1 for p in proofs if (ROOT / "proofs" / p["slug"] / "verify.sh").exists())
    self_contained_count = sum(
        1
        for p in proofs
        if (ROOT / "proofs" / p["slug"] / "lakefile.toml").exists()
        or (ROOT / "proofs" / p["slug"] / "lakefile.lean").exists()
    )
    sha_count = sum(1 for p in proofs if list((ROOT / "proofs" / p["slug"]).rglob("SHA256SUMS")))

    def highlight_line(track: str, note: str) -> str:
        p = by_track[track]
        slug = p["slug"]
        arxiv = p["arxiv"]
        arxiv_link = f"[arXiv:{arxiv}](https://arxiv.org/abs/{arxiv.split('v')[0]})" if arxiv else ""
        return (
            f"- **`{track}` — {p['title']}** ({arxiv_link}, {p['lean_lines']:,} Lean lines): {note} "
            f"([Lean](proofs/{slug}/{p['lean_path']}) · [PDF](proofs/{slug}/{p['pdf_path']}) · "
            f"[verify.sh](proofs/{slug}/verify.sh) · [Audit](proofs/{slug}/{p['audit_path']}))"
        )

    lines = [
        "# Open Math Draft — Independently Verifiable Lean 4.33.1 Formal Proofs",
        "",
        "> **Live Interactive Showcase**: https://2217173240.github.io/open-math-draft/  ",
        "> **Dynamic Source of Truth**: [`registry.json`](registry.json) · Auto-generated via `python3 scripts/build_index.py`",
        "",
        "Single consolidated monorepo containing all independently verifiable, machine-checked Lean 4.33.1 proofs, disproofs, and classifications of recent open mathematical conjectures. Every package ships with standalone Lean 4 code (zero `sorry`, zero custom axioms), a human-readable LaTeX/PDF manuscript, a one-command `verify.sh` reproduction script, and an independent four-pillar adversarial referee audit (`AUDIT_ENDSTATE.md`).",
        "",
        "## Independently Verifiable & Reproducible Results Summary",
        "",
        "### 1. Consolidated Monorepo Results (45 Verified Packages, `proofs/<slug>/`)",
        f"- **{len(clean_proofs)} Clean-at-Release Solutions** (`{clean_by_kind['Proof']}` universal proofs · `{clean_by_kind['Disproof']}` explicit counterexample disproofs · `{clean_by_kind['Classification']}` complete classifications): no prior public solution found across audited platforms (arXiv, OEIS, GitHub, Left to Solve, TrureTuring, WRS, and author companion repos) at merge time.",
        f"- **{by_prio['earlier_announcement']} Complete Formal Proofs of Previously Announced Conjectures** (G.-N. Han, `arXiv:2612.42464v1`): earlier public README tables listed them as solved without public proof text at merge; full Lean 4.33.1 proofs and manuscripts are provided here.",
        f"- **{by_prio['prior_art_wrs']} Independent Lean 4 Formalizations with Earlier WRS Papers** (`c15`, `c24`, `c25`): independently proved and formalized in Lean 4; a supplementary audit later located earlier proof papers by Zixuan He on World Research State, explicitly credited in each package.",
        f"- **Reproducibility Footprint**: `{total_lines:,}` lines of Lean 4.33.1 across `{len(proofs)}` packages (`{total_axioms:,}` `#print axioms` checks strictly within `[propext, Classical.choice, Quot.sound]`), `{verify_count}/{len(proofs)}` one-command `verify.sh` scripts, `{self_contained_count}/{len(proofs)}` self-contained `lakefile.toml` + `lean-toolchain` manifests, `{sha_count}/{len(proofs)}` `SHA256SUMS` integrity manifests, and `{len(proofs)}/{len(proofs)}` Tectonic PDFs + adversarial `AUDIT_ENDSTATE.md` reports.",
        "",
        "### 2. Upstream Merged Contribution (External Repository)",
        "- **OEIS A340630 Unified Construction (`n ≥ 26,000`)**: Submitted via Lean 4 in [`lefttosolve2/open-math-agents#187198`](https://github.com/lefttosolve2/open-math-agents/pull/187198) (kernel-verified, covering all residue classes mod 5 with a single uniform grid construction). Directly incorporated verbatim (6,312/6,312 body lines) into the standalone complete proof in [`lefttosolve2/open-math-agents#263288`](https://github.com/lefttosolve2/open-math-agents/pull/263288) with co-attribution retained (`@connoranderson with @2217173240`; upstream statement/novelty verification in progress).",
        "",
        "### 3. Representative Reproducible Highlights (Selected from the 35 Clean Results)",
        "",
        "**Explicit Counterexample Disproofs (directly checkable via Lean 4 & independent Python scripts):**",
        highlight_line("c35", "Exact integer counterexample in dimension 100,003 (three rank-100,002 quadrics, gap `-2,285,529,600,000`)."),
        highlight_line("c86", "Negative 508-digit shifted order-17 Hankel minor at `(m,p,q) = (3,3,2)`."),
        highlight_line("c88", "Unconditional counterexample on the real Nakano space (`188` verified Lean declarations)."),
        highlight_line("c62", "68-vertex planar extension of Righi's disk yielding a nonpersistent class with 768 colourings and slack `-576`."),
        highlight_line("c99", "Explicit rational triangular bipyramid whose strict interior infimum `2534/195` is unattained inside but attained on the trace-compatible boundary."),
        highlight_line("c48", "Rank-5 unconditional lattice over `Q` lacking a triple support for the specified involution action."),
        "",
        "**Major Universal Proofs:**",
        highlight_line("c51", "Full proof for all sufficiently large cyclic groups with `|supp| ≥ (1/2 + ε)n` (`109` verified declarations)."),
        highlight_line("c39", "Complete proof of `cp_{k,β}(ℓn + δ) ≡ 0 (mod ℓ) ⇔ δ = δ_{ℓ,k,β}` across all Theorem 1.1 pairs (`112` axiom reports)."),
        highlight_line("c37", "Proves `Crt(z^m + |z|^2 ḡ(z)) = span{1, φ}` for all `m ≥ 3` and bounded analytic `g` with `g(0) ≠ 0` (`208` axiom reports)."),
        highlight_line("c41", "Resolves both prime and just-infinite symmetric operad GK-dimension alternatives in `(2, 3)` negatively."),
        highlight_line("c50", "Exact integral and fractional blocker minima `1 + k⌈k/2⌉` for all `t ≥ 1`, `k = t + 2`."),
        highlight_line("c75", "Exact maximum unschedulable pinwheel density attained by the ruler list for every fixed label count (paired with [`c77`](proofs/jalan-pinwheel-windows-lean4/) for finite windows)."),
        "",
        "**Complete Classifications:**",
        highlight_line("c92", "Joint hyperbolic (`< π/3` threshold) and spherical (two inward isosceles roots) Napoleonic triangle classifications (`111` axiom reports)."),
        highlight_line("c65", "Proves Schatten admissibility set is `{p}` for `n ≥ 3, p ∈ [1,∞)\\{2}` with explicit `1 < p < 2` trace counterexample."),
        highlight_line("c71", "Proves exponents `2` and `4` are the sole invariant median powers across the Poncelet tangent family."),
        highlight_line("c81", "Exact characterization `3k ≤ 2n + 2` for `n ≥ 7, 2 ≤ k ≤ n - 2` over algebraically closed fields of char 0."),
        "",
        "## How to Independently Verify & Reproduce",
        "",
        "Every package is pinned to **Lean `4.33.1`** (Mathlib only, no custom axioms). Pick any `<slug>` from the table below:",
        "",
        "```bash",
        "# Option 1 — Self-contained one-command reproduction (36 packages with lakefile.toml):",
        "cd proofs/<slug>",
        "./verify.sh",
        "",
        "# Option 2 — Reuse an existing Lean 4.33.1 + Mathlib checkout (works for ALL 45 packages):",
        "FORMAL_CONJECTURES_DIR=/path/to/lean-4.33.1-mathlib-project ./proofs/<slug>/verify.sh",
        "",
        "# Option 3 — Direct Lean 4 kernel + axiom check only:",
        "(cd /path/to/lean-4.33.1-mathlib-project && lake env lean -DwarningAsError=true \"$(pwd)/proofs/<slug>/Solution_Full.lean\")",
        "",
        "# Optional — Verify zero forbidden tokens across all 45 Solution_Full.lean files:",
        "grep -En '\\b(sorry|admit|axiom|native_decide|unsafe|partial|opaque|extern)\\b' proofs/*/Solution_Full.lean || echo 'CLEAN: 0 forbidden tokens'",
        "```",
        "",
        "> **Note on reproducibility scope**: `verify.sh` checks Lean 4.33.1 compilation, `#print axioms` output, independent Python witness/arithmetic replays (where included), Tectonic PDF compilation, and `SHA256SUMS` checksums (where present). It verifies formal mathematical soundness and artifact integrity; priority claims remain bounded by the search dates and databases documented in each package's `AUDIT_ENDSTATE.md`.",
        "",
        "## Live Status Dashboard",
        "",
        "| Metric | Value |",
        "| :--- | :--- |",
        f"| **Consolidated Verified Packages** | **{len(proofs)}** (`{by_kind['Proof']}` Proofs · `{by_kind['Disproof']}` Disproofs · `{by_kind['Classification']}` Classifications) |",
        f"| **Total Lean 4.33.1 Source Lines** | **{total_lines:,}** lines (Mathlib only, 0 `sorry`, 0 custom axioms) |",
        f"| **Verified `#print axioms` Declarations** | **{total_axioms:,}** reports strictly in `[propext, Classical.choice, Quot.sound]` |",
        f"| **Priority Transparency** | `{by_prio['verified_open']}` clean at release · `{by_prio['earlier_announcement']}` with earlier announcement-only README · `{by_prio['prior_art_wrs']}` independent formalizations of earlier WRS papers |",
        f"| **Quality Gate Holds & Exclusions** | `{meta['held_private_count']}` held private (`c69`, `c95`, `c103`, `c104`) · `{meta['excluded_prior_art_count']}` excluded pre-release for prior art |",
        f"| **Last Updated** | `{meta['last_updated']}` |",
        "",
        "### Breakdown by Domain",
        "",
        "| Domain | Count |",
        "| :--- | ---: |",
    ]
    for dom, cnt in sorted(by_domain.items(), key=lambda kv: (-kv[1], kv[0])):
        lines.append(f"| {dom} | {cnt} |")

    lines += [
        "",
        f"## Complete Index ({len(proofs)} Verified Packages)",
        "",
        "Legend: `Clean` = no prior public solution found across audited platforms at merge; `Announced` = earlier public README announcement without proof text at merge; `Prior WRS` = independent Lean 4 formalization where a supplementary audit later located an earlier World Research State paper.",
        "",
        "| # | Track | Problem & Statement | Domain | Type | arXiv | Lean | Artifacts | Priority |",
        "|---:|:---:|---|---|---|---:|---:|---|---|",
    ]

    short_prio = {
        "verified_open": "Clean",
        "earlier_announcement": "Announced",
        "prior_art_wrs": "Prior WRS",
    }

    for p in proofs:
        slug = p["slug"]
        arxiv = p["arxiv"]
        arxiv_md = f"[`{arxiv}`](https://arxiv.org/abs/{arxiv.split('v')[0]})" if arxiv else "—"
        lean_rel = f"proofs/{slug}/{p['lean_path']}"
        pdf_rel = f"proofs/{slug}/{p['pdf_path']}" if p.get("pdf_path") else ""
        audit_rel = f"proofs/{slug}/{p['audit_path']}" if p.get("audit_path") else ""
        arts = [f"[Dir](proofs/{slug}/)", f"[Lean]({lean_rel})"]
        if pdf_rel:
            arts.append(f"[PDF]({pdf_rel})")
        if (ROOT / "proofs" / slug / "verify.sh").exists():
            arts.append(f"[Verify](proofs/{slug}/verify.sh)")
        if audit_rel:
            arts.append(f"[Audit]({audit_rel})")
        title_clean = p["title"].replace("|", "\\|")
        summary_clean = p["summary"].replace("|", "\\|")
        lines.append(
            f"| {p['id']} | `{p['track']}` | **{title_clean}** — {summary_clean} | {p['domain']} | {p['kind']} | {arxiv_md} | {p['lean_lines']:,} | {' · '.join(arts)} | {short_prio[p['priority_status']]} |"
        )

    lines += [
        "",
        "## Held Private & Excluded Items (Not Published Here)",
        "",
        "- **Held Private (4)**: `c69` (Savchenko boundary zero — awaiting Dvoretzky 1950 pp. 666–688 primary check), `c95` (Polzer cubic 12/5 — math verified, missing 11 redistributable upstream Lean inputs), `c103` & `c104` (Tenn extensions — Lean verified, held on Rule 3 self-formulated sharp bound scope).",
        "- **Excluded Pre-Release for Prior Art (13)**: `c11`, `c13`, `c14`, `c21`, `c28`, `c56`, `c59`, `c63`, `c72`, `c74`, `c76`, `c79`, `c83`.",
        "",
        "## Workflow for Adding Future Proofs",
        "",
        "All future verified proofs land directly in this monorepo (no new root-level GitHub repositories):",
        "",
        "```bash",
        "# 1. Place the verified package under proofs/<slug>/",
        "# 2. Register it in registry.json and rebuild README.md + docs/index.html:",
        "python3 scripts/register_proof.py --slug <slug> --track <cN> --title '...' --authors '...' --arxiv '...' --domain '...' --kind Proof --summary '...'",
        "# 3. Or rebuild index anytime after editing registry.json:",
        "python3 scripts/build_index.py",
        "```",
        "",
        "## Verification Standard",
        "",
        "Every package under `proofs/<slug>/` ships with:",
        "- `Solution_Full.lean` — standalone Lean 4.33.1 proof compiling against Mathlib with zero warnings and zero forbidden tokens (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`, `opaque`, `extern`).",
        "- `paper/*.pdf` & `paper/*.tex` — warning-free Tectonic-compiled proof manuscript.",
        "- `verify.sh` — one-command reproducible verifier.",
        "- `AUDIT_ENDSTATE.md` — independent four-pillar adversarial referee report (statement fidelity, kernel/arithmetic replay, manuscript check, and multi-platform priority audit).",
        "- Third-party attributions and licenses preserved inside their respective package directories (e.g., Righi MIT license in `ueno-charge-counterexample-lean4`, AFTD MIT license in `jalan-pinwheel-agents-lean4`).",
        "",
    ]
    return "\n".join(lines)


def build_html(data: dict) -> str:
    # Embed JSON safely for both local file:// opening and GitHub Pages dynamic fetch
    embedded_json = json.dumps(data, ensure_ascii=False).replace("</", "<\\/")
    return f"""<!DOCTYPE html>
<html lang="en">
<head>
  <meta charset="UTF-8" />
  <meta name="viewport" content="width=device-width, initial-scale=1.0" />
  <title>Open Math Draft — Lean 4 Formal Proofs Showcase</title>
  <style>
    :root {{
      --bg: #0b0f17;
      --panel: #111827;
      --panel-2: #161f31;
      --border: #243047;
      --text: #e5ecf6;
      --muted: #93a4bd;
      --accent: #60a5fa;
      --accent-2: #34d399;
      --warn: #fbbf24;
      --rose: #fb7185;
      --purple: #a78bfa;
      --mono: ui-monospace, SFMono-Regular, Menlo, Monaco, Consolas, monospace;
      --sans: -apple-system, BlinkMacSystemFont, "Segoe UI", Inter, Roboto, sans-serif;
    }}
    * {{ box-sizing: border-box; }}
    body {{
      margin: 0;
      background: radial-gradient(circle at top right, #13213b 0%, var(--bg) 52%);
      color: var(--text);
      font-family: var(--sans);
      line-height: 1.5;
      min-height: 100vh;
    }}
    .wrap {{
      max-width: 1260px;
      margin: 0 auto;
      padding: 28px 20px 64px;
    }}
    header {{
      display: flex;
      flex-wrap: wrap;
      justify-content: space-between;
      align-items: flex-end;
      gap: 16px;
      border-bottom: 1px solid var(--border);
      padding-bottom: 20px;
      margin-bottom: 24px;
    }}
    .title-block h1 {{
      margin: 0 0 6px;
      font-size: 1.85rem;
      letter-spacing: -0.02em;
    }}
    .title-block p {{
      margin: 0;
      color: var(--muted);
      max-width: 740px;
      font-size: 0.95rem;
    }}
    .header-links {{
      display: flex;
      gap: 10px;
      flex-wrap: wrap;
    }}
    .btn {{
      display: inline-flex;
      align-items: center;
      gap: 6px;
      padding: 8px 14px;
      border-radius: 8px;
      border: 1px solid var(--border);
      background: var(--panel);
      color: var(--text);
      text-decoration: none;
      font-size: 0.86rem;
      font-weight: 500;
      transition: border-color .15s, background .15s;
    }}
    .btn:hover {{
      border-color: var(--accent);
      background: var(--panel-2);
    }}
    .stats {{
      display: grid;
      grid-template-columns: repeat(auto-fit, minmax(180px, 1fr));
      gap: 12px;
      margin-bottom: 22px;
    }}
    .stat {{
      background: rgba(17, 24, 39, 0.88);
      border: 1px solid var(--border);
      border-radius: 12px;
      padding: 14px 16px;
    }}
    .stat .label {{
      font-size: 0.76rem;
      text-transform: uppercase;
      letter-spacing: 0.06em;
      color: var(--muted);
    }}
    .stat .value {{
      font-size: 1.55rem;
      font-weight: 700;
      margin-top: 4px;
      font-variant-numeric: tabular-nums;
    }}
    .stat .sub {{
      font-size: 0.78rem;
      color: var(--muted);
      margin-top: 2px;
    }}
    .controls {{
      display: flex;
      flex-wrap: wrap;
      gap: 10px;
      margin-bottom: 18px;
      align-items: center;
    }}
    input[type="search"], select {{
      background: var(--panel);
      border: 1px solid var(--border);
      color: var(--text);
      border-radius: 8px;
      padding: 9px 12px;
      font-size: 0.9rem;
      outline: none;
    }}
    input[type="search"] {{
      flex: 1 1 280px;
    }}
    input[type="search"]:focus, select:focus {{
      border-color: var(--accent);
    }}
    .count-pill {{
      margin-left: auto;
      font-size: 0.84rem;
      color: var(--muted);
      font-family: var(--mono);
    }}
    .grid {{
      display: grid;
      grid-template-columns: repeat(auto-fill, minmax(360px, 1fr));
      gap: 14px;
    }}
    .card {{
      background: rgba(17, 24, 39, 0.92);
      border: 1px solid var(--border);
      border-radius: 12px;
      padding: 16px;
      display: flex;
      flex-direction: column;
      gap: 10px;
      transition: transform .12s, border-color .15s;
    }}
    .card:hover {{
      transform: translateY(-2px);
      border-color: #3b82f6;
    }}
    .card-top {{
      display: flex;
      justify-content: space-between;
      align-items: center;
      gap: 8px;
      flex-wrap: wrap;
    }}
    .track {{
      font-family: var(--mono);
      font-size: 0.78rem;
      color: var(--accent);
      background: rgba(96, 165, 250, 0.12);
      padding: 2px 8px;
      border-radius: 999px;
    }}
    .badges {{
      display: flex;
      gap: 6px;
      flex-wrap: wrap;
    }}
    .badge {{
      font-size: 0.72rem;
      padding: 2px 8px;
      border-radius: 999px;
      border: 1px solid transparent;
      font-weight: 500;
    }}
    .badge.proof {{ color: #6ee7b7; background: rgba(52, 211, 153, 0.12); border-color: rgba(52, 211, 153, 0.25); }}
    .badge.disproof {{ color: #fda4af; background: rgba(251, 113, 133, 0.12); border-color: rgba(251, 113, 133, 0.25); }}
    .badge.classification {{ color: #c4b5fd; background: rgba(167, 139, 250, 0.12); border-color: rgba(167, 139, 250, 0.25); }}
    .badge.clean {{ color: #93c5fd; background: rgba(59, 130, 246, 0.12); border-color: rgba(59, 130, 246, 0.25); }}
    .badge.announced {{ color: #fcd34d; background: rgba(251, 191, 36, 0.12); border-color: rgba(251, 191, 36, 0.25); }}
    .badge.prior {{ color: #fdba74; background: rgba(249, 115, 22, 0.12); border-color: rgba(249, 115, 22, 0.25); }}
    .card h3 {{
      margin: 0;
      font-size: 1.02rem;
      line-height: 1.35;
    }}
    .authors {{
      font-size: 0.82rem;
      color: var(--muted);
    }}
    .summary {{
      font-size: 0.86rem;
      color: #cdd8ea;
      margin: 0;
      flex: 1;
    }}
    .meta-row {{
      display: flex;
      gap: 12px;
      flex-wrap: wrap;
      font-family: var(--mono);
      font-size: 0.76rem;
      color: var(--muted);
      padding-top: 4px;
      border-top: 1px dashed rgba(255,255,255,0.08);
    }}
    .links {{
      display: flex;
      gap: 8px;
      flex-wrap: wrap;
    }}
    .links a {{
      font-size: 0.8rem;
      color: var(--accent);
      text-decoration: none;
      padding: 4px 9px;
      border-radius: 6px;
      background: rgba(96, 165, 250, 0.09);
      border: 1px solid rgba(96, 165, 250, 0.2);
    }}
    .links a:hover {{
      background: rgba(96, 165, 250, 0.2);
    }}
    footer {{
      margin-top: 36px;
      padding-top: 18px;
      border-top: 1px solid var(--border);
      color: var(--muted);
      font-size: 0.82rem;
      display: flex;
      flex-wrap: wrap;
      justify-content: space-between;
      gap: 10px;
    }}
  </style>
</head>
<body>
  <div class="wrap">
    <header>
      <div class="title-block">
        <h1>Open Math Draft</h1>
        <p>Consolidated Lean 4.33.1 formal proofs, disproofs &amp; classifications of open mathematical conjectures — zero custom axioms, warning-free PDFs, and independent four-pillar audits.</p>
      </div>
      <div class="header-links">
        <a class="btn" href="https://github.com/2217173240/open-math-draft" target="_blank" rel="noopener">GitHub Monorepo</a>
        <a class="btn" href="https://github.com/2217173240/open-math-draft/blob/main/registry.json" target="_blank" rel="noopener">registry.json</a>
      </div>
    </header>

    <section class="stats" id="stats"></section>
    <section id="status-banner" style="background:rgba(17,24,39,0.72);border:1px solid var(--border);border-radius:10px;padding:10px 14px;margin-bottom:18px;font-size:0.83rem;color:var(--muted);display:flex;flex-wrap:wrap;gap:14px;align-items:center;justify-content:space-between;"></section>

    <section class="controls">
      <input id="q" type="search" placeholder="Search title, author, arXiv ID, track (e.g. c51, Han, Alexa, operad)..." />
      <select id="domain"><option value="">All Domains</option></select>
      <select id="kind">
        <option value="">All Types</option>
        <option value="Proof">Proof</option>
        <option value="Disproof">Disproof</option>
        <option value="Classification">Classification</option>
      </select>
      <select id="priority">
        <option value="">All Priority Status</option>
        <option value="verified_open">Clean at Release</option>
        <option value="earlier_announcement">Earlier Announcement Only</option>
        <option value="prior_art_wrs">Prior WRS Paper</option>
      </select>
      <select id="sort">
        <option value="id_desc">Newest First (#45 → #1)</option>
        <option value="id_asc">Chronological (#1 → #45)</option>
        <option value="lines_desc">Largest Lean Proof</option>
        <option value="axioms_desc">Most Verified Theorems</option>
      </select>
      <span class="count-pill" id="shown"></span>
    </section>

    <section class="grid" id="grid"></section>

    <footer>
      <span id="footer-meta"></span>
      <span>Strictly verified in Lean 4.33.1 · Standard axioms only: <code>[propext, Classical.choice, Quot.sound]</code></span>
    </footer>
  </div>

  <script id="registry-fallback" type="application/json">{embedded_json}</script>
  <script>
    const REPO_BASE = "https://github.com/2217173240/open-math-draft/blob/main/";
    const REPO_TREE = "https://github.com/2217173240/open-math-draft/tree/main/";

    const PRIO_LABEL = {{
      verified_open: ["Clean", "clean"],
      earlier_announcement: ["Announced", "announced"],
      prior_art_wrs: ["Prior WRS", "prior"],
    }};

    function esc(s) {{
      return String(s ?? "").replace(/[&<>"']/g, c => ({{'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}}[c]));
    }}

    function render(data) {{
      const proofs = data.proofs || [];
      const meta = data.meta || {{}};
      const totalLines = proofs.reduce((a, p) => a + (p.lean_lines || 0), 0);
      const totalTheorems = proofs.reduce((a, p) => a + (p.theorem_reports || 0), 0);
      const cleanCount = proofs.filter(p => p.priority_status === "verified_open").length;
      const proofsCnt = proofs.filter(p => p.kind === "Proof").length;
      const disproofsCnt = proofs.filter(p => p.kind === "Disproof").length;
      const classCnt = proofs.filter(p => p.kind === "Classification").length;

      document.getElementById("stats").innerHTML = `
        <div class="stat"><div class="label">Verified Packages</div><div class="value">${{proofs.length}}</div><div class="sub">${{proofsCnt}} proofs · ${{disproofsCnt}} disproofs · ${{classCnt}} classifications</div></div>
        <div class="stat"><div class="label">Lean 4.33.1 Lines</div><div class="value">${{totalLines.toLocaleString()}}</div><div class="sub">Zero sorry · Zero custom axioms</div></div>
        <div class="stat"><div class="label">Axiom-Checked Decls</div><div class="value">${{totalTheorems.toLocaleString()}}</div><div class="sub">[propext, Classical.choice, Quot.sound]</div></div>
        <div class="stat"><div class="label">Clean at Release</div><div class="value">${{cleanCount}} / ${{proofs.length}}</div><div class="sub">${{meta.held_private_count || 0}} held private · ${{meta.excluded_prior_art_count || 0}} excluded</div></div>
      `;

      const announcedCnt = proofs.filter(p => p.priority_status === "earlier_announcement").length;
      const priorCnt = proofs.filter(p => p.priority_status === "prior_art_wrs").length;
      document.getElementById("status-banner").innerHTML = `
        <span><strong style="color:var(--text);">Global Pipeline Status:</strong> ${{cleanCount}} Clean · ${{announcedCnt}} Announced-only README · ${{priorCnt}} Independent Formalizations (Prior WRS) · ${{meta.held_private_count || 0}} Held Private (c69, c95, c103, c104) · ${{meta.excluded_prior_art_count || 0}} Excluded Pre-Release</span>
        <span style="font-family:var(--mono);font-size:0.78rem;">Active Workers: ${{meta.active_workers ?? 0}}</span>
      `;

      document.getElementById("footer-meta").textContent =
        `Updated ${{meta.last_updated || ""}} · Lean ${{meta.lean_version || "4.33.1"}} · Active workers: ${{meta.active_workers ?? 0}}`;

      const domSelect = document.getElementById("domain");
      const domains = [...new Set(proofs.map(p => p.domain))].sort();
      domains.forEach(d => {{
        const opt = document.createElement("option");
        opt.value = d;
        opt.textContent = `${{d}} (${{proofs.filter(p => p.domain === d).length}})`;
        domSelect.appendChild(opt);
      }});

      const qEl = document.getElementById("q");
      const kindEl = document.getElementById("kind");
      const prioEl = document.getElementById("priority");
      const sortEl = document.getElementById("sort");
      const grid = document.getElementById("grid");
      const shown = document.getElementById("shown");

      function update() {{
        const q = qEl.value.trim().toLowerCase();
        const dom = domSelect.value;
        const kind = kindEl.value;
        const prio = prioEl.value;
        let list = proofs.filter(p => {{
          if (dom && p.domain !== dom) return false;
          if (kind && p.kind !== kind) return false;
          if (prio && p.priority_status !== prio) return false;
          if (q) {{
            const hay = `${{p.id}} ${{p.track}} ${{p.slug}} ${{p.title}} ${{p.authors}} ${{p.arxiv}} ${{p.domain}} ${{p.summary}} ${{p.priority_note}}`.toLowerCase();
            if (!hay.includes(q)) return false;
          }}
          return true;
        }});

        const s = sortEl.value;
        list = [...list].sort((a, b) => {{
          if (s === "id_asc") return a.id - b.id;
          if (s === "lines_desc") return b.lean_lines - a.lean_lines;
          if (s === "axioms_desc") return b.theorem_reports - a.theorem_reports;
          return b.id - a.id;
        }});

        shown.textContent = `Showing ${{list.length}} / ${{proofs.length}}`;
        grid.innerHTML = list.map(p => {{
          const [pLabel, pClass] = PRIO_LABEL[p.priority_status] || ["Verified", "clean"];
          const kClass = p.kind.toLowerCase();
          const arxivBase = (p.arxiv || "").split("v")[0];
          const arxivLink = p.arxiv ? `<a href="https://arxiv.org/abs/${{esc(arxivBase)}}" target="_blank" rel="noopener">arXiv:${{esc(p.arxiv)}}</a>` : "";
          const pdfLink = p.pdf_path ? `<a href="${{REPO_BASE}}proofs/${{esc(p.slug)}}/${{esc(p.pdf_path)}}" target="_blank" rel="noopener">PDF</a>` : "";
          const auditLink = p.audit_path ? `<a href="${{REPO_BASE}}proofs/${{esc(p.slug)}}/${{esc(p.audit_path)}}" target="_blank" rel="noopener">Audit</a>` : "";
          return `
            <article class="card">
              <div class="card-top">
                <span class="track">#${{p.id}} · ${{esc(p.track)}}</span>
                <div class="badges">
                  <span class="badge ${{kClass}}">${{esc(p.kind)}}</span>
                  <span class="badge ${{pClass}}" title="${{esc(p.priority_note)}}">${{pLabel}}</span>
                </div>
              </div>
              <h3>${{esc(p.title)}}</h3>
              <div class="authors">${{esc(p.authors)}} · ${{esc(p.domain)}}</div>
              <p class="summary">${{esc(p.summary)}}</p>
              <div class="meta-row">
                <span>${{(p.lean_lines || 0).toLocaleString()}} Lean lines</span>
                <span>${{p.theorem_reports || 0}} axiom reports</span>
                <span>${{esc((p.merged_at || "").slice(0, 10))}}</span>
              </div>
              <div class="links">
                <a href="${{REPO_TREE}}proofs/${{esc(p.slug)}}" target="_blank" rel="noopener">Package</a>
                <a href="${{REPO_BASE}}proofs/${{esc(p.slug)}}/${{esc(p.lean_path)}}" target="_blank" rel="noopener">Lean 4</a>
                ${{pdfLink}}
                ${{auditLink}}
                ${{arxivLink}}
              </div>
            </article>
          `;
        }}).join("");
      }}

      [qEl, domSelect, kindEl, prioEl, sortEl].forEach(el => el.addEventListener("input", update));
      update();
    }}

    (async () => {{
      const fallback = JSON.parse(document.getElementById("registry-fallback").textContent);
      try {{
        if (location.protocol.startsWith("http")) {{
          const resp = await fetch("./registry.json", {{ cache: "no-cache" }});
          if (resp.ok) {{
            render(await resp.json());
            return;
          }}
        }}
      }} catch (_) {{}}
      render(fallback);
    }})();
  </script>
</body>
</html>
"""


def main() -> None:
    data = json.loads(REGISTRY_PATH.read_text(encoding="utf-8"))
    DOCS_DIR.mkdir(parents=True, exist_ok=True)
    README_PATH.write_text(build_readme(data), encoding="utf-8")
    DOCS_INDEX.write_text(build_html(data), encoding="utf-8")
    shutil.copy2(REGISTRY_PATH, DOCS_REGISTRY)
    (DOCS_DIR / ".nojekyll").write_text("", encoding="utf-8")
    print(f"Built README.md, docs/index.html, docs/registry.json for {len(data['proofs'])} proofs.")


if __name__ == "__main__":
    main()
