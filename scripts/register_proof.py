#!/usr/bin/env python3
"""Register or update a verified proof in registry.json and rebuild README.md + docs/index.html."""
from __future__ import annotations

import argparse
import datetime as dt
import json
import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
REGISTRY_PATH = ROOT / "registry.json"


def detect_stats(pkg_dir: pathlib.Path) -> tuple[str, int, int, str, str]:
    lean_path = "Solution_Full.lean"
    lean_file = pkg_dir / lean_path
    if not lean_file.exists():
        cands = sorted(pkg_dir.glob("*.lean"))
        if not cands:
            raise FileNotFoundError(f"No .lean file found in {pkg_dir}")
        lean_file = cands[0]
        lean_path = lean_file.name
    lean_text = lean_file.read_text(encoding="utf-8", errors="ignore")
    lean_lines = len(lean_text.splitlines())
    axiom_reports = len(re.findall(r"^#print axioms\b", lean_text, re.M))

    pdfs = sorted(p.relative_to(pkg_dir).as_posix() for p in pkg_dir.rglob("*.pdf"))
    pdf_path = pdfs[0] if pdfs else ""
    audit_path = "AUDIT_ENDSTATE.md" if (pkg_dir / "AUDIT_ENDSTATE.md").exists() else ""
    return lean_path, lean_lines, axiom_reports, pdf_path, audit_path


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--slug", required=True)
    ap.add_argument("--track", required=True)
    ap.add_argument("--title", required=True)
    ap.add_argument("--authors", required=True)
    ap.add_argument("--arxiv", default="")
    ap.add_argument("--domain", required=True)
    ap.add_argument("--kind", required=True, choices=["Proof", "Disproof", "Classification"])
    ap.add_argument("--summary", required=True)
    ap.add_argument(
        "--priority-status",
        default="verified_open",
        choices=["verified_open", "earlier_announcement", "prior_art_wrs"],
    )
    ap.add_argument("--priority-note", default="No prior public solution located across audited platforms at merge.")
    args = ap.parse_args()

    pkg_dir = ROOT / "proofs" / args.slug
    if not pkg_dir.is_dir():
        raise SystemExit(f"Package directory not found: {pkg_dir}")

    lean_path, lean_lines, axiom_reports, pdf_path, audit_path = detect_stats(pkg_dir)
    data = json.loads(REGISTRY_PATH.read_text(encoding="utf-8"))
    proofs = data["proofs"]

    now = dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    existing = next((p for p in proofs if p["slug"] == args.slug), None)
    entry_id = existing["id"] if existing else (max((p["id"] for p in proofs), default=0) + 1)

    entry = {
        "id": entry_id,
        "track": args.track,
        "slug": args.slug,
        "title": args.title,
        "authors": args.authors,
        "arxiv": args.arxiv,
        "domain": args.domain,
        "kind": args.kind,
        "lean_lines": lean_lines,
        "theorem_reports": axiom_reports,
        "lean_path": lean_path,
        "pdf_path": pdf_path,
        "audit_path": audit_path,
        "merged_at": existing["merged_at"] if existing else now,
        "priority_status": args.priority_status,
        "priority_note": args.priority_note,
        "summary": args.summary,
    }

    if existing:
        proofs[proofs.index(existing)] = entry
    else:
        proofs.append(entry)

    data["meta"]["last_updated"] = now
    data["meta"]["published_count"] = len(proofs)
    REGISTRY_PATH.write_text(json.dumps(data, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")

    subprocess.run([sys.executable, str(ROOT / "scripts" / "build_index.py")], check=True)


if __name__ == "__main__":
    main()
