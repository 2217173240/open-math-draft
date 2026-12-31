"""Reject incomplete Lean or TeX runs, hidden dependencies and proof shortcuts."""
import re
from pathlib import Path

root = Path(__file__).resolve().parent
logs = root / "verification"
source = (root / "Solution_Full.lean").read_text()
forbidden = r"\b(?:sorry|admit|axiom|native_decide|unsafe|partial|opaque|extern|sorryAx)\b"
if re.search(forbidden, source):
    raise SystemExit("Unexpected declaration or shortcut in Solution_Full.lean")
imports = re.findall(r"^\s*import\s+(\S+)", source, flags=re.M)
if not imports or any(not x.startswith("Mathlib.") for x in imports):
    raise SystemExit("Unexpected Lean import")
names = re.findall(r"^theorem\s+(\w+)", source, flags=re.M)
if names != ["mahler_convergence", "shift_identity", "han_D1"]:
    raise SystemExit("Unexpected public theorem list " + repr(names))
if re.findall(r"^#print axioms (\w+)", source, flags=re.M) != names:
    raise SystemExit("Missing theorem dependency report")
out = (logs / "lean.log").read_text().splitlines()
expected = [f"'HanD1.{n}' depends on axioms: [propext, Classical.choice, Quot.sound]" for n in names]
if out != expected:
    raise SystemExit("Unexpected diagnostic or axiom in the Lean log")
for path in [logs / "tectonic.log", root / "paper/proof_han_D1.log"]:
    if re.search(r"warning|overfull|underfull|missing character|(^|\s)error[:! ]",
                 path.read_text(), flags=re.I | re.M):
        raise SystemExit("Inspect " + str(path))
pdf = (root / "paper/proof_han_D1.pdf").read_bytes()
if not pdf.startswith(b"%PDF-") or not pdf.rstrip().endswith(b"%%EOF"):
    raise SystemExit("Incomplete PDF")
if not re.search(r"\(6 pages,", (root / "paper/proof_han_D1.log").read_text()):
    raise SystemExit("Unexpected page count")
print("PASS. All three public theorems have exactly the three standard dependencies.")
print("PASS. The Lean and Tectonic logs contain no warnings. The paper has six pages.")
