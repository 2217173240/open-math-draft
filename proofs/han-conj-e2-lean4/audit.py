"""Check the final file, the two Lean dependency reports, and the TeX logs."""
import re
from pathlib import Path

root = Path(__file__).resolve().parent
logs = root / "verification"
source = (root / "Solution_Full.lean").read_text()
forbidden = r"\b(?:sorry|admit|axiom|native_decide|unsafe|partial|opaque|extern|sorryAx)\b"
if re.search(forbidden, source):
    raise SystemExit("Unexpected declaration or proof shortcut in Solution_Full.lean")
names = re.findall(r"^theorem\s+(\w+)", source, flags=re.M)
if names != ["mahler_convergence", "han_E2"]:
    raise SystemExit("Unexpected public theorem list: " + repr(names))
if re.findall(r"^#print axioms (\w+)", source, flags=re.M) != names:
    raise SystemExit("Missing theorem dependency report")
out = (logs / "lean.log").read_text().splitlines()
expected = [f"'HanE2.{n}' depends on axioms: [propext, Classical.choice, Quot.sound]" for n in names]
if out != expected:
    raise SystemExit("Unexpected output, warning, or dependency in Lean log")
for path in [logs / "tectonic.log", root / "paper/proof_han_E2.log"]:
    if re.search(r"warning|overfull|underfull|missing character|(^|\s)error[:! ]",
                 path.read_text(), flags=re.I | re.M):
        raise SystemExit("Inspect " + str(path))
pdf = (root / "paper/proof_han_E2.pdf").read_bytes()
if not pdf.startswith(b"%PDF-") or not pdf.rstrip().endswith(b"%%EOF"):
    raise SystemExit("Incomplete PDF")
if not re.search(r"\(5 pages,", (root / "paper/proof_han_E2.log").read_text()):
    raise SystemExit("Unexpected paper page count")
print("PASS. Both public theorems have exactly the three standard dependencies.")
print("PASS. No Lean or TeX warnings. The paper has five pages.")
