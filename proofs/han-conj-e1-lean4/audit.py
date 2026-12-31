"""Fail on any warning, extra proof assumption, or unexpected public theorem."""
from pathlib import Path
import re

root = Path(__file__).resolve().parent
logs = root / "verification"
paper = root / "paper" / "proof_han_E1_open"
source = (root / "Solution_Full.lean").read_text()
forbidden = r"\b(?:sorry|admit|axiom|native_decide|unsafe|partial|opaque|extern|sorryAx)\b"
if re.search(forbidden, source):
    raise SystemExit("Forbidden declaration, dependency, or proof shortcut in Lean source")
if any(not name.startswith("Mathlib.") for name in re.findall(r"^import\s+(\S+)",source,re.M)):
    raise SystemExit("The standalone proof may import only Mathlib modules")
public = re.findall(r"^(?:theorem|lemma)\s+(\w+)",source,re.M)
if public != ["mahler_convergence","han_E1"]:
    raise SystemExit("Unexpected public theorem list " + repr(public))
if re.findall(r"^#print axioms (\w+)",source,re.M) != public:
    raise SystemExit("Missing dependency report")
needed = [f"'HanE1.{n}' depends on axioms: [propext, Classical.choice, Quot.sound]" for n in public]
if (logs / "lean.log").read_text().splitlines() != needed:
    raise SystemExit("Unexpected Lean diagnostic or dependency report")
if "Lean (version 4.33.1," not in (logs / "version.txt").read_text():
    raise SystemExit("Wrong Lean version")
for name in (logs / "tectonic.log", paper.with_suffix(".log")):
    if re.search(r"warning|overfull|underfull|missing character|(^|\s)error[:! ]",
                 name.read_text(), re.I | re.M):
        raise SystemExit("Unclean TeX output in " + str(name))
if "(6 pages," not in paper.with_suffix(".log").read_text():
    raise SystemExit("Unexpected number of paper pages")
pdf = paper.with_suffix(".pdf").read_bytes()
if not pdf.startswith(b"%PDF-") or not pdf.rstrip().endswith(b"%%EOF"):
    raise SystemExit("Missing or incomplete PDF")
print("PASS Lean 4.33.1 with exactly the three standard dependencies for each public theorem.")
print("PASS source scan and warning checks. Tectonic produced six pages.")
