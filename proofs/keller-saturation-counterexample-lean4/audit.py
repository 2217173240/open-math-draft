"""Validate the source, public declarations, exact dependency reports and paper."""
from pathlib import Path
import re
import sys

src = Path("Solution_Full.lean").read_text()
imports = re.findall(r"^import\s+(\S+)", src, re.M)
if not imports or any(not i.startswith("Mathlib.") for i in imports):
    raise SystemExit("Unexpected import")
if re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|opaque|partial|extern|implemented_by|sorryAx|ofReduceBool|ofReduceNat)\b", src):
    raise SystemExit("Unexpected declaration or proof shortcut")
names = ["built_seed","no_generation","far_pairs","admissible_pairs","minimum_three","example_mpgc","obstructed","no_pair","counterexample","disproof","prescribed_disproof","self_seed","without_criticality","counts","no_construction"]
if sorted(re.findall(r"^(?:theorem|lemma)\s+(\w+)", src, re.M)) != sorted(names):
    raise SystemExit("Public theorem list changed")
if re.findall(r"^#print axioms (\w+)", src, re.M) != names:
    raise SystemExit("Dependency report list changed")
expected = [f"'Keller.{name}' depends on axioms: [propext, Classical.choice, Quot.sound]" for name in names]
expected[2] = "\x27Keller.far_pairs\x27 depends on axioms: [propext, Quot.sound]"
if Path("verification/expected-axioms.txt").read_text().splitlines() != expected:
    raise SystemExit("Invalid axiom reference")
if sys.argv[1] == "source":
    sys.exit(0)
if Path("verification/lean.log").read_text().splitlines() != expected:
    raise SystemExit("Unexpected Lean diagnostics")
for path in (Path("verification/tectonic.log"), Path("paper/keller.log")):
    if re.search(r"warning|overfull|underfull|missing character|undefined reference|(^|\s)error[:! ]|^!", path.read_text(), re.I | re.M):
        raise SystemExit(f"Inspect {path}")
if not re.search(r"\(4 pages,", Path("paper/keller.log").read_text()):
    raise SystemExit("Unexpected number of pages")
pdf = Path("paper/keller.pdf").read_bytes()
if not pdf.startswith(b"%PDF-") or not pdf.rstrip().endswith(b"%%EOF"):
    raise SystemExit("Incomplete PDF")
print("PASS. 15 public theorem reports and 4 pages checked.")
