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
names = ["normalizer_eq_zeta","normalization","full_series","ratio_as_tail","root_spec","theta_spec","ratio_limit","kernel_root","kernel_integral","root_limit","corrected_limit","strict_limsup","not_proposed","disproof"]
if sorted(re.findall(r"^(?:theorem|lemma)\s+(\w+)", src, re.M)) != sorted(names):
    raise SystemExit("Public theorem list changed")
if re.findall(r"^#print axioms (\w+)", src, re.M) != names:
    raise SystemExit("Dependency report list changed")
expected = [f"'SavchenkoPower.{name}' depends on axioms: [propext, Classical.choice, Quot.sound]" for name in names]
if Path("verification/expected-axioms.txt").read_text().splitlines() != expected:
    raise SystemExit("Invalid axiom reference")
if sys.argv[1] == "source":
    sys.exit(0)
if Path("verification/lean.log").read_text().splitlines() != expected:
    raise SystemExit("Unexpected Lean diagnostics")
for path in (Path("verification/tectonic.log"), Path("paper/power-law.log")):
    if re.search(r"warning|overfull|underfull|missing character|undefined reference|(^|\s)error[:! ]|^!", path.read_text(), re.I | re.M):
        raise SystemExit(f"Inspect {path}")
if not re.search(r"\(2 pages,", Path("paper/power-law.log").read_text()):
    raise SystemExit("Unexpected number of pages")
pdf = Path("paper/power-law.pdf").read_bytes()
if not pdf.startswith(b"%PDF-") or not pdf.rstrip().endswith(b"%%EOF"):
    raise SystemExit("Incomplete PDF")
print("PASS. 14 public theorem reports and 2 pages checked.")
