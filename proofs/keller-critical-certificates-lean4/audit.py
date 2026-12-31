"""Check the reviewed source, dependencies and typeset paper."""
from pathlib import Path
from hashlib import sha256
import re
import sys
import subprocess

def require(ok, message):
    if not ok:
        raise SystemExit(message)

proof = Path("Solution_Full.lean")
require(sha256(proof.read_bytes()).hexdigest() == "f6d21e4ea8bd8890f22d8f8f540fa1dc7817a0e47f63d755870cc62cd80c91c3", "Source differs from the audited proof")
src = proof.read_text()
imports = re.findall(r"^import\s+(\S+)", src, re.M)
require(imports and all(i == "Mathlib" or i.startswith("Mathlib.") for i in imports), "Unexpected import")
require(not re.search(r"\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|opaque|partial|extern|implemented_by|ofReduceBool|ofReduceNat|run_tac|elab)\b", src), "Unexpected declaration or proof shortcut")
want = re.findall(r"^#print axioms (\S+)$", src, re.M)
ref = Path("verification/expected-axioms.txt")
require(sha256(ref.read_bytes()).hexdigest() == "516c2c106ca97e9e8fc3f08be817e19b01aeb2609a9ff4de0d1c511993d69cfa", "Reference output has changed")
lines = ref.read_text().splitlines()
require(len(lines) == len(want) == 7, "Wrong number of reports")
names = set()
for name, line in zip(want, lines):
    match = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", line)
    require(match and (match[1] == name or match[1].endswith("." + name)), line)
    require(match[1] not in names, "Repeated report")
    names.add(match[1])
    deps = match[2].split(", ") if match[2] else []
    require(set(deps) <= {"propext", "Classical.choice", "Quot.sound"}, line)
require("Keller84.which_graphs" in names, "Missing main result")
require(subprocess.check_output([sys.executable, "-B", "finite.py", "--emit"], text=True) in src, "Fixed witnesses changed")
if sys.argv[1] == "source":
    sys.exit(0)
require(Path("verification/lean.log").read_bytes() == ref.read_bytes(), "Unexpected Lean diagnostics")
for path in (Path("verification/tectonic.log"), Path("paper/certificates.log")):
    require(not re.search(r"warning|overfull|underfull|missing character|undefined reference|(^|\s)error[:! ]|^!", path.read_text(), re.I | re.M), f"Inspect {path}")
require("(6 pages," in Path("paper/certificates.log").read_text(), "Unexpected page count")
pdf = Path("paper/certificates.pdf").read_bytes()
require(pdf.startswith(b"%PDF-") and pdf.rstrip().endswith(b"%%EOF"), "Incomplete PDF")
print("PASS. 7 dependency reports and 6 pages checked.")
