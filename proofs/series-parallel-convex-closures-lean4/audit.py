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
require(sha256(proof.read_bytes()).hexdigest() == "2df7d8ef941c07421145140565bc8f35fdb5d871f6087be23c6783bca6052341", "Source differs from the audited proof")
src = proof.read_text()
imports = re.findall(r"^import\s+(\S+)", src, re.M)
require(imports and all(i == "Mathlib" or i.startswith("Mathlib.") for i in imports), "Unexpected import")
require(not re.search(r"\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|opaque|partial|extern|implemented_by|ofReduceBool|ofReduceNat|run_tac|elab)\b", src), "Unexpected declaration or proof shortcut")
want = re.findall(r"^#print axioms (\S+)$", src, re.M)
ref = Path("verification/expected-axioms.txt")
require(sha256(ref.read_bytes()).hexdigest() == "dc75485ecf2c1d675fb45df8015513fd275b6e1ea4295b6e9aadfae3d9eaa046", "Reference output has changed")
lines = ref.read_text().splitlines()
require(len(lines) == len(want) == 15, "Wrong number of reports")
names = set()
for name, line in zip(want, lines):
    match = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", line)
    require(match and (match[1] == name or match[1].endswith("." + name)), line)
    require(match[1] not in names, "Repeated report")
    names.add(match[1])
    deps = match[2].split(", ") if match[2] else []
    require(set(deps) <= {"propext", "Classical.choice", "Quot.sound"}, line)
declared = re.findall(r"^theorem (\S+)", src, re.M)
require(sorted(want) == sorted("ConvexSP." + name for name in declared), "Missing theorem report")
require({"ConvexSP.source_distinguishes", "ConvexSP.Phi_iso", "ConvexSP.reconstruct", "ConvexSP.source_eq"} <= names, "Missing classification or source bridge")

if sys.argv[1] == "source":
    sys.exit(0)
require(Path("verification/lean.log").read_bytes() == ref.read_bytes(), "Unexpected Lean diagnostics")
def check_log(text):
    # The literal infwarerr package description names the kinds of messages it handles.
    metadata = "Package: infwarerr 2019/12/03 v1.5 Providing info/warning/error messages (HO)"
    records = "\n".join(line for line in text.splitlines() if line != metadata)
    return not re.search(r"warning|overfull|underfull|missing character|undefined reference|(^|\s)error[:! ]|^!", records, re.I | re.M)

for path in (Path("verification/tectonic.log"), Path("paper/closures.log")):
    require(check_log(path.read_text()), f"Inspect {path}")
require("(4 pages," in Path("paper/closures.log").read_text(), "Unexpected page count")
pdf = Path("paper/closures.pdf").read_bytes()
require(pdf.startswith(b"%PDF-") and pdf.rstrip().endswith(b"%%EOF"), "Incomplete PDF")
print("PASS. 15 dependency reports and 4 pages checked.")
