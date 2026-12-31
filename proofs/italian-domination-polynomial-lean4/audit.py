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
require(sha256(proof.read_bytes()).hexdigest() == "d1ad03df15d773b8792f0e866fb8032b5201e9800f75a6cf303742df183590d7", "Source differs from the audited proof")
src = proof.read_text()
imports = re.findall(r"^import\s+(\S+)", src, re.M)
require(imports and all(i == "Mathlib" or i.startswith("Mathlib.") for i in imports), "Unexpected import")
require(not re.search(r"\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|opaque|partial|extern|implemented_by|ofReduceBool|ofReduceNat|run_tac|elab)\b", src), "Unexpected declaration or proof shortcut")
want = re.findall(r"^#print axioms (\S+)$", src, re.M)
ref = Path("verification/expected-axioms.txt")
require(sha256(ref.read_bytes()).hexdigest() == "7371459c33b17591390fb3f37e289d94dfdf78c14066ac5310feaf558771b2b2", "Reference output has changed")
lines = ref.read_text().splitlines()
require(len(lines) == len(want) == 8, "Wrong number of reports")
names = set()
for name, line in zip(want, lines):
    match = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", line)
    require(match and (match[1] == name or match[1].endswith("." + name)), line)
    require(match[1] not in names, "Repeated report")
    names.add(match[1])
    deps = match[2].split(", ") if match[2] else []
    require(set(deps) <= {"propext", "Classical.choice", "Quot.sound"}, line)
declared = re.findall(r"^theorem (\S+)", src, re.M)
require(len(declared) == len(want) and sorted(t.split(".")[-1] for t in declared) == sorted(t.split(".")[-1] for t in want), "Some theorem reports are missing")
require("Italian.collision_iff" in names, "Missing endpoint")
if sys.argv[1] == "source":
    sys.exit(0)
require(Path("verification/lean.log").read_bytes() == ref.read_bytes(), "Unexpected Lean diagnostics")
def check_log(text):
    # The literal infwarerr package description names the kinds of messages it handles.
    metadata = "Package: infwarerr 2019/12/03 v1.5 Providing info/warning/error messages (HO)"
    records = "\n".join(line for line in text.splitlines() if line != metadata)
    return not re.search(r"warning|overfull|underfull|missing character|undefined reference|(^|\s)error[:! ]|^!", records, re.I | re.M)

for path in (Path("verification/tectonic.log"), Path("paper/italian.log")):
    require(check_log(path.read_text()), f"Inspect {path}")
require("(8 pages," in Path("paper/italian.log").read_text(), "Unexpected page count")
pdf = Path("paper/italian.pdf").read_bytes()
require(pdf.startswith(b"%PDF-") and pdf.rstrip().endswith(b"%%EOF"), "Incomplete PDF")
print("PASS. 8 dependency reports and 8 pages checked.")
