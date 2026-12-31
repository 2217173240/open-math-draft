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
require(sha256(proof.read_bytes()).hexdigest() == "e17e3e085ed08a981501a7420c7d9cd55e6d086fa2cce8ff4e691980d33db587", "Source differs from the audited proof")
src = proof.read_text()
imports = re.findall(r"^import\s+(\S+)", src, re.M)
require(imports and all(i == "Mathlib" or i.startswith("Mathlib.") for i in imports), "Unexpected import")
require(not re.search(r"\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|opaque|partial|extern|implemented_by|ofReduceBool|ofReduceNat|run_tac|elab)\b", src), "Unexpected declaration or proof shortcut")
want = re.findall(r"^#print axioms (\S+)$", src, re.M)
ref = Path("verification/expected-axioms.txt")
require(sha256(ref.read_bytes()).hexdigest() == "1f38be441608e0f7d0e45509aec1f633d3f90059b1cf1a926ad0aea00b626b8c", "Reference output has changed")
lines = ref.read_text().splitlines()
require(len(lines) == len(want) == 188, "Wrong number of reports")
names = set()
for name, line in zip(want, lines):
    match = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", line)
    require(match and (match[1] == name or match[1].endswith("." + name)), line)
    require(match[1] not in names, "Repeated report")
    names.add(match[1])
    deps = match[2].split(", ") if match[2] else []
    require(set(deps) <= {"propext", "Classical.choice", "Quot.sound"}, line)
namespace = None
declared = []
for line in src.splitlines():
    if line.startswith("namespace "):
        require(namespace is None, "Unexpected nested namespace")
        namespace = line.split()[1]
    elif line.startswith("end "):
        require(line == "end " + namespace, "Unexpected namespace end")
        namespace = None
    elif pub := re.match(r"^(?:noncomputable )?(?:def|abbrev|theorem|lemma) (\w+)\b", line):
        require(namespace is not None, "Unqualified public name")
        declared.append(namespace + "." + pub[1])
require(namespace is None and want == declared, "Missing report or wrong declaration order")
require(want[-1] == "LeeSolution.disproof", "Missing negation")
require({"LeeSolution.finite_band", "LeeSolution.band_hlawka", "LeeSolution.counterexample", "LeeSolution.pointwise_disproof", "LeeTransfer.lee", "LeeTransfer.seven_norms"} <= names, "Missing witness or source statement")
require(len([n for n in names if n.endswith("_control")]) == 7, "Missing controls")
require(not re.search(r"\b(macro|set_option|run_cmd)\b", src), "Unexpected custom command")
if sys.argv[1] == "source":
    sys.exit(0)
require(Path("verification/lean.log").read_bytes() == ref.read_bytes(), "Unexpected Lean diagnostics")
def check_log(text):
    # The literal infwarerr package description names the kinds of messages it handles.
    metadata = "Package: infwarerr 2019/12/03 v1.5 Providing info/warning/error messages (HO)"
    records = "\n".join(line for line in text.splitlines() if line != metadata)
    return not re.search(r"warning|overfull|underfull|missing character|undefined reference|(^|\s)error[:! ]|^!", records, re.I | re.M)

for path in (Path("verification/tectonic.log"), Path("paper/lee.log")):
    require(check_log(path.read_text()), f"Inspect {path}")
require("(8 pages," in Path("paper/lee.log").read_text(), "Unexpected page count")
pdf = Path("paper/lee.pdf").read_bytes()
require(pdf.startswith(b"%PDF-") and pdf.rstrip().endswith(b"%%EOF"), "Incomplete PDF")
print("PASS. 188 dependency reports and 8 pages checked.")
