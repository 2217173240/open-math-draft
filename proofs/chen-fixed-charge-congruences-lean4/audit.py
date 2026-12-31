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
require(sha256(proof.read_bytes()).hexdigest() == "481e421d5cab260dbb04eb20fd607e1acb3bb5ae91689d599520e8603da697c8", "Source differs from the audited proof")
src = proof.read_text()
imports = re.findall(r"^import\s+(\S+)", src, re.M)
require(imports and all(i == "Mathlib" or i.startswith("Mathlib.") for i in imports), "Unexpected import")
require(not re.search(r"\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|opaque|partial|extern|implemented_by|ofReduceBool|ofReduceNat|run_tac|elab)\b", src), "Unexpected declaration or proof shortcut")
want = re.findall(r"^#print axioms (\S+)$", src, re.M)
ref = Path("verification/expected-axioms.txt")
require(sha256(ref.read_bytes()).hexdigest() == "1855d44a8b06d79923f67a236bb062c1cd7a4f782870b5bb4fdec8c4073de1e6", "Reference output has changed")
lines = ref.read_text().splitlines()
require(len(lines) == len(want) == 112, "Wrong number of reports")
names = set()
for name, line in zip(want, lines):
    match = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", line)
    require(match and (match[1] == name or match[1].endswith("." + name)), line)
    require(match[1] not in names, "Repeated report")
    names.add(match[1])
    deps = match[2].split(", ") if match[2] else []
    require(set(deps) <= {"propext", "Classical.choice", "Quot.sound"}, line)
declared = re.findall(r"^(?:theorem|lemma) ([\w.]+)",src,re.M)
require(sorted(declared) == sorted(want), "Missing theorem report")
require({"Chen43.Canon.canonical_sufficiency", "Chen43.Transport.actual_transfer", "Chen43.Transport.chen_necessity", "Chen43.Transport.chen_43"} <= names, "Missing direction of the equivalence")
require("Congruence p k j δ ↔ Canonical p k j δ" in src, "Wrong classification")
if sys.argv[1] == "source":
    sys.exit(0)
require(Path("verification/lean.log").read_bytes() == ref.read_bytes(), "Unexpected Lean diagnostics")
def check_log(text):
    # The literal infwarerr package description names the kinds of messages it handles.
    metadata = "Package: infwarerr 2019/12/03 v1.5 Providing info/warning/error messages (HO)"
    records = "\n".join(line for line in text.splitlines() if line != metadata)
    return not re.search(r"warning|overfull|underfull|missing character|undefined reference|(^|\s)error[:! ]|^!", records, re.I | re.M)

for path in (Path("verification/tectonic.log"), Path("paper/transport.log")):
    require(check_log(path.read_text()), f"Inspect {path}")
require("(9 pages," in Path("paper/transport.log").read_text(), "Unexpected page count")
pdf = Path("paper/transport.pdf").read_bytes()
require(pdf.startswith(b"%PDF-") and pdf.rstrip().endswith(b"%%EOF"), "Incomplete PDF")
print("PASS. 112 dependency reports and 9 pages checked.")
