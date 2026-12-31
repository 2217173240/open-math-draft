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
require(sha256(proof.read_bytes()).hexdigest() == "d9d52fa91f86b40843bf02f37156a7012fa54f08c70676cf0cf2c63f5c9ec8bb", "Source differs from the audited proof")
src = proof.read_text()
imports = re.findall(r"^import\s+(\S+)", src, re.M)
require(imports and all(i == "Mathlib" or i.startswith("Mathlib.") for i in imports), "Unexpected import")
require(not re.search(r"\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|opaque|partial|extern|implemented_by|ofReduceBool|ofReduceNat|run_tac|elab)\b", src), "Unexpected declaration or proof shortcut")
want = re.findall(r"^#print axioms (\S+)$", src, re.M)
ref = Path("verification/expected-axioms.txt")
require(sha256(ref.read_bytes()).hexdigest() == "b904babcdbde50c9c4dc163f08fa08d3ba604e4376bee1ad434eef603cc8f834", "Reference output has changed")
lines = ref.read_text().splitlines()
require(len(lines) == len(want) == 109, "Wrong number of reports")
names = set()
for name, line in zip(want, lines):
    match = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", line)
    require(match and (match[1] == name or match[1].endswith("." + name)), line)
    require(match[1] not in names, "Repeated report")
    names.add(match[1])
    deps = match[2].split(", ") if match[2] else []
    require(set(deps) <= {"propext", "Classical.choice", "Quot.sound"}, line)
require("DistinctSums.lu_wang_zhang" in names, "Missing main result")

if sys.argv[1] == "source":
    sys.exit(0)
require(Path("verification/lean.log").read_bytes() == ref.read_bytes(), "Unexpected Lean diagnostics")
for path in (Path("verification/tectonic.log"), Path("paper/distinct_sums.log")):
    require(not re.search(r"warning|overfull|underfull|missing character|undefined reference|(^|\s)error[:! ]|^!", path.read_text().replace("Package: infwarerr 2019/12/03 v1.5 Providing info/warning/error messages (HO)", ""), re.I | re.M), f"Inspect {path}")
require("(13 pages," in Path("paper/distinct_sums.log").read_text(), "Unexpected page count")
pdf = Path("paper/distinct_sums.pdf").read_bytes()
require(pdf.startswith(b"%PDF-") and pdf.rstrip().endswith(b"%%EOF"), "Incomplete PDF")
print("PASS. 109 dependency reports and 13 pages checked.")
