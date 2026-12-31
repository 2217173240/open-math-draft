"""Reproduce the theorem checks and the independent arithmetic and paper."""
from collections import Counter
from pathlib import Path
import hashlib
import os
import re
import shutil
import subprocess
import sys
import tempfile
from assemble import build
from generate_grid import make_grid

root=Path(__file__).resolve().parent
lean=root/"Solution_Full.lean"
project=Path(os.environ.get("LEAN_PROJECT",root)).resolve()
evidence=root/"verification"
evidence.mkdir(exist_ok=True)
tmp=root/"tmp"
tmp.mkdir(exist_ok=True)

def require(ok,message):
    if not ok:
        raise SystemExit(message)

def checked(cmd,cwd,logname):
    print("+",*map(str,cmd),flush=True)
    p=subprocess.run(list(map(str,cmd)),cwd=cwd,stdout=subprocess.PIPE,
                     stderr=subprocess.STDOUT,text=True)
    (evidence/logname).write_text(p.stdout.replace(str(root) + "/", ""))
    if p.returncode:
        print(p.stdout[-12000:],file=sys.stderr)
        raise SystemExit(f"Failed with exit {p.returncode}. See {evidence/logname}")
    return p.stdout

def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

require((project/"lean-toolchain").read_text().strip().endswith(":v4.33.1"),"Need Lean 4.33.1")
source=lean.read_text()
require(source==build(),"Source does not match the modular version")
require((root/"modules"/"Grid.lean").read_text()==make_grid(),"Grid regeneration mismatch")
require(not re.search(r"\b(?:sorry|admit|axiom|native_decide|unsafe|partial|opaque|extern)\b",source),
        "Forbidden declaration or proof device found")
require(not re.search(r"^import (?!Mathlib(?:\.|$))",source,re.M),"Non-mathlib import found")
names=re.findall(r"^#print axioms (\S+)$",source,re.M)
require(len(set(names))==len(names)==len(re.findall(r"^theorem ",source,re.M)),
        "Not every public theorem has a distinct dependency audit")
endpoint="Bouhali.Disk.affine_equality"
require(len(names) == 208 and endpoint in names,"Missing disk theorem")
version=checked(["lake","env","lean","--version"],project,"version.txt").strip()
require("version 4.33.1," in version,"Incorrect Lean version")
output=checked(["lake","env","lean",lean],project,"lean.log")
expected=[f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]" for name in names]
lines=[line.strip() for line in output.splitlines() if line.strip()]
if Counter(lines)!=Counter(expected):
    print("Extra lines",list((Counter(lines)-Counter(expected)).elements())[:8],file=sys.stderr)
    print("Missing lines",list((Counter(expected)-Counter(lines)).elements())[:8],file=sys.stderr)
    raise SystemExit("Lean warning, diagnostic, or unexpected dependency")
print(f"Verified {len(names)} public theorems with exactly the standard three axioms and no diagnostics.")
cert=checked([sys.executable,"-B","certificate.py"],root,"certificate.txt")
require("All rational interval checks passed." in cert,"Rational certificate did not complete")
print(cert.strip())
local=root/".tools"/"tectonic"
tex=os.environ.get("TECTONIC") or (str(local) if local.is_file() else shutil.which("tectonic"))
require(tex,"Set TECTONIC or install the Tectonic executable")
paper=root/"paper"/"proof_bouhali_toeplitz.tex"
pdf=paper.with_suffix(".pdf")
with tempfile.TemporaryDirectory(dir=tmp,prefix="verify-") as work:
    cmd=[tex,"--keep-logs","--outdir",work]
    if os.environ.get("TECTONIC_OFFLINE","0")!="0":
        cmd.append("--only-cached")
    run=checked(cmd+[paper],root,"tectonic.txt")
    texlog=(Path(work)/paper.with_suffix(".log").name).read_text()
    (evidence/"tex-engine.txt").write_text(texlog)
    require(not re.search(r"(?im)(warning:|warnings were issued|overfull|underfull|missing character:|^!)",
                          run+"\n"+texlog),"TeX diagnostics detected")
    built=Path(work)/pdf.name
    require(built.is_file() and built.read_bytes().startswith(b"%PDF-"),"No valid PDF was produced")
    require("(6 pages," in texlog, "Unexpected page count")
    shutil.copyfile(built,pdf)
require(pdf.read_bytes().startswith(b"%PDF-"),"The delivered PDF is unreadable")
status="\n".join([version,endpoint,f"Public theorem audits: {len(names)}",
        "Axioms: propext, Classical.choice, Quot.sound","Lean diagnostics: 0",
        "Independent rational interval certificate: passed","TeX diagnostics: 0",
        *(f"SHA256 {digest(p)}  {p.relative_to(root)}" for p in (lean,paper,pdf))])
(evidence/"status.txt").write_text(status+"\n")
print(status)
