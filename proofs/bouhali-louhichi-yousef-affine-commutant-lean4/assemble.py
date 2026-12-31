"""Assemble the module sources into one independent Lean file and audit list."""
from pathlib import Path
import re,sys
ROOT=Path(__file__).resolve().parent
SOURCES="Mellin Obstructions Moments Below Convolution Trace Constant Three Bounds Grid Numeric Matrix Responses Exceptional Affine Symbols Disk".split()
def build():
    imports=[]
    parts=[]
    public=[]
    for src in SOURCES:
        t=(ROOT/"modules"/(src+".lean")).read_text()
        for mod in re.findall(r"^import (\S+)",t,re.M):
            if mod.startswith("Mathlib.") and mod not in imports: imports.append(mod)
            if not mod.startswith("Mathlib.") and mod not in SOURCES: raise ValueError(mod)
        t=re.sub(r"^import .*\n|^#print axioms .*\n","",t,flags=re.M).strip()
        ns=re.search(r"^namespace (\S+)",t,re.M)[1]
        names=re.findall(r"^theorem (\S+)",t,re.M)
        public.extend(ns+"."+name for name in names)
        if src!="Grid":
            if not t.endswith("end "+ns):t+="\n\nend "+ns
            t+="\nend"
        parts.append(f"/-! ## {src} -/\n\n"+t.rstrip())
    header="\n".join("import "+m for m in imports)
    header+="""

/-!
# The right-terminating commutant of a biharmonic Bergman symbol

A self-contained proof for disk functions with normalized area.
The end theorem is Bouhali.Disk.affine_equality. The radial matrix theorem
Bouhali.matrix_affine even allows arbitrary conjugate Taylor sequences.
Bouhali.Three.certified_signs verifies all numerical enclosures through
integer reduction in the kernel. The proof does not import project modules.
-/
"""
    if len(public)!=len(set(public)): raise RuntimeError("duplicate public names")
    return (header+"\n"+"\n\n".join(parts)+"\n\n/-! ## Dependency audit -/\n" +
            "\n".join("#print axioms "+s for s in public)+"\n")
if __name__=="__main__":
    path=ROOT/"Solution_Full.lean"
    s=build()
    if "--check" in sys.argv:
        if s!=path.read_text(): raise SystemExit("The single-file source is not up to date")
    else:
        path.write_text(s)
    print(len(s.splitlines()),"lines,",s.count("#print axioms "),"public theorem audits")
