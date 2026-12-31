"""Static inventory of the single file and dependency/log checks, with optional fresh comparison.
Run with python3 -B inspect_proof.py [new-replay-directory] from this directory.
"""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import re,sys

if not __debug__: raise SystemExit("assertions required")
base=Path(__file__).resolve().parents[1]
src=(base/"Solution_Full.lean").read_text()
assert len(src.splitlines())==6368
for p in ["Solution_Full.lean","paper/proof_bouhali_toeplitz.tex","paper/proof_bouhali_toeplitz.pdf"]:
    h=sha256((base/p).read_bytes()).hexdigest()
    assert ("SHA256 "+h+"  "+p) in (base/"verification/status.txt").read_text().splitlines()
    print(h,p)
for word in """sorry sorryAx admit axiom native_decide unsafe partial opaque extern
    run_tac run_cmd macro syntax elab initialize builtin_initialize implemented_by
    irreducible_def compiler_override nonrec instance attribute exact? bypassTrust
    Lean.ofReduceBool Lean.ofReduceNat""".split():
    assert not re.search(r"(?<!\w)"+re.escape(word)+r"(?!\w)",src),word
assert not any(c in src for c in "\u202a\u202b\u202c\u202d\u202e\u2066\u2067\u2068\u2069")
assert "/-" not in re.sub(r"/-.*?-/","",src,flags=re.S)
strip=lambda m:"\n"*m[0].count("\n")
text=re.sub(r"/-.*?-/",strip,src,flags=re.S)
imports=[]
theorems={}
commands=[]
ns=[]
options=[]
private=0
for line,tx in enumerate(text.splitlines(),1):
    s=tx.strip()
    if not s: continue
    if tx.startswith(" "):
        assert not s.startswith(("#","set_option ","theorem ","lemma ","private theorem ","import ")),line
        continue
    if s.startswith("import "):
        assert re.fullmatch(r"import Mathlib[.][\w.]+",s)
        imports.append(s)
    elif s.startswith("set_option "):
        assert re.fullmatch(r"set_option max(?:Heartbeats|RecDepth) \d+(?: in)?",s)
        options.append(s)
    elif s=="noncomputable section": ns.append("")
    elif s.startswith("namespace "): ns.append(s.split()[1])
    elif s.startswith("end"): assert ns.pop()==s[3:].strip()
    elif s.startswith("theorem "):
        name=".".join([x for x in ns if x]+[s.split()[1]])
        assert name not in theorems
        theorems[name]=line
    elif s.startswith("private theorem "): private+=1
    elif s.startswith("#print axioms "): commands.append(s.split()[2])
    else: assert re.match(r"(?:private )?(?:abbrev|def|open|structure) ",s),(line,s)
assert not ns and len(imports)==len(set(imports))==24 and len(options)==4
assert len(theorems)==208 and list(theorems)==commands
print("Mathlib module count",len(imports),"public theorems",len(theorems),"private theorems",private)
print("Permitted resource settings:",options)
# Generated portions: every line must be a literal leaf, a comparison, a branch or a declaration.
for ix,s in enumerate(src.splitlines()[3520:4357],3521):
    assert re.fullmatch(r"(?:|(?:private def slab\d+|def table) \(x : ℕ\) : Pack :=|if x < \d+ then|slab\d+ x|else|⟨(?:⟨\d+,\d+⟩,){3}⟨\d+,\d+⟩⟩)",s.strip()),(ix,s)
expected=Counter(theorems.keys())
for i,root in enumerate([base]+[Path(p) for p in sys.argv[1:]]):
    logs=root/"verification"
    axioms=Counter()
    for entry in (logs/"lean.log").read_text().splitlines():
        match=re.fullmatch(r"'([^']+)' depends on axioms: \[propext, Classical.choice, Quot.sound\]",entry)
        assert match,entry
        axioms[match[1]]+=1
    assert axioms==expected
    assert "version 4.33.1," in (logs/"version.txt").read_text()
    for name in ("tectonic.txt","tex-engine.txt"):
        lines=(logs/name).read_text().splitlines()
        for s in lines:
            if "Providing info/warning/error messages" in s: continue
            assert not re.search(r"warning|error\b|fatal|overfull|underfull|^!|undefined|missing character|rerun to get|missing reference",s,re.I),s
    print(("Delivered" if not i else "Fresh"),"dependency matches",len(axioms),"Lean or TeX diagnostics 0")
    if i:
        for p in ("Solution_Full.lean","paper/proof_bouhali_toeplitz.tex","verification/lean.log","verification/certificate.txt","verification/version.txt"):
            assert (root/p).read_bytes()==(base/p).read_bytes(),p
        print("Replay inputs and Lean, version and certificate outputs byte-identical")
print("Line\tTheorem\tAxioms")
for n,l in theorems.items(): print(l,n,"propext Classical.choice Quot.sound",sep="\t")
