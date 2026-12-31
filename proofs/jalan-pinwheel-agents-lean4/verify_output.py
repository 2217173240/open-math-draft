import hashlib, pathlib, re, sys
source=pathlib.Path(sys.argv[1]).read_text()
log=pathlib.Path(sys.argv[2]).read_text()
forbidden=r'\b(sorry|admit|axiom|unsafe|native_decide|opaque|partial|extern|implemented_by)\b'
if re.search(forbidden,source) or re.search(r'warning:|error(\(|:)',log,re.I):
    raise SystemExit('Source or diagnostic check failed')
expected=re.findall(r'^#print axioms (\S+)',source,re.M)
reported=re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",log)
if not expected or expected!=[name for name, _ in reported]:
    raise SystemExit('Missing or unexpected dependency reports')
for name, deps in reported:
    if {s.strip() for s in deps.split(',') if s.strip()}-{'propext','Classical.choice','Quot.sound'}:
        raise SystemExit(f'Unexpected dependencies for {name}')
print(f'{len(reported)} dependency reports checked')
print('SHA256',hashlib.sha256(source.encode()).hexdigest())
