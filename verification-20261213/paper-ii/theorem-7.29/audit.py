"""Enumerate every top-level theorem in these three simple source modules."""
import re,sys
from pathlib import Path
names={}
modules=['RelocatedPath','Pieces','Regression']
for mod in modules:
    ns=[]
    source=Path(mod+'.lean').read_text()
    if re.search(r"\b(?:sorry|admit|sorryAx|axiom|opaque|unsafe|native_decide)\b",source):
        raise SystemExit("Unexpected placeholder or trusted declaration in "+mod)
    for i,line in enumerate(source.splitlines(),1):
        if line.startswith('namespace '): ns.append(line.split()[1])
        if line.startswith('end '):
            assert ns.pop()==line.split()[1]
        if line.startswith('theorem '):
            name='.'.join(ns+[line.split()[1]])
            assert name not in names
            names[name]=(mod,i)
    assert not ns
audit="import Pieces\nimport Regression\n\n"+''.join('#print axioms '+n+'\n' for n in names)
if '--generate' in sys.argv:
    Path('Audit.lean').write_text(audit)
    sys.exit()
assert audit==Path('Audit.lean').read_text()
log=Path(sys.argv[1]).read_text()
out={}
for n,aa in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",log):
    out[n]=set(aa.split(', '))
for n in re.findall(r"'([^']+)' does not depend on any axioms",log):
    out[n]=set()
assert names.keys()==out.keys(),(names.keys()-out.keys(),out.keys()-names.keys())
deps=set().union(*out.values())
assert deps<={'propext','Classical.choice','Quot.sound'},deps
for mod in modules: print(mod, sum(m==mod for m,_ in names.values()), "theorems")
print("Verified axiom inventory for",len(names),"theorems.")
print("Union of axiom sets:",', '.join(sorted(deps)))
