"""Check the correspondence of named theorem declarations, axiom queries and logs."""
from pathlib import Path
import re
root=Path(__file__).resolve().parent.parent
allowed={'propext','Classical.choice','Quot.sound'}
n=q=free=0
for p in sorted((root/'proof').glob('HL*.lean')):
    s=p.read_text()
    thms=re.findall(r'^(?:@\[[^\n]*\] +)?(?:(?:private|protected|noncomputable) +)?(?:theorem|lemma) +([^\s(:]+)',s,re.M)
    queries=re.findall(r'^#print axioms (.*)',s,re.M)
    assert all(any(name==th or name.endswith('.'+th) for name in queries) for th in thms),p
    log=(root/'logs/current'/p.with_suffix('.log').name).read_text()
    assert not re.search(r'error:|warning:|sorryAx|ofReduceBool|ofReduceNat',log),p
    results=re.findall(r"'([^']+)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)",log,re.S)
    assert len(results)==len(queries),(p,len(results),len(queries))
    for name,(full,axioms) in zip(queries,results):
        assert full==name or full.endswith('.'+name),(p,name,full)
        if axioms:assert set(''.join(axioms.split()).split(','))<=allowed,(p,name,axioms)
        else:free+=1
    n+=len(thms)
    q+=len(queries)
assert n==2496 and q==2499
print('PASS',n,'theorem or lemma declarations,',q,'matching queries,',free,'axiom-free results')
