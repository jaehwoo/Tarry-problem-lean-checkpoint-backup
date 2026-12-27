"""II1578–1590. Compare physical residual gains with the actual finite certificates."""
from pathlib import Path
from math import comb
from itertools import product
from fractions import Fraction as F
import json, re
base=Path(__file__).resolve().parent
def get(name):
    return next(p/name for p in (base,base.parent/'proof',base.parent/'phys',base.parent/'parent',base.parent.parent/'he'/'src') if (p/name).is_file())
ids=dict(Mf=10,Pf=12,Cf=14,Pa=15,Ce=16,Me=17,Le=19,Cb=20,Md=21,Cd=22)
for k,pr,tail,wrong,retained in [(9,'HN',518,471,551)]:
    data=get(pr+'Data.lean').read_text()
    gains=get(pr+'Compare.lean').read_text().split('def Model.gain')[1].split('def Model.diag')[0]
    cases=json.loads(get(f'regular_degree_{k}_lifted_certificates.json').read_text())['cases']
    c=comb(k+3,4)
    assert len(cases)==22 and 2*6**(3*c)<=2**3900
    r={}
    for n in range(10,23):
        case=cases[n-1]
        rows=case['certificates'][0]['rows']
        assert len(rows)==comb(k+3,3)-1
        R=[sum(a[j] for _,a in rows) for j in range(3)]
        assert R==case['certificates'][0]['R'] and sum(R)+3*c<=3000
        r[n]=[c-a for a in R]
    for i,j in [(10,11),(12,13),(17,18)]:
        assert r[i]==r[j]
        assert sorted((z,tuple(u)) for z,u in cases[i-1]['certificates'][0]['rows'])==sorted((z,tuple(u)) for z,u in cases[j-1]['certificates'][0]['rows'])
    for model,i in ids.items():
        assert re.search(r'\| \.'+model+r' => '+str(i)+r'\b',data)
        a,b,d=r[i]
        expected={'Mf':(a+d,0,0,0),'Pf':(a+d,b,0,a),'Cf':(d,a+b,0,a),'Pa':(2*a+b,0,0,d),
          'Me':(a+b,0,0,a+d),'Le':(a+b+d,a,-d,0),'Ce':(a,a+b,0,a+b+d),
          'Cb':(a,a+b,0,a+b+d),'Md':(a+b,0,0,b+d),'Cd':(a+b,a,0,a+b+d)}[model]
        line=next(s for s in gains.splitlines() if '.'+model+',' in s).split('=>')[1]
        powers=dict(re.findall(r'([HUVW])\^(\d+)',line))
        assert tuple((-1 if '/'+x in line else 1)*int(powers.get(x,'0')) for x in 'HUVW')==expected,(k,model,expected)
    assert sum(r[16][:2])-6==wrong<tail<retained==sum(r[20][:2])-6
    assert sum(r[19][:2])-9==526
    a,b,d=r[20]
    assert (a-6,a+b-6,a+b+d-6)==(307,551,211)
    assert a-6+a+b+d-6==518
    for H in [F(1),F(3,2),F(2),F(17)]:
        assert (H**2)**6/((H**2)**a*H**b*H**d)==H**-tail
    print(f'PASS k={k}, χ={c}, 13 residual rows, 10 characters. Case 19 gives 526. Case 20 equality {tail}. At (0,1,0) case 20 gives {retained}, substituting case 16 gives {wrong}.')
