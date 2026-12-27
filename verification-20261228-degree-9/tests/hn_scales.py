"""Checks for II1578–1590. Use the old rows, domains and nets with the lifted data."""
from pathlib import Path
from fractions import Fraction as F
from math import comb
import json, re, sys
root = Path(__file__).resolve().parent
def locate(name):
    return next(d/name for d in [root,root.parent/'src',root.parent/'proof',root.parent/'parent',
        root.parents[1]/'out66'/'tests',root.parents[1]/'out66'/'parent'] if (d/name).is_file())
sys.path.insert(0,str(locate('he_scales.py').parent))
from he_scales import weight, constraints, vertices, feasible, price, dims, data
def read(name):
    return json.loads(locate(name+'.json').read_text())
def affine(coeff, t):
    return coeff[0]+sum(a*b for a,b in zip(coeff[1:],t))
def measures(q):
    n=len(q['bounds'])
    assert n<=3
    B=q['bounds']+[[0,0]]*(3-n)
    for j,(a,b) in enumerate(B):
        u=tuple(int(k==j) for k in range(3))
        yield (*u,b)
        yield (*(-l for l in u),-a)
    for v,c in q['ineq']:
        assert len(v)==n
        yield (*(v+[0]*(3-n)),c)
old=read('regular_degree_8_certificates')['cases']
new=read('regular_degree_9_lifted_certificates')['cases']
ref=read('regular_degree_9_lifted_exact_verification')
assert ref['prime']==1000033 and ref['chi']==comb(12,4)==495
ledger=(867,867,711,811,611,637,533,637,576,570,558,714,708,746,711,626,570,570,526,518,533,614)
assert len(new)==len(old)==len(ref['cases'])==len(ledger)
def test_ledger():
    expected=[]
    for i,(p,q,r) in enumerate(zip(old,new,ref['cases']),1):
        a,=p['certificates']
        b,=q['certificates']
        assert q['name']==r['name']
        assert a['rows']==b['rows'][:164] and len(b['rows'])==219
        assert all(p[k]==q[k] for k in ('model','m','scale','net','bounds','ineq'))
        assert len(q['bounds'])==dims[i-1]
        assert sorted(measures(q))==sorted(constraints(i))
        m=q['m']
        assert m==data[i-1][0] and b['lift_from_degree']==8
        assert len(q['scale'])==3 and all(len(s)==dims[i-1]+1 for s in (*q['scale'],q['net'],b['tail'],r['tail']))
        assert set(range(m))=={t for t,mu in a['rows']}=={t for t,mu in b['rows']}
        R=[sum(mu[j] for t,mu in b['rows']) for j in range(3)]
        assert R==b['R']==r['R']
        def tail(v):
            x,y,z,n=weight(i,*v)
            return sum((495-r)*s for r,s in zip(R,(x,y,z)))-(m-1)*n
        for v in ((0,0,0),(1,0,0),(0,1,0),(0,0,1)):
            assert tuple(affine(s,v) for s in (*q['scale'],q['net']))==weight(i,*v)
            assert tail(v)==affine(b['tail'],v)==affine(r['tail'],v)
        points=vertices(constraints(i))
        assert len(points)==len(r['vertices'])==len(r['tail_values'])
        pairs=sorted((tuple(map(F,v))+(F(0),)*(3-dims[i-1]),F(b)) for v,b in zip(r['vertices'],r['tail_values']))
        assert [(v,tail(v)) for v in points]==pairs
        floor,pt=min((tail(t),t) for t in points)
        assert F(r['minimum_tail'])==ledger[i-1]==floor
        for d in (F(1,97),F(1,3),F(1)):
            assert min(tail(t) for t in vertices(constraints(i),d)) >= floor-4096*d
        if i==20:
            assert R==[182,251,835] and b['tail']==[0,307,551,211]
            assert pt==(1,0,1) and tail(pt)==518 and tail((0,1,0))==551
            assert price(i,8,(0,1,0))==392 and price(i,8,pt)>392
            assert tail(pt)-weight(i,*pt)[3]<518
        expected.append((i,*R,r['det_mod_prime'],int(floor)))
    assert [j for j,f in enumerate(ledger,1) if f==min(ledger)]==[20]
    assert ledger[18]==526>518 and not feasible(constraints(20),(0,0,0))
    return expected

if __name__=='__main__':
    expected=test_ledger()
    s=locate('HNScaleData.lean').read_text()
    assert [(int(i),*map(int,t.split(','))) for i,t in re.findall(r'\| (\d+) => ⟨([0-9, ]+)⟩',s)]==expected
    print('PASS II1578–1590. 22 exact domains and affine costs, 66 slack checks, unchanged sample sets, all 22 ledger rows.')
    print('PASS Case 20. The old witness gives 551. The new witness (1,0,1) gives 518. Case 19 has minimum 526.')

