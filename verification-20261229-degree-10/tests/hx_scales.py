"""Checks for II1592 onward. Check the degree-ten rows with the original domains and nets."""
from pathlib import Path
from fractions import Fraction as F
from math import comb
import json, re, sys
root = Path(__file__).resolve().parent
def locate(name):
    return next(d/name for d in [root,root.parent/'src',root.parent/'proof',root.parent/'parent',
        root.parents[1]/'out67'/'tests',root.parents[1]/'out67'/'src'] if (d/name).is_file())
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
old=read('regular_degree_9_lifted_certificates')['cases']
new=read('regular_degree_10_certificates')['cases']
ref=read('regular_degree_10_exact_verification')
assert ref['prime']==1000033 and ref['chi']==comb(13,4)==715
ledger=(1242,1303,1227,1391,988,912,834,951,853,922,910,1230,1224,1299,1227,1067,922,922,819,832,834,907)
assert len(new)==len(old)==len(ref['cases'])==len(ledger)
def test_ledger():
    expected=[]
    for i,(p,q,r) in enumerate(zip(old,new,ref['cases']),1):
        a,=p['certificates']
        b,=q['certificates']
        assert q['name']==r['name']
        assert len(a['rows'])==219 and len(b['rows'])==285
        assert len({(t,*mu) for t,mu in b['rows']})==285
        if i==20:
            assert not {(t,*mu) for t,mu in a['rows']} <= {(t,*mu) for t,mu in b['rows']}
        assert all(p[k]==q[k] for k in ('model','m','scale','net','bounds','ineq'))
        assert len(q['bounds'])==dims[i-1]
        assert sorted(measures(q))==sorted(constraints(i))
        m=q['m']
        assert m==data[i-1][0]
        assert len(q['scale'])==3 and all(len(s)==dims[i-1]+1 for s in (*q['scale'],q['net'],b['tail'],r['tail']))
        assert set(range(m))=={t for t,mu in a['rows']}=={t for t,mu in b['rows']}
        R=[sum(mu[j] for t,mu in b['rows']) for j in range(3)]
        assert R==b['R']==r['R']
        def tail(v):
            x,y,z,n=weight(i,*v)
            return sum((715-r)*s for r,s in zip(R,(x,y,z)))-(m-1)*n
        for v in ((0,0,0),(1,0,0),(0,1,0),(0,0,1)):
            assert tuple(affine(s,v) for s in (*q['scale'],q['net']))==weight(i,*v)
            assert tail(v)==affine(b['tail'],v)==affine(r['tail'],v)
        points=vertices(constraints(i))
        assert len(points)==len(r['vertices'])==len(r['tail_values'])
        pairs=sorted((tuple(map(F,v))+(F(0),)*(3-dims[i-1]),F(b)) for v,b in zip(r['vertices'],r['tail_values']))
        assert [(v,tail(v)) for v in points]==pairs
        floor,pt=min((tail(t),t) for t in points)
        assert F(r['minimum_tail'])==q['minimum_tail']==ledger[i-1]==floor
        assert (tuple(map(F,q['minimizer']))+(F(0),)*(3-dims[i-1]),floor) in pairs
        for d in (F(1,97),F(1,3),F(1)):
            assert min(tail(t) for t in vertices(constraints(i),d)) >= floor-4096*d
        if i==19:
            assert R==[295,307,719] and b['tail']==[815,411,4]
            assert pt==(0,1,0) and tail(pt)==819 and tail((1,0,0))==1226
            assert tail(pt)-weight(i,*pt)[3]<819 and not feasible(constraints(i),(0,0,0))
        if i==20:
            assert R==[253,339,1092] and b['tail']==[0,456,832,455]
            assert pt==(0,1,0) and tail(pt)==832 and tail((1,0,1))==911
            assert 4*715-1450-696-12==702<819
        expected.append((i,*R,r['det_mod_prime'],int(floor)))
    assert [j for j,f in enumerate(ledger,1) if f==min(ledger)]==[19]
    assert ledger[19]==832>819 and not feasible(constraints(20),(0,0,0))
    return expected

if __name__=='__main__':
    expected=test_ledger()
    s=locate('HXScaleData.lean').read_text()
    assert [(int(i),*map(int,t.split(','))) for i,t in re.findall(r'\| (\d+) => ⟨([0-9, ]+)⟩',s)]==expected
    print('PASS II1592 onward. 22 exact domains and affine costs, 66 slack checks, unchanged sample sets, all 22 ledger rows.')
    print('PASS Case 19 gives 819 at (0,1). Case 20 gives 832 at (0,1,0), 911 at (1,0,1).')
