"""Checks for II1592 onward. Check the degree-eleven rows with the original domains and nets."""
from pathlib import Path
from fractions import Fraction as F
from math import comb
import json, re, sys
root = Path(__file__).resolve().parent
def locate(name):
    return next(d/name for d in [root,root.parent/'src',root.parent/'proof',root.parent/'parent',
        root.parents[1]/'out68'/'tests',root.parents[1]/'out68'/'src'] if (d/name).is_file())
sys.path.insert(0,str(locate('he_scales.py').parent))
from he_scales import weight, constraints, vertices, feasible, dims, data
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
old=read('regular_degree_10_certificates')['cases']
new=read('regular_degree_11_certificates')['cases']
ref=read('regular_degree_11_exact_verification')
assert ref['prime']==1000033 and ref['chi']==comb(14,4)==1001
ledger=(1725,1809,1708,1932,1373,1266,1154,1319,1186,1290,1278,1711,1705,1807,1708,1484,1290,1290,1139,1154,1154,1256)
assert len(new)==len(old)==len(ref['cases'])==len(ledger)
def test_ledger():
    expected=[]
    for i,(p,q,r) in enumerate(zip(old,new,ref['cases']),1):
        a,=p['certificates']
        b,=q['certificates']
        assert q['name']==r['name']
        assert len(a['rows'])==285 and len(b['rows'])==363
        prev={(t,*mu) for t,mu in a['rows']}
        curr={(t,*mu) for t,mu in b['rows']}
        assert len(prev)==285 and len(curr)==363 and prev<curr
        assert len(curr-prev)==comb(13,2)==78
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
            return sum((1001-r)*s for r,s in zip(R,(x,y,z)))-(m-1)*n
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
            assert R==[420,434,1004] and b['tail']==[1136,572,3]
            assert pt==(0,1,0) and tail(pt)==1139 and tail((1,0,0))==1708
            assert tail(pt)-weight(i,*pt)[3]<1139 and not feasible(constraints(i),(0,0,0))
        if i==20:
            assert R==[361,481,1522] and b['tail']==[0,634,1154,633]
            assert pt==(0,1,0) and tail(pt)==1154 and tail((1,0,1))==1267
            # A degree-10 extension using only 78 homogeneous output rows
            # of degree 11 would fail at (0,1,0), even before testing rank.
            assert sum(j+k+l<11 for _,j,k,l in curr-prev)==48
            for v,cost,ceiling in [((0,1,0),300,1104),((1,0,1),909,1146)]:
                x,y,z,n=weight(i,*v)
                possible=sorted(j*x+k*y+(11-j-k)*z for j in range(12)
                                for k in range(12-j) for _ in range(m))
                assert sum(possible[:78])==cost
                old_cost=sum(j*x+k*y+l*z for _,j,k,l in prev)
                assert 1001*(x+y+z)-old_cost-cost-(m-1)*n==ceiling<tail(v)
            assert 1104<min(ledger)<1146
        expected.append((i,*R,r['det_mod_prime'],int(floor)))
    assert [j for j,f in enumerate(ledger,1) if f==min(ledger)]==[19]
    assert ledger[19]==1154>1139 and not feasible(constraints(20),(0,0,0))
    assert 2*6**3003<=2**7800
    return expected

if __name__=='__main__':
    expected=test_ledger()
    s=locate('HLScaleData.lean').read_text()
    assert [(int(i),*map(int,t.split(','))) for i,t in re.findall(r'\| (\d+) => ⟨([0-9, ]+)⟩',s)]==expected
    print('PASS II1592 onward. 22 exact domains and affine costs, 66 slack checks, unchanged sample sets, mixed degree-11 extension in case 20, all 22 ledger rows.')
    print('PASS Case 19 gives 1139 at (0,1). Case 20 gives 1154 at (0,1,0), 1267 at (1,0,1).')

def next_case_probe():
    """Arithmetic tests before any degree-twelve Lean work. No determinant claim here."""
    from hl_matrix import g
    future=read('regular_degree_12_certificates')['cases']
    assert len(future)==22
    assert all((x['m'],x['model'])==(y['m'],y['model']) for x,y in zip(new,future))
    first,second=new[19],future[19]
    assert all(first[k]==second[k] for k in ['model','m','scale','net','bounds','ineq'])
    assert feasible(constraints(20),(0,1,0))
    assert [affine(a,(0,1,0)) for a in second['scale']]==[1,1,0]
    m=second['m']
    net=(m-1)*affine(second['net'],(0,1,0))
    assert (m,net)==(3,6)
    def selected(x):return {(t,*v) for t,v in x['certificates'][0]['rows']}
    a,b=selected(first),selected(second)
    assert len(a)==363 and len(b)==454 and a<b
    added=b-a
    assert sum(sum(r[1:])<12 for r in added)==56
    inherited=sum(i+j for _,i,j,k in a)
    costs=sorted(i+j for t in range(m) for i in range(13) for j in range(13-i))
    assert inherited==842 and sum(costs[:91])==385
    new_charge=sum(i+j for _,i,j,k in added)
    assert new_charge==324
    initial=2*comb(15,4)-inherited-net
    assert initial-sum(costs[:91])==1497<1544<1558==initial-new_charge
    assert affine(second['certificates'][0]['tail'],(0,1,0))==1558
    sums=[]
    for row in future:
        for t in range(row['m']):
            a,b,c,d,e,f=[6*q for q in g(row['model'],t)]
            sums.extend((6+a+b+c,6+d+e,6+f))
    assert max(sums)==96 and 96**12 < 2**84 < 2**96 < 306**12
    print('PASS preliminary arithmetic only, k=12. Case 20 ceiling 1497, actual 1558. Largest cleared factor sum 96.')

if __name__=='__main__':
    next_case_probe()
