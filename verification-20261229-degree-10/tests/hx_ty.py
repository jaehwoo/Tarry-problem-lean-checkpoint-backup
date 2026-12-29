"""Paper II, II1592–1633. Test the T_y prices against the degree-ten rows."""
from pathlib import Path
from fractions import Fraction as F
from itertools import product
from math import prod,comb
import json, re, sys
root=Path(__file__).resolve().parent
def locate(n):
    return next(d/n for d in (root,root.parent/'src',root.parent/'ty',root.parent/'proof',root.parents[1]/'out67'/'src') if (d/n).is_file())
cases=json.loads(locate('regular_degree_10_certificates.json').read_text())['cases']
k=10
c=comb(k+3,4)
N=comb(k+3,3)-1
assert c==715 and N==285
ids=dict(Mf=10,Pf=12,Cf=14,Pa=15,Ce=16,Me=17,Le=19,Cb=20,Md=21,Cd=22)
def output(j): return cases[j-1]['certificates'][0]['rows']
for r in [10,12,17]:
    assert sorted(output(r))==sorted(output(r+1))
    assert (output(r)==output(r+1))==(r!=12)
rates={}
totals={}
for j,q in enumerate(cases[9:],10):
    b,=q['certificates']
    assert len(b['rows'])==N and q['m']==(3 if j in (16,20) else 4)
    assert q['model']==['Mf','Mf','Pf','Pf','Q','Pa','Q','Me','Me','Le','Q','R','Q'][j-10]
    assert set(t for t,mu in b['rows'])==set(range(q['m']))
    R=[sum(mu[i] for t,mu in b['rows']) for i in range(3)]
    assert R==b['R']
    totals[j]=R
    rates[j]=[c-a for a in R]
    assert sum(R)+3*c<=5000
def gain(j,*axes):
    return prod(v**p for p,v in zip(rates[j],axes))
gains={}
for key,j in ids.items():
    a,b,d=rates[j]
    gains[key]={'Mf':(a+d,0,0,0),'Pf':(a+d,b,0,a),'Cf':(d,a+b,0,a),'Pa':(2*a+b,0,0,d),
          'Me':(a+b,0,0,a+d),'Le':(a+b+d,a,-d,0),'Ce':(a,a+b,0,a+b+d),
          'Cb':(a,a+b,0,a+b+d),'Md':(a+b,0,0,b+d),'Cd':(a+b,a,0,a+b+d)}[key]
assert gains['Cf']==(168,724,0,422)
goal=819
pa,a,u,w,me,le,i,l,x,y,z,m,d,n,t,r=[e for key,j in ids.items() if j>=15 for e in gains[key] if e]
ledger=(pa-18,a+w-10,me-15,me-15,le-9+l,min(x+z-12,y-6),m-9,n-9)
assert ledger==(1227,1067,922,922,819,832,834,907)
assert min(ledger)==goal
assert x+z-12==911 and y-6==832 and x+z-y-6==79
assert u-6==730<goal and a+w-12>goal
assert i-9>=l and d>=9 and r-t>=9 and n>=m
assert 2*6**(3*c)<=2**5600
assert 20*N+1==5701 and 5701+5600+60*5000<=320000
assert 5600+10*5000<=60000
assert 5600+420+24*pa+420+405<=40000
assert 5600+u+w+5*(a+u+w)<=40000
seen=[0]*7
for H,U,V,W,T,B in product(map(F,[1,2,5]),map(F,[1,2,4]),map(F,[1,2,4]),map(F,[1,2,4]),map(F,[0,F(1,2),1,2]),map(F,[1,2])):
    M=max(U,W)
    if U*W<=B*H:
        seen[0]+=1
        assert gain(15,H**2,H,W)==H**pa
        price=(H**2*U**2*W*max(H,U*W)**2)**3/H**pa
        assert price<=B**12/(H**ledger[0]*W**3) and price<=B**13/(H**goal*U*W)
    if H<=U*W:
        seen[1]+=1
        assert gain(16,H*U*W,U*W,W)==H**a*U**u*W**w
        price=(H**2*U**2*W*(U*W)**2)**2/gain(16,H*U*W,U*W,W)
        assert price==H**-ledger[1]*(U*W/H)**(6-w)*U**(w+2-u)
        assert price<=H**-ledger[1] and price<=B**13/(H**goal*U*W)
    if U*V<=B*H and W*V<=B*H:
        seen[2]+=1
        assert gain(17,H*M,H,M)==H**me
        assert (H**2*U*V**2*W*M)**3/H**me<=B**9/H**ledger[2 if U>=W else 3]
    if H<=U*V:
        seen[3]+=1
        g=gain(19,H*U,H,H/V)
        assert g==H**le*U**i*V**l
        assert (H**3*U**3)**3/g<=H**-ledger[4]
    if H<=U*V and H<=V*W:
        seen[4]+=1
        g=gain(20,U*V*W,V*W,W)
        assert g==U**x*V**y*W**z
        assert (U*V*W)**6/g==(U*V)**-456*(V*W)**-376*W**-79
        assert (U*V*W)**6/g<=H**-ledger[5]*W**-79
    if U*V<=B*H:
        seen[5]+=1
        g=gain(21,H,H*W,W)
        assert g==H**m*W**d
        cost=(H*U**2*V**2*W**3)**3
        assert cost/(H**m*W**9)<=B**6/H**ledger[6]
        if T*W>=1:
            seen[6]+=1
            g=gain(22,H*T*W,H*W,W)
            assert g==H**n*T**t*W**r and H**m*W**9*(T*W)**t<=g
            assert cost/g<=B**6*H**-ledger[7]*(T*W)**-t*W**(9-r+t)
assert min(seen)>0
for H in map(F,[1,F(3,2),2,31]):
    assert H**9/gain(19,H,H,F(1))==H**-819
    assert H**6/gain(20,H,H,F(1))==H**-832
    assert H**12/gain(20,H**2,H,H)==H**-911
    assert H**6/gain(16,H,H,F(1))==H**-730
    if H>1:
        assert H**6/gain(16,H,H,F(1))>H**-819 and H**6/gain(20,H,H,F(1))>H**-911
print('PASS',seen,'T_y ledger',ledger,'case 20 alternate vertex exponent 911, case 16 substitution fails at 730, worst case 19 at 819')
if '--numeric' in sys.argv:sys.exit()
data=locate('HXData.lean').read_text()
cmp=locate('HXCompare.lean').read_text().split('def Model.gain :',1)[1].split('def Model.diag',1)[0]
implemented=dict(re.findall(r'  \| \.(\w+),[^ ]+ => ([^\n]+)',cmp))
for key,j in ids.items():
    assert f'| .{key} => {j}\n' in data
    assert f'| .{key} => !['+','.join(map(str,totals[j]))+']' in data
    assert implemented[key]=='*'.join(v+'^'+str(e) for v,e in zip('HUVW',gains[key]) if e)
first=locate('HXASum.lean').read_text()
central=locate('HXACentralSlice.lean').read_text()
assert f'if large then H^{a}*U^{u}*W^{w} else H^{pa}' in first
for key,g in [('mixed',f'H^{me}'),('linear',f'H^{le}*U^{i}*V^{l}'),('chain',f'U^{x}*V^{y}*W^{z}'),
              ('swapMixed',f'H^{m}*W^9'),('swapCubic',f'H^{m}*W^9*(t*W)^{t}')]:
    assert f'| .{key} => {g}\n' in central
chain=locate('HXACentralSum.lean').read_text()
assert 'H^832 * W^79 ≤ U^456*V^832*W^455' in chain and '(H^819)⁻¹' in chain
direct=locate('HXYDirect.lean').read_text()
minor=locate('HXYCalibratedMinor.lean').read_text()
assert 'G/L^60000*2^5600*(L^10)^5000' in direct and 'L^(5600+10*5000)' in direct
assert 'B^(60*5000) * |c.factor X Y Z|' in minor
assert 'G/B^320000 * B^5701 * 2^5600 * (B^60)^5000' in minor
assert 'B^(5701+5600+60*5000)' in minor
print('PASS residual row data, characters, central prices, comparison and transfer budgets')
