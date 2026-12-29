"""Paper II, II1592–1633. Test the T_y prices against the degree-eleven rows."""
from pathlib import Path
from fractions import Fraction as F
from itertools import product
from math import prod,comb
import json, re, sys
root=Path(__file__).resolve().parent
def locate(n):
    return next(d/n for d in (root,root.parent/'src',root.parent/'ty',root.parent/'proof',root.parents[1]/'out68'/'src') if (d/n).is_file())
cases=json.loads(locate('regular_degree_11_certificates.json').read_text())['cases']
k=11
c=comb(k+3,4)
N=comb(k+3,3)-1
assert c==1001 and N==363 and len(cases)==22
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
    assert len({(t,*mu) for t,mu in b['rows']})==N
    assert all(len(mu)==3 and min(mu)>=0 and 1<=sum(mu)<=k for t,mu in b['rows'])
    assert q['model']==['Mf','Mf','Pf','Pf','Q','Pa','Q','Me','Me','Le','Q','R','Q'][j-10]
    assert set(t for t,mu in b['rows'])==set(range(q['m']))
    R=[sum(mu[i] for t,mu in b['rows']) for i in range(3)]
    assert R==b['R']
    totals[j]=R
    rates[j]=[c-a for a in R]
    assert sum(R)+3*c<=7000
    assert len(q['scale'])==3 and all(len(axis)==len(q['net']) for axis in q['scale'])
    tail=[sum(v*e for v,e in zip(rates[j],col))-(q['m']-1)*net
          for col,net in zip(zip(*q['scale']),q['net'])]
    assert tail==b['tail']
    vertex=list(map(F,q['minimizer']))
    assert len(vertex)==len(q['bounds'])==len(tail)-1
    assert all(lo<=v<=hi for v,(lo,hi) in zip(vertex,q['bounds']))
    assert all(sum(x*v for x,v in zip(coeff,vertex))<=bound for coeff,bound in q['ineq'])
    assert sum(x*v for x,v in zip(tail,[1,*vertex]))==F(q['minimum_tail'])
def gain(j,*axes):
    return prod(v**p for p,v in zip(rates[j],axes))
gains={}
for key,j in ids.items():
    a,b,d=rates[j]
    gains[key]={'Mf':(a+d,0,0,0),'Pf':(a+d,b,0,a),'Cf':(d,a+b,0,a),'Pa':(2*a+b,0,0,d),
          'Me':(a+b,0,0,a+d),'Le':(a+b+d,a,-d,0),'Ce':(a,a+b,0,a+b+d),
          'Cb':(a,a+b,0,a+b+d),'Md':(a+b,0,0,b+d),'Cd':(a+b,a,0,a+b+d)}[key]
assert gains['Cf']==(234,1003,0,585)
goal=1139
pa,a,u,w,me,le,i,l,x,y,z,m,d,n,t,r=[e for key,j in ids.items() if j>=15 for e in gains[key] if e]
ledger=(pa-18,a+w-10,me-15,me-15,le-9+l,min(x+z-12,y-6),m-9,n-9)
assert ledger==(1708,1484,1290,1290,1139,1154,1154,1256)
assert ledger==tuple(F(q['minimum_tail']) for q in cases[14:])
assert min(ledger)==goal
assert x+z-12==1267 and y-6==1154 and x+z-y-6==113
assert u-6==1011<goal and a+w-12>goal
assert i-9>=l and d>=9 and r-t>=9 and n>=m
assert 2*6**(3*c)<=2**7800
assert 2*k*N+1==7987 and 7987+7800+60*7000==435787<=440000
assert 7800+10*7000==77800<=80000
assert 7800+581+24*pa+581+564==50950<=60000
assert 7800+u+w+5*(a+u+w)==22122<=60000
# The signed and independently perturbed diagonals used in compare_factor.
for key,j in ids.items():
    base=tuple(map(F,[5,2,3]))
    for scales in product(map(F,[2,-2,F(1,2),F(-1,2)]),repeat=3):
        moved=tuple(b*z for b,z in zip(base,scales))
        assert gain(j,*base)<=2**7000*abs(gain(j,*moved))
        assert abs(gain(j,*moved))<=2**7000*gain(j,*base)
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
        assert (U*V*W)**6/g==(U*V)**-634*(V*W)**-520*W**-113
        assert (U*V*W)**6/g<=H**-ledger[5]*W**-113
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
    assert H**9/gain(19,H,H,F(1))==H**-1139
    assert H**6/gain(20,H,H,F(1))==H**-1154
    assert H**12/gain(20,H**2,H,H)==H**-1267
    assert H**6/gain(16,H,H,F(1))==H**-1011
    if H>1:
        assert H**6/gain(16,H,H,F(1))>H**-1139 and H**6/gain(20,H,H,F(1))>H**-1267
# Interchanged axes. Both normalizations are available at the common endpoint.
for B in map(F,[8,9]):
    Q,R,cut=B**-9,B**-18,B**27
    assert Q**2*cut==B**9 and R**2*cut==B**-9
    for X in [0,cut-1,cut,cut+1]:
        if X<=cut:
            assert R**2*X<=B**-9 and max(1,R**2*X)==1
        if cut<=X:
            assert (Q**2*X)**-1<=B**-9 and max(1,Q**2*X)==Q**2*X
    for rho,sigma,theta in product([0,B],[B**9,B**10],[R,Q]):
        budget=rho/sigma+theta*rho+theta**2*rho*(1+rho)
        assert budget+theta+B**-9<=B**-6
print('PASS',seen,'T_y ledger',ledger,'case 20 alternate vertex exponent 1267, case 16 substitution fails at 1011, worst case 19 at 1139')
if '--numeric' in sys.argv:sys.exit()
data=locate('HLData.lean').read_text()
cmp=locate('HLCompare.lean').read_text().split('def Model.gain :',1)[1].split('def Model.diag',1)[0]
implemented=dict(re.findall(r'  \| \.(\w+),[^ ]+ => ([^\n]+)',cmp))
for key,j in ids.items():
    assert f'| .{key} => {j}\n' in data
    assert f'| .{key} => !['+','.join(map(str,totals[j]))+']' in data
    assert implemented[key]=='*'.join(v+'^'+str(e) for v,e in zip('HUVW',gains[key]) if e)
first=locate('HLASum.lean').read_text()
central=locate('HLACentralSlice.lean').read_text()
assert f'if large then H^{a}*U^{u}*W^{w} else H^{pa}' in first
for key,g in [('mixed',f'H^{me}'),('linear',f'H^{le}*U^{i}*V^{l}'),('chain',f'U^{x}*V^{y}*W^{z}'),
              ('swapMixed',f'H^{m}*W^9'),('swapCubic',f'H^{m}*W^9*(t*W)^{t}')]:
    assert f'| .{key} => {g}\n' in central
chain=locate('HLACentralSum.lean').read_text()
assert 'H^1154 * W^113 ≤ U^634*V^1154*W^633' in chain and '(H^1139)⁻¹' in chain
direct=locate('HLYDirect.lean').read_text()
minor=locate('HLYCalibratedMinor.lean').read_text()
rank=locate('HLYRank.lean').read_text()
sharp=locate('HLASharpRealized.lean').read_text()
assert rank.count('C*(6*T)^22')==2 and 'originalUpperCoefficient_polynomial_bound 11' in rank
assert 'Fintype.card Index = 363' in minor and 'loss Index (C*(6*B)^22) ≤ B^7987' in minor
assert 'H^1265*W^404*(u*W)^577' in minor
assert 'B^50950' in sharp and 'B^22122' in sharp and 'B^60000' in sharp
assert 'G/L^80000*2^7800*(L^10)^7000' in direct and 'L^(7800+10*7000)' in direct
assert 'B^(60*7000) * |c.factor X Y Z|' in minor
assert 'G/B^440000 * B^7987 * 2^7800 * (B^60)^7000' in minor
assert 'B^(7987+7800+60*7000)' in minor
print('PASS residual row data, characters, central prices, comparison and transfer budgets')
