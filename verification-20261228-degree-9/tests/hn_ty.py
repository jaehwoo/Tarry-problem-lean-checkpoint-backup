"""Paper II II1578–1590. Exact multiplicative tests at all T_y branch boundaries."""
from pathlib import Path
from fractions import Fraction as F
from itertools import product
from math import prod,comb
import json,re
def locate(name):
    return next(d/name for d in (root,root.parent/'src',root.parent/'proof') if (d/name).is_file())
root=Path(__file__).resolve().parent
source=json.loads(locate('regular_degree_9_lifted_certificates.json').read_text())['cases'][14:]
rows={9:[]}
for j,q in enumerate(source,15):
    b,=q['certificates']
    assert len(b['rows'])==219 and q['m']==(3 if j in (16,20) else 4)
    assert q['model']==['Pa','Q','Me','Me','Le','Q','R','Q'][j-15]
    assert set(t for t,mu in b['rows'])==set(range(q['m']))
    R=tuple(sum(mu[i] for t,mu in b['rows']) for i in range(3))
    assert list(R)==b['R']
    if j==18: assert R==rows[9][-1]
    else: rows[9].append(R)
def rates(k):
    c=comb(k+3,4)
    return tuple(tuple(c-r for r in row) for row in rows[k])
def exps(k):
    (p,q,r),(a,b,t),(e,f,o),(i,j,l),(x,y,z),(h,d,n),(s,v,g)=rates(k)
    assert r==0 and e+o==0
    return (2*p+q,a,a+b,a+b+t,e+f,i+j+l,i,-l,x,x+y,x+y+z,h+d,d+n,s+v,s,s+v+g)
def tests(k):
    c=comb(k+3,4)
    goal=518
    def gain(j,*axes):
        return prod(v**p for p,v in zip(rates(k)[j],axes))
    pa,a,u,w,me,le,i,l,x,y,z,m,d,n,t,r=exps(k)
    # Ordered as II1578–1590, cases 15 through 22. The mixed case splits
    # at U=W, with the same row sums on both sides.
    ledger=(pa-18,a+w-10,me-15,me-15,le-9+l,x+z-12,m-9,n-9)
    assert ledger==(711,626,570,570,526,518,533,614)
    assert min(ledger)==goal
    assert 2000<3*c+max(map(sum,rows[k]))<=3000
    # Test both opposite vertices. The case 16 rows fail at U=W=1 and V=H.
    assert a+w-12==624 and a+w-12>goal
    assert u-6<goal
    assert x+z<y+6 and y-6==551 and y+6-x-z==33
    assert le-9+l>goal and i-9>=l
    assert 18*219+1==3943 and 3943+3900+60*3000<=200000
    assert 3900+10*3000<=35000
    assert 3900+341+24*pa+341+47<=24000
    assert 3900+u+w+5*(a+u+w)<=24000
    assert me-15>=goal and m-9>=goal and d>=9 and r-t>=9 and n>=m
    # Compare the normalized monomials against the chart implementation.
    data=locate('HNData.lean').read_text()
    cmp=locate('HNCompare.lean').read_text().split('def Model.gain :',1)[1].split('def Model.diag',1)[0]
    gains=dict(re.findall(r'  \| \.(\w+),[^ ]+ => ([^\n]+)',cmp))
    powers=[f'H^{pa}',f'H^{a}*U^{u}*W^{w}',f'H^{me}',f'H^{le}*U^{i}*V^{l}',
            f'H^{x}*U^{y}*W^{z}',f'H^{m}*W^{d}',f'H^{n}*U^{t}*W^{r}']
    for key,idx,R,power in zip(('Pa','Ce','Me','Le','Cb','Md','Cd'),(15,16,17,19,20,21,22),rows[k],powers):
        assert f'| .{key} => {idx}\n' in data
        assert f'| .{key} => !['+','.join(map(str,R))+']' in data
        assert gains[key]==power
    first=locate('HNASum.lean').read_text()
    central=locate('HNACentralSlice.lean').read_text()
    assert f'if large then H^{a}*U^{u}*W^{w} else H^{pa}' in first
    for key,g in [('mixed',f'H^{me}'),('linear',f'H^{le}*U^{i}*V^{l}'),('chain',f'U^{x}*V^{y}*W^{z}'),
                  ('swapMixed',f'H^{m}*W^9'),('swapCubic',f'H^{m}*W^9*(t*W)^{t}')]:
        assert f'| .{key} => {g}\n' in central
    chain=locate('HNACentralSum.lean').read_text()
    assert f'H^{goal} * V^{y+6-x-z} ≤ U^{x-6}*V^{y-6}*W^{z-6}' in chain
    assert '(H^526)⁻¹' in chain
    # Keep the two physical error budgets tied to the determinant loss and the dimension.
    direct=locate('HNYDirect.lean').read_text()
    minor=locate('HNYCalibratedMinor.lean').read_text()
    assert 'G/L^35000*2^3900*(L^10)^3000' in direct and 'L^(3900+10*3000)' in direct
    assert 'B^(60*3000) * |c.factor X Y Z|' in minor
    assert 'G/B^200000 * B^3943 * 2^3900 * (B^60)^3000' in minor
    assert 'B^(3943+3900+60*3000)' in minor and 60*3000==180000
    seen=[0]*7
    for H,U,V,W,T,B in product(map(F,[1,2,5]),map(F,[1,2,4]),map(F,[1,2,4]),map(F,[1,2,4]),map(F,[0,F(1,2),1,2]),map(F,[1,2])):
        M=max(U,W)
        if U*W<=B*H:
            seen[0]+=1
            assert gain(0,H**2,H,W)==H**pa
            price=(H**2*U**2*W*max(H,U*W)**2)**3/H**pa
            assert price<=B**12/(H**ledger[0]*W**3) and price<=B**13/(H**goal*U*W)
        if H<=U*W:
            seen[1]+=1
            assert gain(1,H*U*W,U*W,W)==H**a*U**u*W**w
            price=(H**2*U**2*W*(U*W)**2)**2/gain(1,H*U*W,U*W,W)
            assert price==H**-ledger[1]*(U*W/H)**(6-w)*U**(w+2-u)
            assert price<=H**-ledger[1] and price<=B**13/(H**goal*U*W)
        if U*V<=B*H and W*V<=B*H:
            seen[2]+=1
            assert gain(2,H*M,H,M)==H**me
            assert (H**2*U*V**2*W*M)**3/H**me<=B**9/H**ledger[2 if U>=W else 3]
        if H<=U*V:
            seen[3]+=1
            g=gain(3,H*U,H,H/V)
            assert g==H**le*U**i*V**l
            assert (H**3*U**3)**3/g<=H**-ledger[4]
        if H<=U*V and H<=V*W:
            seen[4]+=1
            g=gain(4,U*V*W,V*W,W)
            assert g==U**x*V**y*W**z
            assert (U*V*W)**6/g==(U*V)**-307*(V*W)**-211*V**-33
            assert (U*V*W)**6/g<=H**-ledger[5]*V**-33
        if U*V<=B*H:
            seen[5]+=1
            g=gain(5,H,H*W,W)
            assert g==H**m*W**d
            cost=(H*U**2*V**2*W**3)**3
            assert cost/(H**m*W**9)<=B**6/H**ledger[6]
            if T*W>=1:
                seen[6]+=1
                g=gain(6,H*T*W,H*W,W)
                assert g==H**n*T**t*W**r and H**m*W**9*(T*W)**t<=g
                assert cost/g<=B**6*H**-ledger[7]*(T*W)**-t*W**(9-r+t)
    assert min(seen)>0
    print('PASS degree',k,'goal',goal,'counts',seen,'gains',exps(k),'ledger',ledger,
          'case16 rows at case20 vertex give',u-6)
if __name__=='__main__':
    for k in rows:tests(k)

