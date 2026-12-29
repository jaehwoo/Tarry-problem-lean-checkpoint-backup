"""II1592–1632. Check signs, edge cases and H^2 displacement."""
from math import comb
from fractions import Fraction as Q
from itertools import product
from collections import Counter

def check(k,tail,exps,prices):
    chi=comb(k+3,4)
    (mx,my,mz),(px,py,pz),(cx,cy,cz)=[tuple(chi-r for r in R) for R in exps]
    M=mx+mz
    P=px+pz
    C=cx+cy
    assert py==0 and M-27>=tail and M<=P+px and M<=2*cx+cz
    assert min(mx,mz,px,pz,cx,cy-3)>0 and cz==168
    # The ordered test exceeds the earlier degree-nine budget.
    assert 20000<max(5*M+mx,18*(P+px)+px,5*(cx+cz+2*C))+5600==28430<=30000
    assert (M-15,M-27,P+px-15,P+px-21,2*cx+cz+cy-15)==prices
    tested=set()
    for H in map(Q, (1, 2, 8, 64, 1024)):
        for u in (0, 1, H/2, H, 2*H, H**2):
            if u>H**2:continue
            B=max(H,u)
            N=H**2*B**3*max(1,u/H)
            assert N<=H**9 and N**3/H**M<=H**(-tail)
            if u<=H:
                assert N**3/H**M == H**(-prices[0])
                tested.add(10)
            else:
                assert N**3/H**M == H**(-(M-3))*u**12 <= H**(-prices[1])
                tested.add(11)
            for v,a in product((H,-H,Q(0)),(Q(0),Q(1),Q(-1),Q(1,2),H/max(u,H))):
                r=abs(a)*H
                if not v:continue
                z=abs(v)
                if u<=H or abs(a)*u<=z:
                    score=H**P*z**px
                    if u<=H:
                        tested.add(12)
                        assert H**15/score==H**(-prices[2])
                    else:
                        tested.add(13)
                        assert (H*z/u)*z*(H*z)*(u/H)*u<=H*z**2*u**2
                        assert (H*z**2*u**2)**3/score<=H**(-prices[3])
                else:
                    tested.add(14)
                    assert r*u>=H**2
                    score=H**cz*r**cx*u**C
                    assert (r**3*u**4/H**2)**3/score<=H**(-prices[4])
                assert H**M<=score
    assert tested==set(range(10,15))
    B=Q(8)
    checked=Counter()
    for H,s,a,c in product((B,B**24,B**38),(-1,1),(0,B**-1,-B**-1,B**-2,-B**-2,B),(0,B**-1,-B**-1,1,-1)):
        if max(abs(a),abs(c))*B<1:continue
        v,r=H*abs(c),H*abs(a)
        edge=B**17*v/abs(a) if a else Q(0)
        for d in (0,-1,1,B**-5,-B**-5,edge/H**2,-edge/H**2,2*edge/H**2):
            if abs(d)>B:continue
            u=H**2*abs(d)
            U=max(1,u)
            if H<=B*r:
                mode='Mf'
                w=s*H/B**5
                x,y=w*a,Q(1)
                assert w*y*a/x==1
                score=r**mx*H**mz/B**(5*M)
                ex=exps[0]
            elif B*abs(a)*U<=B**18*v:
                mode='Pf'
                w=s*H/B**18
                x,y=w**2*c,U/B**36
                assert abs(w*y*a/x)<=1/B and w**2*c/x==1 and abs(w**2*d/y)<=1
                score=v**px*H**P/B**(18*(P+px))
                ex=exps[1]
            else:
                mode='Cf'
                w=s*H/B**5
                x,y=w**3*a*d,w**2*d
                assert w*y*a/x==1 and w**2*d/y==1 and abs(w**2*c/x)<=1/B
                assert u>1 and r*u>=H**2
                score=r**cx*H**cz*u**C/B**(5*(cx+cz+2*C))
                ex=exps[2]
            rx,ry,rz=ex
            direct=abs(x**chi*y**chi*w**chi/(x**rx*y**ry*w**rz))
            assert direct==score and direct*B**30000>=H**M*2**5600
            assert 4*abs(w)<=H/2 and 8*abs(w)*B**2<=H/B
            assert len({i*w for i in range(4)})==4
            checked[mode]+=1
    assert set(checked)=={'Mf','Pf','Cf'}
    print('PASS',k,prices,sorted(checked.items()),'common decay',M-27,'target',tail)

from pathlib import Path
import json
folder=Path(__file__).resolve().parent
filename='regular_degree_10_certificates.json'
cases=json.loads(next(p for p in (folder/filename,folder.parent/'tests'/filename,folder.parents[1]/'out67'/'src'/filename,folder.parent/'src'/filename) if p.is_file()).read_text())['cases'][9:14]
assert [c['model'] for c in cases]==['Mf','Mf','Pf','Pf','Q']
R=[]
for i,c in enumerate(cases):
    assert c['m']==4 and len(c['certificates'])==1
    d=c['certificates'][0]
    assert len(d['rows'])==285
    sums=tuple(sum(row[1][j] for row in d['rows']) for j in range(3))
    assert list(sums)==d['R']
    R.append(sums)
    assert d['tail']==[[922],[934,-12],[1230,0],[1236,-6],[174,413,712]][i]
assert R[0]==R[1] and R[2]==R[3] and R[4][2]<715
check(10,819,(R[0],R[2],R[4]),(922,910,1230,1224,1299))

def module(name):
    return next((place/name).read_text() for place in (folder,folder.parent/'proof') if (place/name).is_file())
calibration=module('HXTCalibrate.lean')
for i,(x,y,z) in enumerate(R[::2]):
    v='1' if i==0 else 'y'
    assert f'x^715*{v}^715*w^715 / (x^{x}*{v}^{y}*w^{z})' in calibration
assert '|x|^422*|y|^302*|w|^168' in calibration
assert '((p.r H)^422*(p.u H)^724*H^168/L^2038)' in calibration
assert 'H^937/B^30000*2^5600' in calibration
variants=module('HXTVariants.lean')
assert all(f'H^{k}' in variants for k in (922,910,1230,1224,1299))
assert '1/(H^174*r^413*U^712)' in variants
assert '(H^937)⁻¹ * (H^9)^3 * 1 ≤ H^(-(819:ℝ))' in module('HXTUnion.lean')
print('PASS signed exponents and charges in degree-ten Lean sources')
