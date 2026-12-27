"""II1419, II1451, II1481. Check signs, edge cases and H^2 displacement."""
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
    assert min(mx,mz,px,pz,cx,cy-3,cz)>0
    assert max(5*M+mx,18*(P+px)+px,5*(cx+cz+2*C))+2600<=20000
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
            assert direct==score and direct*B**20000>=H**M*2**2600
            assert 4*abs(w)<=H/2 and 8*abs(w)*B**2<=H/B
            assert len({i*w for i in range(4)})==4
            checked[mode]+=1
    assert set(checked)=={'Mf','Pf','Cf'}
    print('PASS',k,prices,sorted(checked.items()),'common decay',M-27,'target',tail)
check(7,243,((86,334,44),(80,210,91),(78,117,166)),(275,263,364,358,386))
check(8,382,((141,519,75),(130,330,142),(130,184,256)),(429,417,573,567,605))

