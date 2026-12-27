"""Paper II II1451 and II1560. Exact multiplicative tests at all T_y branch boundaries."""
from fractions import Fraction as F
from itertools import product
from math import prod,comb
rows={7:((80,91,210),(45,148,273),(86,44,334),(80,88,213),(69,93,328),(82,80,220),(81,59,274)),
      8:((130,142,330),(75,236,424),(141,75,519),(130,139,334),(112,150,511),(129,130,346),(132,95,430))}
def rates(k):
    c=comb(k+3,4)
    return tuple(tuple(c-r for r in row) for row in rows[k])
def exps(k):
    (p,q,r),(a,b,t),(e,f,o),(i,j,l),(x,y,z),(h,d,n),(s,v,g)=rates(k)
    assert r==0 and e+o==0
    return (2*p+q,a,a+b,a+b+t,e+f,i+j+l,i,-l,x,x+y,x+y+z,h+d,d+n,s+v,s,s+v+g)
def tests(k):
    c=comb(k+3,4)
    goal=243 if k==7 else 382
    def gain(j,*axes):
        return prod(v**p for p,v in zip(rates(k)[j],axes))
    pa,a,u,w,me,le,i,l,x,y,z,m,d,n,t,r=exps(k)
    # Ordered as II1548–1555, right-hand column. The mixed case splits
    # at U=W, with the same row sums on both sides.
    ledger=(pa-18,a+w-10,me-15,me-15,le-9+l,y-6,m-9,n-9)
    assert ledger=={7:(361,319,275,275,243,252,249,271),
                    8:(570,500,429,429,382,392,392,424)}[k]
    assert min(ledger)==goal
    assert 3*c+max(map(sum,rows[k]))<=2000
    # At U=W=1,V=H, applying case 16's rows to case 20 is too expensive.
    assert u-6<goal<=y-6
    assert x+z>=y+6 and y>=z
    assert le-9+l==goal and i-9>=l
    assert me-15>=goal and m-9>=goal and d>=9 and r-t>=9 and n>=m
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
            assert (H**3*U**3)**3/g<=H**-goal
        if H<=U*V and H<=V*W:
            seen[4]+=1
            g=gain(4,U*V*W,V*W,W)
            assert g==U**x*V**y*W**z
            assert (U*V*W)**6/g<=H**-ledger[5]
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

