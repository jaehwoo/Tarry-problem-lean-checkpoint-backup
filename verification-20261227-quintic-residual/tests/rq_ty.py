"""II1228–1273. Test assigned-scale obstructions before formalizing the union."""
from fractions import Fraction as F
from itertools import product
from math import prod
powers=dict(Pa=(24,32,70), Ce=(23,27,107), Me=(26,14,114),
            Le=(24,24,84), Md=(16,24,103), Cd=(17,18,120))
def g(c,*scales):
    return prod(F(x)**(70-r) for x,r in zip(scales,powers[c]))
assert F(487,1161683025219092623645605888)/2 >= F(1,2**90)
assert 3*70+max(map(sum,powers.values())) <= 370
assert 136+24*130+84 <= 4800 and 233+5*190 <= 4800
assert 90+10*370 <= 4000 and 551+90+60*370 <= 24000
count=[0]*7
def test(H,U,V,W,t,B):
    M=max(U,W)
    assert g('Pa',H*H,H,W)==H**130 and g('Me',H*M,H,M)==H**100
    if U*W <= B*H:
        count[0]+=1
        cost=(H**2*U**2*W*max(H,U*W)**2)**3/H**130
        assert cost<=B**13/H**89/U/W
        if U*W<=H: assert cost==U**6*W**3/H**118<=1/H**112/W**3
    if U*W>=H:
        count[1]+=1
        cost=(H**2*U**4*W**3)**2/g('Ce',H*U*W,U*W,W)
        assert cost==1/H**43/U**82/W**47<=1/H**89/U/W
        assert cost==1/H**90/(U*W/H)**47/U**35
    if U*V<=B*H and V*W<=B*H:
        count[2]+=1
        assert (H**2*U*V**2*W*M)**3/H**100<=B**9/H**85
    if U*V>=H:
        count[3]+=1
        assert (H**3*U**3)**3/g('Le',U*H,H,H/V)<=1/H**83/U**23
    if U*V>=H and V*W>=H:
        count[4]+=1
        assert (U**3*V**3*W**3)**2/g('Ce',U*V*W,V*W,W)<=V**4/H**88<=B**4/H**84
    if U*V<=B*H and V*W>=H:
        n=H*U**2*V**2*W**3
        common=H**98*W**9
        assert n**3/common<=B**6/H**89
        assert common<=g('Md',H,H*W,W)
        if t*W>=B**27: assert common<=g('Cd',H*t*W,H*W,W)
        if t*W<=B:
            count[5]+=1
            assert n**3/g('Md',H,H*W,W)<=B**6/H**91
        if t*W>=1:
            count[6]+=1
            assert n**3/g('Cd',H*t*W,H*W,W)<=B**13/H**89/(t*W)**53
for B,H in product(map(F,[1,2,7]),map(F,[1,2,8,127])):
    for U,V,W in product((F(1),H,B*H),repeat=3):
        for t in [F(0),F(1,2)/W,1/W,B/W,(B+1)/W,B**27/W,(B**27+1)/W]:
            test(H,U,V,W,t,B)
assert all(count)
# The full mixed lower bound cannot be transferred to the cubic case.
H=W=F(1024)
t=F(2)/W
assert H**98*W**9<=g('Cd',H*t*W,H*W,W)<g('Md',H,H*W,W)
# Dropping W's cap is false even at fixed t*W.
H,U,V,W,t=map(F,[1,1,1,128,F(1,64)])
assert (H*U**2*V**2*W**3)**3/g('Cd',H*t*W,H*W,W)>1/(t*W)**53
# Three cubic net costs lose the majorant.
H,U,W=map(F,[128,1,128])
assert (H**2*U**4*W**3)**3/g('Ce',H*U*W,U*W,W)>1/H**89/U/W
print('PASS seven Ty comparisons, admissible thresholds, zero displacement and net counts',count)
