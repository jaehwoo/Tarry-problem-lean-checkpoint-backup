"""II1368–1405. Exact price checks and obstructions on all Ty regimes."""
from fractions import Fraction as F
from itertools import product
from math import prod
powers=dict(Pa=(46,55,126), Ce=(46,49,183), Me=(50,27,202),
            Le=(46,46,143), Md=(30,47,181), Cd=(35,35,205))
def g(c,*scales):
    return prod(F(x)**(126-r) for x,r in zip(scales,powers[c]))
assert F(11*23*241,2**37*3**75)/2 >= F(1,2**150)
assert 3*126+max(map(sum,powers.values())) <= 700
count=[0]*7
def test(H,U,V,W,t,B):
    M=max(U,W)
    assert g('Pa',H*H,H,W)==H**231 and g('Me',H*M,H,M)==H**175
    if U*W <= B*H:
        count[0]+=1
        cost=(H**2*U**2*W*max(H,U*W)**2)**3/H**231
        assert cost<=B**13/H**169/U/W
        if U*W<=H: assert cost==U**6*W**3/H**219<=1/H**213/W**3
    if U*W>=H:
        count[1]+=1
        cost=(H**2*U**4*W**3)**2/g('Ce',H*U*W,U*W,W)
        assert cost==1/H**76/U**149/W**94<=1/H**169/U/W
        assert cost==1/H**170/(U*W/H)**94/U**55
    if U*V<=B*H and V*W<=B*H:
        count[2]+=1
        assert (H**2*U*V**2*W*M)**3/H**175<=B**9/H**160
    if U*V>=H:
        count[3]+=1
        assert (H**3*U**3)**3/g('Le',U*H,H,H/V)<=1/H**151/U**54
    if U*V>=H and V*W>=H:
        count[4]+=1
        assert (U**3*V**3*W**3)**2/g('Ce',U*V*W,V*W,W)<=V**17/H**168<=B**17/H**151
    if U*V<=B*H and V*W>=H:
        n=H*U**2*V**2*W**3
        common=H**173*W**9
        assert n**3/common<=B**6/H**164
        assert common<=g('Md',H,H*W,W)
        if t*W>=1: assert common<=g('Cd',H*t*W,H*W,W)
        if t*W<=B:
            count[5]+=1
            assert n**3/g('Md',H,H*W,W)<=B**6/H**166/W**15
        if t*W>=1:
            count[6]+=1
            assert n**3/g('Cd',H*t*W,H*W,W)<=B**6/H**173/(t*W)**91/W**3
for B,H in product(map(F,[1,2,7]),map(F,[1,2,8,127])):
    for U,V,W in product((F(1),H,B*H),repeat=3):
        for t in [F(0),F(1,2)/W,1/W,B/W,(B+1)/W,B**27/W,(B**27+1)/W]:
            test(H,U,V,W,t,B)
assert all(count)
H=W=F(2**20)
t=F(2)/W
assert H**173*W**9<=g('Cd',H*t*W,H*W,W)<g('Md',H,H*W,W)
H=F(1);W=F(128);t=F(2)/W
assert H**173*W**9<=g('Cd',H*t*W,H*W,W)
H,U,W=map(F,[128,1,128])
assert (H**2*U**4*W**3)**3/g('Ce',H*U*W,U*W,W)>1/H**169/U/W
print('PASS seven sextic Ty regimes, threshold, cap, zero and net-count obstructions',count)
# Check the actual normalized signed velocities on both sides of the A split.
assert 230+24*231+151==5925 and 407+5*337==2092
assert 150+10*700<=8000 and 997+150+60*700<=48000
pa,ce,boundary=0,0,0
B=F(8)
for H in (F(1),B**12,B**12+1,B**20):
    for d,e,f,s in product([0,-B,-1,F(1,8),1],[F(1,8),-1,B],[0,1,-1,B],[-1,1]):
        U,W=max(1,H*abs(d)),max(1,H*abs(f))
        if U*W<=B**12*H:
            pa+=1
            boundary+=int(U*W==B**12*H)
            w=s*H/B**24
            x,y,z=w*w*e/2,w*e,W/B**24
            assert (w*y/x,w*e/y)==(2,1) and abs(w*z*d/y)<=1/B and abs(w*f/z)<=1
            assert abs(g('Pa',x,y,z))==abs(x**80*y**71)
            assert H**231*2**150<=B**9600*abs(g('Pa',x,y,z))
        else:
            ce+=1
            w=s*H/B**5
            x,y,z=w**3*d*f,w*w*d*f,w*f
            assert (w*y/x,w*z*d/y,w*f/z)==(1,1,1) and abs(w*e/y)<=1/B
            assert abs(g('Ce',x,y,z))==abs(x**80*y**77/z**57)
            assert H**80*(2*U)**157*(2*W)**100*2**150<=B**9600*abs(g('Ce',x,y,z))
        assert abs(w)*4<=H/2 and 8*abs(w)*B**2<=H/B
assert min(pa,ce,boundary)>0
print('PASS signed Ty A-chart controls (Pa, Ce, Pa boundary)',pa,ce,boundary)
