"""II1592–1632. Check strict exponent and cutoff conditions on test cases."""
from math import comb
from fractions import Fraction as Q
from itertools import product

for k,tail in ((11,1139),):
    chi=comb(k+3,4)
    low=chi+3
    assert (comb(k+3,3)-1,chi,low)==(363,1001,1004)
    tests=0
    eps=Q(1,10**8)
    for h,c in product((Q(0),eps,Q(1,2),1-eps,Q(1)), (Q(0),eps,Q(1,2),1-eps,Q(1),1+eps)):
        p=low+h
        eta=c*(tail+1-p)/(p-1)
        q=(1+eta)*(p-1)
        assert (eta>0)==(c>0)
        assert (tail-q)==(1-c)*(tail+1-p)
        assert (q<tail)==(c<1)
        assert (q==tail)==(c==1)
        assert (p-chi-3>0)==(h>0)
        assert p-chi-1>0 and p-chi+1>0
        if not 0<h<1 or not 0<c<1: continue
        for A in (Q(-1),Q(0),Q(10**6)):
            # Pick a positive cutoff satisfying the family's low inequality.
            delta=h/(8*k*(abs(A)+1)+h)
            sigma=(1-delta)*h/(8*k*p)
            assert 0<delta<1 and sigma>0
            assert delta*A/p<2*sigma
            assert delta*A/p-(1-delta)*(p-chi-3)/(2*k*p)+sigma < -sigma
            tests+=1
    print('PASS',k,'chi',chi,'p',low,low+1,'tail',tail,'interior',tests,'strict endpoints checked')

# At length one both none and some 0 can occur. Check the cost of
# their union, and the short-length threshold including equality.
hits=0
for a,d,P in product((0,3),(0,1,4),(2,4,16)):
    size=P**((a+1)*363)
    for e in range(1+d*P.bit_length()+1):
        H=2**e
        estimate=Q(P**((a+1)*363+d*1139),H**1139)
        assert (size<=estimate)==(H<=P**d)
        assert (size==estimate)==(H==P**d)
        for s in (0,363,1000):
            both=Q(P**s,H**1139)+(size if e==0 else 0)
            assert both<=Q(P**(max(s,(a+1)*363)+1),H**1139)
            assert both*8**1001<=Q(P**(max(s,(a+1)*363)+1+3*1001),H**1139)
            hits+=1
print('PASS',hits,'short lengths, double level zero and frame budget')

from pathlib import Path
folder=Path(__file__).resolve().parent
def module(name):
    return next((place/name).read_text() for place in (folder,folder.parent/'proof') if (place/name).is_file())
assert 'd*1139' in module('HLFResidual.lean')
assert '(decay:=1139)' in module('HLPieces.lean')
assert 'chi 11 = 1001' in module('HLVHeight.lean')
ann=module('HLVAnnular.lean')
assert '1004 < p' in ann and 'p < 1005' in ann and '(1+η)*(p-1) < 1139' in ann
final=module('HLSummation.lean')
assert 'η < (1140-p)/(p-1)' in final and '1004 < p' in final and 'p < 1005' in final
print('PASS exponents in degree-eleven Lean statements')

# The length union begins at the first dyadic scale whose P^w
# multiple reaches the target. Test exact thresholds and both neighbors.
from fractions import Fraction
hits=0
for P,w,j,e in product((2,3),(0,1,3),(0,1,2,10),(-eps,Q(0),eps)):
    H=max(Q(1),P**w*2**j+e)
    n=next(k for k in range(30) if H<=P**w*2**k)
    assert (n==j+1 if e>0 else n==j)
    D=P**(1139*w)*H**(-1139)
    total=Q(0)
    for i in range(12):
        term=Q(1,2**(n+i))**1139
        assert term<=D/2**i
        total+=term
    assert total<=2*D<=P*D
    hits+=1
print('PASS',hits,'dyadic length union tests around equality')
