"""II1438 and II1562. Check strict exponent and cutoff conditions on test cases."""
from math import comb
from fractions import Fraction as Q
from itertools import product

for k,tail in ((7,243),(8,382)):
    chi=comb(k+3,4)
    low=chi+3
    assert (comb(k+3,3)-1,chi,low)==((119,210,213) if k==7 else (164,330,333))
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
