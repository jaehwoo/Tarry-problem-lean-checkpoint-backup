"""II1362–1366, II1388–1392. Test overlaps, zeros, sign choices and the fixed-f net powers."""
from fractions import Fraction as Q
from itertools import product
paths = set()
total = 0
for H in map(Q, (1, 2, 8, 64, 1024)):
 for u in (0, 1, H/2, H, 2*H, H**2):
  if u > H**2: continue
  B = max(H,u)
  N = H**2 * B**3 * max(1,u/H)
  assert N <= H**9 and N**3/H**175 <= H**-148
  if u <= H: assert N**3/H**175 == H**-160
  else: assert N**3/H**175 == H**-172*u**12
  for v in (H,-H,Q(0)):
   for a in (Q(0),Q(1), Q(-1), Q(1,2), H/max(u,H)):
    r = abs(a)*H
    if abs(a) == 1: paths.add('M')
    if not v: continue
    z=abs(v)
    total+=1
    if u<=H or abs(a)*u<=z:
     M=H**151*z**80
     if u<=H:
      paths.add('P0')
      assert H**15/M == H**-216
     else:
      paths.add('P1')
      assert (H*z/u)*z*(H*z)*(u/H)*u <= H*z**2*u**2
      assert (H*z**2*u**2)**3/M <= H**-210
    else:
     paths.add('C')
     assert r*u>=H**2
     M=H**30*r**92*u**129
     assert (r**3*u**4/H**2)**3/M <= H**-202*u**-34 <= H**-236
    assert H**175 <= M
assert paths=={'M','P0','P1','C'}
assert Q(2)**-148 == (Q(2)**9)**3/Q(2)**175
# The two signed sample grids and disjoint negative f levels are needed.
for H,L in product([8,128],[8**5,8**18]):
 for sign in (-1,1):
  assert 4*Q(H,L)<=Q(H,2)
  assert len({sign*Q(H,L)*i for i in range(4)})==4
print(f'PASS {total} signed/zero/transition cases, original box and four sharp costs, H^-148 endpoint')

# Use the actual signed short clocks of SXTCalibrate and SXTPrices.
# Exercise both sides of B |a| U = B^18 v and the alpha cutoff.
from collections import Counter
B=Q(8)
checked=Counter()
for H,s,a,c in product((B,B**24,B**38), (-1,1), (0,B**-1,-B**-1,B**-2,-B**-2,B), (0,B**-1,-B**-1, 1,-1)):
 if max(abs(a),abs(c))*B < 1: continue
 v,r=H*abs(c),H*abs(a)
 edge=B**17*v/abs(a) if a else Q(0)
 for d in (0,-1,1,B**-5,-B**-5,edge/H**2,-edge/H**2,2*edge/H**2):
  if abs(d)>B: continue
  u=H**2*abs(d)
  U=max(1,u)
  if H <= B*r:
   mode='Mf'
   w=s*H/B**5
   x,y=w*a, Q(1)
   assert w*y*a/x==1
   score=r**76*H**99/B**875
   ex=(50,202,27)
  elif B*abs(a)*U <= B**18*v:
   mode='Pf'
   w=s*H/B**18
   x,y=w**2*c,U/B**36
   assert abs(w*y*a/x)<=1/B and w**2*c/x==1 and abs(w**2*d/y)<=1
   score=v**80*H**151/B**4158
   ex=(46,126,55)
  else:
   mode='Cf'
   w=s*H/B**5
   x,y=w**3*a*d,w**2*d
   assert w*y*a/x==1 and w**2*d/y==1 and abs(w**2*c/x)<=1/B
   assert u>1 and r*u>=H**2
   score=r**92*H**30*u**129/B**1900
   ex=(34,89,96)
  rx,ry,rz=ex
  direct=abs(x**126*y**126*w**126/(x**rx*y**ry*w**rz))
  assert direct == score and direct*B**20000 >= H**175*2**150
  assert 4*abs(w)<=H/2 and 8*abs(w)*B**2<=H/B
  checked[mode]+=1
assert set(checked)=={'Mf','Pf','Cf'}
print('PASS signed centre, exact character and threshold tests',sorted(checked.items()))
