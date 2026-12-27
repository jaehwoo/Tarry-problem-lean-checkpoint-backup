"""II1337–1407. Test signed axes, the endpoint, and the roles of spectator variables."""
from itertools import product
from fractions import Fraction as F
cases={
'Mf':((50, 202, 27),lambda h,u,v,w:((h,1,h),h**175)),
'Pf':((46, 126, 55),lambda h,u,v,w:((h*w,u,h),h**151*w**80)),
'Cf':((34, 89, 96),lambda h,u,v,w:((w*u,u,h),h**30*w**92*u**129)),
'Pa':((46, 55, 126),lambda h,u,v,w:((h*h,h,w),h**231)),
'Me':((50, 27, 202),lambda h,u,v,w:((h*w,h,w),h**175)),
'Le':((46, 46, 143),lambda h,u,v,w:((u*h,h,h/v),h**143*u**80*v**17)),
'Ce':((46, 49, 183),lambda h,u,v,w:((h*u*w,u*w,w),h**80*u**157*w**100)),
'Md':((30, 47, 181),lambda h,u,v,w:((h,h*w,w),h**175*w**24)),
'Cd':((35, 35, 205),lambda h,u,v,w:((h*u*w,h*w,w),h**182*u**91*w**103))}
for k,(a,fn) in cases.items():
 assert sum(a)<=322
 for h,u,v,w in ((F(1),)*4,(F(3),F(2),F(5),F(7)),(F(5),F(1,3),F(5,2),F(3,7))):
  (x,y,z),g=fn(h,u,v,w)
  for i,j,l in product([-1,1],repeat=3):
   assert abs(F(i*x)**(126-a[0])*F(j*y)**(126-a[1])*F(l*z)**(126-a[2]))==g,k
for h in (F(1),F(2),F(256)):
 for u in (F(0),F(1),h,h*h):
  b=max(h,u)
  assert (h**2*b**3*max(F(1),u/h))**3<=h**27
 assert h**-175*(h**9)**3==h**-148
 if h>1: assert h**-175*(h**9)**4>h**-148
ce=F(11*23*241,2**37*3**75)
assert ce*2**149 >= 1 and ce*2**90 < 1
assert cases['Md'][1](3,5,7,11)[1] == 3**175*11**24
assert 3**175*11**25 != 3**175*11**24
print('PASS nine signed characters, 216 configurations, small Ce, terminal power distinction and sharp H^-148 cost.')
