"""II1194–1278. Test signed axes, the endpoint, and the roles of spectator variables."""
from itertools import product
from fractions import Fraction as F
cases={
'Mf':((26,114,14),lambda h,u,v,w:((h,1,h),h**100)),
'Pf':((24,70,32),lambda h,u,v,w:((h*w,u,h),h**84*w**46)),
'Cf':((17,50,56),lambda h,u,v,w:((w*u,u,h),h**14*w**53*u**73)),
'Pa':((24,32,70),lambda h,u,v,w:((h*h,h,w),h**130)),
'Me':((26,14,114),lambda h,u,v,w:((h*w,h,w),h**100)),
'Le':((24,24,84),lambda h,u,v,w:((u*h,h,h/v),h**78*u**46*v**14)),
'Ce':((23,27,107),lambda h,u,v,w:((h*u*w,u*w,w),h**47*u**90*w**53)),
'Md':((16,24,103),lambda h,u,v,w:((h,h*w,w),h**100*w**13)),
'Cd':((17,18,120),lambda h,u,v,w:((h*u*w,h*w,w),h**105*u**53*w**55))}
for k,(a,fn) in cases.items():
 assert sum(a)<=160
 for h,u,v,w in ((F(1),)*4,(F(3),F(2),F(5),F(7)),(F(5),F(1,3),F(5,2),F(3,7))):
  (x,y,z),g=fn(h,u,v,w)
  for i,j,l in product([-1,1],repeat=3):
   assert abs(F(i*x)**(70-a[0])*F(j*y)**(70-a[1])*F(l*z)**(70-a[2]))==g,k
for h in (F(1),F(2),F(256)):
 for u in (F(0),F(1),h,h*h):
  b=max(h,u)
  assert (h**2*b**3*max(F(1),u/h))**3<=h**27
 assert h**-100*(h**9)**3==h**-73
 if h>1: assert h**-100*(h**9)**4>h**-73
assert F(487,1161683025219092623645605888)*2**89>=1
assert F(487,1161683025219092623645605888)*2**41<1
print('PASS nine exact characters, 216 signed configurations, tiny cubic constant, zero displacement and sharp H^-73 cost.')

