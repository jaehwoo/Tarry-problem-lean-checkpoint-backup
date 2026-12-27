"""Paper II. Check the D-chart characters and charges, including the product band."""
from fractions import Fraction as F
from itertools import product
exps=[(10,118,250),(27,73,192),(126,46,55),(27,73,192),(17,48,204),(46,30,302),(31,46,181),(35,35,205),(35,35,205)]
m=[4,3,4,3,5,5,4,4,4]
seen=set()
def verify(h,u,w):
 U,W=max(F(1),u),max(F(1),w)
 scales=[(h*h,h,1),(h*h*W,h*W,W),(1,h*h,h),(h*U*W,h*W,W),(h,h,1),(h*U,h,1),(h,h*W,W),(h*U*W,h*W,W),(h*u*w,h*W,W)]
 applies=[U<=h and W==1,U<=h,U==1 and W<=h,W>=h,U==W==1,W==1,w>=1 and u*w<=1,u>=1 and w>=1,u<1 and w>=1 and u*w>=1]
 full=[h**2,h**2*W,h**2,h*U*W,h,h*U,h*W,h*U*W,h*W]
 powers=[h**222,h**239*W**80,h**213,h**146*U**93*W**80,h**175,h**164*U**68,h**166*W**16,h**173*U**82*W**94,h**173*(u*w)**91*W**3]
 for j,(x,y,z) in enumerate(scales):
  if not applies[j]:continue
  seen.add(j)
  a,b,c=exps[j]
  gain=F(x)**(126-a)*F(y)**(126-b)*F(z)**(126-c)
  assert h*U*W<=full[j]
  assert gain == powers[j]*full[j]**(3*(m[j]-1))
  assert powers[j]>=h**164
for h in map(F,(1,2,128)):
 for u,w in product([F(0),F(1,256),1/h,F(1),F(2),h,h*h],repeat=2):verify(h,u,w)
assert len(seen)==9
assert exps[6]!=(30,47,181)
h=F(128)
assert h**176/h**12==h**164 and h**176/h**15<h**164
assert (1/h)**91*h**103==h**12 and h**12/h**9==h**3
print('PASS all nine D rows, zero and tied scales, small-u product, arities and H^-164 endpoint')
