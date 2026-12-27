"""II1451 and II1560, D-omitted rows 1 to 9. Exact exponent and boundary checks."""
from pathlib import Path
import json,re
from itertools import product
from math import comb
root=Path(__file__).resolve().parent
cs='L4 Q3 P4 Q3T M5 L5 R4 Q4 Q4S'.split()
rows="shear shearQ terminal terminalQ mixed mixedL mixedR mixedQ mixedSmall".split()
def locate(name):
 return next(p/name for p in (root,root.parent/'proof',root.parent/'parent',root.parent/'d',root.parent.parent/'he'/'src') if (p/name).is_file())
def slopes(i,h,v,w):
 # TerminalQ specializes W=H. MixedSmall uses V=uw on the triangle u≤1≤uw.
 return [[h],[h,w],[h],[h+w,v],[h],[h,v],[h,w],[h,v,w],[h,v,v+w]][i]

def values(k):
 c={7:210,8:330}[k]
 b={7:243,8:382}[k]
 gain=[];cost=[];rr=[];ms=[]
 for i,l in enumerate(json.loads(locate(f'regular_degree_{k}_certificates.json').read_text())['cases'][:9]):
  a=l['certificates'][0];m=l['m'];r=[sum(mu[j] for _,mu in a['rows']) for j in range(3)]
  assert len(a['rows'])==len({(t,*mu) for t,mu in a['rows']})==comb(k+3,3)-1
  assert {t for t,mu in a['rows']}==set(range(m))
  assert all(len(mu)==3 and min(mu)>=0 and 1<=sum(mu)<=k for t,mu in a['rows'])
  assert l['model']==cs[i][0] and m==int(cs[i][1]) and a['R']==r
  x,y,z=[c-u for u in r];f=3*(m-1)
  h,v,w=[(2*x+y,0,0),(2*x+y,0,x+y+z),(2*y+z,0,0),(x+y,x,x+y+z),(x+y,0,0),(x+y,x,0),(x+y,0,y+z),(x+y,x,x+y+z),(x+y,x,y+z)][i]
  n,j,e=[(2,0,0),(2,0,1),(2,0,0),(1,1,1),(1,0,0),(1,1,0),(1,0,1),(1,1,1),(1,0,1)][i]
  h0,v0,w0=(h-f*n,v-f*j,w-f*e)
  delta=[x*a1+y*a2+z*a3 for a1,a2,a3 in zip(*l['scale'])]
  tail=[d-(m-1)*q for d,q in zip(delta,l['net'])]
  assert delta==a['delta']==slopes(i,h,v,w)
  assert tail==a['tail']==slopes(i,h0,v0,w0)
  # The only extra constraint cuts the last rectangle along a diagonal.
  assert l['ineq']==([[[-1,-1],0]] if i==8 else [])
  corners=[t for t in product(*l['bounds']) if i!=8 or t[0]+t[1]>=0]
  assert len(corners)==(3 if i==8 else 2**len(l['bounds']))
  assert min(tail[0]+sum(d*s for d,s in zip(tail[1:],t)) for t in corners)==l['minimum_tail']
  gain.append((h,v,w));cost.append((h0,v0,w0));rr.append(r);ms.append(m)
  assert sum(abs(a) for a in (x,y,z))<=3*c
  assert all(0<=a for a in (h0,v0,w0))
  assert (h0+w0 if i==3 else h0)==l['minimum_tail']>=b
  if i==3:assert 0<b-h0<w0
  if i==8:
   assert w0>0 and v0>0
   for H in (1,2,4):
    for W in (1,H,H*2):
     for V in (1,W):
      assert H**h*V**v*W**w==(H*V)**x*(H*W)**y//W**(-z)
      assert H**h*V**v*W**w==(H*W)**f*H**h0*V**v0*W**w0
  if i==2:assert x==0
  if i in (0,5):assert x+y+z==0
 return rr,ms,gain,cost
def check_lean(k,rr,ms,gain,cost):
 base={7:'RUV',8:'RWV'}[k]
 text=locate(base+'ChartData.lean').read_text()
 def entries(name):
  block=text.split('def '+name+' : ',1)[1].split('\n\n',1)[0]
  return dict(re.findall(r'\| (\w+) => \.?(\w+)',block))
 assert entries('cert')==dict(zip(rows,cs))
 for name,keys,ns in [('rowId',cs,range(1,10)),('m',cs,ms),*zip(('rx','ry','rz'),[cs]*3,zip(*rr)),*zip('nab',[rows]*3,zip(*cost))]:
  assert entries(name)==dict(zip(keys,map(str,ns)))
 scales=locate(base+'ChartCost.lean').read_text()
 for name,triple in zip(rows,gain):
  expr='*'.join(x+'^'+str(v) for x,v in zip('HVW',triple) if v)
  assert '  | '+name+' => '+expr+'\n' in scales
 sig=locate(base+'Significant.lean').read_text()
 c={7:12,8:14}[k]
 assert c*c >= comb(k+3,3)-1+12
 assert sig.count(f'{c}*(1+|e|)^{k}')==3
 assert f'{c*2**k} * dim {k} * sensors' in sig
 assert f'loss * V^{k+2} < B' in sig
 target={7:243,8:382}[k]
 nt,at,bt=cost[3]
 shift=target-nt
 assert str(target)+' ≤ r.n' in text
 # TerminalQ: H ≤ A W restores the missing H powers, retaining decay in W.
 for H in (1,2,4):
  for A in (1,2,4):
   for W in (1,2,4,8):
    if H<=A*W:
     for V in (1,2):
      assert H**target*V**at*W**(bt-shift) <= A**shift * H**nt * V**at * W**bt
 # MixedSmall: max(1,u) must not be substituted for uw in the determinant.
 h,v,w=gain[8]
 assert v>0 and 2**h*2**v*4**w!=2**h*4**w
 assert '(u*w) w = H^'+str(h)+' * u^'+str(v)+' * w^'+str(v+w) in scales
if __name__=='__main__':
 for k in (7,8):
  rr,ms,gain,cost=values(k)
  check_lean(k,rr,ms,gain,cost)
  print(k,ms,gain,cost)
  assert rr[1]!=rr[3] and rr[7]!=rr[8]
  print('PASS D chart, distinct Q3 and Q4 lists, H=1, u=1, uw=1 and u<1. Terminal shortfall', {7:243,8:382}[k]-cost[3][0])

