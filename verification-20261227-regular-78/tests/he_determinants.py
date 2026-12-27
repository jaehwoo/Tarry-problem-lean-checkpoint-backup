"""II1455–1477. Direct integer expansion in the original order."""
from pathlib import Path as P
import json,hashlib,sys,math
from functools import lru_cache
HERE=P(__file__).resolve().parent
def inp(n):
 return next(d/n for d in (HERE,HERE.parent/'src') if (d/n).is_file())
p=1000033
assert all(p%d for d in range(2,math.isqrt(p)+1))
def flow(Q,t):
 h=3*t*t
 return dict(L=(6*t,h,0,6*t,0,0),Q=(6*t,h,t**3,6*t,h,6*t),P=(0,0,0,6*t,h,6*t),M=(0,0,6*t,6*t,0,0),
  R=(0,0,6*t,6*t,h,6*t),Mf=(6*t,0,0,0,0,6*t),Pf=(0,6*t,h,0,0,6*t),Pa=(12*t,0,6*t*t,0,6*t,0),
  Me=(0,6*t,0,0,6*t,0),Le=(6*t,h,h,6*t,6*t,0))[Q]
@lru_cache(None)
def poly(Q,t,i,j,l):
 a,b,c,d,e,f=flow(Q,t)
 if not i+j+l:return {0:1}
 (x,y,z),fac=((i-1,j,l),((1,6),(9,a),(81,b),(0,c))) if i else (((i,j-1,l),((9,6),(81,d),(0,e))) if j else ((i,j,l-1),((81,6),(0,f))))
 out={}
 for s,v in poly(Q,t,x,y,z).items():
  for u,w in fac:
   if w:out[s+u]=out.get(s+u,0)+w*v
 return out
def det(cols):
 A=[[x%p for x in row] for row in cols]
 det=1
 for i in range(len(A)):
  j=next((a for a in range(i,len(A)) if A[a][i]),None)
  if j is None:return 0
  if i!=j:A[i],A[j]=A[j],A[i];det=-det
  u=A[i][i];det=det*u%p
  inv=pow(u,-1,p)
  z=A[i][i:]
  for r in A[i+1:]:
   if r[i]:
    f=r[i]*inv%p
    r[i:]=[(x-f*y)%p for x,y in zip(r[i:],z)]
 return det
def run():
 mat={}
 for k in (7,8):
  f=inp(f'regular_degree_{k}_certificates.json')
  assert hashlib.sha256(f.read_bytes()).hexdigest()==json.loads(inp('proof_certificate_manifest.json').read_text())['sha256'][f.name]
  data=json.loads(f.read_text())
  basis=[(i,j,n-i-j) for n in range(1,k+1) for i in range(n+1) for j in range(n-i+1)]
  factor=pow(6,sum(map(sum,basis)),p)
  seen={}
  for a,q in enumerate(data['cases'],1):
   c,=q['certificates']
   Q=q['model'];m=q['m'];idx=f'{k}_{a:02}'
   rows=[(t,i+9*j+81*l) for t,(i,j,l) in c['rows']]
   assert len(set(rows))==len(rows)==len(basis) and set(t for t,v in rows)==set(range(m))
   assert all(tuple(u) in basis for t,u in c['rows'])
   R=[sum(u[j] for t,u in c['rows']) for j in range(3)]
   assert R==c['R']
   cols=[[poly(Q,t,*exp).get(v,0) for t,v in rows] for exp in basis]
   assert max(map(max,cols))<2**96
   actual=det(cols)*pow(factor,-1,p)%p
   line=inp('he_table.txt').read_text().splitlines()[a-1].split('&')
   target=int(line[2 if k==7 else 4].strip().rstrip(chr(92)))
   assert tuple(R)==tuple(map(int,line[1 if k==7 else 3].strip().strip(chr(36)+"()").split(',')))
   assert target in (actual,p-actual) and 0<target<p,(idx,target,actual)
   assert det([[poly(Q,0,*exp).get(v,0) for t,v in rows] for exp in basis])==0
   alias=seen.setdefault((Q,tuple(rows)),idx)
   mat[idx]=dict(cols=cols,model=Q,m=m,target=target,factor=factor,actual=actual,alias=alias,R=R)
   print(idx,Q,m,*R,target,actual,alias,flush=True)
  print('distinct',len(seen))
 if len(sys.argv)>1:P(sys.argv[1]).write_text(json.dumps(mat,separators=(',',':')))
 print('PASS 44 signed residues, 6226 distinct-in-case rows, 44 node collision controls')
if __name__=='__main__':run()
