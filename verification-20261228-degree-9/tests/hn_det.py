"""Reproduce the 22 ordered degree-nine extensions and their Lean witnesses."""
from pathlib import Path
from hashlib import sha256
from functools import lru_cache
from fractions import Fraction as F
import json, sys
root=Path(__file__).resolve().parent
folder=root.parent/('det' if (root.parent/'det').is_dir() else 'proof')
def load(s):return json.loads((root/s).read_bytes())
old,new=['regular_degree_'+s for s in ('8','9_lifted')]
manifest=load('proof_certificate_manifest.json')
assert new+'_certificates.json'==manifest['degree_nine_proof_input']
for file in [s+'_certificates.json' for s in (old,new)]:
 assert sha256((root/file).read_bytes()).hexdigest()==manifest['sha256'][file]
o,n,oe,ne=[load(s+t+'.json') for t in ('_certificates','_exact_verification') for s in (old,new)]
N,P,B=55,1000033,2**96
assert ne['prime']==oe['prime']==P and 306**9<B
def bs(k):return [(i,j,n-i-j) for n in range(1,k+1) for i in range(n+1) for j in range(n-i+1)]
def g(model,t):
 t=F(t);h=t*t/2;c=t*t*t/6
 return {'L':(t,h,0,t,0,0),'Q':(t,h,c,t,h,t),'P':(0,0,0,t,h,t),'M':(0,0,t,t,0,0),'R':(0,0,t,t,h,t),'Mf':(t,0,0,0,0,t),'Pf':(0,t,h,0,0,t),'Pa':(2*t,0,t*t,0,t,0),'Me':(0,t,0,0,t,0),'Le':(t,h,h,t,t,0)}[model]
def slot(v):return v[0]+10*v[1]+100*v[2]
assert len({slot(v) for v in [(0,0,0)]+bs(9)})==220
assert len({x+9*y+81*z for x,y,z in [(0,0,0)]+bs(9)})<220
@lru_cache(None)
def packed(m,t,u):
 c=tuple(6*x for x in g(m,t))
 assert all(0<=x<=100 and int(x)==x for x in c)
 a,b,c,d,e,f=map(int,c)
 return (6*B+a*B**10+b*B**100+c)**u[0]*(6*B**10+d*B**100+e)**u[1]*(6*B**100+f)**u[2]
def columns(a):
 return [sum(x<<(96*r) for r,x in enumerate(col)) for col in zip(*a)]
def factor(A):
 u=[[v%P for v in a] for a in A]
 l=[[int(r==c) for c in range(N)] for r in range(N)]
 perm=list(range(N));det=1
 for r in range(N):
  j=next(j for j in range(r,N) if u[r][j])
  if j!=r:
   for a in u:a[r],a[j]=a[j],a[r]
   perm[r],perm[j]=perm[j],perm[r]
   det=-det
  det=det*u[r][r]%P
  inv=pow(u[r][r],-1,P)
  for w in range(r+1,N):
   if not u[w][r]: continue
   l[w][r]=f=u[w][r]*inv%P
   u[w]=[(x-f*y)%P for x,y in zip(u[w],u[r])]
 return l,u,perm,det*pow(6,-495,P)%P
def witness(i,a,l,u,p,res):
 s=f'import HEVerified\nimport HNFast\nnamespace PaperII.Finite9.C{i:02}\nopen PaperII.Finite78.LU\n'
 for name,mat in [('A',a),('L',l),('U',u)]:
  s+=f'def {name} : List ℕ := [\n  '+',\n  '.join(map(hex,columns(mat)))+']\n'
 s+='def mask : ℕ := '+hex(sum((2**20-1)<<(96*k) for k in range(N)))+'\n'
 for name,perm in [('σ',p),('τ',[p.index(j) for j in range(N)])]:
  s+=f'def {name} (i : Fin 55) : Fin 55 := ({perm} : List (Fin 55)).getD i.val 0\n'
 s+=f"""def piv : Equiv.Perm (Fin 55) := ⟨σ, τ, by unfold Function.LeftInverse; decide +kernel,
  by unfold Function.RightInverse Function.LeftInverse; decide +kernel⟩

theorem cert : Verified 55 A 495 {res} := by
  exact certify L U mask piv (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem matched : checkMatrix {i} A = true := by decide +kernel
#print axioms cert
#print axioms matched
end PaperII.Finite9.C{i:02}
"""
 return s
assert all(len(z['cases'])==22 for z in [o,n,oe,ne])
for i,(x,y,xv,yv) in enumerate(zip(*(z['cases'] for z in (o,n,oe,ne))),1):
 assert x['name']==y['name']==xv['name']==yv['name'] and x['model']==y['model']
 rows=y['certificates'][0]['rows']
 assert rows[:164]==x['certificates'][0]['rows'] and len(rows)==219
 assert all(sum(v)==9 for t,v in rows[164:])
 A=[[(packed(y['model'],t,u)>>(96*slot(v)))%(B) for u in bs(9)[164:]] for t,v in rows[164:]]
 L,U,p,d=factor(A)
 assert 0<d<P and xv['det_mod_prime']*d%P==yv['det_mod_prime']
 path=folder/f'HNCase{i:02}.lean'
 s=witness(i,A,L,U,p,d)
 if '--write' in sys.argv:path.write_text(s)
 else:assert (path if path.exists() else root.parent/'parent'/path.name).read_text()==s
 print(i,d,xv['det_mod_prime'],yv['det_mod_prime'])
