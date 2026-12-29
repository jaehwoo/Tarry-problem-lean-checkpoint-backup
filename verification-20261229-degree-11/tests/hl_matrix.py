"""Recompute the full 363 by 363 rational model, triangular factors and permutation witnesses."""
from pathlib import Path
import sys, json, re, hashlib
from functools import lru_cache
from fractions import Fraction as F
root=Path(__file__).resolve().parent.parent
src=root/'src' if (root/'src').exists() else root.parent/'out68/src'
out=root/'proof' if (root/'proof/HLFast.lean').is_file() else root/'det'
def data(name):return json.loads((src/f'regular_degree_11_{name}.json').read_text())['cases']
cases,checks=data('certificates'),data('exact_verification')
N,P,B=363,1000033,2**96
bs=[(i,j,n-i-j) for n in range(1,12) for i in range(n+1) for j in range(n-i+1)]
assert len(bs)==N and sum(map(sum,bs))==3003 and 306**11<B
assert len({x+11*y+121*z for x,y,z in bs})<N
def slot(v):return v[0]+12*v[1]+144*v[2]
assert len(set(map(slot,bs)))==N
def g(m,t):
 h=F(t*t,2);c=F(t*t*t,6)
 return {'L':(t,h,0,t,0,0),'Q':(t,h,c,t,h,t),'P':(0,0,0,t,h,t),'M':(0,0,t,t,0,0),'R':(0,0,t,t,h,t),'Mf':(t,0,0,0,0,t),'Pf':(0,t,h,0,0,t),'Pa':(2*t,0,t*t,0,t,0),'Me':(0,t,0,0,t,0),'Le':(t,h,h,t,t,0)}[m]
@lru_cache(None)
def packed(m,t,u):
 c=tuple(6*x for x in g(m,t))
 assert all(0<=x<=100 and int(x)==x for x in c)
 a,b,c,d,e,f=map(int,c)
 return (6*B+a*B**12+b*B**144+c)**u[0]*(6*B**12+d*B**144+e)**u[1]*(6*B**144+f)**u[2]
def mat(i):
 x=cases[i-1];rows=x['certificates'][0]['rows']
 assert len(rows)==len(set((t,*v) for t,v in rows))==N
 assert set(t for t,v in rows)==set(range(x['m']))
 return [[(packed(x['model'],t,u)>>(96*slot(v)))%(B) for u in bs] for t,v in rows]
def columns(a):
 return [sum(x<<(96*r) for r,x in enumerate(col)) for col in zip(*a)]
def factor(A):
 u=[[v%P for v in a] for a in A]
 l=[[int(r==c) for c in range(N)] for r in range(N)]
 perm=list(range(N));det=1;steps=[]
 for r in range(N):
  j=next(j for j in range(r,N) if u[r][j])
  if j!=r:
   steps.append((r,j))
   for a in u:a[r],a[j]=a[j],a[r]
   perm[r],perm[j]=perm[j],perm[r]
   det=-det
  det=det*u[r][r]%P
  inv=pow(u[r][r],-1,P)
  for w in range(r+1,N):
   if not u[w][r]: continue
   l[w][r]=f=u[w][r]*inv%P
   u[w]=[(x-f*y)%P for x,y in zip(u[w],u[r])]
 return l,u,perm,steps,det*pow(6,-3003,P)%P
def make(i):
 a=mat(i);l,u,p,steps,r=factor(a)
 assert max(map(max,a))<2**84
 assert 0<r==checks[i-1]['det_mod_prime']<P
 s='import HEVerified\nnamespace PaperII.Finite11.C%02d\n'%i
 for name,M in [('A',a),('L',l),('U',u)]:
  s+=f'def {name} : List ℕ := [\n  '+',\n  '.join(map(hex,columns(M)))+']\n'
 for name,perm in [('σ',p),('τ',[p.index(j) for j in range(N)])]:
  val=sum(v<<(10*j) for j,v in enumerate(perm))
  s+=f"def {name} (i : Fin 363) : Fin 363 := Fin.ofNat' 363 (({hex(val)} >>> (10*i.val)) % 1024)\n"
 s+=f"""def piv : Equiv.Perm (Fin 363) := ⟨σ, τ, by unfold Function.LeftInverse; decide +kernel,
  by unfold Function.RightInverse Function.LeftInverse; decide +kernel⟩
def steps : List (Fin 363 × Fin 363) := {steps}
end PaperII.Finite11.C{i:02}
"""
 f=out/f'HLColumn{i:02}.lean'
 if '--write' in sys.argv:
  if not f.exists() or f.read_text()!=s:f.write_text(s)
 else:assert f.read_text()==s
 print(i,r,len(steps),flush=True)
 packed.cache_clear()
if __name__=='__main__':
 assert len(cases)==len(checks)==22
 mirrors={}
 for i in [19]+[i for i in range(1,23) if i!=19]:
  d=next((j for j in range(1,i) if cases[j-1]['model']==cases[i-1]['model'] and cases[j-1]['certificates'][0]['rows']==cases[i-1]['certificates'][0]['rows']),None)
  if d:
   assert checks[d-1]['det_mod_prime']==checks[i-1]['det_mod_prime']
   mirrors[i]=d
   print('duplicate',i,d);continue
  make(i)
 assert mirrors=={11:10,18:17,21:7}
 assert set(map(str,cases[11]['certificates'][0]['rows']))==set(map(str,cases[12]['certificates'][0]['rows']))
 assert checks[11]['det_mod_prime']+checks[12]['det_mod_prime']==P
 w=[cases[11]['certificates'][0]['rows'].index(v) for v in cases[12]['certificates'][0]['rows']]
 assert sum(x>y for i,x in enumerate(w) for y in w[i+1:])==17635
