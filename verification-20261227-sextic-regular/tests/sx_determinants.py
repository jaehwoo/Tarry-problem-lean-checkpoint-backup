"""S1186–1361. Exact determinant checks with independent elimination, signs and grades."""
from fractions import Fraction as Q
from pathlib import Path as P
from functools import lru_cache
import re,math
root=P(__file__).resolve().parent
mons=[(x,y,n-x-y) for n in range(1,7) for x in range(n+1) for y in range(n-x+1)]
dets=dict(L4=Q(3**40,2**36),Q3=Q(11,2**29*3**82),P4=Q(2**3*3**38*5**2*7*11),
M5=Q(2**93*3**39*5),L5=Q(2**43*3**48),R4=Q(2**46*3**38*5**4),Q4=Q(7*53*101,2**33*3**24),
Mf=Q(2**60*3**26*5),Pf=Q(2**3*3**38*5**2*7*11),Cf=Q(2**15*5**3*7*11*13,3**24),
Pa=Q(2**83*3**38*5**2*7*11),Me=Q(2**60*3**26*5),Le=Q(2*3**41),
Ce=Q(11*23*241,2**37*3**75),Md=Q(2**46*3**37*5**4),Cd=Q(7*53*101,2**33*3**24))
powers=dict(L4=(10,118,250),Q3=(27,73,192),P4=(126,46,55),M5=(17,48,204),L5=(46,30,302),R4=(31,46,181),Q4=(35,35,205),
Mf=(50,202,27),Pf=(46,126,55),Cf=(34,89,96),Pa=(46,55,126),Me=(50,27,202),Le=(46,46,143),Ce=(46,49,183),Md=(30,47,181),Cd=(35,35,205))
models={}
for line in (root/'sx_rows.txt').read_text().splitlines():
 h=re.search(r'Certificate \$([LQPMRC])_([345afde])\$',line)
 if h:
  k=''.join(h.groups())
  models[k]=[]
 j=re.search(r'^\d+ (\d) & ',line)
 if j:
  t=int(j[1])
  assert len(re.findall(r'\\\(([^)]*)\\\)',line))==line.count(',')+1
  for term in re.findall(r'\\\(([^)]*)\\\)',line):
   mu=[0]*3
   for a,b in re.findall(r'([xyz])(?:\^\{([2-6])\})?',term):
    mu['xyz'.index(a)]=int(b or 1)
   assert ''.join(x+(f'^{{{e}}}' if e>1 else '') for x,e in zip('xyz',mu) if e)==term
   models[k].append((t,mons.index(tuple(mu))))
assert list(models)==list(dets)
assert set(models['R4'])!=set(models['Md'])
grades={'L4':(0,1,2),'L5':(0,1,2),'Mf':(0,1),'Me':(0,2),'Pf':(1,),'Pa':(2,)}
for k,r in models.items():
 assert len(r)==len(set(r))==83,(k,len(r))
 assert sorted(set(t for t,j in r))==list(range(int(k[1]) if k[1].isdigit() else (3 if k=='Ce' else 4)))
 assert tuple(sum(mons[j][i] for t,j in r) for i in range(3))==powers[k]
 assert any(t==1 and (0,j) in r for t,j in r)
 if k in grades:
  for b in [mons,[mons[j] for t,j in r]]:
   w=[sum(m[i] for i in grades[k]) for m in b]
   assert [w.count(i) for i in range(7)]=={3:[0,3,6,10,15,21,28],2:[6,12,15,16,15,12,7],1:[27,21,15,10,6,3,1]}[len(grades[k])]
@lru_cache(None)
def col(k,t,mon,change=False,violate=False):
 t=Q(t)
 a,b,c,d,e,f={'L4':(t,t*t/2,0,t,0,0),'L5':(t,t*t/2,0,t,0,0),'P4':(0,0,0,t,t*t/2,t),'M5':(0,0,t,t,0,0),'R4':(0,0,t,t,t*t/2,t),'Mf':(t,0,0,0,0,t),'Pf':(0,t,t*t/2,0,0,t),'Pa':(2*t,0,t*t,0,t,0),'Me':(0,t,0,0,t,0),'Le':(t,t*t/2,t*t/2,t,t,0),'Md':(0,0,t,t,t*t/2,t)}.get(k,(t,t*t/2,t**3/6,t,t*t/2,t))
 if violate:
  if k=='Pf':a=t+t*t
  if k=='Me':d=t+2*t*t
  if k=='Pa':b,d=t*t,t+3*t*t
 if change:
  h=(13-7*t,3*t*t+2,17*t**3-23,2+7*t**4)
  if k=='Mf':b,c,d,e=h
  if k=='Me':a,c,f=h[:3]
  if k=='Pf':d,e=h[:2]
  if k=='Pa':f=h[0]
  if k in ("L4","L5"):c,e,f=h[:3]
 z=(0,0,0); x=(1,0,0); y=(0,1,0); w=(0,0,1)
 g=({x:1,y:a,w:b,z:c},{y:1,w:d,z:e},{w:1,z:f})
 h={z:Q(1)}
 for i,m in enumerate(mon):
  for _ in range(m):
   hh={}
   for u,v in h.items():
    for p,q in g[i].items():
     if q:
      l=tuple(j+j2 for j,j2 in zip(u,p));hh[l]=hh.get(l,0)+v*q
   h=hh
 return h
def det(a):
 n=len(a)
 d=s=1
 for i in range(n-1):
  if not a[i][i]:
   j=next((j for j in range(i+1,n) if a[j][i]),None)
   if j is None:return 0
   a[i],a[j]=a[j],a[i]
   s*=-1
  p=a[i][i]
  for j in range(i+1,n):
   for v in range(i+1,n):
    a[j][v],r=divmod(a[j][v]*p-a[j][i]*a[i][v],d)
    assert r==0
  d=p
 return s*a[-1][-1]
def mat(k,r,change=False,violate=False):
 raw=[[46656*col(k,t,mu,change,violate).get(mons[j],Q(0)) for mu in mons] for t,j in r]
 assert all(x.denominator==1 for row in raw for x in row)
 return [[int(x) for x in row] for row in raw]

for k,r in models.items():
 v=det(mat(k,r))
 assert abs(v)==dets[k]*46656**83
 assert not det(mat(k,[(0 if t==1 else t,j) for t,j in r]))
 if k in grades:assert det(mat(k,r,True))==v
 print(k,'absolute determinant',dets[k],'output',powers[k],'samples',[sum(t==i for t,j in r) for i in range(max(i for i,j in r)+1)])
print('PASS 1328 ordered row pairs, sixteen exact determinants, six grading checks, grade-lowering perturbations and singularity at colliding nodes.')
def read_lean(name):
 return next(p for p in (root/name,root.parent/'proof'/name) if p.is_file()).read_text()
reg=read_lean('SXVSampleData.lean')
ext=read_lean('SXData.lean')
assert [tuple(map(int,t)) for t in re.findall(r'⟨!\[(\d),(\d),(\d)\], by decide⟩',reg)]==mons
for src,keys in [(reg,list(models)[:7]),(ext,list(models)[7:])]:
 blocks=re.split(r'\| \.([LQPMRC][345afde]) =>',src.split('def literalRows :')[1].split('theorem literalRows_injective')[0])
 assert blocks[1::2]==keys
 for k,part in zip(blocks[1::2],blocks[2::2]):
  assert [tuple(map(int,t)) for t in re.findall(r'\(⟨(\d),by decide⟩, inputIndex (\d+)\)',part)]==models[k]
 assert [Q(t) for t in re.findall(r'=> ([0-9/]+)',src.split('def expectedQ :')[1].split('noncomputable def expected')[0])]==[dets[k] for k in keys]
chart=read_lean('SXVChartData.lean')
for i,a in enumerate('xyz'):
 line=chart.split('def r'+a+' : Cert → ℕ\n')[1].split('\n')[0]
 assert [int(x) for x in re.findall(r'=> (\d+)',line)]==[powers[k][i] for k in list(models)[:7]]
out=ext.split('def exponents :')[1].split('theorem rowExponentSums')[0]
assert [tuple(map(int,t)) for t in re.findall(r'!\[(\d+),(\d+),(\d+)\]',out)]==list(powers.values())[7:]
assert models['Q4']==models['Cd']
assert set(models['R4'])-set(models['Md'])=={(1,mons.index((1,0,5)))}
assert set(models['Md'])-set(models['R4'])=={(0,mons.index((0,1,5)))}
print('PASS the basis, all 1328 ordered Lean row pairs and exponents, distinct R4 and Md, and identical Q4 and Cd.')
for k in ['Pf','Me','Pa']:
 v,w=[det(mat(k,models[k],change,True)) for change in (False,True)]
 assert v*w!=0 and abs(v)!=abs(w)
print('PASS the grade invariances can fail if the limiting restrictions on Pf, Me and Pa are dropped.')

