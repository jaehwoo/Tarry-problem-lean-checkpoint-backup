"""Exact Bareiss checks from S1056–1174. The assigned grades are tested
with independent perturbations at the sample points."""
from fractions import Fraction as Q
from pathlib import Path as P
import re, math
from functools import lru_cache
mons=[(x,y,n-x-y) for n in range(1,6) for x in range(n+1) for y in range(n-x+1)]
dets=dict(Mf=Q(5546527766851092480),Pf=Q(10983370863150),Cf=Q(330176000,6561),Pa=Q(772886014477410984630681600),Me=Q(5546527766851092480),Le=Q(17433922005),Ce=Q(487,1161683025219092623645605888),Md=Q(1150471189139816448000),Cd=Q(310841,2821109907456))
powers=dict(Mf=(26,114,14),Pf=(24,70,32),Cf=(17,50,56),Pa=(24,32,70),Me=(26,14,114),Le=(24,24,84),Ce=(23,27,107),Md=(16,24,103),Cd=(17,18,120))
root=P(__file__).resolve().parent
models={}
for line in (root/'rq_rows.txt').read_text().splitlines():
 h=re.search(r'\\mathcal ([MCPL])_([a-z])',line)
 if h:
  k=''.join(h.groups())
  models[k]=[]
  t=None
 r=re.fullmatch(r'\d+ (\d?)&(.*)\\\\',line)
 if not r:continue
 if r[1]: t=int(r[1])
 assert t is not None
 for term in r[2].replace(r'\,','').rstrip(',').split(','):
  mu=[0,0,0]
  for a,b in re.findall(r'([xyz])(?:\^\{([2-5])\})?',term):
   mu['xyz'.index(a)]=int(b or 1)
  assert ''.join(x+(f'^{{{e}}}' if e>1 else '') for x,e in zip('xyz',mu) if e)==term
  models[k].append((t,mons.index(tuple(mu))))
assert list(models)==list(dets)
grades={'Mf':(0,1),'Me':(0,2),'Pf':(1,),'Pa':(2,)}
for k,r in models.items():
 assert len(r)==len(set(r))==55,(k,len(r))
 assert sorted(set(t for t,j in r))==list(range(3 if k=='Ce' else 4))
 assert tuple(sum(mons[j][i] for t,j in r) for i in range(3))==powers[k]
 assert any(t==1 and (0,j) in r for t,j in r)
 if k in grades:
  for b in [mons,[mons[j] for t,j in r]]:
   w=[sum(m[i] for i in grades[k]) for m in b]
   assert [w.count(i) for i in range(6)]==([5,10,12,12,10,6] if len(grades[k])==2 else [20,15,10,6,3,1])
@lru_cache(None)
def col(k,t,mon,change=False,violate=False):
 t=Q(t)
 a,b,c,d,e,f={'Mf':(t,0,0,0,0,t),'Pf':(0,t,t*t/2,0,0,t),'Pa':(2*t,0,t*t,0,t,0),'Me':(0,t,0,0,t,0),'Le':(t,t*t/2,t*t/2,t,t,0),'Md':(0,0,t,t,t*t/2,t)}.get(k,(t,t*t/2,t**3/6,t,t*t/2,t))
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
 if k=='Pa' and violate in ('single','control'):
  b,d,f=Q(int(violate=='single' and t==1)),Q(0),Q(int(change and t==2))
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
 raw=[[7776*col(k,t,mu,change,violate).get(mons[j],Q(0)) for mu in mons] for t,j in r]
 assert all(x.denominator==1 for row in raw for x in row)
 return [[int(x) for x in row] for row in raw]
for k,r in models.items():
 v=det(mat(k,r))
 assert abs(v)==dets[k]*7776**55
 assert not det(mat(k,[(0 if t==1 else t,j) for t,j in r]))
 if k in grades:assert det(mat(k,r,True))==v
 print(k,'absolute determinant',dets[k],'output',powers[k],'samples',[sum(t==i for t,j in r) for i in range(3 if k=='Ce' else 4)])
print('PASS 495 ordered row pairs, nine exact determinants, four gradings, grade-lowering perturbations and singularity at colliding nodes.')

def read_lean(name):
 return next(p for p in (root/name,root.parent/'proof'/name,root.parent/'parent'/name) if p.is_file()).read_text()
src=read_lean('RQData.lean')
v=read_lean('VSampleData.lean')
assert [tuple(map(int,t)) for t in re.findall(r'⟨!\[(\d),(\d),(\d)\], by decide⟩',v)]==mons
blocks=re.split(r'\| \.([MPLC][afed]) =>',src.split('def literalRows :')[1].split('theorem literalRows_injective')[0])
assert blocks[1::2]==list(models)
for k,part in zip(blocks[1::2],blocks[2::2]):
 assert [tuple(map(int,t)) for t in re.findall(r'\(⟨(\d),by decide⟩, inputIndex (\d+)\)',part)]==models[k]
assert [Q(t) for t in re.findall(r'=> ([0-9/]+)',src.split('def expectedQ :')[1].split('noncomputable def expected')[0])]==list(dets.values())
out=src.split('def exponents :')[1].split('theorem rowExponentSums')[0]
assert [tuple(map(int,t)) for t in re.findall(r'!\[(\d+),(\d+),(\d+)\]',out)]==list(powers.values())
print('PASS RQData and VSampleData match S1056–1174, II1181–1189 and the ordered quintic input basis.')

# Negative controls for the restrictions on the Pf, Me and Pa comparisons.
# In each pair, first introduce the forbidden state, then change only
# the putative grade-lowering coordinates, keeping that state fixed.
for k in ('Pf','Me','Pa'):
 v,w=[det(mat(k,models[k],change,True)) for change in (False,True)]
 assert v*w!=0 and abs(v)!=abs(w),k
print('PASS the lower-grade invariance can fail at nonzero Pf a_t, Me d_t and Pa z-shears.')

# A single shear suffices. Leave all other samples and the anchor intact.
for mode,ratio in [('control',Q(1)),('single',Q(487,28))]:
 v,w=[det(mat('Pa',models['Pa'],change,mode)) for change in (False,True)]
 assert abs(v)==dets['Pa']*7776**55 and abs(Q(w,v))==ratio
print('PASS Pa changing f_2 from 0 to 1 gives absolute ratio 1 at zero shears and 487/28 with just b_1=1.')
