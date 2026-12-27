"""Compare m, model and both sets of (R,r,b) against Paper II."""
from pathlib import Path
import re, json
root=Path(__file__).resolve().parent
def read(name):
 return next((f/name).read_text() for f in (root,root.parent/'src',root.parent/'main',root.parent/'scale',root.parent/'proof',root.parent/'parent') if (f/name).exists())
src=read('HEScaleData.lean')
m={int(i):int(v) for i,v in re.findall(r'\| (\d+) => (\d+)',src.split('def seven')[0])}
cols=[tuple(map(int,row.split(','))) for row in re.findall(r'\| \d+ => ⟨([0-9, ]+)⟩',src)]
assert len(cols)==44
models={}
for row in read('HEFast.lean').split('def model :')[1].split('def coords')[0].splitlines():
 if ' => ' not in row: continue
 lhs,rhs=row.split(' => .')
 for i in re.findall(r'\d+',lhs):models[int(i)]=rhs
 if '_' in lhs:default=rhs
def rows(name):
 for row in read(name).splitlines():
  yield row.split(' ',1)[1].replace(chr(92),'').replace('$','').replace('_','').split(' & ')
S={};E={}
for j,a in enumerate(rows('he_ledger.txt')):
 for y in (a[:len(a)//2],a[len(a)//2:]):
  if j<11:S[int(y[0])]=y[1].split('/')
  else:E[int(y[0])]=list(map(int,y[1:]))
assert set(S)==set(E)==set(m)==set(range(1,23))
for k in (7,8):
 data=json.loads(read(f'regular_degree_{k}_certificates.json'))['cases']
 for i,x in enumerate(rows('he_table.txt'),1):
  q=data[i-1]
  assert q['m']==m[i]==int(S[i][1])
  assert q['model']==models.get(i,default)==S[i][0]
  assert q['minimum_tail']==E[i][k-7]
  assert int(x[0])==i
  a,b=x[1+2*(k-7):3+2*(k-7)]
  exp=tuple(map(int,a.strip('()').split(',')))
  c,=q['certificates']
  assert c['prime']==1000003 and exp==tuple(c['R'])
  assert (*exp,int(b),E[i][k-7])==cols[(k-7)*22+i-1]
 assert len(data)==i==22
 a,b=[q['certificates'][0]['rows'] for q in data[11:13]]
 assert sorted(a)==sorted(b) and a!=b
 print('PASS',k,'22 model and count assignments, output triples, residues and minima. Cases 12/13 have different orders.')

