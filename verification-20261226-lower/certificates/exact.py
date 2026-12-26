"""Reconstruct the S835 and S1583 tables directly from the frozen Supplement."""
import math, re, itertools, json, hashlib
from pathlib import Path
from sympy import Poly, QQ, ZZ, symbols, Matrix, gcd, diff, prod, Rational
from sympy.polys.rings import ring
t=symbols('t')
R,T=ring('t',ZZ)
src=Path(__file__).resolve().parent.parent/'S.tex'
assert hashlib.sha256(src.read_bytes()).hexdigest()=='31b5340997aac383d037029596d1c52c88679cab366263b25ecda7d594aef312'
s=['']+src.read_text().splitlines()
def fac(a):return math.factorial(a)
def cols(d):
 return [(i,j,h-i-j) for h in range(1,d+1) for i in range(h+1) for j in range(h+1-i)]
def coefficients(p):
 return [int(p.get((i,),0)) for i in range(int(p.degree())+1)] if p else []
def nine(w):
 group=lambda r,b:[(r,i,j) for i in range(b+1) for j in range(b+1)]
 rows=group(0,9)[1:]+group(2,6)+group(1,6)+[(1,7,0),(1,0,7)]+group(3,3)+group(4,1)
 cut=lambda xs:[x for x in xs if sum(x)+x[0]==w]
 rows,cs=cut(rows),cut(cols(9))
 assert len(rows)==len(cs)==[2,4,6,9,12,16,20,25,30,25,20,16,12,9,6,4,2,1][w-1]
 def ent(r,i,j,a,b,c):
  p=R.zero
  for u in range(a-r+1):
   v=i-b-2*u; z=a-r-u-v
   if v>=0 and z>=0 and v+2*z+c==j:p+=fac(a)//(fac(u)*fac(v)*fac(z))*T**u
  return p
 return rows,cs,[[ent(*r,*c) for c in cs] for r in rows]
def factors():
 c=int(s[1586].split('=')[1][:-1])
 F=[]
 for i,line in enumerate(s[1592:1616],1):
  j,e,poly=line.split('&')
  assert int(j)==i
  poly=poly.split('$')[1].replace('\\begin{gathered}','').replace('\\end{gathered}','').replace('\\\\','').replace(' ','').replace('^{','**').replace('}','')
  poly=re.sub(r'(\d)t',r'\1*t',poly)
  assert re.fullmatch(r'[0-9t+*\-]+',poly)
  F.append((R.from_expr(Poly(poly,t,domain=ZZ).as_expr()),int(e)))
 return c,F
def lu(orig):
 n=len(orig); A=[row[:] for row in orig];U=[];L=[[] for i in A];d=[R.one]*n
 rs=[];cs=[]
 def gcds(xs):
  g=R.zero
  for x in xs:
   if x: g=g.gcd(x)
   if g==1: break
  return g
 for k in range(n):
  sizes=[sum(map(bool,a)) for a in A]; counts=[sum(bool(row[j]) for row in A[k:]) for j in range(n)]
  gs={i:gcds(A[i]) for i in range(k,n)}
  _,_,_,_,u,v=min((int(a.degree()-gs[i].degree()),(sizes[i]-1)*(counts[j]-1),sizes[i],abs(int(a.LC)),i,j) for i in range(k,n) for j,a in enumerate(A[i]) if a)
  if k!=u:
   rs.append((k,u))
   for M in [A,d,L]:M[k],M[u]=M[u],M[k]
  if k!=v:
   cs.append((k,v))
   for row in A+U: row[k],row[v]=row[v],row[k]
  g=gs[u]; row=[a.exquo(g) for a in A[k]];p=row[k]
  U.append(row);L[k].append(g)
  for i in range(k+1,n):
   if not A[i][k]:
    L[i].append(R.zero); continue
   b=A[i][k]; z=b.gcd(p)
   l=b.exquo(z);q=p.exquo(z)
   A[i]=[x*q-l*y for x,y in zip(A[i],row)]
   d[i]=d[i]*q
   L[i]=[q*x for x in L[i]]+[l]
   red=gcds([d[i]]+A[i]+L[i])
   if red!=1:
    d[i]=d[i].exquo(red)
    L[i]=[x.exquo(red) for x in L[i]]
    A[i]=[x.exquo(red) for x in A[i]]
 D=prod(L[i][i]*U[i][i] for i in range(n)).exquo(prod(d))*(-1)**(len(rs)+len(cs))
 P=[r[:] for r in orig]
 for i,j in rs:P[i],P[j]=P[j],P[i]
 for i,j in cs:
  for row in P:row[i],row[j]=row[j],row[i]
 assert all(P[i][j]*d[i]==sum(a*U[k][j] for k,a in enumerate(L[i]) if a) for i in range(n) for j in range(n))
 return D,rs,cs,d,L,U
models=['Mf','Pf','Cf5','Cf4','Pa','Me','Le','Ce','Md','Cd']
def mono(z):
 assert re.fullmatch(r'([xyz](\^\{[234]\})?)+',z)
 return tuple(int(m[1] or '1') if (m:=re.search(c+r'(?:\^\{([234])\})?',z)) else 0 for c in 'xyz')
def table(m):
 idx=models.index(m)
 start,end=[(878,882),(888,891),(897,901),(907,910),(916,919),(925,928),(934,937),(943,945),(951,954),(960,963)][idx]
 rows=[(int(line[0]),*mono(z)) for line in s[start:end+1] for z in line.split('\\{')[1].split('\\}')[0].split(',\\,')]
 assert len(rows)==len(set(rows))==34
 _,d,r=s[840+idx].split('&')
 assert tuple(map(int,re.findall('[0-9]+',r)))==tuple(sum(row[i] for row in rows) for i in (1,2,3))
 return rows,Rational(*map(int,re.findall('[0-9]+',d)))
def state(m,u):
 # All affine coefficients are scaled by 6, including the diagonal.
 q=6*u
 return {'Mf':(q,0,0,0,0,q),'Pf':(0,q,3*u*u,0,0,q),'Pa':(2*q,0,q*u,0,q,0),'Me':(0,q,0,0,q,0),'Le':(q,3*u*u,3*u*u,q,q,0),'Md':(0,0,q,q,3*u*u,q)}.get(m,(q,3*u*u,u**3,q,3*u*u,q))
def four(m):
 rows,want=table(m);cs=cols(4)
 def entry(row,col):
  t,p,y,z=row; i,j,k=col;a,b,c,d,e,f=state(m,t)
  count=0
  for q in range(min(i-p,y)+1):
   u=y-q
   for r in range(min(i-p-q,z)+1):
    s=i-p-q-r
    for h in range(min(k,z-r)+1):
     v=z-r-h;w=j-u-v
     if w<0:continue
     count+=fac(i)*fac(j)*fac(k)//prod(fac(l) for l in [p,q,r,s,u,v,w,h,k-h])*a**q*b**r*c**s*d**v*e**w*f**(k-h)*6**(p+u+h+4-i-j-k)
  return count
 M=[[entry(r,c) for c in cs] for r in rows]
 assert abs(Matrix(M).det(method='domain-ge'))==want*1296**34
 return rows,cs,[[R(v) for v in r] for r in M]
def check():
 c,F=factors();G=prod(p**e for p,e in F)*c;H=prod(p for p,e in F)
 assert G.degree()==137 and G[0,]==c and H.degree()==112
 assert all(p.gcd(p.diff(T))==1 and all(p.gcd(q)==1 for q,e in F[:i]) for i,(p,e) in enumerate(F))
 for x,deg,g1 in [(H,112,0),(G,137,25)]:
  p=Poly(x.as_expr(),t,modulus=1000003)
  assert p.degree()==deg and p.gcd(p.diff()).degree()==g1 and p.gcd(p.diff()).gcd(p.diff().diff()).degree()==0
 assert nine(18)[2][0][0]==sum(T**a*(fac(9)//fac(a)//fac(9-2*a)//fac(a)) for a in range(5))
 print('D9 factors and derivative tests passed. Checking source matrices.')
 product=R.one
 for w in range(1,19):
  r,k,M=nine(w);p,*_=lu(M)
  # Independent determinant via exact polynomial-domain elimination.
  assert R.from_expr(Matrix([[a.as_expr() for a in row] for row in M]).det(method='domain-ge'))==p
  product*=p;print('D9',w,len(M),p.degree(),p[0,])
 assert product==G
 print('D9 exact signed product OK')
 for m in ['Cf5']+[x for x in models if x!='Cf5']:
  rows,cs,M=four(m);p,*_=lu(M);assert abs(p[0,])==table(m)[1]*1296**34
  print('D4',m,len(rows),Rational(p[0,],1296**34))
  if m=='Cf5':
   assert Matrix([[v.get((0,),0) for v in row] for row in [M[0]]+M[:-1]]).det(method='domain-ge')==0
   assert len(set(rows))==34 and set(cs)==set(cols(4)) and (0,0,0) not in cs
 print('D4 exact absolute determinants and output weights OK')
if __name__=='__main__':check()
