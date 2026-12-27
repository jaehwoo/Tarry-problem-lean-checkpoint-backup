"""I1936–1957, I1968–1989, II1491–1555. Exact-rational vertex regression."""
from itertools import combinations
from fractions import Fraction as F
from math import comb

# Sample counts, then R and printed b in each degree. Original row numbers begin at 1.
data=[
(4,20,200,410,372,36,318,636,582),
(3,51,123,305,393,82,201,472,613),
(4,210,80,91,361,330,130,142,570),
(3,81,116,228,416,135,180,356,652),
(5,32,84,336,292,51,136,524,461),
(5,80,54,496,274,130,90,770,428),
(4,82,80,220,249,129,130,346,392),
(4,64,62,318,285,95,109,511,447),
(4,97,52,255,262,168,86,375,397),
(4,86,334,44,275,141,519,75,429),
(4,86,334,44,263,141,519,75,417),
(4,80,210,91,364,130,330,142,573),
(4,80,210,91,358,130,330,142,567),
(4,78,117,166,386,130,184,256,605),
(4,80,91,210,361,130,142,330,570),
(3,45,148,273,319,75,236,424,500),
(4,86,44,334,275,141,75,519,429),
(4,86,44,334,275,141,75,519,429),
(4,80,88,213,243,130,139,334,382),
(3,69,93,328,252,112,150,511,392),
(4,82,80,220,249,129,130,346,392),
(4,81,59,274,271,132,95,430,424)]
dims=[0,1,0,1,0,1,1,2,2,0,1,1,1,2,2,2,3,3,2,3,3,2]
def constraints(i):
    """(a,b,c,d) for ax+by+cz ≤ d."""
    limits=[[0,int(j<dims[i-1])] for j in range(3)]
    if i==9: limits[0]=[-1,0]
    if i in (11,13): limits[0]=[1,2]
    if i==14: limits[1]=[1,2]
    out=[]
    for j,(u,v) in enumerate(limits):
        lj=[int(j==l) for l in range(3)]
        out.extend([(*[-t for t in lj],-u),(*lj,v)])
    if i==9: out.append((-1,-1,0,0))
    if i==14: out.append((-1,-1,0,-2))
    if i in (15,17,18,21):out.append((1,1,0,1))
    if i in (16,19,20):out.append((-1,-1,0,-1))
    if i in (17,18):out.extend([(0,1,1,1),(-1,0,1,0) if i==17 else (1,0,-1,0)])
    if i in (20,21):out.append((0,-1,-1,-1))
    return out
def weight(i,x,y,z):
    return [(2,1,0,6),(2+x,1+x,x,6+3*x),(2,2,1,6),(2+x,2,1,6+3*x),
            (1,1,0,3),(1+x,1,0,3+3*x),(1,1+x,x,3+3*x),
            (1+x+y,1+y,y,3+3*x+3*y),(1+x+y,1+y,y,3+3*y),
            (1,0,1,5),(1,0,1,1+4*x),(2,x,1,5),(2,x,1,3+2*x),
            (x+y,y,1,-2+3*x+4*y),(2,1,y,4+2*x+y),
            (1+x+y,x+y,y,2+4*x+3*y),(1+x,1,x,2+2*x+2*y+z),
            (1+z,1,z,2+x+2*y+2*z),(1+x,1,1-y,3+3*x),
            (x+y+z,y+z,z,3*x+3*y+3*z),(1,1+z,z,1+2*x+2*y+3*z),
            (1+x,1+y,y,3+3*y)][i-1]
def price(i,k,X):
    row=data[i-1]
    start=1+4*(k-7)
    r=row[start:start+3]
    a=weight(i,*X)
    return sum((comb(k+3,4)-ri)*ai for ri,ai in zip(r,a))-(row[0]-1)*a[3]
def feasible(ineqs,t,eps=0):
    return all(sum(s*x for s,x in zip(g,t))<=g[-1]+eps for g in ineqs)
def det(rows):
    ((a,b,c),(d,e,f),(g,h,j))=rows
    return a*(e*j-f*h)-b*(d*j-g*f)+c*(d*h-g*e)
def vertices(ineqs,eps=0):
    vs=set()
    for c in combinations(ineqs,3):
        d=det([r[:3] for r in c])
        if not d: continue
        v=tuple(F(det([tuple((r[3]+eps if l==a else r[l]) for l in range(3)) for r in c]),d) for a in range(3))
        if feasible(ineqs,v,eps):vs.add(v)
    return sorted(vs)

if __name__=='__main__':
    assert feasible(constraints(9),(-1,1,0))
    assert not feasible(constraints(9),(-1,0,0))
    assert feasible(constraints(14),(0,2,0)) and not feasible(constraints(14),(0,1,0))
    assert feasible(constraints(17),(F(1,2),)*3) and feasible(constraints(18),(F(1,2),)*3)
    assert not feasible(constraints(21),(1,1,1))
    assert feasible(constraints(21),(0,1,0)) and feasible(constraints(22),(0,0,0))
    assert all(vertices(constraints(i))==[(0,0,0)] for i in [1,3,5,10])
    for k in (7,8):
        ledger=[]
        for i,row in enumerate(data,1):
            cons=constraints(i)
            vs=vertices(cons)
            b,t=min((price(i,k,v),v) for v in vs)
            assert b==row[4*(k-6)]
            for eps in (F(1,37),F(1,2)):
                assert min(price(i,k,v) for v in vertices(cons,eps))>=b-4096*eps
            ledger.append(b)
            print('k=%d case=%2d m=%d vertices=%d b=%3d at (%s)'%(k,i,row[0],len(vs),b,','.join(map(str,t))))
        assert [i for i,b in enumerate(ledger,1) if b==min(ledger)]==[19]
        assert min(ledger)=={7:243,8:382}[k]
        assert price(9,k,(-1,0,0))<ledger[8]
        assert price(14,k,(0,1,0))<ledger[13]
        assert price(19,k,(0,1,0))-weight(19,0,1,0)[3] < min(ledger)
    print('PASS 44 exact minima, 88 perturbed domains, tied, signed and degenerate cases.')

def check_lean():
    from pathlib import Path
    import re,ast,operator
    root=Path(__file__).resolve().parent
    def read(name):
        candidates=(root/name,root.parent/'proof'/name,root.parent/'parent'/name)
        return next(p for p in candidates if p.is_file()).read_text()
    s=read('HEScaleData.lean')
    arity={int(i):int(m) for i,m in re.findall(r'^  \| (\d+) => (\d+)$',s,re.M)}
    assert len(arity)==22
    for k,name in [(7,'seven'),(8,'eight')]:
        block=s.split('def '+name+' :')[1].split('  | _ =>')[0]
        ledger=[tuple(map(int,re.findall(r'\d+',l))) for l in block.splitlines()[1:] if l]
        assert len(ledger)==22
        u=1+4*(k-7)
        for i,(n,x,y,z,res,b) in enumerate(ledger,1):
            assert i==n and arity[i]==data[i-1][0] and (x,y,z,b)==data[i-1][u:u+4]
            assert 0<res<1000033
    # Compare the four affine functions on an affine basis of R³.
    block=read('HEScaleDomains.lean').split('def costs ')[1].split('  | _')[0]
    printed=re.findall(r'^  \| (\d+) +=> ⟨(.*)⟩$',block,re.M)
    assert len(printed)==22
    for n,coeffs in printed:
        for t in ((0,0,0),(1,0,0),(0,1,0),(0,0,1)):
            def val(e):
                if isinstance(e,ast.Name): return t['xyz'.index(e.id)]
                if isinstance(e,ast.Constant): return e.value
                if isinstance(e,ast.UnaryOp) and isinstance(e.op,ast.USub):return -val(e.operand)
                f={ast.Add:operator.add,ast.Sub:operator.sub,ast.Mult:operator.mul}[type(e.op)]
                return f(val(e.left),val(e.right))
            a=tuple(val(ast.parse(l.strip(),mode='eval').body) for l in coeffs.split(','))
            assert a==weight(int(n),*t)
    print('PASS Lean data for all arities, output sums, minima and scale formulas.')

if __name__=='__main__':
    check_lean()
