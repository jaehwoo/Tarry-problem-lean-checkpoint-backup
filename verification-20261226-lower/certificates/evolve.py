import sys
from exact import *
def perm(a):
 x=list(range(34))
 for i,j in a:x[i],x[j]=x[j],x[i]
 return x

def num(x):return int(x.get((0,),0))
def plain(xs):return '['+',\n'.join(str(list(map(num,row))) for row in xs)+']'
def emit(m):
 rows,cs,M=four(m)
 det,r,c,d,L,U=lu(M)
 rr=perm(r);cc=perm(c)
 shape=lambda a:[a.index(i) for i in range(34)]
 b=[[M[i][j] for j in cc] for i in rr]
 begin='PaperI.IntegerRows.B'+m
 ss=f'''import RowCertificate
namespace {begin}
abbrev n : ℕ := 34
def A : List Vec := {plain(b)}
def U : List Vec := {plain(U)}
def L0 : List (Sparse n) := ['''+',\n'.join(str([(j,num(a)) for j,a in enumerate(row) if a]) for row in L)+f''']
def L (i : Fin n) : Sparse n := L0.getD i.val []
def d0 : Vec := {list(map(num,d))}
def d (i : Fin n) : ℤ := d0.getD i.val 0
def value : ℤ := {num(det*(-1)**(len(r)+len(c)))}
'''
 ss+=''.join(f'private theorem row{i} : times (d {i}) (load A ({i} : Fin n)) = timesRows U (L {i}) := by decide +kernel\n' for i in range(34))
 ss+='''private theorem rows (i : Fin n) : times (d i) (load A i) = timesRows U (L i) := by
  fin_cases i
'''+''.join(f'  · exact row{i}\n' for i in range(34))
 ss+='''theorem determinant : (mat A : Matrix (Fin n) (Fin n) ℤ).det = value := by
  apply scaled_lu A U L d value _ _ rows
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms determinant
end '''+begin+'\n'
 bp=Path('B'+m+'.lean')
 if bp.is_file():assert bp.read_text()==ss
 else:bp.write_text(ss)
 a=f'''import B{m}
import IntegerLink
namespace {begin}
open PaperI.PortfolioSlopes
'''
 for key,data in [('rp',rr),('cp',cc)]:
  a+=f'''def {key}A (i : Fin n) : Fin n := ({data} : List (Fin n)).getD i.val 0
def {key}B (i : Fin n) : Fin n := ({shape(data)} : List (Fin n)).getD i.val 0
def {key} : Equiv.Perm (Fin n) :=
  ⟨{key}A, {key}B, by unfold Function.LeftInverse; decide +kernel,
    by unfold Function.RightInverse Function.LeftInverse; decide +kernel⟩
'''
 M=m.lower()
 for i in range(34):
  a+=f'private theorem literal_{i} : ∀ j : Fin n, treeMatrix .{M} (rp {i}) (cp j) = atZeroInt ((mat A : Matrix (Fin n) (Fin n) ℤ) {i} j) := by decide +kernel\n'
 a=a.replace('Fin n','Fin 34')
 a+=f'''theorem actual_abs_det :
    |(minorMatrix .{M} (modelStates .{M})).det| = expected .{M} := by
  have hdet : (mat A : Matrix (Fin 34) (Fin 34) ℤ).det = value := by
    exact @Eq.ndrec ℕ n (fun k => (mat A : Matrix (Fin k) (Fin k) ℤ).det = value) determinant 34 rfl
  refine link_integer .{M} A value rp cp ?_ hdet (by decide +kernel)
  intro i
  fin_cases i
'''+''.join('  · exact literal_'+str(i)+'\n' for i in range(34))+f'''#print axioms actual_abs_det
end {begin}
'''
 Path('C'+m+'.lean').write_text(a)
if __name__=='__main__':
 for m in sys.argv[1:]:emit(m)
