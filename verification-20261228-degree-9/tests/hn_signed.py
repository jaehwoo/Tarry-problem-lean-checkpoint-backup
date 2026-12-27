"""Independently reconstruct the column permutations in the signed Lean checks."""
import re,ast,json,sys
from pathlib import Path
path=Path(__file__).resolve().parent
def get(name):
 return next(p/name for p in (path.parent/'proof',path.parent/'parent',path.parent/'det',path.parents[1]/'out66'/'parent') if (p/name).exists())
def steps(k,i):
 old={11:10,18:17,21:7}.get(i,i)
 s=get((f'HELU8_{old:02}' if k==8 else f'HNCase{i:02}')+'.lean').read_text()
 p=ast.literal_eval(s.split('def σ')[1].split(':= (')[1].split(' : List')[0]);n=len(p)
 a=list(range(n));t=[]
 for j,b in enumerate(p):
  q=a.index(b)
  if j!=q:a[j],a[q]=a[q],a[j];t.append((j,q))
 assert a==p
 d=1
 for x in 'LU':
  for j,w in enumerate(ast.literal_eval(s.split('def '+x+' : List ℕ := ')[1].split(']')[0]+']')):
   d=d*((w>>(96*j))%(2**96))%1000033
 r=int(re.search('theorem cert : Verified .* A [0-9]+ ([0-9]+)',s)[1])
 assert d*(-1)**len(t)*pow(6,-(990 if k==8 else 495),1000033)%1000033==r
 return old,n,t,r
def both(i):
 parts=[]
 imports=[]
 for k in (8,9):
  old,n,t,r=steps(k,i)
  space=f'Finite78.C8_{old:02}' if k==8 else f'Finite9.C{i:02}'
  deg=990 if k==8 else 495
  duplicate=({11:10,18:17,21:7} if k==8 else {11:10,14:1,17:13,18:13,19:1,21:7}).get(i)
  if duplicate:
   original=steps(k,duplicate)
   assert original[3]==r
   imports.append(f'import HNSigned{duplicate:02}')
   proof = (f"by\n  rw [show A = PaperII.Finite9.C{duplicate:02}.A from rfl]\n  exact S{duplicate:02}.ordered9" if k==9 else f"S{duplicate:02}.ordered8")
   parts.append(f"""section
open PaperII.{space}

theorem ordered{k} :
    (reduced A : Matrix (Fin {n}) (Fin {n}) _).det = (({r}*6^{deg} : ℕ) : ZMod P) :=
  {proof}
#print axioms ordered{k}
end
""")
   continue
  parts.append(f"""section
open PaperII.{space}
def steps{k} : List (Fin {n} × Fin {n}) := {t}

theorem ordered{k} :
    (reduced A : Matrix (Fin {n}) (Fin {n}) _).det = (({r}*6^{deg} : ℕ) : ZMod P) := by
  exact signed L U mask piv steps{k} (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
#print axioms ordered{k}
end
""")
 return "".join(x+"\n" for x in sorted(set(imports)))+f"""import HNSign
import HELU8_{i:02}
import HNCase{i:02}
namespace PaperII.Finite9.Signed.S{i:02}
open PaperII.Finite78.LU
{parts[0]}
{parts[1]}
end PaperII.Finite9.Signed.S{i:02}
"""
for i in range(1,23):
 s=both(i)
 if '--write' in sys.argv:
  target=path.parent/'det'/f'HNSigned{i:02}.lean'
  if not target.exists() or target.read_text()!=s:target.write_text(s)
 else:
  assert get(f'HNSigned{i:02}.lean').read_text()==s
 print(i,steps(8,i)[3],steps(9,i)[3])
