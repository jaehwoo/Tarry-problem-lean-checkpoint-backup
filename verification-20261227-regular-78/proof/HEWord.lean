import RowCertificate
import Mathlib.Data.ZMod.Basic

/-! II1455–1457. Nonnegative columns after clearing the degree-dependent
denominators. Slot width 96 suffices for the scaled inputs and the
integer products of the two modular factors. -/
namespace PaperII.Finite78.LU

def B : ℕ := 2^96
def P : ℕ := 1000033
def digit (x i : ℕ) : ℕ := (x >>> (96*i)) % B
def mat {n : ℕ} (A : List ℕ) : Matrix (Fin n) (Fin n) ℕ :=
  fun i j => digit (A.getD j.val 0) i.val

end PaperII.Finite78.LU
