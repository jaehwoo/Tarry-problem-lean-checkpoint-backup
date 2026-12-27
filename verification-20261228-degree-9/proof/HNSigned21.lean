import HNSigned07
import HNSign
import HELU8_21
import HNCase21
namespace PaperII.Finite9.Signed.S21
open PaperII.Finite78.LU
section
open PaperII.Finite78.C8_07

theorem ordered8 :
    (reduced A : Matrix (Fin 164) (Fin 164) _).det = ((229701*6^990 : ℕ) : ZMod P) :=
  S07.ordered8
#print axioms ordered8
end

section
open PaperII.Finite9.C21

theorem ordered9 :
    (reduced A : Matrix (Fin 55) (Fin 55) _).det = ((679496*6^495 : ℕ) : ZMod P) :=
  by
  rw [show A = PaperII.Finite9.C07.A from rfl]
  exact S07.ordered9
#print axioms ordered9
end

end PaperII.Finite9.Signed.S21
