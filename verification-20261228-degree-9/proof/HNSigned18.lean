import HNSigned13
import HNSigned17
import HNSign
import HELU8_18
import HNCase18
namespace PaperII.Finite9.Signed.S18
open PaperII.Finite78.LU
section
open PaperII.Finite78.C8_17

theorem ordered8 :
    (reduced A : Matrix (Fin 164) (Fin 164) _).det = ((20247*6^990 : ℕ) : ZMod P) :=
  S17.ordered8
#print axioms ordered8
end

section
open PaperII.Finite9.C18

theorem ordered9 :
    (reduced A : Matrix (Fin 55) (Fin 55) _).det = ((320537*6^495 : ℕ) : ZMod P) :=
  by
  rw [show A = PaperII.Finite9.C13.A from rfl]
  exact S13.ordered9
#print axioms ordered9
end

end PaperII.Finite9.Signed.S18
