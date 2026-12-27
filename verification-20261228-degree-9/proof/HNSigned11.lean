import HNSigned10
import HNSign
import HELU8_11
import HNCase11
namespace PaperII.Finite9.Signed.S11
open PaperII.Finite78.LU
section
open PaperII.Finite78.C8_10

theorem ordered8 :
    (reduced A : Matrix (Fin 164) (Fin 164) _).det = ((20247*6^990 : ℕ) : ZMod P) :=
  S10.ordered8
#print axioms ordered8
end

section
open PaperII.Finite9.C11

theorem ordered9 :
    (reduced A : Matrix (Fin 55) (Fin 55) _).det = ((679496*6^495 : ℕ) : ZMod P) :=
  by
  rw [show A = PaperII.Finite9.C10.A from rfl]
  exact S10.ordered9
#print axioms ordered9
end

end PaperII.Finite9.Signed.S11
