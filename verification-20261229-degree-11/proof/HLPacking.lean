import HEFast
namespace PaperII.Finite11
open PaperII.Finite78.LU (B digit)
def packed (g : Fin 6 → ℕ) (u : ℕ × ℕ × ℕ) : ℕ :=
  (6*B + g 0*B^12 + g 1*B^144 + g 2)^u.1 *
  (6*B^12 + g 3*B^144 + g 4)^u.2.1 *
  (6*B^144 + g 5)^u.2.2

def slot (v : ℕ × ℕ × ℕ) : ℕ := v.1 + 12*v.2.1 + 144*v.2.2

end PaperII.Finite11
