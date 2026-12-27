import HEFast
namespace PaperII.Finite9
open PaperII.Finite78.LU (B digit)
def packed (g : Fin 6 → ℕ) (u : ℕ × ℕ × ℕ) : ℕ :=
  (6*B + g 0*B^10 + g 1*B^100 + g 2)^u.1 *
  (6*B^10 + g 3*B^100 + g 4)^u.2.1 *
  (6*B^100 + g 5)^u.2.2

def slot (v : ℕ × ℕ × ℕ) : ℕ := v.1 + 10*v.2.1 + 100*v.2.2

end PaperII.Finite9
