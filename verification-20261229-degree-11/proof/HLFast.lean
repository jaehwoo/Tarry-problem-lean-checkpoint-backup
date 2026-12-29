import HLPacking
import HLRowData
namespace PaperII.Finite11
open PaperII.Finite78.LU (B digit)
open PaperII.Finite78 (allLt coords model)
def checkColumn (i j : ℕ) (A : List ℕ) : Bool :=
  allLt (fun r =>
    let e := rawRow i r
    digit (A.getD j 0) r ==
      digit (packed (coords (model i) e.1) (rawInput j)) (slot (rawInput e.2))) 363

def checkMatrix (i : ℕ) (A : List ℕ) : Bool :=
  allLt (fun j => checkColumn i j A) 363

end PaperII.Finite11

