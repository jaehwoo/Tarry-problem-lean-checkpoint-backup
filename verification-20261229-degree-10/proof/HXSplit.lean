import HXFast
import HESplit
namespace PaperII.Finite10
open PaperII.Finite78 (coords model tabulate tabulate_eq allLt allLt_iff)
open PaperII.Finite78.LU (B digit)
def verifyColumns (i : ℕ) (A : List ℕ) (j : ℕ) : Bool :=
  allLt (fun r =>
    let e := rawRow i r
    digit (A.getD j 0) r ==
      digit (tabulate (fun t => packed (coords (model i) t) (rawInput j)) e.1)
        (slot (rawInput e.2))) 285

def part (i : ℕ) (A : List ℕ) (start len : ℕ) : Bool :=
  allLt (fun j => verifyColumns i A (j+start)) len

theorem join_parts {i : ℕ} {A : List ℕ} {n m : ℕ}
    (h : part i A 0 n = true) (g : part i A n m = true) :
    part i A 0 (n + m) = true := by
  simp only [part,allLt_iff,add_zero] at h g ⊢
  intro j hj
  by_cases h' : j < n
  · exact h _ h'
  · simpa [Nat.sub_add_cancel (le_of_not_gt h')] using g (j-n) (by omega)

theorem of_parts {i : ℕ} {A : List ℕ}
    (h : part i A 0 285 = true) : checkMatrix i A = true := by
  simpa only [part,verifyColumns,tabulate_eq,checkMatrix,checkColumn,add_zero] using h

#print axioms join_parts
#print axioms of_parts
end PaperII.Finite10
