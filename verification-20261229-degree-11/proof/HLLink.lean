import HLModel
namespace PaperII.Finite11
open PaperI
theorem checked_det {i : ℕ} {A : List ℕ} {r : ℕ}
    (hi : 1 ≤ i ∧ i ≤ 22) (hc : checkMatrix i A = true)
    (hd : Finite78.LU.Verified 363 A 3003 r) :
    Finite78.LU.modResidue (rationalMinor i).det r := by
  exact @Finite78.LU.link 363 A 3003 r (rationalMinor i) (fun j : (Fin 363) => totalDegree (inputIndex j).val) hd degree_sum (@checked_entries i A hi hc)

#print axioms checked_det
end PaperII.Finite11
