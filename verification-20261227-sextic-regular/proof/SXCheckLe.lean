import SXLULe
import SXPackMatrices

/-! All 83² actual entries and the resulting absolute determinant for Le. -/
namespace PaperI.IntegerRows.SexticLe
open PaperII.SRChart
def rpA (i : Fin 83) : Fin 83 := ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 34, 54, 33, 53, 73, 32, 41, 42, 62, 52, 61, 71, 30, 39, 40, 60, 79, 50, 70, 78, 59, 35, 43, 55, 29, 37, 46, 48, 68, 45, 65, 82, 31, 36, 74, 44, 63, 56, 64, 80, 75, 81, 38, 47, 58, 67, 51, 49, 57, 66, 69, 72, 76, 77] : List (Fin 83)).getD i.val 0
def rpB (i : Fin 83) : Fin 83 := ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 53, 41, 61, 34, 31, 29, 50, 62, 54, 71, 42, 43, 35, 36, 51, 64, 58, 55, 72, 56, 76, 46, 75, 38, 32, 30, 52, 66, 77, 73, 49, 44, 39, 37, 65, 67, 59, 78, 74, 57, 79, 47, 40, 80, 33, 63, 69, 81, 82, 48, 45, 68, 70, 60] : List (Fin 83)).getD i.val 0
def rp : Equiv.Perm (Fin 83) :=
  ⟨rpA, rpB, by unfold Function.LeftInverse; decide +kernel,
    by unfold Function.RightInverse Function.LeftInverse; decide +kernel⟩
def cpA (i : Fin 83) : Fin 83 := ([0, 3, 9, 19, 34, 55, 1, 2, 4, 6, 10, 13, 20, 24, 35, 40, 5, 7, 8, 11, 14, 16, 21, 25, 28, 12, 15, 17, 18, 62, 56, 68, 63, 57, 36, 58, 41, 45, 73, 69, 64, 37, 59, 42, 46, 49, 65, 74, 70, 77, 23, 39, 61, 22, 38, 26, 29, 31, 32, 30, 72, 48, 67, 51, 33, 44, 53, 76, 79, 54, 27, 52, 80, 50, 71, 47, 81, 75, 43, 82, 78, 66, 60] : List (Fin 83)).getD i.val 0
def cpB (i : Fin 83) : Fin 83 := ([0, 6, 7, 1, 8, 16, 9, 17, 18, 2, 10, 19, 25, 11, 20, 26, 21, 27, 28, 3, 12, 22, 53, 50, 13, 23, 55, 70, 24, 56, 59, 57, 58, 64, 4, 14, 34, 41, 54, 51, 15, 36, 43, 78, 65, 37, 44, 75, 61, 45, 73, 63, 71, 66, 69, 5, 30, 33, 35, 42, 82, 52, 29, 32, 40, 46, 81, 62, 31, 39, 48, 74, 60, 38, 47, 77, 67, 49, 80, 68, 72, 76, 79] : List (Fin 83)).getD i.val 0
def cp : Equiv.Perm (Fin 83) :=
  ⟨cpA, cpB, by unfold Function.LeftInverse; decide +kernel,
    by unfold Function.RightInverse Function.LeftInverse; decide +kernel⟩
private theorem group0 : ∀ i : Fin 83,
    packedMatrix .Le (rp i) (cp 0) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 0 ∧
    packedMatrix .Le (rp i) (cp 1) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 1 ∧
    packedMatrix .Le (rp i) (cp 2) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 2 ∧
    packedMatrix .Le (rp i) (cp 3) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 3 ∧
    packedMatrix .Le (rp i) (cp 4) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 4 := by decide +kernel
private theorem group5 : ∀ i : Fin 83,
    packedMatrix .Le (rp i) (cp 5) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 5 ∧
    packedMatrix .Le (rp i) (cp 6) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 6 ∧
    packedMatrix .Le (rp i) (cp 7) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 7 ∧
    packedMatrix .Le (rp i) (cp 8) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 8 ∧
    packedMatrix .Le (rp i) (cp 9) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 9 := by decide +kernel
private theorem group10 : ∀ i : Fin 83,
    packedMatrix .Le (rp i) (cp 10) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 10 ∧
    packedMatrix .Le (rp i) (cp 11) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 11 ∧
    packedMatrix .Le (rp i) (cp 12) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 12 ∧
    packedMatrix .Le (rp i) (cp 13) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 13 ∧
    packedMatrix .Le (rp i) (cp 14) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 14 := by decide +kernel
private theorem group15 : ∀ i : Fin 83,
    packedMatrix .Le (rp i) (cp 15) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 15 ∧
    packedMatrix .Le (rp i) (cp 16) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 16 ∧
    packedMatrix .Le (rp i) (cp 17) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 17 ∧
    packedMatrix .Le (rp i) (cp 18) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 18 ∧
    packedMatrix .Le (rp i) (cp 19) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 19 := by decide +kernel
private theorem group20 : ∀ i : Fin 83,
    packedMatrix .Le (rp i) (cp 20) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 20 ∧
    packedMatrix .Le (rp i) (cp 21) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 21 ∧
    packedMatrix .Le (rp i) (cp 22) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 22 ∧
    packedMatrix .Le (rp i) (cp 23) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 23 ∧
    packedMatrix .Le (rp i) (cp 24) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 24 := by decide +kernel
private theorem group25 : ∀ i : Fin 83,
    packedMatrix .Le (rp i) (cp 25) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 25 ∧
    packedMatrix .Le (rp i) (cp 26) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 26 ∧
    packedMatrix .Le (rp i) (cp 27) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 27 ∧
    packedMatrix .Le (rp i) (cp 28) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 28 ∧
    packedMatrix .Le (rp i) (cp 29) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 29 := by decide +kernel
private theorem group30 : ∀ i : Fin 83,
    packedMatrix .Le (rp i) (cp 30) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 30 ∧
    packedMatrix .Le (rp i) (cp 31) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 31 ∧
    packedMatrix .Le (rp i) (cp 32) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 32 ∧
    packedMatrix .Le (rp i) (cp 33) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 33 ∧
    packedMatrix .Le (rp i) (cp 34) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 34 := by decide +kernel
private theorem group35 : ∀ i : Fin 83,
    packedMatrix .Le (rp i) (cp 35) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 35 ∧
    packedMatrix .Le (rp i) (cp 36) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 36 ∧
    packedMatrix .Le (rp i) (cp 37) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 37 ∧
    packedMatrix .Le (rp i) (cp 38) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 38 ∧
    packedMatrix .Le (rp i) (cp 39) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 39 := by decide +kernel
private theorem group40 : ∀ i : Fin 83,
    packedMatrix .Le (rp i) (cp 40) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 40 ∧
    packedMatrix .Le (rp i) (cp 41) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 41 ∧
    packedMatrix .Le (rp i) (cp 42) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 42 ∧
    packedMatrix .Le (rp i) (cp 43) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 43 ∧
    packedMatrix .Le (rp i) (cp 44) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 44 := by decide +kernel
private theorem group45 : ∀ i : Fin 83,
    packedMatrix .Le (rp i) (cp 45) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 45 ∧
    packedMatrix .Le (rp i) (cp 46) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 46 ∧
    packedMatrix .Le (rp i) (cp 47) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 47 ∧
    packedMatrix .Le (rp i) (cp 48) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 48 ∧
    packedMatrix .Le (rp i) (cp 49) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 49 := by decide +kernel
private theorem group50 : ∀ i : Fin 83,
    packedMatrix .Le (rp i) (cp 50) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 50 ∧
    packedMatrix .Le (rp i) (cp 51) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 51 ∧
    packedMatrix .Le (rp i) (cp 52) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 52 ∧
    packedMatrix .Le (rp i) (cp 53) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 53 ∧
    packedMatrix .Le (rp i) (cp 54) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 54 := by decide +kernel
private theorem group55 : ∀ i : Fin 83,
    packedMatrix .Le (rp i) (cp 55) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 55 ∧
    packedMatrix .Le (rp i) (cp 56) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 56 ∧
    packedMatrix .Le (rp i) (cp 57) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 57 ∧
    packedMatrix .Le (rp i) (cp 58) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 58 ∧
    packedMatrix .Le (rp i) (cp 59) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 59 := by decide +kernel
private theorem group60 : ∀ i : Fin 83,
    packedMatrix .Le (rp i) (cp 60) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 60 ∧
    packedMatrix .Le (rp i) (cp 61) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 61 ∧
    packedMatrix .Le (rp i) (cp 62) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 62 ∧
    packedMatrix .Le (rp i) (cp 63) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 63 ∧
    packedMatrix .Le (rp i) (cp 64) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 64 := by decide +kernel
private theorem group65 : ∀ i : Fin 83,
    packedMatrix .Le (rp i) (cp 65) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 65 ∧
    packedMatrix .Le (rp i) (cp 66) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 66 ∧
    packedMatrix .Le (rp i) (cp 67) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 67 ∧
    packedMatrix .Le (rp i) (cp 68) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 68 ∧
    packedMatrix .Le (rp i) (cp 69) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 69 := by decide +kernel
private theorem group70 : ∀ i : Fin 83,
    packedMatrix .Le (rp i) (cp 70) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 70 ∧
    packedMatrix .Le (rp i) (cp 71) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 71 ∧
    packedMatrix .Le (rp i) (cp 72) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 72 ∧
    packedMatrix .Le (rp i) (cp 73) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 73 ∧
    packedMatrix .Le (rp i) (cp 74) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 74 := by decide +kernel
private theorem group75 : ∀ i : Fin 83,
    packedMatrix .Le (rp i) (cp 75) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 75 ∧
    packedMatrix .Le (rp i) (cp 76) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 76 ∧
    packedMatrix .Le (rp i) (cp 77) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 77 ∧
    packedMatrix .Le (rp i) (cp 78) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 78 ∧
    packedMatrix .Le (rp i) (cp 79) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 79 := by decide +kernel
private theorem group80 : ∀ i : Fin 83,
    packedMatrix .Le (rp i) (cp 80) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 80 ∧
    packedMatrix .Le (rp i) (cp 81) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 81 ∧
    packedMatrix .Le (rp i) (cp 82) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 82 := by decide +kernel
theorem actual_abs_det :
    |(minorMatrix .Le (modelStates .Le)).det| = expected .Le := by
  have hdet : (mat A : Matrix (Fin 83) (Fin 83) ℤ).det = value := by
    exact @Eq.ndrec ℕ n (fun k => (mat A : Matrix (Fin k) (Fin k) ℤ).det = value) determinant 83 rfl
  refine link_integer .Le A value rp cp ?_ hdet (by decide +kernel)
  intro i j
  rw [← nMatrix_eq, ← packedMatrix_eq]
  refine congrArg PaperII.SVChart.atZeroInt ?_
  fin_cases j
  · exact (group0 i).1
  · exact (group0 i).2.1
  · exact (group0 i).2.2.1
  · exact (group0 i).2.2.2.1
  · exact (group0 i).2.2.2.2
  · exact (group5 i).1
  · exact (group5 i).2.1
  · exact (group5 i).2.2.1
  · exact (group5 i).2.2.2.1
  · exact (group5 i).2.2.2.2
  · exact (group10 i).1
  · exact (group10 i).2.1
  · exact (group10 i).2.2.1
  · exact (group10 i).2.2.2.1
  · exact (group10 i).2.2.2.2
  · exact (group15 i).1
  · exact (group15 i).2.1
  · exact (group15 i).2.2.1
  · exact (group15 i).2.2.2.1
  · exact (group15 i).2.2.2.2
  · exact (group20 i).1
  · exact (group20 i).2.1
  · exact (group20 i).2.2.1
  · exact (group20 i).2.2.2.1
  · exact (group20 i).2.2.2.2
  · exact (group25 i).1
  · exact (group25 i).2.1
  · exact (group25 i).2.2.1
  · exact (group25 i).2.2.2.1
  · exact (group25 i).2.2.2.2
  · exact (group30 i).1
  · exact (group30 i).2.1
  · exact (group30 i).2.2.1
  · exact (group30 i).2.2.2.1
  · exact (group30 i).2.2.2.2
  · exact (group35 i).1
  · exact (group35 i).2.1
  · exact (group35 i).2.2.1
  · exact (group35 i).2.2.2.1
  · exact (group35 i).2.2.2.2
  · exact (group40 i).1
  · exact (group40 i).2.1
  · exact (group40 i).2.2.1
  · exact (group40 i).2.2.2.1
  · exact (group40 i).2.2.2.2
  · exact (group45 i).1
  · exact (group45 i).2.1
  · exact (group45 i).2.2.1
  · exact (group45 i).2.2.2.1
  · exact (group45 i).2.2.2.2
  · exact (group50 i).1
  · exact (group50 i).2.1
  · exact (group50 i).2.2.1
  · exact (group50 i).2.2.2.1
  · exact (group50 i).2.2.2.2
  · exact (group55 i).1
  · exact (group55 i).2.1
  · exact (group55 i).2.2.1
  · exact (group55 i).2.2.2.1
  · exact (group55 i).2.2.2.2
  · exact (group60 i).1
  · exact (group60 i).2.1
  · exact (group60 i).2.2.1
  · exact (group60 i).2.2.2.1
  · exact (group60 i).2.2.2.2
  · exact (group65 i).1
  · exact (group65 i).2.1
  · exact (group65 i).2.2.1
  · exact (group65 i).2.2.2.1
  · exact (group65 i).2.2.2.2
  · exact (group70 i).1
  · exact (group70 i).2.1
  · exact (group70 i).2.2.1
  · exact (group70 i).2.2.2.1
  · exact (group70 i).2.2.2.2
  · exact (group75 i).1
  · exact (group75 i).2.1
  · exact (group75 i).2.2.1
  · exact (group75 i).2.2.2.1
  · exact (group75 i).2.2.2.2
  · exact (group80 i).1
  · exact (group80 i).2.1
  · exact (group80 i).2.2
#print axioms group0
#print axioms group5
#print axioms group10
#print axioms group15
#print axioms group20
#print axioms group25
#print axioms group30
#print axioms group35
#print axioms group40
#print axioms group45
#print axioms group50
#print axioms group55
#print axioms group60
#print axioms group65
#print axioms group70
#print axioms group75
#print axioms group80
#print axioms actual_abs_det
end PaperI.IntegerRows.SexticLe
