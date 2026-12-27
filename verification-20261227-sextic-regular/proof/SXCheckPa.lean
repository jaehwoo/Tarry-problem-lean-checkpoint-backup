import SXLUPa
import SXPackMatrices

/-! All 83² actual entries and the resulting absolute determinant for Pa. -/
namespace PaperI.IntegerRows.SexticPa
open PaperII.SRChart
def rpA (i : Fin 83) : Fin 83 := ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 33, 53, 32, 52, 72, 43, 63, 31, 37, 51, 57, 71, 30, 36, 42, 62, 79, 50, 56, 70, 75, 29, 35, 41, 48, 68, 46, 40, 60, 49, 66, 78, 55, 61, 69, 74, 34, 39, 45, 47, 67, 82, 38, 54, 44, 65, 59, 58, 64, 73, 76, 77, 81, 80] : List (Fin 83)).getD i.val 0
def rpB (i : Fin 83) : Fin 83 := ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 50, 41, 36, 31, 29, 65, 51, 42, 37, 71, 66, 56, 52, 43, 34, 73, 67, 55, 68, 53, 58, 46, 38, 32, 30, 72, 61, 47, 39, 76, 75, 57, 62, 44, 35, 77, 74, 59, 69, 54, 63, 48, 40, 33, 78, 64, 49, 79, 80, 60, 45, 82, 81, 70] : List (Fin 83)).getD i.val 0
def rp : Equiv.Perm (Fin 83) :=
  ⟨rpA, rpB, by unfold Function.LeftInverse; decide +kernel,
    by unfold Function.RightInverse Function.LeftInverse; decide +kernel⟩
def cpA (i : Fin 83) : Fin 83 := ([0, 3, 9, 19, 34, 55, 1, 4, 10, 20, 35, 2, 5, 6, 11, 13, 21, 24, 40, 7, 12, 14, 25, 8, 15, 16, 28, 17, 18, 56, 62, 57, 63, 68, 41, 64, 36, 58, 45, 69, 73, 37, 59, 42, 65, 70, 46, 49, 74, 77, 22, 38, 60, 29, 47, 71, 43, 26, 31, 66, 75, 50, 52, 78, 80, 23, 39, 61, 72, 48, 30, 67, 32, 44, 27, 51, 33, 76, 54, 53, 81, 79, 82] : List (Fin 83)).getD i.val 0
def cpB (i : Fin 83) : Fin 83 := ([0, 6, 11, 1, 7, 12, 13, 19, 23, 2, 8, 14, 20, 15, 21, 24, 25, 27, 28, 3, 9, 16, 50, 65, 17, 22, 57, 74, 26, 53, 70, 58, 72, 76, 4, 10, 36, 41, 51, 66, 18, 34, 43, 56, 73, 38, 46, 54, 69, 47, 61, 75, 62, 79, 78, 5, 29, 31, 37, 42, 52, 67, 30, 32, 35, 44, 59, 71, 33, 39, 45, 55, 68, 40, 48, 60, 77, 49, 63, 81, 64, 80, 82] : List (Fin 83)).getD i.val 0
def cp : Equiv.Perm (Fin 83) :=
  ⟨cpA, cpB, by unfold Function.LeftInverse; decide +kernel,
    by unfold Function.RightInverse Function.LeftInverse; decide +kernel⟩
private theorem group0 : ∀ i : Fin 83,
    packedMatrix .Pa (rp i) (cp 0) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 0 ∧
    packedMatrix .Pa (rp i) (cp 1) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 1 ∧
    packedMatrix .Pa (rp i) (cp 2) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 2 ∧
    packedMatrix .Pa (rp i) (cp 3) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 3 ∧
    packedMatrix .Pa (rp i) (cp 4) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 4 := by decide +kernel
private theorem group5 : ∀ i : Fin 83,
    packedMatrix .Pa (rp i) (cp 5) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 5 ∧
    packedMatrix .Pa (rp i) (cp 6) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 6 ∧
    packedMatrix .Pa (rp i) (cp 7) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 7 ∧
    packedMatrix .Pa (rp i) (cp 8) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 8 ∧
    packedMatrix .Pa (rp i) (cp 9) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 9 := by decide +kernel
private theorem group10 : ∀ i : Fin 83,
    packedMatrix .Pa (rp i) (cp 10) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 10 ∧
    packedMatrix .Pa (rp i) (cp 11) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 11 ∧
    packedMatrix .Pa (rp i) (cp 12) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 12 ∧
    packedMatrix .Pa (rp i) (cp 13) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 13 ∧
    packedMatrix .Pa (rp i) (cp 14) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 14 := by decide +kernel
private theorem group15 : ∀ i : Fin 83,
    packedMatrix .Pa (rp i) (cp 15) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 15 ∧
    packedMatrix .Pa (rp i) (cp 16) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 16 ∧
    packedMatrix .Pa (rp i) (cp 17) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 17 ∧
    packedMatrix .Pa (rp i) (cp 18) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 18 ∧
    packedMatrix .Pa (rp i) (cp 19) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 19 := by decide +kernel
private theorem group20 : ∀ i : Fin 83,
    packedMatrix .Pa (rp i) (cp 20) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 20 ∧
    packedMatrix .Pa (rp i) (cp 21) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 21 ∧
    packedMatrix .Pa (rp i) (cp 22) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 22 ∧
    packedMatrix .Pa (rp i) (cp 23) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 23 ∧
    packedMatrix .Pa (rp i) (cp 24) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 24 := by decide +kernel
private theorem group25 : ∀ i : Fin 83,
    packedMatrix .Pa (rp i) (cp 25) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 25 ∧
    packedMatrix .Pa (rp i) (cp 26) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 26 ∧
    packedMatrix .Pa (rp i) (cp 27) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 27 ∧
    packedMatrix .Pa (rp i) (cp 28) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 28 ∧
    packedMatrix .Pa (rp i) (cp 29) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 29 := by decide +kernel
private theorem group30 : ∀ i : Fin 83,
    packedMatrix .Pa (rp i) (cp 30) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 30 ∧
    packedMatrix .Pa (rp i) (cp 31) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 31 ∧
    packedMatrix .Pa (rp i) (cp 32) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 32 ∧
    packedMatrix .Pa (rp i) (cp 33) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 33 ∧
    packedMatrix .Pa (rp i) (cp 34) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 34 := by decide +kernel
private theorem group35 : ∀ i : Fin 83,
    packedMatrix .Pa (rp i) (cp 35) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 35 ∧
    packedMatrix .Pa (rp i) (cp 36) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 36 ∧
    packedMatrix .Pa (rp i) (cp 37) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 37 ∧
    packedMatrix .Pa (rp i) (cp 38) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 38 ∧
    packedMatrix .Pa (rp i) (cp 39) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 39 := by decide +kernel
private theorem group40 : ∀ i : Fin 83,
    packedMatrix .Pa (rp i) (cp 40) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 40 ∧
    packedMatrix .Pa (rp i) (cp 41) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 41 ∧
    packedMatrix .Pa (rp i) (cp 42) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 42 ∧
    packedMatrix .Pa (rp i) (cp 43) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 43 ∧
    packedMatrix .Pa (rp i) (cp 44) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 44 := by decide +kernel
private theorem group45 : ∀ i : Fin 83,
    packedMatrix .Pa (rp i) (cp 45) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 45 ∧
    packedMatrix .Pa (rp i) (cp 46) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 46 ∧
    packedMatrix .Pa (rp i) (cp 47) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 47 ∧
    packedMatrix .Pa (rp i) (cp 48) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 48 ∧
    packedMatrix .Pa (rp i) (cp 49) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 49 := by decide +kernel
private theorem group50 : ∀ i : Fin 83,
    packedMatrix .Pa (rp i) (cp 50) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 50 ∧
    packedMatrix .Pa (rp i) (cp 51) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 51 ∧
    packedMatrix .Pa (rp i) (cp 52) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 52 ∧
    packedMatrix .Pa (rp i) (cp 53) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 53 ∧
    packedMatrix .Pa (rp i) (cp 54) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 54 := by decide +kernel
private theorem group55 : ∀ i : Fin 83,
    packedMatrix .Pa (rp i) (cp 55) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 55 ∧
    packedMatrix .Pa (rp i) (cp 56) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 56 ∧
    packedMatrix .Pa (rp i) (cp 57) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 57 ∧
    packedMatrix .Pa (rp i) (cp 58) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 58 ∧
    packedMatrix .Pa (rp i) (cp 59) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 59 := by decide +kernel
private theorem group60 : ∀ i : Fin 83,
    packedMatrix .Pa (rp i) (cp 60) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 60 ∧
    packedMatrix .Pa (rp i) (cp 61) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 61 ∧
    packedMatrix .Pa (rp i) (cp 62) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 62 ∧
    packedMatrix .Pa (rp i) (cp 63) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 63 ∧
    packedMatrix .Pa (rp i) (cp 64) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 64 := by decide +kernel
private theorem group65 : ∀ i : Fin 83,
    packedMatrix .Pa (rp i) (cp 65) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 65 ∧
    packedMatrix .Pa (rp i) (cp 66) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 66 ∧
    packedMatrix .Pa (rp i) (cp 67) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 67 ∧
    packedMatrix .Pa (rp i) (cp 68) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 68 ∧
    packedMatrix .Pa (rp i) (cp 69) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 69 := by decide +kernel
private theorem group70 : ∀ i : Fin 83,
    packedMatrix .Pa (rp i) (cp 70) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 70 ∧
    packedMatrix .Pa (rp i) (cp 71) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 71 ∧
    packedMatrix .Pa (rp i) (cp 72) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 72 ∧
    packedMatrix .Pa (rp i) (cp 73) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 73 ∧
    packedMatrix .Pa (rp i) (cp 74) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 74 := by decide +kernel
private theorem group75 : ∀ i : Fin 83,
    packedMatrix .Pa (rp i) (cp 75) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 75 ∧
    packedMatrix .Pa (rp i) (cp 76) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 76 ∧
    packedMatrix .Pa (rp i) (cp 77) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 77 ∧
    packedMatrix .Pa (rp i) (cp 78) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 78 ∧
    packedMatrix .Pa (rp i) (cp 79) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 79 := by decide +kernel
private theorem group80 : ∀ i : Fin 83,
    packedMatrix .Pa (rp i) (cp 80) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 80 ∧
    packedMatrix .Pa (rp i) (cp 81) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 81 ∧
    packedMatrix .Pa (rp i) (cp 82) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 82 := by decide +kernel
theorem actual_abs_det :
    |(minorMatrix .Pa (modelStates .Pa)).det| = expected .Pa := by
  have hdet : (mat A : Matrix (Fin 83) (Fin 83) ℤ).det = value := by
    exact @Eq.ndrec ℕ n (fun k => (mat A : Matrix (Fin k) (Fin k) ℤ).det = value) determinant 83 rfl
  refine link_integer .Pa A value rp cp ?_ hdet (by decide +kernel)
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
end PaperI.IntegerRows.SexticPa
