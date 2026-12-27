import SXVLUQ4
import SXPackMatrices

/-! All 83² actual entries and the resulting absolute determinant for Q4. -/
namespace PaperI.IntegerRows.SexticQ4
open PaperII.SVChart
def rpA (i : Fin 83) : Fin 83 := ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 27, 38, 48, 59, 69, 80, 81, 68, 39, 26, 60, 47, 36, 22, 25, 34, 46, 57, 78, 58, 37, 79, 23, 55, 67, 76, 35, 56, 77, 24, 41, 28, 49, 30, 32, 40, 29, 33, 31, 43, 50, 52, 61, 44, 45, 51, 53, 64, 65, 70, 42, 62, 54, 74, 63, 66, 82, 75, 71, 72, 73] : List (Fin 83)).getD i.val 0
def rpB (i : Fin 83) : Fin 83 := ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 35, 44, 51, 36, 31, 22, 53, 58, 55, 60, 56, 59, 37, 48, 34, 42, 23, 30, 57, 52, 72, 61, 65, 66, 38, 33, 24, 54, 62, 67, 63, 68, 74, 45, 49, 39, 41, 25, 32, 64, 73, 76, 69, 70, 77, 46, 29, 26, 71, 80, 81, 82, 75, 79, 47, 50, 40, 43, 27, 28, 78] : List (Fin 83)).getD i.val 0
def rp : Equiv.Perm (Fin 83) :=
  ⟨rpA, rpB, by unfold Function.LeftInverse; decide +kernel,
    by unfold Function.RightInverse Function.LeftInverse; decide +kernel⟩
def cpA (i : Fin 83) : Fin 83 := ([0, 3, 9, 19, 34, 55, 1, 2, 4, 6, 10, 13, 20, 24, 35, 40, 56, 62, 5, 7, 8, 11, 57, 58, 59, 60, 61, 67, 63, 36, 64, 37, 69, 38, 39, 12, 21, 22, 23, 44, 50, 41, 42, 43, 14, 27, 31, 49, 25, 26, 29, 15, 28, 30, 17, 45, 16, 68, 46, 18, 32, 74, 65, 47, 70, 73, 66, 48, 33, 53, 52, 54, 71, 51, 77, 75, 72, 78, 76, 79, 80, 81, 82] : List (Fin 83)).getD i.val 0
def cpB (i : Fin 83) : Fin 83 := ([0, 6, 7, 1, 8, 18, 9, 19, 20, 2, 10, 21, 35, 11, 44, 51, 56, 54, 59, 3, 12, 36, 37, 38, 13, 48, 49, 45, 52, 50, 53, 46, 60, 68, 4, 14, 29, 31, 33, 34, 15, 41, 42, 43, 39, 55, 58, 63, 67, 47, 40, 73, 70, 69, 71, 5, 16, 22, 23, 24, 25, 26, 17, 28, 30, 62, 66, 27, 57, 32, 64, 72, 76, 65, 61, 75, 78, 74, 77, 79, 80, 81, 82] : List (Fin 83)).getD i.val 0
def cp : Equiv.Perm (Fin 83) :=
  ⟨cpA, cpB, by unfold Function.LeftInverse; decide +kernel,
    by unfold Function.RightInverse Function.LeftInverse; decide +kernel⟩
private theorem group0 : ∀ i : Fin 83,
    packedMatrix .Q4 (rp i) (cp 0) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 0 ∧
    packedMatrix .Q4 (rp i) (cp 1) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 1 ∧
    packedMatrix .Q4 (rp i) (cp 2) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 2 ∧
    packedMatrix .Q4 (rp i) (cp 3) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 3 ∧
    packedMatrix .Q4 (rp i) (cp 4) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 4 := by decide +kernel
private theorem group5 : ∀ i : Fin 83,
    packedMatrix .Q4 (rp i) (cp 5) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 5 ∧
    packedMatrix .Q4 (rp i) (cp 6) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 6 ∧
    packedMatrix .Q4 (rp i) (cp 7) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 7 ∧
    packedMatrix .Q4 (rp i) (cp 8) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 8 ∧
    packedMatrix .Q4 (rp i) (cp 9) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 9 := by decide +kernel
private theorem group10 : ∀ i : Fin 83,
    packedMatrix .Q4 (rp i) (cp 10) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 10 ∧
    packedMatrix .Q4 (rp i) (cp 11) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 11 ∧
    packedMatrix .Q4 (rp i) (cp 12) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 12 ∧
    packedMatrix .Q4 (rp i) (cp 13) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 13 ∧
    packedMatrix .Q4 (rp i) (cp 14) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 14 := by decide +kernel
private theorem group15 : ∀ i : Fin 83,
    packedMatrix .Q4 (rp i) (cp 15) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 15 ∧
    packedMatrix .Q4 (rp i) (cp 16) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 16 ∧
    packedMatrix .Q4 (rp i) (cp 17) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 17 ∧
    packedMatrix .Q4 (rp i) (cp 18) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 18 ∧
    packedMatrix .Q4 (rp i) (cp 19) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 19 := by decide +kernel
private theorem group20 : ∀ i : Fin 83,
    packedMatrix .Q4 (rp i) (cp 20) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 20 ∧
    packedMatrix .Q4 (rp i) (cp 21) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 21 ∧
    packedMatrix .Q4 (rp i) (cp 22) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 22 ∧
    packedMatrix .Q4 (rp i) (cp 23) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 23 ∧
    packedMatrix .Q4 (rp i) (cp 24) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 24 := by decide +kernel
private theorem group25 : ∀ i : Fin 83,
    packedMatrix .Q4 (rp i) (cp 25) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 25 ∧
    packedMatrix .Q4 (rp i) (cp 26) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 26 ∧
    packedMatrix .Q4 (rp i) (cp 27) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 27 ∧
    packedMatrix .Q4 (rp i) (cp 28) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 28 ∧
    packedMatrix .Q4 (rp i) (cp 29) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 29 := by decide +kernel
private theorem group30 : ∀ i : Fin 83,
    packedMatrix .Q4 (rp i) (cp 30) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 30 ∧
    packedMatrix .Q4 (rp i) (cp 31) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 31 ∧
    packedMatrix .Q4 (rp i) (cp 32) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 32 ∧
    packedMatrix .Q4 (rp i) (cp 33) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 33 ∧
    packedMatrix .Q4 (rp i) (cp 34) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 34 := by decide +kernel
private theorem group35 : ∀ i : Fin 83,
    packedMatrix .Q4 (rp i) (cp 35) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 35 ∧
    packedMatrix .Q4 (rp i) (cp 36) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 36 ∧
    packedMatrix .Q4 (rp i) (cp 37) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 37 ∧
    packedMatrix .Q4 (rp i) (cp 38) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 38 ∧
    packedMatrix .Q4 (rp i) (cp 39) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 39 := by decide +kernel
private theorem group40 : ∀ i : Fin 83,
    packedMatrix .Q4 (rp i) (cp 40) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 40 ∧
    packedMatrix .Q4 (rp i) (cp 41) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 41 ∧
    packedMatrix .Q4 (rp i) (cp 42) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 42 ∧
    packedMatrix .Q4 (rp i) (cp 43) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 43 ∧
    packedMatrix .Q4 (rp i) (cp 44) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 44 := by decide +kernel
private theorem group45 : ∀ i : Fin 83,
    packedMatrix .Q4 (rp i) (cp 45) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 45 ∧
    packedMatrix .Q4 (rp i) (cp 46) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 46 ∧
    packedMatrix .Q4 (rp i) (cp 47) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 47 ∧
    packedMatrix .Q4 (rp i) (cp 48) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 48 ∧
    packedMatrix .Q4 (rp i) (cp 49) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 49 := by decide +kernel
private theorem group50 : ∀ i : Fin 83,
    packedMatrix .Q4 (rp i) (cp 50) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 50 ∧
    packedMatrix .Q4 (rp i) (cp 51) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 51 ∧
    packedMatrix .Q4 (rp i) (cp 52) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 52 ∧
    packedMatrix .Q4 (rp i) (cp 53) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 53 ∧
    packedMatrix .Q4 (rp i) (cp 54) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 54 := by decide +kernel
private theorem group55 : ∀ i : Fin 83,
    packedMatrix .Q4 (rp i) (cp 55) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 55 ∧
    packedMatrix .Q4 (rp i) (cp 56) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 56 ∧
    packedMatrix .Q4 (rp i) (cp 57) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 57 ∧
    packedMatrix .Q4 (rp i) (cp 58) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 58 ∧
    packedMatrix .Q4 (rp i) (cp 59) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 59 := by decide +kernel
private theorem group60 : ∀ i : Fin 83,
    packedMatrix .Q4 (rp i) (cp 60) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 60 ∧
    packedMatrix .Q4 (rp i) (cp 61) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 61 ∧
    packedMatrix .Q4 (rp i) (cp 62) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 62 ∧
    packedMatrix .Q4 (rp i) (cp 63) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 63 ∧
    packedMatrix .Q4 (rp i) (cp 64) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 64 := by decide +kernel
private theorem group65 : ∀ i : Fin 83,
    packedMatrix .Q4 (rp i) (cp 65) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 65 ∧
    packedMatrix .Q4 (rp i) (cp 66) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 66 ∧
    packedMatrix .Q4 (rp i) (cp 67) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 67 ∧
    packedMatrix .Q4 (rp i) (cp 68) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 68 ∧
    packedMatrix .Q4 (rp i) (cp 69) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 69 := by decide +kernel
private theorem group70 : ∀ i : Fin 83,
    packedMatrix .Q4 (rp i) (cp 70) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 70 ∧
    packedMatrix .Q4 (rp i) (cp 71) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 71 ∧
    packedMatrix .Q4 (rp i) (cp 72) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 72 ∧
    packedMatrix .Q4 (rp i) (cp 73) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 73 ∧
    packedMatrix .Q4 (rp i) (cp 74) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 74 := by decide +kernel
private theorem group75 : ∀ i : Fin 83,
    packedMatrix .Q4 (rp i) (cp 75) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 75 ∧
    packedMatrix .Q4 (rp i) (cp 76) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 76 ∧
    packedMatrix .Q4 (rp i) (cp 77) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 77 ∧
    packedMatrix .Q4 (rp i) (cp 78) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 78 ∧
    packedMatrix .Q4 (rp i) (cp 79) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 79 := by decide +kernel
private theorem group80 : ∀ i : Fin 83,
    packedMatrix .Q4 (rp i) (cp 80) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 80 ∧
    packedMatrix .Q4 (rp i) (cp 81) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 81 ∧
    packedMatrix .Q4 (rp i) (cp 82) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 82 := by decide +kernel
theorem actual_abs_det :
    |(minorMatrix .Q4 (modelStates .Q4)).det| = expected .Q4 := by
  have hdet : (mat A : Matrix (Fin 83) (Fin 83) ℤ).det = value := by
    exact @Eq.ndrec ℕ n (fun k => (mat A : Matrix (Fin k) (Fin k) ℤ).det = value) determinant 83 rfl
  refine link_integer .Q4 A value rp cp ?_ hdet (by decide +kernel)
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
end PaperI.IntegerRows.SexticQ4
