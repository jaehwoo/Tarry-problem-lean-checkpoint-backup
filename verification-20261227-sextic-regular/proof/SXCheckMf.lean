import SXLUMf
import SXPackMatrices

/-! All 83² actual entries and the resulting absolute determinant for Mf. -/
namespace PaperI.IntegerRows.SexticMf
open PaperII.SRChart
def rpA (i : Fin 83) : Fin 83 := ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 34, 46, 56, 77, 33, 45, 55, 67, 76, 35, 57, 78, 36, 28, 50, 58, 71, 47, 68, 79, 38, 37, 59, 60, 29, 51, 72, 44, 32, 66, 54, 43, 65, 75, 82, 42, 31, 64, 49, 53, 70, 41, 63, 81, 74, 30, 40, 48, 69, 52, 39, 61, 62, 73, 80] : List (Fin 83)).getD i.val 0
def rpB (i : Fin 83) : Fin 83 := ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 41, 52, 73, 64, 56, 32, 28, 37, 40, 49, 48, 78, 74, 69, 63, 59, 55, 33, 29, 45, 75, 66, 42, 53, 77, 67, 58, 34, 30, 38, 43, 50, 51, 79, 80, 70, 65, 60, 57, 35, 46, 76, 68, 44, 54, 81, 72, 61, 36, 31, 39, 47, 82, 71, 62] : List (Fin 83)).getD i.val 0
def rp : Equiv.Perm (Fin 83) :=
  ⟨rpA, rpB, by unfold Function.LeftInverse; decide +kernel,
    by unfold Function.RightInverse Function.LeftInverse; decide +kernel⟩
def cpA (i : Fin 83) : Fin 83 := ([1, 5, 12, 23, 39, 61, 0, 2, 4, 7, 11, 15, 22, 27, 38, 44, 60, 67, 3, 6, 8, 14, 17, 26, 30, 43, 48, 18, 9, 19, 34, 55, 72, 76, 79, 81, 82, 40, 24, 13, 62, 10, 20, 56, 35, 45, 28, 16, 68, 25, 41, 63, 57, 36, 21, 66, 51, 71, 53, 75, 78, 80, 54, 59, 32, 65, 47, 50, 70, 33, 52, 74, 77, 37, 58, 69, 46, 29, 64, 42, 31, 73, 49] : List (Fin 83)).getD i.val 0
def cpB (i : Fin 83) : Fin 83 := ([6, 0, 7, 18, 8, 1, 19, 9, 20, 28, 41, 10, 2, 39, 21, 11, 47, 22, 27, 29, 42, 54, 12, 3, 38, 49, 23, 13, 46, 77, 24, 80, 64, 69, 30, 44, 53, 73, 14, 4, 37, 50, 79, 25, 15, 45, 76, 66, 26, 82, 67, 56, 70, 58, 62, 31, 43, 52, 74, 63, 16, 5, 40, 51, 78, 65, 55, 17, 48, 75, 68, 57, 32, 81, 71, 59, 33, 72, 60, 34, 61, 35, 36] : List (Fin 83)).getD i.val 0
def cp : Equiv.Perm (Fin 83) :=
  ⟨cpA, cpB, by unfold Function.LeftInverse; decide +kernel,
    by unfold Function.RightInverse Function.LeftInverse; decide +kernel⟩
private theorem group0 : ∀ i : Fin 83,
    packedMatrix .Mf (rp i) (cp 0) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 0 ∧
    packedMatrix .Mf (rp i) (cp 1) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 1 ∧
    packedMatrix .Mf (rp i) (cp 2) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 2 ∧
    packedMatrix .Mf (rp i) (cp 3) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 3 ∧
    packedMatrix .Mf (rp i) (cp 4) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 4 := by decide +kernel
private theorem group5 : ∀ i : Fin 83,
    packedMatrix .Mf (rp i) (cp 5) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 5 ∧
    packedMatrix .Mf (rp i) (cp 6) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 6 ∧
    packedMatrix .Mf (rp i) (cp 7) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 7 ∧
    packedMatrix .Mf (rp i) (cp 8) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 8 ∧
    packedMatrix .Mf (rp i) (cp 9) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 9 := by decide +kernel
private theorem group10 : ∀ i : Fin 83,
    packedMatrix .Mf (rp i) (cp 10) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 10 ∧
    packedMatrix .Mf (rp i) (cp 11) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 11 ∧
    packedMatrix .Mf (rp i) (cp 12) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 12 ∧
    packedMatrix .Mf (rp i) (cp 13) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 13 ∧
    packedMatrix .Mf (rp i) (cp 14) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 14 := by decide +kernel
private theorem group15 : ∀ i : Fin 83,
    packedMatrix .Mf (rp i) (cp 15) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 15 ∧
    packedMatrix .Mf (rp i) (cp 16) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 16 ∧
    packedMatrix .Mf (rp i) (cp 17) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 17 ∧
    packedMatrix .Mf (rp i) (cp 18) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 18 ∧
    packedMatrix .Mf (rp i) (cp 19) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 19 := by decide +kernel
private theorem group20 : ∀ i : Fin 83,
    packedMatrix .Mf (rp i) (cp 20) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 20 ∧
    packedMatrix .Mf (rp i) (cp 21) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 21 ∧
    packedMatrix .Mf (rp i) (cp 22) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 22 ∧
    packedMatrix .Mf (rp i) (cp 23) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 23 ∧
    packedMatrix .Mf (rp i) (cp 24) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 24 := by decide +kernel
private theorem group25 : ∀ i : Fin 83,
    packedMatrix .Mf (rp i) (cp 25) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 25 ∧
    packedMatrix .Mf (rp i) (cp 26) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 26 ∧
    packedMatrix .Mf (rp i) (cp 27) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 27 ∧
    packedMatrix .Mf (rp i) (cp 28) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 28 ∧
    packedMatrix .Mf (rp i) (cp 29) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 29 := by decide +kernel
private theorem group30 : ∀ i : Fin 83,
    packedMatrix .Mf (rp i) (cp 30) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 30 ∧
    packedMatrix .Mf (rp i) (cp 31) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 31 ∧
    packedMatrix .Mf (rp i) (cp 32) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 32 ∧
    packedMatrix .Mf (rp i) (cp 33) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 33 ∧
    packedMatrix .Mf (rp i) (cp 34) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 34 := by decide +kernel
private theorem group35 : ∀ i : Fin 83,
    packedMatrix .Mf (rp i) (cp 35) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 35 ∧
    packedMatrix .Mf (rp i) (cp 36) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 36 ∧
    packedMatrix .Mf (rp i) (cp 37) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 37 ∧
    packedMatrix .Mf (rp i) (cp 38) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 38 ∧
    packedMatrix .Mf (rp i) (cp 39) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 39 := by decide +kernel
private theorem group40 : ∀ i : Fin 83,
    packedMatrix .Mf (rp i) (cp 40) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 40 ∧
    packedMatrix .Mf (rp i) (cp 41) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 41 ∧
    packedMatrix .Mf (rp i) (cp 42) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 42 ∧
    packedMatrix .Mf (rp i) (cp 43) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 43 ∧
    packedMatrix .Mf (rp i) (cp 44) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 44 := by decide +kernel
private theorem group45 : ∀ i : Fin 83,
    packedMatrix .Mf (rp i) (cp 45) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 45 ∧
    packedMatrix .Mf (rp i) (cp 46) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 46 ∧
    packedMatrix .Mf (rp i) (cp 47) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 47 ∧
    packedMatrix .Mf (rp i) (cp 48) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 48 ∧
    packedMatrix .Mf (rp i) (cp 49) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 49 := by decide +kernel
private theorem group50 : ∀ i : Fin 83,
    packedMatrix .Mf (rp i) (cp 50) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 50 ∧
    packedMatrix .Mf (rp i) (cp 51) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 51 ∧
    packedMatrix .Mf (rp i) (cp 52) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 52 ∧
    packedMatrix .Mf (rp i) (cp 53) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 53 ∧
    packedMatrix .Mf (rp i) (cp 54) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 54 := by decide +kernel
private theorem group55 : ∀ i : Fin 83,
    packedMatrix .Mf (rp i) (cp 55) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 55 ∧
    packedMatrix .Mf (rp i) (cp 56) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 56 ∧
    packedMatrix .Mf (rp i) (cp 57) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 57 ∧
    packedMatrix .Mf (rp i) (cp 58) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 58 ∧
    packedMatrix .Mf (rp i) (cp 59) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 59 := by decide +kernel
private theorem group60 : ∀ i : Fin 83,
    packedMatrix .Mf (rp i) (cp 60) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 60 ∧
    packedMatrix .Mf (rp i) (cp 61) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 61 ∧
    packedMatrix .Mf (rp i) (cp 62) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 62 ∧
    packedMatrix .Mf (rp i) (cp 63) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 63 ∧
    packedMatrix .Mf (rp i) (cp 64) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 64 := by decide +kernel
private theorem group65 : ∀ i : Fin 83,
    packedMatrix .Mf (rp i) (cp 65) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 65 ∧
    packedMatrix .Mf (rp i) (cp 66) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 66 ∧
    packedMatrix .Mf (rp i) (cp 67) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 67 ∧
    packedMatrix .Mf (rp i) (cp 68) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 68 ∧
    packedMatrix .Mf (rp i) (cp 69) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 69 := by decide +kernel
private theorem group70 : ∀ i : Fin 83,
    packedMatrix .Mf (rp i) (cp 70) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 70 ∧
    packedMatrix .Mf (rp i) (cp 71) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 71 ∧
    packedMatrix .Mf (rp i) (cp 72) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 72 ∧
    packedMatrix .Mf (rp i) (cp 73) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 73 ∧
    packedMatrix .Mf (rp i) (cp 74) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 74 := by decide +kernel
private theorem group75 : ∀ i : Fin 83,
    packedMatrix .Mf (rp i) (cp 75) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 75 ∧
    packedMatrix .Mf (rp i) (cp 76) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 76 ∧
    packedMatrix .Mf (rp i) (cp 77) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 77 ∧
    packedMatrix .Mf (rp i) (cp 78) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 78 ∧
    packedMatrix .Mf (rp i) (cp 79) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 79 := by decide +kernel
private theorem group80 : ∀ i : Fin 83,
    packedMatrix .Mf (rp i) (cp 80) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 80 ∧
    packedMatrix .Mf (rp i) (cp 81) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 81 ∧
    packedMatrix .Mf (rp i) (cp 82) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 82 := by decide +kernel
theorem actual_abs_det :
    |(minorMatrix .Mf (modelStates .Mf)).det| = expected .Mf := by
  have hdet : (mat A : Matrix (Fin 83) (Fin 83) ℤ).det = value := by
    exact @Eq.ndrec ℕ n (fun k => (mat A : Matrix (Fin k) (Fin k) ℤ).det = value) determinant 83 rfl
  refine link_integer .Mf A value rp cp ?_ hdet (by decide +kernel)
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
end PaperI.IntegerRows.SexticMf
