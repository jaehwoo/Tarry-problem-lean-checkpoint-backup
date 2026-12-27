import SXLUPf
import SXPackMatrices

/-! All 83² actual entries and the resulting absolute determinant for Pf. -/
namespace PaperI.IntegerRows.SexticPf
open PaperII.SRChart
def rpA (i : Fin 83) : Fin 83 := ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 33, 53, 32, 52, 72, 43, 63, 31, 37, 51, 57, 71, 30, 42, 36, 50, 79, 56, 62, 70, 75, 29, 48, 40, 35, 46, 41, 68, 49, 60, 55, 78, 61, 66, 69, 74, 34, 39, 45, 47, 67, 82, 38, 44, 58, 59, 54, 64, 65, 76, 80, 73, 77, 81] : List (Fin 83)).getD i.val 0
def rpB (i : Fin 83) : Fin 83 := ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 50, 41, 36, 31, 29, 65, 53, 43, 37, 71, 66, 52, 55, 42, 34, 72, 67, 54, 68, 51, 57, 44, 38, 32, 30, 75, 59, 46, 39, 73, 74, 58, 61, 47, 35, 76, 77, 62, 69, 56, 63, 48, 40, 33, 80, 64, 49, 78, 81, 60, 45, 79, 82, 70] : List (Fin 83)).getD i.val 0
def rp : Equiv.Perm (Fin 83) :=
  ⟨rpA, rpB, by unfold Function.LeftInverse; decide +kernel,
    by unfold Function.RightInverse Function.LeftInverse; decide +kernel⟩
def cpA (i : Fin 83) : Fin 83 := ([1, 5, 12, 23, 39, 61, 0, 4, 11, 22, 38, 2, 3, 7, 10, 15, 21, 27, 44, 6, 9, 14, 26, 8, 13, 17, 30, 16, 18, 67, 60, 72, 66, 59, 76, 48, 71, 65, 43, 58, 37, 57, 42, 36, 47, 64, 51, 70, 75, 79, 56, 29, 41, 35, 25, 20, 46, 32, 63, 50, 69, 53, 74, 78, 81, 19, 34, 55, 82, 54, 33, 52, 77, 80, 68, 73, 62, 49, 45, 40, 24, 28, 31] : List (Fin 83)).getD i.val 0
def cpB (i : Fin 83) : Fin 83 := ([6, 0, 11, 12, 7, 1, 19, 13, 23, 20, 14, 8, 2, 24, 21, 15, 27, 25, 28, 65, 55, 16, 9, 3, 80, 54, 22, 17, 81, 51, 26, 82, 57, 70, 66, 53, 43, 40, 10, 4, 79, 52, 42, 38, 18, 78, 56, 44, 35, 77, 59, 46, 71, 61, 69, 67, 50, 41, 39, 33, 30, 5, 76, 58, 45, 37, 32, 29, 74, 60, 47, 36, 31, 75, 62, 48, 34, 72, 63, 49, 73, 64, 68] : List (Fin 83)).getD i.val 0
def cp : Equiv.Perm (Fin 83) :=
  ⟨cpA, cpB, by unfold Function.LeftInverse; decide +kernel,
    by unfold Function.RightInverse Function.LeftInverse; decide +kernel⟩
private theorem group0 : ∀ i : Fin 83,
    packedMatrix .Pf (rp i) (cp 0) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 0 ∧
    packedMatrix .Pf (rp i) (cp 1) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 1 ∧
    packedMatrix .Pf (rp i) (cp 2) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 2 ∧
    packedMatrix .Pf (rp i) (cp 3) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 3 ∧
    packedMatrix .Pf (rp i) (cp 4) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 4 := by decide +kernel
private theorem group5 : ∀ i : Fin 83,
    packedMatrix .Pf (rp i) (cp 5) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 5 ∧
    packedMatrix .Pf (rp i) (cp 6) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 6 ∧
    packedMatrix .Pf (rp i) (cp 7) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 7 ∧
    packedMatrix .Pf (rp i) (cp 8) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 8 ∧
    packedMatrix .Pf (rp i) (cp 9) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 9 := by decide +kernel
private theorem group10 : ∀ i : Fin 83,
    packedMatrix .Pf (rp i) (cp 10) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 10 ∧
    packedMatrix .Pf (rp i) (cp 11) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 11 ∧
    packedMatrix .Pf (rp i) (cp 12) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 12 ∧
    packedMatrix .Pf (rp i) (cp 13) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 13 ∧
    packedMatrix .Pf (rp i) (cp 14) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 14 := by decide +kernel
private theorem group15 : ∀ i : Fin 83,
    packedMatrix .Pf (rp i) (cp 15) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 15 ∧
    packedMatrix .Pf (rp i) (cp 16) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 16 ∧
    packedMatrix .Pf (rp i) (cp 17) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 17 ∧
    packedMatrix .Pf (rp i) (cp 18) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 18 ∧
    packedMatrix .Pf (rp i) (cp 19) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 19 := by decide +kernel
private theorem group20 : ∀ i : Fin 83,
    packedMatrix .Pf (rp i) (cp 20) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 20 ∧
    packedMatrix .Pf (rp i) (cp 21) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 21 ∧
    packedMatrix .Pf (rp i) (cp 22) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 22 ∧
    packedMatrix .Pf (rp i) (cp 23) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 23 ∧
    packedMatrix .Pf (rp i) (cp 24) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 24 := by decide +kernel
private theorem group25 : ∀ i : Fin 83,
    packedMatrix .Pf (rp i) (cp 25) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 25 ∧
    packedMatrix .Pf (rp i) (cp 26) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 26 ∧
    packedMatrix .Pf (rp i) (cp 27) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 27 ∧
    packedMatrix .Pf (rp i) (cp 28) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 28 ∧
    packedMatrix .Pf (rp i) (cp 29) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 29 := by decide +kernel
private theorem group30 : ∀ i : Fin 83,
    packedMatrix .Pf (rp i) (cp 30) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 30 ∧
    packedMatrix .Pf (rp i) (cp 31) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 31 ∧
    packedMatrix .Pf (rp i) (cp 32) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 32 ∧
    packedMatrix .Pf (rp i) (cp 33) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 33 ∧
    packedMatrix .Pf (rp i) (cp 34) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 34 := by decide +kernel
private theorem group35 : ∀ i : Fin 83,
    packedMatrix .Pf (rp i) (cp 35) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 35 ∧
    packedMatrix .Pf (rp i) (cp 36) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 36 ∧
    packedMatrix .Pf (rp i) (cp 37) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 37 ∧
    packedMatrix .Pf (rp i) (cp 38) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 38 ∧
    packedMatrix .Pf (rp i) (cp 39) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 39 := by decide +kernel
private theorem group40 : ∀ i : Fin 83,
    packedMatrix .Pf (rp i) (cp 40) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 40 ∧
    packedMatrix .Pf (rp i) (cp 41) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 41 ∧
    packedMatrix .Pf (rp i) (cp 42) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 42 ∧
    packedMatrix .Pf (rp i) (cp 43) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 43 ∧
    packedMatrix .Pf (rp i) (cp 44) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 44 := by decide +kernel
private theorem group45 : ∀ i : Fin 83,
    packedMatrix .Pf (rp i) (cp 45) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 45 ∧
    packedMatrix .Pf (rp i) (cp 46) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 46 ∧
    packedMatrix .Pf (rp i) (cp 47) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 47 ∧
    packedMatrix .Pf (rp i) (cp 48) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 48 ∧
    packedMatrix .Pf (rp i) (cp 49) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 49 := by decide +kernel
private theorem group50 : ∀ i : Fin 83,
    packedMatrix .Pf (rp i) (cp 50) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 50 ∧
    packedMatrix .Pf (rp i) (cp 51) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 51 ∧
    packedMatrix .Pf (rp i) (cp 52) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 52 ∧
    packedMatrix .Pf (rp i) (cp 53) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 53 ∧
    packedMatrix .Pf (rp i) (cp 54) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 54 := by decide +kernel
private theorem group55 : ∀ i : Fin 83,
    packedMatrix .Pf (rp i) (cp 55) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 55 ∧
    packedMatrix .Pf (rp i) (cp 56) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 56 ∧
    packedMatrix .Pf (rp i) (cp 57) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 57 ∧
    packedMatrix .Pf (rp i) (cp 58) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 58 ∧
    packedMatrix .Pf (rp i) (cp 59) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 59 := by decide +kernel
private theorem group60 : ∀ i : Fin 83,
    packedMatrix .Pf (rp i) (cp 60) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 60 ∧
    packedMatrix .Pf (rp i) (cp 61) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 61 ∧
    packedMatrix .Pf (rp i) (cp 62) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 62 ∧
    packedMatrix .Pf (rp i) (cp 63) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 63 ∧
    packedMatrix .Pf (rp i) (cp 64) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 64 := by decide +kernel
private theorem group65 : ∀ i : Fin 83,
    packedMatrix .Pf (rp i) (cp 65) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 65 ∧
    packedMatrix .Pf (rp i) (cp 66) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 66 ∧
    packedMatrix .Pf (rp i) (cp 67) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 67 ∧
    packedMatrix .Pf (rp i) (cp 68) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 68 ∧
    packedMatrix .Pf (rp i) (cp 69) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 69 := by decide +kernel
private theorem group70 : ∀ i : Fin 83,
    packedMatrix .Pf (rp i) (cp 70) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 70 ∧
    packedMatrix .Pf (rp i) (cp 71) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 71 ∧
    packedMatrix .Pf (rp i) (cp 72) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 72 ∧
    packedMatrix .Pf (rp i) (cp 73) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 73 ∧
    packedMatrix .Pf (rp i) (cp 74) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 74 := by decide +kernel
private theorem group75 : ∀ i : Fin 83,
    packedMatrix .Pf (rp i) (cp 75) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 75 ∧
    packedMatrix .Pf (rp i) (cp 76) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 76 ∧
    packedMatrix .Pf (rp i) (cp 77) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 77 ∧
    packedMatrix .Pf (rp i) (cp 78) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 78 ∧
    packedMatrix .Pf (rp i) (cp 79) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 79 := by decide +kernel
private theorem group80 : ∀ i : Fin 83,
    packedMatrix .Pf (rp i) (cp 80) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 80 ∧
    packedMatrix .Pf (rp i) (cp 81) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 81 ∧
    packedMatrix .Pf (rp i) (cp 82) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) i 82 := by decide +kernel
theorem actual_abs_det :
    |(minorMatrix .Pf (modelStates .Pf)).det| = expected .Pf := by
  have hdet : (mat A : Matrix (Fin 83) (Fin 83) ℤ).det = value := by
    exact @Eq.ndrec ℕ n (fun k => (mat A : Matrix (Fin k) (Fin k) ℤ).det = value) determinant 83 rfl
  refine link_integer .Pf A value rp cp ?_ hdet (by decide +kernel)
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
end PaperI.IntegerRows.SexticPf
