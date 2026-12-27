import VLUM5
import VSparse

/-! All 55² actual entries and the resulting absolute determinant for M5. -/
namespace PaperI.IntegerRows.QuinticM5
open PaperII.VChart
def rpA (i : Fin 55) : Fin 55 := ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 17, 29, 39, 49, 22, 34, 44, 54, 23, 19, 14, 26, 36, 46, 31, 41, 51, 18, 13, 30, 40, 50, 25, 35, 45, 16, 15, 27, 20, 24, 32, 37, 42, 52, 47, 21, 28, 33, 38, 43, 53, 48] : List (Fin 55)).getD i.val 0
def rpB (i : Fin 55) : Fin 55 := ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 31, 23, 39, 38, 13, 30, 22, 41, 48, 17, 21, 42, 35, 24, 40, 49, 14, 32, 27, 43, 50, 18, 36, 25, 44, 51, 15, 33, 28, 45, 52, 19, 37, 26, 47, 54, 16, 34, 29, 46, 53, 20] : List (Fin 55)).getD i.val 0
def rp : Equiv.Perm (Fin 55) :=
  ⟨rpA, rpB, by unfold Function.LeftInverse; decide +kernel,
    by unfold Function.RightInverse Function.LeftInverse; decide +kernel⟩
def cpA (i : Fin 55) : Fin 55 := ([0, 3, 9, 19, 34, 1, 4, 10, 20, 35, 2, 5, 11, 36, 37, 38, 39, 8, 18, 33, 54, 30, 29, 28, 13, 49, 15, 14, 50, 51, 32, 31, 17, 7, 53, 16, 6, 52, 40, 45, 24, 25, 47, 46, 26, 12, 48, 27, 41, 21, 42, 22, 43, 44, 23] : List (Fin 55)).getD i.val 0
def cpB (i : Fin 55) : Fin 55 := ([0, 5, 10, 1, 6, 11, 36, 33, 17, 2, 7, 12, 45, 24, 27, 26, 35, 32, 18, 3, 8, 49, 51, 54, 40, 41, 44, 47, 23, 22, 21, 31, 30, 19, 4, 9, 13, 14, 15, 16, 38, 48, 50, 52, 53, 39, 43, 42, 46, 25, 28, 29, 37, 34, 20] : List (Fin 55)).getD i.val 0
def cp : Equiv.Perm (Fin 55) :=
  ⟨cpA, cpB, by unfold Function.LeftInverse; decide +kernel,
    by unfold Function.RightInverse Function.LeftInverse; decide +kernel⟩
private theorem literal_0 : ∀ j : Fin 55, sparseMatrix .M5 (rp 0) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 0 j) := by decide +kernel
private theorem literal_1 : ∀ j : Fin 55, sparseMatrix .M5 (rp 1) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 1 j) := by decide +kernel
private theorem literal_2 : ∀ j : Fin 55, sparseMatrix .M5 (rp 2) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 2 j) := by decide +kernel
private theorem literal_3 : ∀ j : Fin 55, sparseMatrix .M5 (rp 3) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 3 j) := by decide +kernel
private theorem literal_4 : ∀ j : Fin 55, sparseMatrix .M5 (rp 4) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 4 j) := by decide +kernel
private theorem literal_5 : ∀ j : Fin 55, sparseMatrix .M5 (rp 5) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 5 j) := by decide +kernel
private theorem literal_6 : ∀ j : Fin 55, sparseMatrix .M5 (rp 6) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 6 j) := by decide +kernel
private theorem literal_7 : ∀ j : Fin 55, sparseMatrix .M5 (rp 7) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 7 j) := by decide +kernel
private theorem literal_8 : ∀ j : Fin 55, sparseMatrix .M5 (rp 8) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 8 j) := by decide +kernel
private theorem literal_9 : ∀ j : Fin 55, sparseMatrix .M5 (rp 9) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 9 j) := by decide +kernel
private theorem literal_10 : ∀ j : Fin 55, sparseMatrix .M5 (rp 10) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 10 j) := by decide +kernel
private theorem literal_11 : ∀ j : Fin 55, sparseMatrix .M5 (rp 11) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 11 j) := by decide +kernel
private theorem literal_12 : ∀ j : Fin 55, sparseMatrix .M5 (rp 12) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 12 j) := by decide +kernel
private theorem literal_13 : ∀ j : Fin 55, sparseMatrix .M5 (rp 13) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 13 j) := by decide +kernel
private theorem literal_14 : ∀ j : Fin 55, sparseMatrix .M5 (rp 14) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 14 j) := by decide +kernel
private theorem literal_15 : ∀ j : Fin 55, sparseMatrix .M5 (rp 15) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 15 j) := by decide +kernel
private theorem literal_16 : ∀ j : Fin 55, sparseMatrix .M5 (rp 16) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 16 j) := by decide +kernel
private theorem literal_17 : ∀ j : Fin 55, sparseMatrix .M5 (rp 17) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 17 j) := by decide +kernel
private theorem literal_18 : ∀ j : Fin 55, sparseMatrix .M5 (rp 18) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 18 j) := by decide +kernel
private theorem literal_19 : ∀ j : Fin 55, sparseMatrix .M5 (rp 19) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 19 j) := by decide +kernel
private theorem literal_20 : ∀ j : Fin 55, sparseMatrix .M5 (rp 20) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 20 j) := by decide +kernel
private theorem literal_21 : ∀ j : Fin 55, sparseMatrix .M5 (rp 21) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 21 j) := by decide +kernel
private theorem literal_22 : ∀ j : Fin 55, sparseMatrix .M5 (rp 22) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 22 j) := by decide +kernel
private theorem literal_23 : ∀ j : Fin 55, sparseMatrix .M5 (rp 23) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 23 j) := by decide +kernel
private theorem literal_24 : ∀ j : Fin 55, sparseMatrix .M5 (rp 24) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 24 j) := by decide +kernel
private theorem literal_25 : ∀ j : Fin 55, sparseMatrix .M5 (rp 25) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 25 j) := by decide +kernel
private theorem literal_26 : ∀ j : Fin 55, sparseMatrix .M5 (rp 26) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 26 j) := by decide +kernel
private theorem literal_27 : ∀ j : Fin 55, sparseMatrix .M5 (rp 27) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 27 j) := by decide +kernel
private theorem literal_28 : ∀ j : Fin 55, sparseMatrix .M5 (rp 28) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 28 j) := by decide +kernel
private theorem literal_29 : ∀ j : Fin 55, sparseMatrix .M5 (rp 29) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 29 j) := by decide +kernel
private theorem literal_30 : ∀ j : Fin 55, sparseMatrix .M5 (rp 30) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 30 j) := by decide +kernel
private theorem literal_31 : ∀ j : Fin 55, sparseMatrix .M5 (rp 31) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 31 j) := by decide +kernel
private theorem literal_32 : ∀ j : Fin 55, sparseMatrix .M5 (rp 32) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 32 j) := by decide +kernel
private theorem literal_33 : ∀ j : Fin 55, sparseMatrix .M5 (rp 33) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 33 j) := by decide +kernel
private theorem literal_34 : ∀ j : Fin 55, sparseMatrix .M5 (rp 34) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 34 j) := by decide +kernel
private theorem literal_35 : ∀ j : Fin 55, sparseMatrix .M5 (rp 35) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 35 j) := by decide +kernel
private theorem literal_36 : ∀ j : Fin 55, sparseMatrix .M5 (rp 36) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 36 j) := by decide +kernel
private theorem literal_37 : ∀ j : Fin 55, sparseMatrix .M5 (rp 37) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 37 j) := by decide +kernel
private theorem literal_38 : ∀ j : Fin 55, sparseMatrix .M5 (rp 38) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 38 j) := by decide +kernel
private theorem literal_39 : ∀ j : Fin 55, sparseMatrix .M5 (rp 39) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 39 j) := by decide +kernel
private theorem literal_40 : ∀ j : Fin 55, sparseMatrix .M5 (rp 40) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 40 j) := by decide +kernel
private theorem literal_41 : ∀ j : Fin 55, sparseMatrix .M5 (rp 41) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 41 j) := by decide +kernel
private theorem literal_42 : ∀ j : Fin 55, sparseMatrix .M5 (rp 42) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 42 j) := by decide +kernel
private theorem literal_43 : ∀ j : Fin 55, sparseMatrix .M5 (rp 43) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 43 j) := by decide +kernel
private theorem literal_44 : ∀ j : Fin 55, sparseMatrix .M5 (rp 44) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 44 j) := by decide +kernel
private theorem literal_45 : ∀ j : Fin 55, sparseMatrix .M5 (rp 45) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 45 j) := by decide +kernel
private theorem literal_46 : ∀ j : Fin 55, sparseMatrix .M5 (rp 46) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 46 j) := by decide +kernel
private theorem literal_47 : ∀ j : Fin 55, sparseMatrix .M5 (rp 47) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 47 j) := by decide +kernel
private theorem literal_48 : ∀ j : Fin 55, sparseMatrix .M5 (rp 48) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 48 j) := by decide +kernel
private theorem literal_49 : ∀ j : Fin 55, sparseMatrix .M5 (rp 49) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 49 j) := by decide +kernel
private theorem literal_50 : ∀ j : Fin 55, sparseMatrix .M5 (rp 50) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 50 j) := by decide +kernel
private theorem literal_51 : ∀ j : Fin 55, sparseMatrix .M5 (rp 51) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 51 j) := by decide +kernel
private theorem literal_52 : ∀ j : Fin 55, sparseMatrix .M5 (rp 52) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 52 j) := by decide +kernel
private theorem literal_53 : ∀ j : Fin 55, sparseMatrix .M5 (rp 53) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 53 j) := by decide +kernel
private theorem literal_54 : ∀ j : Fin 55, sparseMatrix .M5 (rp 54) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 54 j) := by decide +kernel
theorem actual_abs_det :
    |(minorMatrix .M5 (modelStates .M5)).det| = expected .M5 := by
  have hdet : (mat A : Matrix (Fin 55) (Fin 55) ℤ).det = value := by
    exact @Eq.ndrec ℕ n (fun k => (mat A : Matrix (Fin k) (Fin k) ℤ).det = value) determinant 55 rfl
  refine link_integer .M5 A value rp cp ?_ hdet (by decide +kernel)
  rw [← sparse_eq]
  intro i
  fin_cases i
  · exact literal_0
  · exact literal_1
  · exact literal_2
  · exact literal_3
  · exact literal_4
  · exact literal_5
  · exact literal_6
  · exact literal_7
  · exact literal_8
  · exact literal_9
  · exact literal_10
  · exact literal_11
  · exact literal_12
  · exact literal_13
  · exact literal_14
  · exact literal_15
  · exact literal_16
  · exact literal_17
  · exact literal_18
  · exact literal_19
  · exact literal_20
  · exact literal_21
  · exact literal_22
  · exact literal_23
  · exact literal_24
  · exact literal_25
  · exact literal_26
  · exact literal_27
  · exact literal_28
  · exact literal_29
  · exact literal_30
  · exact literal_31
  · exact literal_32
  · exact literal_33
  · exact literal_34
  · exact literal_35
  · exact literal_36
  · exact literal_37
  · exact literal_38
  · exact literal_39
  · exact literal_40
  · exact literal_41
  · exact literal_42
  · exact literal_43
  · exact literal_44
  · exact literal_45
  · exact literal_46
  · exact literal_47
  · exact literal_48
  · exact literal_49
  · exact literal_50
  · exact literal_51
  · exact literal_52
  · exact literal_53
  · exact literal_54
#print axioms literal_0
#print axioms literal_1
#print axioms literal_2
#print axioms literal_3
#print axioms literal_4
#print axioms literal_5
#print axioms literal_6
#print axioms literal_7
#print axioms literal_8
#print axioms literal_9
#print axioms literal_10
#print axioms literal_11
#print axioms literal_12
#print axioms literal_13
#print axioms literal_14
#print axioms literal_15
#print axioms literal_16
#print axioms literal_17
#print axioms literal_18
#print axioms literal_19
#print axioms literal_20
#print axioms literal_21
#print axioms literal_22
#print axioms literal_23
#print axioms literal_24
#print axioms literal_25
#print axioms literal_26
#print axioms literal_27
#print axioms literal_28
#print axioms literal_29
#print axioms literal_30
#print axioms literal_31
#print axioms literal_32
#print axioms literal_33
#print axioms literal_34
#print axioms literal_35
#print axioms literal_36
#print axioms literal_37
#print axioms literal_38
#print axioms literal_39
#print axioms literal_40
#print axioms literal_41
#print axioms literal_42
#print axioms literal_43
#print axioms literal_44
#print axioms literal_45
#print axioms literal_46
#print axioms literal_47
#print axioms literal_48
#print axioms literal_49
#print axioms literal_50
#print axioms literal_51
#print axioms literal_52
#print axioms literal_53
#print axioms literal_54
#print axioms actual_abs_det
end PaperI.IntegerRows.QuinticM5
