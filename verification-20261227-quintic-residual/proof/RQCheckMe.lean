import RQLUMe
import RQData

/-! All 55² actual entries and the resulting absolute determinant for Me. -/
namespace PaperI.IntegerRows.Residual5Me
open PaperII.RChart
open PaperII.VChart (atZeroInt)
def rpA (i : Fin 55) : Fin 55 := ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 36, 46, 32, 34, 44, 54, 26, 23, 21, 25, 39, 38, 48, 49, 33, 28, 31, 42, 52, 43, 53, 20, 18, 37, 47, 22, 35, 45, 29, 24, 30, 41, 27, 50, 40, 51] : List (Fin 55)).getD i.val 0
def rpB (i : Fin 55) : Fin 55 := ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 41, 18, 40, 27, 44, 26, 48, 28, 25, 51, 34, 47, 49, 35, 21, 33, 22, 45, 19, 42, 30, 29, 53, 50, 36, 38, 23, 46, 20, 43, 31, 32, 52, 54, 37, 39, 24] : List (Fin 55)).getD i.val 0
def rp : Equiv.Perm (Fin 55) :=
  ⟨rpA, rpB, by unfold Function.LeftInverse; decide +kernel,
    by unfold Function.RightInverse Function.LeftInverse; decide +kernel⟩
def cpA (i : Fin 55) : Fin 55 := ([0, 1, 2, 3, 4, 5, 6, 9, 10, 8, 13, 19, 20, 16, 24, 34, 35, 40, 12, 23, 39, 45, 49, 52, 54, 30, 26, 37, 21, 14, 17, 48, 43, 41, 33, 46, 28, 53, 31, 50, 15, 38, 7, 27, 44, 22, 11, 36, 25, 47, 42, 29, 18, 51, 32] : List (Fin 55)).getD i.val 0
def cpB (i : Fin 55) : Fin 55 := ([0, 1, 2, 3, 4, 5, 6, 42, 9, 7, 8, 46, 18, 10, 29, 40, 13, 30, 52, 11, 12, 28, 45, 19, 14, 48, 26, 43, 36, 51, 25, 38, 54, 34, 15, 16, 47, 27, 41, 20, 17, 33, 50, 32, 44, 21, 35, 49, 31, 22, 39, 53, 23, 37, 24] : List (Fin 55)).getD i.val 0
def cp : Equiv.Perm (Fin 55) :=
  ⟨cpA, cpB, by unfold Function.LeftInverse; decide +kernel,
    by unfold Function.RightInverse Function.LeftInverse; decide +kernel⟩
private theorem literal_0 : ∀ j : Fin 55, sparseMatrix .Me (rp 0) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 0 j) := by decide +kernel
private theorem literal_1 : ∀ j : Fin 55, sparseMatrix .Me (rp 1) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 1 j) := by decide +kernel
private theorem literal_2 : ∀ j : Fin 55, sparseMatrix .Me (rp 2) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 2 j) := by decide +kernel
private theorem literal_3 : ∀ j : Fin 55, sparseMatrix .Me (rp 3) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 3 j) := by decide +kernel
private theorem literal_4 : ∀ j : Fin 55, sparseMatrix .Me (rp 4) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 4 j) := by decide +kernel
private theorem literal_5 : ∀ j : Fin 55, sparseMatrix .Me (rp 5) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 5 j) := by decide +kernel
private theorem literal_6 : ∀ j : Fin 55, sparseMatrix .Me (rp 6) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 6 j) := by decide +kernel
private theorem literal_7 : ∀ j : Fin 55, sparseMatrix .Me (rp 7) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 7 j) := by decide +kernel
private theorem literal_8 : ∀ j : Fin 55, sparseMatrix .Me (rp 8) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 8 j) := by decide +kernel
private theorem literal_9 : ∀ j : Fin 55, sparseMatrix .Me (rp 9) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 9 j) := by decide +kernel
private theorem literal_10 : ∀ j : Fin 55, sparseMatrix .Me (rp 10) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 10 j) := by decide +kernel
private theorem literal_11 : ∀ j : Fin 55, sparseMatrix .Me (rp 11) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 11 j) := by decide +kernel
private theorem literal_12 : ∀ j : Fin 55, sparseMatrix .Me (rp 12) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 12 j) := by decide +kernel
private theorem literal_13 : ∀ j : Fin 55, sparseMatrix .Me (rp 13) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 13 j) := by decide +kernel
private theorem literal_14 : ∀ j : Fin 55, sparseMatrix .Me (rp 14) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 14 j) := by decide +kernel
private theorem literal_15 : ∀ j : Fin 55, sparseMatrix .Me (rp 15) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 15 j) := by decide +kernel
private theorem literal_16 : ∀ j : Fin 55, sparseMatrix .Me (rp 16) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 16 j) := by decide +kernel
private theorem literal_17 : ∀ j : Fin 55, sparseMatrix .Me (rp 17) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 17 j) := by decide +kernel
private theorem literal_18 : ∀ j : Fin 55, sparseMatrix .Me (rp 18) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 18 j) := by decide +kernel
private theorem literal_19 : ∀ j : Fin 55, sparseMatrix .Me (rp 19) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 19 j) := by decide +kernel
private theorem literal_20 : ∀ j : Fin 55, sparseMatrix .Me (rp 20) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 20 j) := by decide +kernel
private theorem literal_21 : ∀ j : Fin 55, sparseMatrix .Me (rp 21) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 21 j) := by decide +kernel
private theorem literal_22 : ∀ j : Fin 55, sparseMatrix .Me (rp 22) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 22 j) := by decide +kernel
private theorem literal_23 : ∀ j : Fin 55, sparseMatrix .Me (rp 23) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 23 j) := by decide +kernel
private theorem literal_24 : ∀ j : Fin 55, sparseMatrix .Me (rp 24) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 24 j) := by decide +kernel
private theorem literal_25 : ∀ j : Fin 55, sparseMatrix .Me (rp 25) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 25 j) := by decide +kernel
private theorem literal_26 : ∀ j : Fin 55, sparseMatrix .Me (rp 26) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 26 j) := by decide +kernel
private theorem literal_27 : ∀ j : Fin 55, sparseMatrix .Me (rp 27) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 27 j) := by decide +kernel
private theorem literal_28 : ∀ j : Fin 55, sparseMatrix .Me (rp 28) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 28 j) := by decide +kernel
private theorem literal_29 : ∀ j : Fin 55, sparseMatrix .Me (rp 29) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 29 j) := by decide +kernel
private theorem literal_30 : ∀ j : Fin 55, sparseMatrix .Me (rp 30) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 30 j) := by decide +kernel
private theorem literal_31 : ∀ j : Fin 55, sparseMatrix .Me (rp 31) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 31 j) := by decide +kernel
private theorem literal_32 : ∀ j : Fin 55, sparseMatrix .Me (rp 32) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 32 j) := by decide +kernel
private theorem literal_33 : ∀ j : Fin 55, sparseMatrix .Me (rp 33) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 33 j) := by decide +kernel
private theorem literal_34 : ∀ j : Fin 55, sparseMatrix .Me (rp 34) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 34 j) := by decide +kernel
private theorem literal_35 : ∀ j : Fin 55, sparseMatrix .Me (rp 35) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 35 j) := by decide +kernel
private theorem literal_36 : ∀ j : Fin 55, sparseMatrix .Me (rp 36) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 36 j) := by decide +kernel
private theorem literal_37 : ∀ j : Fin 55, sparseMatrix .Me (rp 37) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 37 j) := by decide +kernel
private theorem literal_38 : ∀ j : Fin 55, sparseMatrix .Me (rp 38) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 38 j) := by decide +kernel
private theorem literal_39 : ∀ j : Fin 55, sparseMatrix .Me (rp 39) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 39 j) := by decide +kernel
private theorem literal_40 : ∀ j : Fin 55, sparseMatrix .Me (rp 40) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 40 j) := by decide +kernel
private theorem literal_41 : ∀ j : Fin 55, sparseMatrix .Me (rp 41) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 41 j) := by decide +kernel
private theorem literal_42 : ∀ j : Fin 55, sparseMatrix .Me (rp 42) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 42 j) := by decide +kernel
private theorem literal_43 : ∀ j : Fin 55, sparseMatrix .Me (rp 43) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 43 j) := by decide +kernel
private theorem literal_44 : ∀ j : Fin 55, sparseMatrix .Me (rp 44) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 44 j) := by decide +kernel
private theorem literal_45 : ∀ j : Fin 55, sparseMatrix .Me (rp 45) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 45 j) := by decide +kernel
private theorem literal_46 : ∀ j : Fin 55, sparseMatrix .Me (rp 46) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 46 j) := by decide +kernel
private theorem literal_47 : ∀ j : Fin 55, sparseMatrix .Me (rp 47) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 47 j) := by decide +kernel
private theorem literal_48 : ∀ j : Fin 55, sparseMatrix .Me (rp 48) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 48 j) := by decide +kernel
private theorem literal_49 : ∀ j : Fin 55, sparseMatrix .Me (rp 49) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 49 j) := by decide +kernel
private theorem literal_50 : ∀ j : Fin 55, sparseMatrix .Me (rp 50) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 50 j) := by decide +kernel
private theorem literal_51 : ∀ j : Fin 55, sparseMatrix .Me (rp 51) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 51 j) := by decide +kernel
private theorem literal_52 : ∀ j : Fin 55, sparseMatrix .Me (rp 52) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 52 j) := by decide +kernel
private theorem literal_53 : ∀ j : Fin 55, sparseMatrix .Me (rp 53) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 53 j) := by decide +kernel
private theorem literal_54 : ∀ j : Fin 55, sparseMatrix .Me (rp 54) (cp j) = atZeroInt ((mat A : Matrix (Fin 55) (Fin 55) ℤ) 54 j) := by decide +kernel
theorem actual_abs_det :
    |(minorMatrix .Me (modelStates .Me)).det| = expected .Me := by
  have hdet : (mat A : Matrix (Fin 55) (Fin 55) ℤ).det = value := by
    exact @Eq.ndrec ℕ n (fun k => (mat A : Matrix (Fin k) (Fin k) ℤ).det = value) determinant 55 rfl
  refine link_integer .Me A value rp cp ?_ hdet (by decide +kernel)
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
end PaperI.IntegerRows.Residual5Me
