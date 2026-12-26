import DScaledLU
import DSampleLink

namespace PaperI.IntegerRows.BQ3
open PaperII.DChart
def rpA (i : Fin 34) : Fin 34 := ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 19, 26, 30, 20, 22, 21, 31, 33, 16, 14, 27, 23, 12, 13, 25, 24, 28, 18, 32, 17, 29] : List (Fin 34)).getD i.val 0
def rpB (i : Fin 34) : Fin 34 := ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 25, 26, 22, 12, 21, 32, 30, 13, 16, 18, 17, 24, 28, 27, 14, 23, 29, 33, 15, 19, 31, 20] : List (Fin 34)).getD i.val 0
def rp : Equiv.Perm (Fin 34) :=
  ⟨rpA, rpB, by unfold Function.LeftInverse; decide +kernel,
    by unfold Function.RightInverse Function.LeftInverse; decide +kernel⟩
def cpA (i : Fin 34) : Fin 34 := ([0, 3, 9, 19, 1, 4, 10, 20, 2, 5, 6, 21, 22, 23, 24, 29, 8, 7, 13, 25, 26, 11, 12, 28, 31, 14, 27, 30, 32, 33, 16, 15, 17, 18] : List (Fin 34)).getD i.val 0
def cpB (i : Fin 34) : Fin 34 := ([0, 4, 8, 1, 5, 9, 10, 17, 16, 2, 6, 21, 22, 18, 25, 31, 30, 32, 33, 3, 7, 11, 12, 13, 14, 19, 20, 26, 23, 15, 27, 24, 28, 29] : List (Fin 34)).getD i.val 0
def cp : Equiv.Perm (Fin 34) :=
  ⟨cpA, cpB, by unfold Function.LeftInverse; decide +kernel,
    by unfold Function.RightInverse Function.LeftInverse; decide +kernel⟩
private theorem literal_0 : ∀ j : Fin 34, treeMatrix .Q3 (rp 0) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 0 j) := by decide +kernel
private theorem literal_1 : ∀ j : Fin 34, treeMatrix .Q3 (rp 1) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 1 j) := by decide +kernel
private theorem literal_2 : ∀ j : Fin 34, treeMatrix .Q3 (rp 2) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 2 j) := by decide +kernel
private theorem literal_3 : ∀ j : Fin 34, treeMatrix .Q3 (rp 3) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 3 j) := by decide +kernel
private theorem literal_4 : ∀ j : Fin 34, treeMatrix .Q3 (rp 4) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 4 j) := by decide +kernel
private theorem literal_5 : ∀ j : Fin 34, treeMatrix .Q3 (rp 5) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 5 j) := by decide +kernel
private theorem literal_6 : ∀ j : Fin 34, treeMatrix .Q3 (rp 6) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 6 j) := by decide +kernel
private theorem literal_7 : ∀ j : Fin 34, treeMatrix .Q3 (rp 7) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 7 j) := by decide +kernel
private theorem literal_8 : ∀ j : Fin 34, treeMatrix .Q3 (rp 8) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 8 j) := by decide +kernel
private theorem literal_9 : ∀ j : Fin 34, treeMatrix .Q3 (rp 9) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 9 j) := by decide +kernel
private theorem literal_10 : ∀ j : Fin 34, treeMatrix .Q3 (rp 10) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 10 j) := by decide +kernel
private theorem literal_11 : ∀ j : Fin 34, treeMatrix .Q3 (rp 11) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 11 j) := by decide +kernel
private theorem literal_12 : ∀ j : Fin 34, treeMatrix .Q3 (rp 12) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 12 j) := by decide +kernel
private theorem literal_13 : ∀ j : Fin 34, treeMatrix .Q3 (rp 13) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 13 j) := by decide +kernel
private theorem literal_14 : ∀ j : Fin 34, treeMatrix .Q3 (rp 14) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 14 j) := by decide +kernel
private theorem literal_15 : ∀ j : Fin 34, treeMatrix .Q3 (rp 15) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 15 j) := by decide +kernel
private theorem literal_16 : ∀ j : Fin 34, treeMatrix .Q3 (rp 16) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 16 j) := by decide +kernel
private theorem literal_17 : ∀ j : Fin 34, treeMatrix .Q3 (rp 17) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 17 j) := by decide +kernel
private theorem literal_18 : ∀ j : Fin 34, treeMatrix .Q3 (rp 18) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 18 j) := by decide +kernel
private theorem literal_19 : ∀ j : Fin 34, treeMatrix .Q3 (rp 19) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 19 j) := by decide +kernel
private theorem literal_20 : ∀ j : Fin 34, treeMatrix .Q3 (rp 20) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 20 j) := by decide +kernel
private theorem literal_21 : ∀ j : Fin 34, treeMatrix .Q3 (rp 21) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 21 j) := by decide +kernel
private theorem literal_22 : ∀ j : Fin 34, treeMatrix .Q3 (rp 22) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 22 j) := by decide +kernel
private theorem literal_23 : ∀ j : Fin 34, treeMatrix .Q3 (rp 23) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 23 j) := by decide +kernel
private theorem literal_24 : ∀ j : Fin 34, treeMatrix .Q3 (rp 24) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 24 j) := by decide +kernel
private theorem literal_25 : ∀ j : Fin 34, treeMatrix .Q3 (rp 25) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 25 j) := by decide +kernel
private theorem literal_26 : ∀ j : Fin 34, treeMatrix .Q3 (rp 26) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 26 j) := by decide +kernel
private theorem literal_27 : ∀ j : Fin 34, treeMatrix .Q3 (rp 27) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 27 j) := by decide +kernel
private theorem literal_28 : ∀ j : Fin 34, treeMatrix .Q3 (rp 28) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 28 j) := by decide +kernel
private theorem literal_29 : ∀ j : Fin 34, treeMatrix .Q3 (rp 29) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 29 j) := by decide +kernel
private theorem literal_30 : ∀ j : Fin 34, treeMatrix .Q3 (rp 30) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 30 j) := by decide +kernel
private theorem literal_31 : ∀ j : Fin 34, treeMatrix .Q3 (rp 31) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 31 j) := by decide +kernel
private theorem literal_32 : ∀ j : Fin 34, treeMatrix .Q3 (rp 32) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 32 j) := by decide +kernel
private theorem literal_33 : ∀ j : Fin 34, treeMatrix .Q3 (rp 33) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 33 j) := by decide +kernel
theorem actual_abs_det :
    |(minorMatrix .Q3 (modelStates .Q3)).det| = expected .Q3 := by
  have hdet : (mat A : Matrix (Fin 34) (Fin 34) ℤ).det = value := by
    exact @Eq.ndrec ℕ n (fun k => (mat A : Matrix (Fin k) (Fin k) ℤ).det = value) determinant 34 rfl
  refine link_integer .Q3 A value rp cp ?_ hdet (by decide +kernel)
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
#print axioms actual_abs_det
end PaperI.IntegerRows.BQ3

