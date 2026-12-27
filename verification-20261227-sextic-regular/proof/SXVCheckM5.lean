import SXVLUM5
import SXPackMatrices

/-! All 83² actual entries and the resulting absolute determinant for M5. -/
namespace PaperI.IntegerRows.SexticM5
open PaperII.SVChart
def rpA (i : Fin 83) : Fin 83 := ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 35, 55, 70, 82, 28, 34, 49, 64, 76, 41, 56, 66, 78, 30, 24, 51, 45, 37, 60, 72, 29, 23, 50, 44, 65, 59, 77, 71, 36, 40, 27, 39, 26, 33, 54, 48, 63, 75, 69, 81, 25, 38, 42, 57, 46, 31, 67, 52, 79, 61, 73, 32, 43, 53, 58, 68, 80, 74, 47, 62] : List (Fin 83)).getD i.val 0
def rpB (i : Fin 83) : Fin 83 := ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 44, 37, 63, 55, 53, 27, 43, 36, 68, 74, 56, 28, 23, 51, 40, 64, 54, 52, 32, 65, 75, 46, 39, 67, 81, 58, 29, 45, 38, 70, 76, 57, 24, 33, 66, 77, 48, 41, 72, 82, 59, 30, 47, 34, 69, 78, 61, 25, 50, 42, 73, 80, 60, 31, 49, 35, 71, 79, 62, 26] : List (Fin 83)).getD i.val 0
def rp : Equiv.Perm (Fin 83) :=
  ⟨rpA, rpB, by unfold Function.LeftInverse; decide +kernel,
    by unfold Function.RightInverse Function.LeftInverse; decide +kernel⟩
def cpA (i : Fin 83) : Fin 83 := ([0, 3, 9, 19, 34, 55, 1, 4, 10, 20, 35, 56, 2, 6, 13, 24, 40, 62, 5, 11, 21, 8, 12, 18, 33, 54, 82, 57, 58, 59, 60, 61, 15, 30, 51, 79, 50, 49, 29, 28, 14, 77, 78, 7, 52, 17, 31, 32, 16, 53, 80, 81, 63, 37, 68, 41, 38, 66, 36, 64, 67, 65, 39, 73, 45, 47, 26, 75, 25, 46, 74, 48, 27, 76, 69, 42, 22, 70, 43, 71, 23, 44, 72] : List (Fin 83)).getD i.val 0
def cpB (i : Fin 83) : Fin 83 := ([0, 6, 12, 1, 7, 18, 13, 43, 21, 2, 8, 19, 22, 14, 40, 32, 48, 45, 23, 3, 9, 20, 76, 80, 15, 68, 66, 72, 39, 38, 33, 46, 47, 24, 4, 10, 58, 53, 56, 62, 16, 55, 75, 78, 81, 64, 69, 65, 71, 37, 36, 34, 44, 49, 25, 5, 11, 27, 28, 29, 30, 31, 17, 52, 59, 61, 57, 60, 54, 74, 77, 79, 82, 63, 70, 67, 73, 41, 42, 35, 50, 51, 26] : List (Fin 83)).getD i.val 0
def cp : Equiv.Perm (Fin 83) :=
  ⟨cpA, cpB, by unfold Function.LeftInverse; decide +kernel,
    by unfold Function.RightInverse Function.LeftInverse; decide +kernel⟩
private theorem literal_0 : ∀ j : Fin 83, packedMatrix .M5 (rp 0) (cp j) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) 0 j := by decide +kernel
private theorem literal_1 : ∀ j : Fin 83, packedMatrix .M5 (rp 1) (cp j) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) 1 j := by decide +kernel
private theorem literal_2 : ∀ j : Fin 83, packedMatrix .M5 (rp 2) (cp j) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) 2 j := by decide +kernel
private theorem literal_3 : ∀ j : Fin 83, packedMatrix .M5 (rp 3) (cp j) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) 3 j := by decide +kernel
private theorem literal_4 : ∀ j : Fin 83, packedMatrix .M5 (rp 4) (cp j) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) 4 j := by decide +kernel
private theorem literal_5 : ∀ j : Fin 83, packedMatrix .M5 (rp 5) (cp j) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) 5 j := by decide +kernel
private theorem literal_6 : ∀ j : Fin 83, packedMatrix .M5 (rp 6) (cp j) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) 6 j := by decide +kernel
private theorem literal_7 : ∀ j : Fin 83, packedMatrix .M5 (rp 7) (cp j) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) 7 j := by decide +kernel
private theorem literal_8 : ∀ j : Fin 83, packedMatrix .M5 (rp 8) (cp j) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) 8 j := by decide +kernel
private theorem literal_9 : ∀ j : Fin 83, packedMatrix .M5 (rp 9) (cp j) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) 9 j := by decide +kernel
private theorem literal_10 : ∀ j : Fin 83, packedMatrix .M5 (rp 10) (cp j) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) 10 j := by decide +kernel
private theorem literal_11 : ∀ j : Fin 83, packedMatrix .M5 (rp 11) (cp j) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) 11 j := by decide +kernel
private theorem literal_12 : ∀ j : Fin 83, packedMatrix .M5 (rp 12) (cp j) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) 12 j := by decide +kernel
private theorem literal_13 : ∀ j : Fin 83, packedMatrix .M5 (rp 13) (cp j) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) 13 j := by decide +kernel
private theorem literal_14 : ∀ j : Fin 83, packedMatrix .M5 (rp 14) (cp j) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) 14 j := by decide +kernel
private theorem literal_15 : ∀ j : Fin 83, packedMatrix .M5 (rp 15) (cp j) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) 15 j := by decide +kernel
private theorem literal_16 : ∀ j : Fin 83, packedMatrix .M5 (rp 16) (cp j) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) 16 j := by decide +kernel
private theorem literal_17 : ∀ j : Fin 83, packedMatrix .M5 (rp 17) (cp j) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) 17 j := by decide +kernel
private theorem literal_18 : ∀ j : Fin 83, packedMatrix .M5 (rp 18) (cp j) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) 18 j := by decide +kernel
private theorem literal_19 : ∀ j : Fin 83, packedMatrix .M5 (rp 19) (cp j) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) 19 j := by decide +kernel
private theorem literal_20 : ∀ j : Fin 83, packedMatrix .M5 (rp 20) (cp j) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) 20 j := by decide +kernel
private theorem literal_21 : ∀ j : Fin 83, packedMatrix .M5 (rp 21) (cp j) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) 21 j := by decide +kernel
private theorem literal_22 : ∀ j : Fin 83, packedMatrix .M5 (rp 22) (cp j) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) 22 j := by decide +kernel
private theorem literal_23 : ∀ j : Fin 83, packedMatrix .M5 (rp 23) (cp j) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) 23 j := by decide +kernel
private theorem literal_24 : ∀ j : Fin 83, packedMatrix .M5 (rp 24) (cp j) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) 24 j := by decide +kernel
private theorem literal_25 : ∀ j : Fin 83, packedMatrix .M5 (rp 25) (cp j) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) 25 j := by decide +kernel
private theorem literal_26 : ∀ j : Fin 83, packedMatrix .M5 (rp 26) (cp j) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) 26 j := by decide +kernel
private theorem literal_27 : ∀ j : Fin 83, packedMatrix .M5 (rp 27) (cp j) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) 27 j := by decide +kernel
private theorem literal_28 : ∀ j : Fin 83, packedMatrix .M5 (rp 28) (cp j) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) 28 j := by decide +kernel
private theorem literal_29 : ∀ j : Fin 83, packedMatrix .M5 (rp 29) (cp j) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) 29 j := by decide +kernel
private theorem literal_30 : ∀ j : Fin 83, packedMatrix .M5 (rp 30) (cp j) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) 30 j := by decide +kernel
private theorem literal_31 : ∀ j : Fin 83, packedMatrix .M5 (rp 31) (cp j) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) 31 j := by decide +kernel
private theorem literal_32 : ∀ j : Fin 83, packedMatrix .M5 (rp 32) (cp j) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) 32 j := by decide +kernel
private theorem literal_33 : ∀ j : Fin 83, packedMatrix .M5 (rp 33) (cp j) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) 33 j := by decide +kernel
private theorem literal_34 : ∀ j : Fin 83, packedMatrix .M5 (rp 34) (cp j) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) 34 j := by decide +kernel
private theorem literal_35 : ∀ j : Fin 83, packedMatrix .M5 (rp 35) (cp j) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) 35 j := by decide +kernel
private theorem literal_36 : ∀ j : Fin 83, packedMatrix .M5 (rp 36) (cp j) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) 36 j := by decide +kernel
private theorem literal_37 : ∀ j : Fin 83, packedMatrix .M5 (rp 37) (cp j) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) 37 j := by decide +kernel
private theorem literal_38 : ∀ j : Fin 83, packedMatrix .M5 (rp 38) (cp j) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) 38 j := by decide +kernel
private theorem literal_39 : ∀ j : Fin 83, packedMatrix .M5 (rp 39) (cp j) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) 39 j := by decide +kernel
private theorem literal_40 : ∀ j : Fin 83, packedMatrix .M5 (rp 40) (cp j) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) 40 j := by decide +kernel
private theorem literal_41 : ∀ j : Fin 83, packedMatrix .M5 (rp 41) (cp j) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) 41 j := by decide +kernel
private theorem literal_42 : ∀ j : Fin 83, packedMatrix .M5 (rp 42) (cp j) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) 42 j := by decide +kernel
private theorem literal_43 : ∀ j : Fin 83, packedMatrix .M5 (rp 43) (cp j) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) 43 j := by decide +kernel
private theorem literal_44 : ∀ j : Fin 83, packedMatrix .M5 (rp 44) (cp j) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) 44 j := by decide +kernel
private theorem literal_45 : ∀ j : Fin 83, packedMatrix .M5 (rp 45) (cp j) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) 45 j := by decide +kernel
private theorem literal_46 : ∀ j : Fin 83, packedMatrix .M5 (rp 46) (cp j) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) 46 j := by decide +kernel
private theorem literal_47 : ∀ j : Fin 83, packedMatrix .M5 (rp 47) (cp j) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) 47 j := by decide +kernel
private theorem literal_48 : ∀ j : Fin 83, packedMatrix .M5 (rp 48) (cp j) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) 48 j := by decide +kernel
private theorem literal_49 : ∀ j : Fin 83, packedMatrix .M5 (rp 49) (cp j) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) 49 j := by decide +kernel
private theorem literal_50 : ∀ j : Fin 83, packedMatrix .M5 (rp 50) (cp j) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) 50 j := by decide +kernel
private theorem literal_51 : ∀ j : Fin 83, packedMatrix .M5 (rp 51) (cp j) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) 51 j := by decide +kernel
private theorem literal_52 : ∀ j : Fin 83, packedMatrix .M5 (rp 52) (cp j) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) 52 j := by decide +kernel
private theorem literal_53 : ∀ j : Fin 83, packedMatrix .M5 (rp 53) (cp j) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) 53 j := by decide +kernel
private theorem literal_54 : ∀ j : Fin 83, packedMatrix .M5 (rp 54) (cp j) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) 54 j := by decide +kernel
private theorem literal_55 : ∀ j : Fin 83, packedMatrix .M5 (rp 55) (cp j) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) 55 j := by decide +kernel
private theorem literal_56 : ∀ j : Fin 83, packedMatrix .M5 (rp 56) (cp j) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) 56 j := by decide +kernel
private theorem literal_57 : ∀ j : Fin 83, packedMatrix .M5 (rp 57) (cp j) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) 57 j := by decide +kernel
private theorem literal_58 : ∀ j : Fin 83, packedMatrix .M5 (rp 58) (cp j) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) 58 j := by decide +kernel
private theorem literal_59 : ∀ j : Fin 83, packedMatrix .M5 (rp 59) (cp j) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) 59 j := by decide +kernel
private theorem literal_60 : ∀ j : Fin 83, packedMatrix .M5 (rp 60) (cp j) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) 60 j := by decide +kernel
private theorem literal_61 : ∀ j : Fin 83, packedMatrix .M5 (rp 61) (cp j) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) 61 j := by decide +kernel
private theorem literal_62 : ∀ j : Fin 83, packedMatrix .M5 (rp 62) (cp j) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) 62 j := by decide +kernel
private theorem literal_63 : ∀ j : Fin 83, packedMatrix .M5 (rp 63) (cp j) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) 63 j := by decide +kernel
private theorem literal_64 : ∀ j : Fin 83, packedMatrix .M5 (rp 64) (cp j) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) 64 j := by decide +kernel
private theorem literal_65 : ∀ j : Fin 83, packedMatrix .M5 (rp 65) (cp j) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) 65 j := by decide +kernel
private theorem literal_66 : ∀ j : Fin 83, packedMatrix .M5 (rp 66) (cp j) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) 66 j := by decide +kernel
private theorem literal_67 : ∀ j : Fin 83, packedMatrix .M5 (rp 67) (cp j) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) 67 j := by decide +kernel
private theorem literal_68 : ∀ j : Fin 83, packedMatrix .M5 (rp 68) (cp j) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) 68 j := by decide +kernel
private theorem literal_69 : ∀ j : Fin 83, packedMatrix .M5 (rp 69) (cp j) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) 69 j := by decide +kernel
private theorem literal_70 : ∀ j : Fin 83, packedMatrix .M5 (rp 70) (cp j) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) 70 j := by decide +kernel
private theorem literal_71 : ∀ j : Fin 83, packedMatrix .M5 (rp 71) (cp j) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) 71 j := by decide +kernel
private theorem literal_72 : ∀ j : Fin 83, packedMatrix .M5 (rp 72) (cp j) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) 72 j := by decide +kernel
private theorem literal_73 : ∀ j : Fin 83, packedMatrix .M5 (rp 73) (cp j) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) 73 j := by decide +kernel
private theorem literal_74 : ∀ j : Fin 83, packedMatrix .M5 (rp 74) (cp j) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) 74 j := by decide +kernel
private theorem literal_75 : ∀ j : Fin 83, packedMatrix .M5 (rp 75) (cp j) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) 75 j := by decide +kernel
private theorem literal_76 : ∀ j : Fin 83, packedMatrix .M5 (rp 76) (cp j) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) 76 j := by decide +kernel
private theorem literal_77 : ∀ j : Fin 83, packedMatrix .M5 (rp 77) (cp j) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) 77 j := by decide +kernel
private theorem literal_78 : ∀ j : Fin 83, packedMatrix .M5 (rp 78) (cp j) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) 78 j := by decide +kernel
private theorem literal_79 : ∀ j : Fin 83, packedMatrix .M5 (rp 79) (cp j) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) 79 j := by decide +kernel
private theorem literal_80 : ∀ j : Fin 83, packedMatrix .M5 (rp 80) (cp j) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) 80 j := by decide +kernel
private theorem literal_81 : ∀ j : Fin 83, packedMatrix .M5 (rp 81) (cp j) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) 81 j := by decide +kernel
private theorem literal_82 : ∀ j : Fin 83, packedMatrix .M5 (rp 82) (cp j) = (mat A : Matrix (Fin 83) (Fin 83) ℤ) 82 j := by decide +kernel
theorem actual_abs_det :
    |(minorMatrix .M5 (modelStates .M5)).det| = expected .M5 := by
  have hdet : (mat A : Matrix (Fin 83) (Fin 83) ℤ).det = value := by
    exact @Eq.ndrec ℕ n (fun k => (mat A : Matrix (Fin k) (Fin k) ℤ).det = value) determinant 83 rfl
  refine link_integer .M5 A value rp cp ?_ hdet (by decide +kernel)
  intro i j
  rw [← nMatrix_eq, ← packedMatrix_eq]
  refine congrArg PaperII.SVChart.atZeroInt ?_
  revert j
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
  · exact literal_55
  · exact literal_56
  · exact literal_57
  · exact literal_58
  · exact literal_59
  · exact literal_60
  · exact literal_61
  · exact literal_62
  · exact literal_63
  · exact literal_64
  · exact literal_65
  · exact literal_66
  · exact literal_67
  · exact literal_68
  · exact literal_69
  · exact literal_70
  · exact literal_71
  · exact literal_72
  · exact literal_73
  · exact literal_74
  · exact literal_75
  · exact literal_76
  · exact literal_77
  · exact literal_78
  · exact literal_79
  · exact literal_80
  · exact literal_81
  · exact literal_82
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
#print axioms literal_55
#print axioms literal_56
#print axioms literal_57
#print axioms literal_58
#print axioms literal_59
#print axioms literal_60
#print axioms literal_61
#print axioms literal_62
#print axioms literal_63
#print axioms literal_64
#print axioms literal_65
#print axioms literal_66
#print axioms literal_67
#print axioms literal_68
#print axioms literal_69
#print axioms literal_70
#print axioms literal_71
#print axioms literal_72
#print axioms literal_73
#print axioms literal_74
#print axioms literal_75
#print axioms literal_76
#print axioms literal_77
#print axioms literal_78
#print axioms literal_79
#print axioms literal_80
#print axioms literal_81
#print axioms literal_82
#print axioms actual_abs_det
end PaperI.IntegerRows.SexticM5
