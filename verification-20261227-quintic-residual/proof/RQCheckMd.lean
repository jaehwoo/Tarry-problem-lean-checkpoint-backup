import RQData
import VCheckR4

/-! Reuse the regular d-chart determinant after reordering its 55 selected rows. -/
namespace PaperI.IntegerRows.Residual5Md
open PaperII.RChart

def rpA (i : Fin 55) : Fin 55 := ([0, 1, 2, 3, 4, 6, 5, 8, 7, 10, 9, 12, 11, 14, 13, 15, 16, 17, 18, 19, 20, 22, 21, 24, 23, 26, 25, 28, 27, 29, 30, 31, 32, 33, 34, 36, 35, 38, 37, 40, 39, 41, 42, 43, 44, 45, 46, 47, 49, 48, 51, 50, 53, 52, 54] : List (Fin 55)).getD i.val 0
def rpB (i : Fin 55) : Fin 55 := ([0, 1, 2, 3, 4, 6, 5, 8, 7, 10, 9, 12, 11, 14, 13, 15, 16, 17, 18, 19, 20, 22, 21, 24, 23, 26, 25, 28, 27, 29, 30, 31, 32, 33, 34, 36, 35, 38, 37, 40, 39, 41, 42, 43, 44, 45, 46, 47, 49, 48, 51, 50, 53, 52, 54] : List (Fin 55)).getD i.val 0
def rp : Equiv.Perm (Fin 55) :=
  ⟨rpA, rpB, by unfold Function.LeftInverse; decide +kernel,
    by unfold Function.RightInverse Function.LeftInverse; decide +kernel⟩

local instance : DecidableEq (MonomialIndex 5) := by
  unfold MonomialIndex
  infer_instance

theorem row_reuse : ∀ i : Fin 55,
    (literalRows .Md i : Fin 4 × MonomialIndex 5) = PaperII.VChart.literalRows .R4 (rp i) := by
  decide +kernel

theorem matrix_reuse :
    minorMatrix .Md (modelStates .Md) =
    (PaperII.VChart.minorMatrix .R4 (PaperII.VChart.modelStates .R4)).submatrix rp (Equiv.refl (Fin 55)) := by
  funext i j
  rw [Matrix.submatrix_apply]
  unfold minorMatrix PaperII.VChart.minorMatrix
  rw [row_reuse i]
  rfl

theorem actual_abs_det :
    |(minorMatrix .Md (modelStates .Md)).det| = expected .Md := by
  rw [matrix_reuse, Matrix.abs_det_submatrix_equiv_equiv]
  exact QuinticR4.actual_abs_det

#print axioms row_reuse
#print axioms matrix_reuse
#print axioms actual_abs_det
end PaperI.IntegerRows.Residual5Md
