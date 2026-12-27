import RQData
import VCheckQ4

/-! Reuse the regular d-chart determinant without reordering. -/
namespace PaperI.IntegerRows.Residual5Cd
open PaperII.RChart

def rp := Equiv.refl (Fin 55)

local instance : DecidableEq (MonomialIndex 5) := by
  unfold MonomialIndex
  infer_instance

theorem row_reuse : ∀ i : Fin 55,
    (literalRows .Cd i : Fin 4 × MonomialIndex 5) = PaperII.VChart.literalRows .Q4 (rp i) := by
  decide +kernel

theorem matrix_reuse :
    minorMatrix .Cd (modelStates .Cd) =
    (PaperII.VChart.minorMatrix .Q4 (PaperII.VChart.modelStates .Q4)).submatrix rp (Equiv.refl (Fin 55)) := by
  funext i j
  rw [Matrix.submatrix_apply]
  unfold minorMatrix PaperII.VChart.minorMatrix
  rw [row_reuse i]
  rfl

theorem actual_abs_det :
    |(minorMatrix .Cd (modelStates .Cd)).det| = expected .Cd := by
  rw [matrix_reuse, Matrix.abs_det_submatrix_equiv_equiv]
  exact QuinticQ4.actual_abs_det

#print axioms row_reuse
#print axioms matrix_reuse
#print axioms actual_abs_det
end PaperI.IntegerRows.Residual5Cd
