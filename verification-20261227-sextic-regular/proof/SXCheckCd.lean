import SXData
import SXVCheckQ4

/-! Reuse the regular d-chart determinant without reordering. -/
namespace PaperI.IntegerRows.SexticCd
open PaperII.SRChart

def rp := Equiv.refl (Fin 83)

local instance : DecidableEq (MonomialIndex 6) := by
  unfold MonomialIndex
  infer_instance

theorem row_reuse : ∀ i : Fin 83,
    (literalRows .Cd i : Fin 4 × MonomialIndex 6) = PaperII.SVChart.literalRows .Q4 (rp i) := by
  decide +kernel

theorem matrix_reuse :
    minorMatrix .Cd (modelStates .Cd) =
    (PaperII.SVChart.minorMatrix .Q4 (PaperII.SVChart.modelStates .Q4)).submatrix rp (Equiv.refl (Fin 83)) := by
  funext i j
  rw [Matrix.submatrix_apply]
  unfold minorMatrix PaperII.SVChart.minorMatrix
  rw [row_reuse i]
  rfl

theorem actual_abs_det :
    |(minorMatrix .Cd (modelStates .Cd)).det| = expected .Cd := by
  rw [matrix_reuse, Matrix.abs_det_submatrix_equiv_equiv]
  exact SexticQ4.actual_abs_det

#print axioms row_reuse
#print axioms matrix_reuse
#print axioms actual_abs_det
end PaperI.IntegerRows.SexticCd
