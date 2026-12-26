import QChart
import PaperILean.RotationNeighborhoods

noncomputable section
namespace PaperII.Chart
open Matrix PaperI

/-- The rational rotation in the group that carries Paper I's probability Haar measure. -/
def rot (w : Fin 3 → ℝ) : rotationGroup3 :=
  ⟨⟨rotation (w 0) (w 1) (w 2), by
    rw [Matrix.mem_orthogonalGroup_iff', Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    exact rotation_orthogonal _ _ _⟩, rotation_det _ _ _⟩

theorem rotationMatrix_rot (w : Fin 3 → ℝ) :
    rotationMatrix (rot w) = rotation (w 0) (w 1) (w 2) := rfl

#print axioms rot
#print axioms rotationMatrix_rot
