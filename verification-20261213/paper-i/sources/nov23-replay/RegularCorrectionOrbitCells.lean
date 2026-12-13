import RegularCorrectionCellDimension
import RegularCorrectionDerivative
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! Actual five-output cell dimensions on the retained pivot locus. -/

noncomputable section
namespace PaperI.RegularCorrectionPacking
open RegularCorrectionDerivative RegularSectionDifferential

/-- A selected five-output fiber on the actual augmented orbit has no
decomposition cell of dimension greater than one, under its retained minor. -/
theorem actual_five_output_cell_dimension {k : ℕ}
    (S₀ : AugmentedState k) (rows : Fin 5 → AugmentedCoordinateIndex k)
    (columns : Fin 5 → Fin 6) (q : Fin 5 → ℝ) (S : Set (Fin 6 → ℝ))
    (C : SemialgebraicCellDecomposition S)
    (hfiber : ∀ g ∈ S, orbitOutputMap S₀ rows g = q)
    (hpivot : ∀ g ∈ S,
      ((augmentedOrbitMatrix k (augmentedPullback S₀ g)).submatrix rows columns).det ≠ 0)
    (i : Fin C.count) : C.dimension i ≤ 1 := by
  apply five_output_cell_dimension_of_surjective_derivative C (orbitOutputMap S₀ rows) q hfiber _ i
  intro g hg
  let F := orbitOutputMap S₀ rows
  have hc : ContDiff ℝ ⊤ F := contDiff_orbitOutputMap S₀ rows
  have hd : HasFDerivAt F (fderiv ℝ F g) g :=
    (hc.differentiable (by simp) g).hasFDerivAt
  exact ⟨fderiv ℝ F g, hc.contDiffAt.hasStrictFDerivAt' hd (by simp),
    orbitOutputMap_fderiv_surjective S₀ rows columns g (hpivot g hg)⟩

end PaperI.RegularCorrectionPacking

#print axioms PaperI.RegularCorrectionPacking.actual_five_output_cell_dimension
