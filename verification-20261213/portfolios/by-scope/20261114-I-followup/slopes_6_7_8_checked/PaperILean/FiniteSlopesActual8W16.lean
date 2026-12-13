import PaperILean.FiniteSlopesBlock8W16
import PaperILean.FiniteSlopesActual8W16Rows0

namespace PaperI.FiniteSlopes.Block8W16
open DetCertificate

private theorem entries_are_source_data (i : Fin n) : ∀ j : Fin n,
    same (input i j) (entryCoeffs (actualRows.getD i.val (0,0,0))
      (actualCols.getD j.val (0,0,0))) = true := by
  fin_cases i
  · exact actual_row_0

theorem standardized (x : ℝ) :
    sourceBlock 8 16 x 1 1 = Polynomial.eval₂ (Int.castRingHom ℝ) x (decode factor) := by
  apply sourceBlock_univariate 8 16 input factor rows_size _ determinant x
  intro i j
  unfold literalRow literalCol
  rw [actualRows_eq, actualCols_eq]
  exact entries_are_source_data i j

theorem scaling (A B C : ℝ) (hB : B ≠ 0) :
    sourceBlock 8 16 A B C = B ^ 8 * sourceBlock 8 16 (A*C/B^2) 1 1 :=
  sourceBlock_scaling_of_check 8 16 8 (by rfl) (by rfl) A B C hB

#print axioms standardized
#print axioms scaling

end PaperI.FiniteSlopes.Block8W16
