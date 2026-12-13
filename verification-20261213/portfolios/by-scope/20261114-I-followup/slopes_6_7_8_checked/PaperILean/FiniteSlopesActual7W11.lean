import PaperILean.FiniteSlopesBlock7W11
import PaperILean.FiniteSlopesActual7W11Rows0

namespace PaperI.FiniteSlopes.Block7W11
open DetCertificate

private theorem entries_are_source_data (i : Fin n) : ∀ j : Fin n,
    same (input i j) (entryCoeffs (actualRows.getD i.val (0,0,0))
      (actualCols.getD j.val (0,0,0))) = true := by
  fin_cases i
  · exact actual_row_0
  · exact actual_row_1
  · exact actual_row_2
  · exact actual_row_3
  · exact actual_row_4
  · exact actual_row_5

theorem standardized (x : ℝ) :
    sourceBlock 7 11 x 1 1 = Polynomial.eval₂ (Int.castRingHom ℝ) x (decode factor) := by
  apply sourceBlock_univariate 7 11 input factor rows_size _ determinant x
  intro i j
  unfold literalRow literalCol
  rw [actualRows_eq, actualCols_eq]
  exact entries_are_source_data i j

theorem scaling (A B C : ℝ) (hB : B ≠ 0) :
    sourceBlock 7 11 A B C = B ^ 22 * sourceBlock 7 11 (A*C/B^2) 1 1 :=
  sourceBlock_scaling_of_check 7 11 22 (by rfl) (by rfl) A B C hB

#print axioms standardized
#print axioms scaling

end PaperI.FiniteSlopes.Block7W11
