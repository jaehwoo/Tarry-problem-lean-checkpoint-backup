import PaperILean.FiniteSlopesBlock9W10
import PaperILean.FiniteSlopesActual9W10Rows0
import PaperILean.FiniteSlopesActual9W10Rows4
import PaperILean.FiniteSlopesActual9W10Rows8
import PaperILean.FiniteSlopesActual9W10Rows12
import PaperILean.FiniteSlopesActual9W10Rows16
import PaperILean.FiniteSlopesActual9W10Rows20
import PaperILean.FiniteSlopesActual9W10Rows24

namespace PaperI.FiniteSlopes.Block9W10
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
  · exact actual_row_6
  · exact actual_row_7
  · exact actual_row_8
  · exact actual_row_9
  · exact actual_row_10
  · exact actual_row_11
  · exact actual_row_12
  · exact actual_row_13
  · exact actual_row_14
  · exact actual_row_15
  · exact actual_row_16
  · exact actual_row_17
  · exact actual_row_18
  · exact actual_row_19
  · exact actual_row_20
  · exact actual_row_21
  · exact actual_row_22
  · exact actual_row_23
  · exact actual_row_24

theorem standardized (x : ℝ) :
    sourceBlock 9 10 x 1 1 = Polynomial.eval₂ (Int.castRingHom ℝ) x (decode factor) := by
  apply sourceBlock_univariate 9 10 input factor rows_size _ determinant x
  intro i j
  unfold literalRow literalCol
  rw [actualRows_eq, actualCols_eq]
  exact entries_are_source_data i j

theorem scaling (A B C : ℝ) (hB : B ≠ 0) :
    sourceBlock 9 10 A B C = B ^ 23 * sourceBlock 9 10 (A*C/B^2) 1 1 :=
  sourceBlock_scaling_of_check 9 10 23 (by rfl) (by rfl) A B C hB

#print axioms standardized
#print axioms scaling

end PaperI.FiniteSlopes.Block9W10
