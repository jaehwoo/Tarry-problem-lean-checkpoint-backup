import PaperILean.FiniteSlopesActual7W11Data

namespace PaperI.FiniteSlopes.Block7W11
open DetCertificate

theorem actual_row_0 (j : Fin n) :
    same (input 0 j) (entryCoeffs (actualRows.getD 0 (0,0,0))
      (actualCols.getD j.val (0,0,0))) = true := by
  fin_cases j
  · exact (show same (input 0 0) (entryCoeffs (actualRows.getD 0 (0,0,0)) (actualCols.getD 0 (0,0,0))) = true from rfl)
  · exact (show same (input 0 1) (entryCoeffs (actualRows.getD 0 (0,0,0)) (actualCols.getD 1 (0,0,0))) = true from rfl)
  · exact (show same (input 0 2) (entryCoeffs (actualRows.getD 0 (0,0,0)) (actualCols.getD 2 (0,0,0))) = true from rfl)
  · exact (show same (input 0 3) (entryCoeffs (actualRows.getD 0 (0,0,0)) (actualCols.getD 3 (0,0,0))) = true from rfl)
  · exact (show same (input 0 4) (entryCoeffs (actualRows.getD 0 (0,0,0)) (actualCols.getD 4 (0,0,0))) = true from rfl)
  · exact (show same (input 0 5) (entryCoeffs (actualRows.getD 0 (0,0,0)) (actualCols.getD 5 (0,0,0))) = true from rfl)

theorem actual_row_1 (j : Fin n) :
    same (input 1 j) (entryCoeffs (actualRows.getD 1 (0,0,0))
      (actualCols.getD j.val (0,0,0))) = true := by
  fin_cases j
  · exact (show same (input 1 0) (entryCoeffs (actualRows.getD 1 (0,0,0)) (actualCols.getD 0 (0,0,0))) = true from rfl)
  · exact (show same (input 1 1) (entryCoeffs (actualRows.getD 1 (0,0,0)) (actualCols.getD 1 (0,0,0))) = true from rfl)
  · exact (show same (input 1 2) (entryCoeffs (actualRows.getD 1 (0,0,0)) (actualCols.getD 2 (0,0,0))) = true from rfl)
  · exact (show same (input 1 3) (entryCoeffs (actualRows.getD 1 (0,0,0)) (actualCols.getD 3 (0,0,0))) = true from rfl)
  · exact (show same (input 1 4) (entryCoeffs (actualRows.getD 1 (0,0,0)) (actualCols.getD 4 (0,0,0))) = true from rfl)
  · exact (show same (input 1 5) (entryCoeffs (actualRows.getD 1 (0,0,0)) (actualCols.getD 5 (0,0,0))) = true from rfl)

theorem actual_row_2 (j : Fin n) :
    same (input 2 j) (entryCoeffs (actualRows.getD 2 (0,0,0))
      (actualCols.getD j.val (0,0,0))) = true := by
  fin_cases j
  · exact (show same (input 2 0) (entryCoeffs (actualRows.getD 2 (0,0,0)) (actualCols.getD 0 (0,0,0))) = true from rfl)
  · exact (show same (input 2 1) (entryCoeffs (actualRows.getD 2 (0,0,0)) (actualCols.getD 1 (0,0,0))) = true from rfl)
  · exact (show same (input 2 2) (entryCoeffs (actualRows.getD 2 (0,0,0)) (actualCols.getD 2 (0,0,0))) = true from rfl)
  · exact (show same (input 2 3) (entryCoeffs (actualRows.getD 2 (0,0,0)) (actualCols.getD 3 (0,0,0))) = true from rfl)
  · exact (show same (input 2 4) (entryCoeffs (actualRows.getD 2 (0,0,0)) (actualCols.getD 4 (0,0,0))) = true from rfl)
  · exact (show same (input 2 5) (entryCoeffs (actualRows.getD 2 (0,0,0)) (actualCols.getD 5 (0,0,0))) = true from rfl)

theorem actual_row_3 (j : Fin n) :
    same (input 3 j) (entryCoeffs (actualRows.getD 3 (0,0,0))
      (actualCols.getD j.val (0,0,0))) = true := by
  fin_cases j
  · exact (show same (input 3 0) (entryCoeffs (actualRows.getD 3 (0,0,0)) (actualCols.getD 0 (0,0,0))) = true from rfl)
  · exact (show same (input 3 1) (entryCoeffs (actualRows.getD 3 (0,0,0)) (actualCols.getD 1 (0,0,0))) = true from rfl)
  · exact (show same (input 3 2) (entryCoeffs (actualRows.getD 3 (0,0,0)) (actualCols.getD 2 (0,0,0))) = true from rfl)
  · exact (show same (input 3 3) (entryCoeffs (actualRows.getD 3 (0,0,0)) (actualCols.getD 3 (0,0,0))) = true from rfl)
  · exact (show same (input 3 4) (entryCoeffs (actualRows.getD 3 (0,0,0)) (actualCols.getD 4 (0,0,0))) = true from rfl)
  · exact (show same (input 3 5) (entryCoeffs (actualRows.getD 3 (0,0,0)) (actualCols.getD 5 (0,0,0))) = true from rfl)

theorem actual_row_4 (j : Fin n) :
    same (input 4 j) (entryCoeffs (actualRows.getD 4 (0,0,0))
      (actualCols.getD j.val (0,0,0))) = true := by
  fin_cases j
  · exact (show same (input 4 0) (entryCoeffs (actualRows.getD 4 (0,0,0)) (actualCols.getD 0 (0,0,0))) = true from rfl)
  · exact (show same (input 4 1) (entryCoeffs (actualRows.getD 4 (0,0,0)) (actualCols.getD 1 (0,0,0))) = true from rfl)
  · exact (show same (input 4 2) (entryCoeffs (actualRows.getD 4 (0,0,0)) (actualCols.getD 2 (0,0,0))) = true from rfl)
  · exact (show same (input 4 3) (entryCoeffs (actualRows.getD 4 (0,0,0)) (actualCols.getD 3 (0,0,0))) = true from rfl)
  · exact (show same (input 4 4) (entryCoeffs (actualRows.getD 4 (0,0,0)) (actualCols.getD 4 (0,0,0))) = true from rfl)
  · exact (show same (input 4 5) (entryCoeffs (actualRows.getD 4 (0,0,0)) (actualCols.getD 5 (0,0,0))) = true from rfl)

theorem actual_row_5 (j : Fin n) :
    same (input 5 j) (entryCoeffs (actualRows.getD 5 (0,0,0))
      (actualCols.getD j.val (0,0,0))) = true := by
  fin_cases j
  · exact (show same (input 5 0) (entryCoeffs (actualRows.getD 5 (0,0,0)) (actualCols.getD 0 (0,0,0))) = true from rfl)
  · exact (show same (input 5 1) (entryCoeffs (actualRows.getD 5 (0,0,0)) (actualCols.getD 1 (0,0,0))) = true from rfl)
  · exact (show same (input 5 2) (entryCoeffs (actualRows.getD 5 (0,0,0)) (actualCols.getD 2 (0,0,0))) = true from rfl)
  · exact (show same (input 5 3) (entryCoeffs (actualRows.getD 5 (0,0,0)) (actualCols.getD 3 (0,0,0))) = true from rfl)
  · exact (show same (input 5 4) (entryCoeffs (actualRows.getD 5 (0,0,0)) (actualCols.getD 4 (0,0,0))) = true from rfl)
  · exact (show same (input 5 5) (entryCoeffs (actualRows.getD 5 (0,0,0)) (actualCols.getD 5 (0,0,0))) = true from rfl)

end PaperI.FiniteSlopes.Block7W11
