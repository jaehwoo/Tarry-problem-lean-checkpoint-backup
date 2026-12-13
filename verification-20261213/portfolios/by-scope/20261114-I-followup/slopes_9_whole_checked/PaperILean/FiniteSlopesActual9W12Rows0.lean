import PaperILean.FiniteSlopesActual9W12Data

namespace PaperI.FiniteSlopes.Block9W12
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
  · exact (show same (input 0 6) (entryCoeffs (actualRows.getD 0 (0,0,0)) (actualCols.getD 6 (0,0,0))) = true from rfl)
  · exact (show same (input 0 7) (entryCoeffs (actualRows.getD 0 (0,0,0)) (actualCols.getD 7 (0,0,0))) = true from rfl)
  · exact (show same (input 0 8) (entryCoeffs (actualRows.getD 0 (0,0,0)) (actualCols.getD 8 (0,0,0))) = true from rfl)
  · exact (show same (input 0 9) (entryCoeffs (actualRows.getD 0 (0,0,0)) (actualCols.getD 9 (0,0,0))) = true from rfl)
  · exact (show same (input 0 10) (entryCoeffs (actualRows.getD 0 (0,0,0)) (actualCols.getD 10 (0,0,0))) = true from rfl)
  · exact (show same (input 0 11) (entryCoeffs (actualRows.getD 0 (0,0,0)) (actualCols.getD 11 (0,0,0))) = true from rfl)
  · exact (show same (input 0 12) (entryCoeffs (actualRows.getD 0 (0,0,0)) (actualCols.getD 12 (0,0,0))) = true from rfl)
  · exact (show same (input 0 13) (entryCoeffs (actualRows.getD 0 (0,0,0)) (actualCols.getD 13 (0,0,0))) = true from rfl)
  · exact (show same (input 0 14) (entryCoeffs (actualRows.getD 0 (0,0,0)) (actualCols.getD 14 (0,0,0))) = true from rfl)
  · exact (show same (input 0 15) (entryCoeffs (actualRows.getD 0 (0,0,0)) (actualCols.getD 15 (0,0,0))) = true from rfl)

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
  · exact (show same (input 1 6) (entryCoeffs (actualRows.getD 1 (0,0,0)) (actualCols.getD 6 (0,0,0))) = true from rfl)
  · exact (show same (input 1 7) (entryCoeffs (actualRows.getD 1 (0,0,0)) (actualCols.getD 7 (0,0,0))) = true from rfl)
  · exact (show same (input 1 8) (entryCoeffs (actualRows.getD 1 (0,0,0)) (actualCols.getD 8 (0,0,0))) = true from rfl)
  · exact (show same (input 1 9) (entryCoeffs (actualRows.getD 1 (0,0,0)) (actualCols.getD 9 (0,0,0))) = true from rfl)
  · exact (show same (input 1 10) (entryCoeffs (actualRows.getD 1 (0,0,0)) (actualCols.getD 10 (0,0,0))) = true from rfl)
  · exact (show same (input 1 11) (entryCoeffs (actualRows.getD 1 (0,0,0)) (actualCols.getD 11 (0,0,0))) = true from rfl)
  · exact (show same (input 1 12) (entryCoeffs (actualRows.getD 1 (0,0,0)) (actualCols.getD 12 (0,0,0))) = true from rfl)
  · exact (show same (input 1 13) (entryCoeffs (actualRows.getD 1 (0,0,0)) (actualCols.getD 13 (0,0,0))) = true from rfl)
  · exact (show same (input 1 14) (entryCoeffs (actualRows.getD 1 (0,0,0)) (actualCols.getD 14 (0,0,0))) = true from rfl)
  · exact (show same (input 1 15) (entryCoeffs (actualRows.getD 1 (0,0,0)) (actualCols.getD 15 (0,0,0))) = true from rfl)

end PaperI.FiniteSlopes.Block9W12
