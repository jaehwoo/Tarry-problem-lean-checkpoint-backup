import PaperILean.FiniteSlopesActual9W12Data

namespace PaperI.FiniteSlopes.Block9W12
open DetCertificate

theorem actual_row_12 (j : Fin n) :
    same (input 12 j) (entryCoeffs (actualRows.getD 12 (0,0,0))
      (actualCols.getD j.val (0,0,0))) = true := by
  fin_cases j
  · exact (show same (input 12 0) (entryCoeffs (actualRows.getD 12 (0,0,0)) (actualCols.getD 0 (0,0,0))) = true from rfl)
  · exact (show same (input 12 1) (entryCoeffs (actualRows.getD 12 (0,0,0)) (actualCols.getD 1 (0,0,0))) = true from rfl)
  · exact (show same (input 12 2) (entryCoeffs (actualRows.getD 12 (0,0,0)) (actualCols.getD 2 (0,0,0))) = true from rfl)
  · exact (show same (input 12 3) (entryCoeffs (actualRows.getD 12 (0,0,0)) (actualCols.getD 3 (0,0,0))) = true from rfl)
  · exact (show same (input 12 4) (entryCoeffs (actualRows.getD 12 (0,0,0)) (actualCols.getD 4 (0,0,0))) = true from rfl)
  · exact (show same (input 12 5) (entryCoeffs (actualRows.getD 12 (0,0,0)) (actualCols.getD 5 (0,0,0))) = true from rfl)
  · exact (show same (input 12 6) (entryCoeffs (actualRows.getD 12 (0,0,0)) (actualCols.getD 6 (0,0,0))) = true from rfl)
  · exact (show same (input 12 7) (entryCoeffs (actualRows.getD 12 (0,0,0)) (actualCols.getD 7 (0,0,0))) = true from rfl)
  · exact (show same (input 12 8) (entryCoeffs (actualRows.getD 12 (0,0,0)) (actualCols.getD 8 (0,0,0))) = true from rfl)
  · exact (show same (input 12 9) (entryCoeffs (actualRows.getD 12 (0,0,0)) (actualCols.getD 9 (0,0,0))) = true from rfl)
  · exact (show same (input 12 10) (entryCoeffs (actualRows.getD 12 (0,0,0)) (actualCols.getD 10 (0,0,0))) = true from rfl)
  · exact (show same (input 12 11) (entryCoeffs (actualRows.getD 12 (0,0,0)) (actualCols.getD 11 (0,0,0))) = true from rfl)
  · exact (show same (input 12 12) (entryCoeffs (actualRows.getD 12 (0,0,0)) (actualCols.getD 12 (0,0,0))) = true from rfl)
  · exact (show same (input 12 13) (entryCoeffs (actualRows.getD 12 (0,0,0)) (actualCols.getD 13 (0,0,0))) = true from rfl)
  · exact (show same (input 12 14) (entryCoeffs (actualRows.getD 12 (0,0,0)) (actualCols.getD 14 (0,0,0))) = true from rfl)
  · exact (show same (input 12 15) (entryCoeffs (actualRows.getD 12 (0,0,0)) (actualCols.getD 15 (0,0,0))) = true from rfl)

theorem actual_row_13 (j : Fin n) :
    same (input 13 j) (entryCoeffs (actualRows.getD 13 (0,0,0))
      (actualCols.getD j.val (0,0,0))) = true := by
  fin_cases j
  · exact (show same (input 13 0) (entryCoeffs (actualRows.getD 13 (0,0,0)) (actualCols.getD 0 (0,0,0))) = true from rfl)
  · exact (show same (input 13 1) (entryCoeffs (actualRows.getD 13 (0,0,0)) (actualCols.getD 1 (0,0,0))) = true from rfl)
  · exact (show same (input 13 2) (entryCoeffs (actualRows.getD 13 (0,0,0)) (actualCols.getD 2 (0,0,0))) = true from rfl)
  · exact (show same (input 13 3) (entryCoeffs (actualRows.getD 13 (0,0,0)) (actualCols.getD 3 (0,0,0))) = true from rfl)
  · exact (show same (input 13 4) (entryCoeffs (actualRows.getD 13 (0,0,0)) (actualCols.getD 4 (0,0,0))) = true from rfl)
  · exact (show same (input 13 5) (entryCoeffs (actualRows.getD 13 (0,0,0)) (actualCols.getD 5 (0,0,0))) = true from rfl)
  · exact (show same (input 13 6) (entryCoeffs (actualRows.getD 13 (0,0,0)) (actualCols.getD 6 (0,0,0))) = true from rfl)
  · exact (show same (input 13 7) (entryCoeffs (actualRows.getD 13 (0,0,0)) (actualCols.getD 7 (0,0,0))) = true from rfl)
  · exact (show same (input 13 8) (entryCoeffs (actualRows.getD 13 (0,0,0)) (actualCols.getD 8 (0,0,0))) = true from rfl)
  · exact (show same (input 13 9) (entryCoeffs (actualRows.getD 13 (0,0,0)) (actualCols.getD 9 (0,0,0))) = true from rfl)
  · exact (show same (input 13 10) (entryCoeffs (actualRows.getD 13 (0,0,0)) (actualCols.getD 10 (0,0,0))) = true from rfl)
  · exact (show same (input 13 11) (entryCoeffs (actualRows.getD 13 (0,0,0)) (actualCols.getD 11 (0,0,0))) = true from rfl)
  · exact (show same (input 13 12) (entryCoeffs (actualRows.getD 13 (0,0,0)) (actualCols.getD 12 (0,0,0))) = true from rfl)
  · exact (show same (input 13 13) (entryCoeffs (actualRows.getD 13 (0,0,0)) (actualCols.getD 13 (0,0,0))) = true from rfl)
  · exact (show same (input 13 14) (entryCoeffs (actualRows.getD 13 (0,0,0)) (actualCols.getD 14 (0,0,0))) = true from rfl)
  · exact (show same (input 13 15) (entryCoeffs (actualRows.getD 13 (0,0,0)) (actualCols.getD 15 (0,0,0))) = true from rfl)

end PaperI.FiniteSlopes.Block9W12
