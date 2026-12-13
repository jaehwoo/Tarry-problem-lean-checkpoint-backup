import PaperILean.FiniteSlopesActual9W12Data

namespace PaperI.FiniteSlopes.Block9W12
open DetCertificate

theorem actual_row_10 (j : Fin n) :
    same (input 10 j) (entryCoeffs (actualRows.getD 10 (0,0,0))
      (actualCols.getD j.val (0,0,0))) = true := by
  fin_cases j
  · exact (show same (input 10 0) (entryCoeffs (actualRows.getD 10 (0,0,0)) (actualCols.getD 0 (0,0,0))) = true from rfl)
  · exact (show same (input 10 1) (entryCoeffs (actualRows.getD 10 (0,0,0)) (actualCols.getD 1 (0,0,0))) = true from rfl)
  · exact (show same (input 10 2) (entryCoeffs (actualRows.getD 10 (0,0,0)) (actualCols.getD 2 (0,0,0))) = true from rfl)
  · exact (show same (input 10 3) (entryCoeffs (actualRows.getD 10 (0,0,0)) (actualCols.getD 3 (0,0,0))) = true from rfl)
  · exact (show same (input 10 4) (entryCoeffs (actualRows.getD 10 (0,0,0)) (actualCols.getD 4 (0,0,0))) = true from rfl)
  · exact (show same (input 10 5) (entryCoeffs (actualRows.getD 10 (0,0,0)) (actualCols.getD 5 (0,0,0))) = true from rfl)
  · exact (show same (input 10 6) (entryCoeffs (actualRows.getD 10 (0,0,0)) (actualCols.getD 6 (0,0,0))) = true from rfl)
  · exact (show same (input 10 7) (entryCoeffs (actualRows.getD 10 (0,0,0)) (actualCols.getD 7 (0,0,0))) = true from rfl)
  · exact (show same (input 10 8) (entryCoeffs (actualRows.getD 10 (0,0,0)) (actualCols.getD 8 (0,0,0))) = true from rfl)
  · exact (show same (input 10 9) (entryCoeffs (actualRows.getD 10 (0,0,0)) (actualCols.getD 9 (0,0,0))) = true from rfl)
  · exact (show same (input 10 10) (entryCoeffs (actualRows.getD 10 (0,0,0)) (actualCols.getD 10 (0,0,0))) = true from rfl)
  · exact (show same (input 10 11) (entryCoeffs (actualRows.getD 10 (0,0,0)) (actualCols.getD 11 (0,0,0))) = true from rfl)
  · exact (show same (input 10 12) (entryCoeffs (actualRows.getD 10 (0,0,0)) (actualCols.getD 12 (0,0,0))) = true from rfl)
  · exact (show same (input 10 13) (entryCoeffs (actualRows.getD 10 (0,0,0)) (actualCols.getD 13 (0,0,0))) = true from rfl)
  · exact (show same (input 10 14) (entryCoeffs (actualRows.getD 10 (0,0,0)) (actualCols.getD 14 (0,0,0))) = true from rfl)
  · exact (show same (input 10 15) (entryCoeffs (actualRows.getD 10 (0,0,0)) (actualCols.getD 15 (0,0,0))) = true from rfl)

theorem actual_row_11 (j : Fin n) :
    same (input 11 j) (entryCoeffs (actualRows.getD 11 (0,0,0))
      (actualCols.getD j.val (0,0,0))) = true := by
  fin_cases j
  · exact (show same (input 11 0) (entryCoeffs (actualRows.getD 11 (0,0,0)) (actualCols.getD 0 (0,0,0))) = true from rfl)
  · exact (show same (input 11 1) (entryCoeffs (actualRows.getD 11 (0,0,0)) (actualCols.getD 1 (0,0,0))) = true from rfl)
  · exact (show same (input 11 2) (entryCoeffs (actualRows.getD 11 (0,0,0)) (actualCols.getD 2 (0,0,0))) = true from rfl)
  · exact (show same (input 11 3) (entryCoeffs (actualRows.getD 11 (0,0,0)) (actualCols.getD 3 (0,0,0))) = true from rfl)
  · exact (show same (input 11 4) (entryCoeffs (actualRows.getD 11 (0,0,0)) (actualCols.getD 4 (0,0,0))) = true from rfl)
  · exact (show same (input 11 5) (entryCoeffs (actualRows.getD 11 (0,0,0)) (actualCols.getD 5 (0,0,0))) = true from rfl)
  · exact (show same (input 11 6) (entryCoeffs (actualRows.getD 11 (0,0,0)) (actualCols.getD 6 (0,0,0))) = true from rfl)
  · exact (show same (input 11 7) (entryCoeffs (actualRows.getD 11 (0,0,0)) (actualCols.getD 7 (0,0,0))) = true from rfl)
  · exact (show same (input 11 8) (entryCoeffs (actualRows.getD 11 (0,0,0)) (actualCols.getD 8 (0,0,0))) = true from rfl)
  · exact (show same (input 11 9) (entryCoeffs (actualRows.getD 11 (0,0,0)) (actualCols.getD 9 (0,0,0))) = true from rfl)
  · exact (show same (input 11 10) (entryCoeffs (actualRows.getD 11 (0,0,0)) (actualCols.getD 10 (0,0,0))) = true from rfl)
  · exact (show same (input 11 11) (entryCoeffs (actualRows.getD 11 (0,0,0)) (actualCols.getD 11 (0,0,0))) = true from rfl)
  · exact (show same (input 11 12) (entryCoeffs (actualRows.getD 11 (0,0,0)) (actualCols.getD 12 (0,0,0))) = true from rfl)
  · exact (show same (input 11 13) (entryCoeffs (actualRows.getD 11 (0,0,0)) (actualCols.getD 13 (0,0,0))) = true from rfl)
  · exact (show same (input 11 14) (entryCoeffs (actualRows.getD 11 (0,0,0)) (actualCols.getD 14 (0,0,0))) = true from rfl)
  · exact (show same (input 11 15) (entryCoeffs (actualRows.getD 11 (0,0,0)) (actualCols.getD 15 (0,0,0))) = true from rfl)

end PaperI.FiniteSlopes.Block9W12
