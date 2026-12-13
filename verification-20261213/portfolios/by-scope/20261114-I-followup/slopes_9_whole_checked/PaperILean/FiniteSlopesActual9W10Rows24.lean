import PaperILean.FiniteSlopesActual9W10Data

namespace PaperI.FiniteSlopes.Block9W10
open DetCertificate

theorem actual_row_24 (j : Fin n) :
    same (input 24 j) (entryCoeffs (actualRows.getD 24 (0,0,0))
      (actualCols.getD j.val (0,0,0))) = true := by
  fin_cases j
  · exact (show same (input 24 0) (entryCoeffs (actualRows.getD 24 (0,0,0)) (actualCols.getD 0 (0,0,0))) = true from rfl)
  · exact (show same (input 24 1) (entryCoeffs (actualRows.getD 24 (0,0,0)) (actualCols.getD 1 (0,0,0))) = true from rfl)
  · exact (show same (input 24 2) (entryCoeffs (actualRows.getD 24 (0,0,0)) (actualCols.getD 2 (0,0,0))) = true from rfl)
  · exact (show same (input 24 3) (entryCoeffs (actualRows.getD 24 (0,0,0)) (actualCols.getD 3 (0,0,0))) = true from rfl)
  · exact (show same (input 24 4) (entryCoeffs (actualRows.getD 24 (0,0,0)) (actualCols.getD 4 (0,0,0))) = true from rfl)
  · exact (show same (input 24 5) (entryCoeffs (actualRows.getD 24 (0,0,0)) (actualCols.getD 5 (0,0,0))) = true from rfl)
  · exact (show same (input 24 6) (entryCoeffs (actualRows.getD 24 (0,0,0)) (actualCols.getD 6 (0,0,0))) = true from rfl)
  · exact (show same (input 24 7) (entryCoeffs (actualRows.getD 24 (0,0,0)) (actualCols.getD 7 (0,0,0))) = true from rfl)
  · exact (show same (input 24 8) (entryCoeffs (actualRows.getD 24 (0,0,0)) (actualCols.getD 8 (0,0,0))) = true from rfl)
  · exact (show same (input 24 9) (entryCoeffs (actualRows.getD 24 (0,0,0)) (actualCols.getD 9 (0,0,0))) = true from rfl)
  · exact (show same (input 24 10) (entryCoeffs (actualRows.getD 24 (0,0,0)) (actualCols.getD 10 (0,0,0))) = true from rfl)
  · exact (show same (input 24 11) (entryCoeffs (actualRows.getD 24 (0,0,0)) (actualCols.getD 11 (0,0,0))) = true from rfl)
  · exact (show same (input 24 12) (entryCoeffs (actualRows.getD 24 (0,0,0)) (actualCols.getD 12 (0,0,0))) = true from rfl)
  · exact (show same (input 24 13) (entryCoeffs (actualRows.getD 24 (0,0,0)) (actualCols.getD 13 (0,0,0))) = true from rfl)
  · exact (show same (input 24 14) (entryCoeffs (actualRows.getD 24 (0,0,0)) (actualCols.getD 14 (0,0,0))) = true from rfl)
  · exact (show same (input 24 15) (entryCoeffs (actualRows.getD 24 (0,0,0)) (actualCols.getD 15 (0,0,0))) = true from rfl)
  · exact (show same (input 24 16) (entryCoeffs (actualRows.getD 24 (0,0,0)) (actualCols.getD 16 (0,0,0))) = true from rfl)
  · exact (show same (input 24 17) (entryCoeffs (actualRows.getD 24 (0,0,0)) (actualCols.getD 17 (0,0,0))) = true from rfl)
  · exact (show same (input 24 18) (entryCoeffs (actualRows.getD 24 (0,0,0)) (actualCols.getD 18 (0,0,0))) = true from rfl)
  · exact (show same (input 24 19) (entryCoeffs (actualRows.getD 24 (0,0,0)) (actualCols.getD 19 (0,0,0))) = true from rfl)
  · exact (show same (input 24 20) (entryCoeffs (actualRows.getD 24 (0,0,0)) (actualCols.getD 20 (0,0,0))) = true from rfl)
  · exact (show same (input 24 21) (entryCoeffs (actualRows.getD 24 (0,0,0)) (actualCols.getD 21 (0,0,0))) = true from rfl)
  · exact (show same (input 24 22) (entryCoeffs (actualRows.getD 24 (0,0,0)) (actualCols.getD 22 (0,0,0))) = true from rfl)
  · exact (show same (input 24 23) (entryCoeffs (actualRows.getD 24 (0,0,0)) (actualCols.getD 23 (0,0,0))) = true from rfl)
  · exact (show same (input 24 24) (entryCoeffs (actualRows.getD 24 (0,0,0)) (actualCols.getD 24 (0,0,0))) = true from rfl)

end PaperI.FiniteSlopes.Block9W10
