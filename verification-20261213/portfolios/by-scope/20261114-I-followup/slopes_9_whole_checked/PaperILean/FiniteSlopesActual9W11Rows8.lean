import PaperILean.FiniteSlopesActual9W11Data

namespace PaperI.FiniteSlopes.Block9W11
open DetCertificate

theorem actual_row_8 (j : Fin n) :
    same (input 8 j) (entryCoeffs (actualRows.getD 8 (0,0,0))
      (actualCols.getD j.val (0,0,0))) = true := by
  fin_cases j
  · exact (show same (input 8 0) (entryCoeffs (actualRows.getD 8 (0,0,0)) (actualCols.getD 0 (0,0,0))) = true from rfl)
  · exact (show same (input 8 1) (entryCoeffs (actualRows.getD 8 (0,0,0)) (actualCols.getD 1 (0,0,0))) = true from rfl)
  · exact (show same (input 8 2) (entryCoeffs (actualRows.getD 8 (0,0,0)) (actualCols.getD 2 (0,0,0))) = true from rfl)
  · exact (show same (input 8 3) (entryCoeffs (actualRows.getD 8 (0,0,0)) (actualCols.getD 3 (0,0,0))) = true from rfl)
  · exact (show same (input 8 4) (entryCoeffs (actualRows.getD 8 (0,0,0)) (actualCols.getD 4 (0,0,0))) = true from rfl)
  · exact (show same (input 8 5) (entryCoeffs (actualRows.getD 8 (0,0,0)) (actualCols.getD 5 (0,0,0))) = true from rfl)
  · exact (show same (input 8 6) (entryCoeffs (actualRows.getD 8 (0,0,0)) (actualCols.getD 6 (0,0,0))) = true from rfl)
  · exact (show same (input 8 7) (entryCoeffs (actualRows.getD 8 (0,0,0)) (actualCols.getD 7 (0,0,0))) = true from rfl)
  · exact (show same (input 8 8) (entryCoeffs (actualRows.getD 8 (0,0,0)) (actualCols.getD 8 (0,0,0))) = true from rfl)
  · exact (show same (input 8 9) (entryCoeffs (actualRows.getD 8 (0,0,0)) (actualCols.getD 9 (0,0,0))) = true from rfl)
  · exact (show same (input 8 10) (entryCoeffs (actualRows.getD 8 (0,0,0)) (actualCols.getD 10 (0,0,0))) = true from rfl)
  · exact (show same (input 8 11) (entryCoeffs (actualRows.getD 8 (0,0,0)) (actualCols.getD 11 (0,0,0))) = true from rfl)
  · exact (show same (input 8 12) (entryCoeffs (actualRows.getD 8 (0,0,0)) (actualCols.getD 12 (0,0,0))) = true from rfl)
  · exact (show same (input 8 13) (entryCoeffs (actualRows.getD 8 (0,0,0)) (actualCols.getD 13 (0,0,0))) = true from rfl)
  · exact (show same (input 8 14) (entryCoeffs (actualRows.getD 8 (0,0,0)) (actualCols.getD 14 (0,0,0))) = true from rfl)
  · exact (show same (input 8 15) (entryCoeffs (actualRows.getD 8 (0,0,0)) (actualCols.getD 15 (0,0,0))) = true from rfl)
  · exact (show same (input 8 16) (entryCoeffs (actualRows.getD 8 (0,0,0)) (actualCols.getD 16 (0,0,0))) = true from rfl)
  · exact (show same (input 8 17) (entryCoeffs (actualRows.getD 8 (0,0,0)) (actualCols.getD 17 (0,0,0))) = true from rfl)
  · exact (show same (input 8 18) (entryCoeffs (actualRows.getD 8 (0,0,0)) (actualCols.getD 18 (0,0,0))) = true from rfl)
  · exact (show same (input 8 19) (entryCoeffs (actualRows.getD 8 (0,0,0)) (actualCols.getD 19 (0,0,0))) = true from rfl)

theorem actual_row_9 (j : Fin n) :
    same (input 9 j) (entryCoeffs (actualRows.getD 9 (0,0,0))
      (actualCols.getD j.val (0,0,0))) = true := by
  fin_cases j
  · exact (show same (input 9 0) (entryCoeffs (actualRows.getD 9 (0,0,0)) (actualCols.getD 0 (0,0,0))) = true from rfl)
  · exact (show same (input 9 1) (entryCoeffs (actualRows.getD 9 (0,0,0)) (actualCols.getD 1 (0,0,0))) = true from rfl)
  · exact (show same (input 9 2) (entryCoeffs (actualRows.getD 9 (0,0,0)) (actualCols.getD 2 (0,0,0))) = true from rfl)
  · exact (show same (input 9 3) (entryCoeffs (actualRows.getD 9 (0,0,0)) (actualCols.getD 3 (0,0,0))) = true from rfl)
  · exact (show same (input 9 4) (entryCoeffs (actualRows.getD 9 (0,0,0)) (actualCols.getD 4 (0,0,0))) = true from rfl)
  · exact (show same (input 9 5) (entryCoeffs (actualRows.getD 9 (0,0,0)) (actualCols.getD 5 (0,0,0))) = true from rfl)
  · exact (show same (input 9 6) (entryCoeffs (actualRows.getD 9 (0,0,0)) (actualCols.getD 6 (0,0,0))) = true from rfl)
  · exact (show same (input 9 7) (entryCoeffs (actualRows.getD 9 (0,0,0)) (actualCols.getD 7 (0,0,0))) = true from rfl)
  · exact (show same (input 9 8) (entryCoeffs (actualRows.getD 9 (0,0,0)) (actualCols.getD 8 (0,0,0))) = true from rfl)
  · exact (show same (input 9 9) (entryCoeffs (actualRows.getD 9 (0,0,0)) (actualCols.getD 9 (0,0,0))) = true from rfl)
  · exact (show same (input 9 10) (entryCoeffs (actualRows.getD 9 (0,0,0)) (actualCols.getD 10 (0,0,0))) = true from rfl)
  · exact (show same (input 9 11) (entryCoeffs (actualRows.getD 9 (0,0,0)) (actualCols.getD 11 (0,0,0))) = true from rfl)
  · exact (show same (input 9 12) (entryCoeffs (actualRows.getD 9 (0,0,0)) (actualCols.getD 12 (0,0,0))) = true from rfl)
  · exact (show same (input 9 13) (entryCoeffs (actualRows.getD 9 (0,0,0)) (actualCols.getD 13 (0,0,0))) = true from rfl)
  · exact (show same (input 9 14) (entryCoeffs (actualRows.getD 9 (0,0,0)) (actualCols.getD 14 (0,0,0))) = true from rfl)
  · exact (show same (input 9 15) (entryCoeffs (actualRows.getD 9 (0,0,0)) (actualCols.getD 15 (0,0,0))) = true from rfl)
  · exact (show same (input 9 16) (entryCoeffs (actualRows.getD 9 (0,0,0)) (actualCols.getD 16 (0,0,0))) = true from rfl)
  · exact (show same (input 9 17) (entryCoeffs (actualRows.getD 9 (0,0,0)) (actualCols.getD 17 (0,0,0))) = true from rfl)
  · exact (show same (input 9 18) (entryCoeffs (actualRows.getD 9 (0,0,0)) (actualCols.getD 18 (0,0,0))) = true from rfl)
  · exact (show same (input 9 19) (entryCoeffs (actualRows.getD 9 (0,0,0)) (actualCols.getD 19 (0,0,0))) = true from rfl)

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
  · exact (show same (input 10 16) (entryCoeffs (actualRows.getD 10 (0,0,0)) (actualCols.getD 16 (0,0,0))) = true from rfl)
  · exact (show same (input 10 17) (entryCoeffs (actualRows.getD 10 (0,0,0)) (actualCols.getD 17 (0,0,0))) = true from rfl)
  · exact (show same (input 10 18) (entryCoeffs (actualRows.getD 10 (0,0,0)) (actualCols.getD 18 (0,0,0))) = true from rfl)
  · exact (show same (input 10 19) (entryCoeffs (actualRows.getD 10 (0,0,0)) (actualCols.getD 19 (0,0,0))) = true from rfl)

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
  · exact (show same (input 11 16) (entryCoeffs (actualRows.getD 11 (0,0,0)) (actualCols.getD 16 (0,0,0))) = true from rfl)
  · exact (show same (input 11 17) (entryCoeffs (actualRows.getD 11 (0,0,0)) (actualCols.getD 17 (0,0,0))) = true from rfl)
  · exact (show same (input 11 18) (entryCoeffs (actualRows.getD 11 (0,0,0)) (actualCols.getD 18 (0,0,0))) = true from rfl)
  · exact (show same (input 11 19) (entryCoeffs (actualRows.getD 11 (0,0,0)) (actualCols.getD 19 (0,0,0))) = true from rfl)

end PaperI.FiniteSlopes.Block9W11
