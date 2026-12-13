import PaperILean.FiniteSlopesActual9W11Data

namespace PaperI.FiniteSlopes.Block9W11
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
  · exact (show same (input 12 16) (entryCoeffs (actualRows.getD 12 (0,0,0)) (actualCols.getD 16 (0,0,0))) = true from rfl)
  · exact (show same (input 12 17) (entryCoeffs (actualRows.getD 12 (0,0,0)) (actualCols.getD 17 (0,0,0))) = true from rfl)
  · exact (show same (input 12 18) (entryCoeffs (actualRows.getD 12 (0,0,0)) (actualCols.getD 18 (0,0,0))) = true from rfl)
  · exact (show same (input 12 19) (entryCoeffs (actualRows.getD 12 (0,0,0)) (actualCols.getD 19 (0,0,0))) = true from rfl)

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
  · exact (show same (input 13 16) (entryCoeffs (actualRows.getD 13 (0,0,0)) (actualCols.getD 16 (0,0,0))) = true from rfl)
  · exact (show same (input 13 17) (entryCoeffs (actualRows.getD 13 (0,0,0)) (actualCols.getD 17 (0,0,0))) = true from rfl)
  · exact (show same (input 13 18) (entryCoeffs (actualRows.getD 13 (0,0,0)) (actualCols.getD 18 (0,0,0))) = true from rfl)
  · exact (show same (input 13 19) (entryCoeffs (actualRows.getD 13 (0,0,0)) (actualCols.getD 19 (0,0,0))) = true from rfl)

theorem actual_row_14 (j : Fin n) :
    same (input 14 j) (entryCoeffs (actualRows.getD 14 (0,0,0))
      (actualCols.getD j.val (0,0,0))) = true := by
  fin_cases j
  · exact (show same (input 14 0) (entryCoeffs (actualRows.getD 14 (0,0,0)) (actualCols.getD 0 (0,0,0))) = true from rfl)
  · exact (show same (input 14 1) (entryCoeffs (actualRows.getD 14 (0,0,0)) (actualCols.getD 1 (0,0,0))) = true from rfl)
  · exact (show same (input 14 2) (entryCoeffs (actualRows.getD 14 (0,0,0)) (actualCols.getD 2 (0,0,0))) = true from rfl)
  · exact (show same (input 14 3) (entryCoeffs (actualRows.getD 14 (0,0,0)) (actualCols.getD 3 (0,0,0))) = true from rfl)
  · exact (show same (input 14 4) (entryCoeffs (actualRows.getD 14 (0,0,0)) (actualCols.getD 4 (0,0,0))) = true from rfl)
  · exact (show same (input 14 5) (entryCoeffs (actualRows.getD 14 (0,0,0)) (actualCols.getD 5 (0,0,0))) = true from rfl)
  · exact (show same (input 14 6) (entryCoeffs (actualRows.getD 14 (0,0,0)) (actualCols.getD 6 (0,0,0))) = true from rfl)
  · exact (show same (input 14 7) (entryCoeffs (actualRows.getD 14 (0,0,0)) (actualCols.getD 7 (0,0,0))) = true from rfl)
  · exact (show same (input 14 8) (entryCoeffs (actualRows.getD 14 (0,0,0)) (actualCols.getD 8 (0,0,0))) = true from rfl)
  · exact (show same (input 14 9) (entryCoeffs (actualRows.getD 14 (0,0,0)) (actualCols.getD 9 (0,0,0))) = true from rfl)
  · exact (show same (input 14 10) (entryCoeffs (actualRows.getD 14 (0,0,0)) (actualCols.getD 10 (0,0,0))) = true from rfl)
  · exact (show same (input 14 11) (entryCoeffs (actualRows.getD 14 (0,0,0)) (actualCols.getD 11 (0,0,0))) = true from rfl)
  · exact (show same (input 14 12) (entryCoeffs (actualRows.getD 14 (0,0,0)) (actualCols.getD 12 (0,0,0))) = true from rfl)
  · exact (show same (input 14 13) (entryCoeffs (actualRows.getD 14 (0,0,0)) (actualCols.getD 13 (0,0,0))) = true from rfl)
  · exact (show same (input 14 14) (entryCoeffs (actualRows.getD 14 (0,0,0)) (actualCols.getD 14 (0,0,0))) = true from rfl)
  · exact (show same (input 14 15) (entryCoeffs (actualRows.getD 14 (0,0,0)) (actualCols.getD 15 (0,0,0))) = true from rfl)
  · exact (show same (input 14 16) (entryCoeffs (actualRows.getD 14 (0,0,0)) (actualCols.getD 16 (0,0,0))) = true from rfl)
  · exact (show same (input 14 17) (entryCoeffs (actualRows.getD 14 (0,0,0)) (actualCols.getD 17 (0,0,0))) = true from rfl)
  · exact (show same (input 14 18) (entryCoeffs (actualRows.getD 14 (0,0,0)) (actualCols.getD 18 (0,0,0))) = true from rfl)
  · exact (show same (input 14 19) (entryCoeffs (actualRows.getD 14 (0,0,0)) (actualCols.getD 19 (0,0,0))) = true from rfl)

theorem actual_row_15 (j : Fin n) :
    same (input 15 j) (entryCoeffs (actualRows.getD 15 (0,0,0))
      (actualCols.getD j.val (0,0,0))) = true := by
  fin_cases j
  · exact (show same (input 15 0) (entryCoeffs (actualRows.getD 15 (0,0,0)) (actualCols.getD 0 (0,0,0))) = true from rfl)
  · exact (show same (input 15 1) (entryCoeffs (actualRows.getD 15 (0,0,0)) (actualCols.getD 1 (0,0,0))) = true from rfl)
  · exact (show same (input 15 2) (entryCoeffs (actualRows.getD 15 (0,0,0)) (actualCols.getD 2 (0,0,0))) = true from rfl)
  · exact (show same (input 15 3) (entryCoeffs (actualRows.getD 15 (0,0,0)) (actualCols.getD 3 (0,0,0))) = true from rfl)
  · exact (show same (input 15 4) (entryCoeffs (actualRows.getD 15 (0,0,0)) (actualCols.getD 4 (0,0,0))) = true from rfl)
  · exact (show same (input 15 5) (entryCoeffs (actualRows.getD 15 (0,0,0)) (actualCols.getD 5 (0,0,0))) = true from rfl)
  · exact (show same (input 15 6) (entryCoeffs (actualRows.getD 15 (0,0,0)) (actualCols.getD 6 (0,0,0))) = true from rfl)
  · exact (show same (input 15 7) (entryCoeffs (actualRows.getD 15 (0,0,0)) (actualCols.getD 7 (0,0,0))) = true from rfl)
  · exact (show same (input 15 8) (entryCoeffs (actualRows.getD 15 (0,0,0)) (actualCols.getD 8 (0,0,0))) = true from rfl)
  · exact (show same (input 15 9) (entryCoeffs (actualRows.getD 15 (0,0,0)) (actualCols.getD 9 (0,0,0))) = true from rfl)
  · exact (show same (input 15 10) (entryCoeffs (actualRows.getD 15 (0,0,0)) (actualCols.getD 10 (0,0,0))) = true from rfl)
  · exact (show same (input 15 11) (entryCoeffs (actualRows.getD 15 (0,0,0)) (actualCols.getD 11 (0,0,0))) = true from rfl)
  · exact (show same (input 15 12) (entryCoeffs (actualRows.getD 15 (0,0,0)) (actualCols.getD 12 (0,0,0))) = true from rfl)
  · exact (show same (input 15 13) (entryCoeffs (actualRows.getD 15 (0,0,0)) (actualCols.getD 13 (0,0,0))) = true from rfl)
  · exact (show same (input 15 14) (entryCoeffs (actualRows.getD 15 (0,0,0)) (actualCols.getD 14 (0,0,0))) = true from rfl)
  · exact (show same (input 15 15) (entryCoeffs (actualRows.getD 15 (0,0,0)) (actualCols.getD 15 (0,0,0))) = true from rfl)
  · exact (show same (input 15 16) (entryCoeffs (actualRows.getD 15 (0,0,0)) (actualCols.getD 16 (0,0,0))) = true from rfl)
  · exact (show same (input 15 17) (entryCoeffs (actualRows.getD 15 (0,0,0)) (actualCols.getD 17 (0,0,0))) = true from rfl)
  · exact (show same (input 15 18) (entryCoeffs (actualRows.getD 15 (0,0,0)) (actualCols.getD 18 (0,0,0))) = true from rfl)
  · exact (show same (input 15 19) (entryCoeffs (actualRows.getD 15 (0,0,0)) (actualCols.getD 19 (0,0,0))) = true from rfl)

end PaperI.FiniteSlopes.Block9W11
