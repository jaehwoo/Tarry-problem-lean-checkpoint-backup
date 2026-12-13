import PaperILean.FiniteSlopesActual9W11Data

namespace PaperI.FiniteSlopes.Block9W11
open DetCertificate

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
  · exact (show same (input 4 6) (entryCoeffs (actualRows.getD 4 (0,0,0)) (actualCols.getD 6 (0,0,0))) = true from rfl)
  · exact (show same (input 4 7) (entryCoeffs (actualRows.getD 4 (0,0,0)) (actualCols.getD 7 (0,0,0))) = true from rfl)
  · exact (show same (input 4 8) (entryCoeffs (actualRows.getD 4 (0,0,0)) (actualCols.getD 8 (0,0,0))) = true from rfl)
  · exact (show same (input 4 9) (entryCoeffs (actualRows.getD 4 (0,0,0)) (actualCols.getD 9 (0,0,0))) = true from rfl)
  · exact (show same (input 4 10) (entryCoeffs (actualRows.getD 4 (0,0,0)) (actualCols.getD 10 (0,0,0))) = true from rfl)
  · exact (show same (input 4 11) (entryCoeffs (actualRows.getD 4 (0,0,0)) (actualCols.getD 11 (0,0,0))) = true from rfl)
  · exact (show same (input 4 12) (entryCoeffs (actualRows.getD 4 (0,0,0)) (actualCols.getD 12 (0,0,0))) = true from rfl)
  · exact (show same (input 4 13) (entryCoeffs (actualRows.getD 4 (0,0,0)) (actualCols.getD 13 (0,0,0))) = true from rfl)
  · exact (show same (input 4 14) (entryCoeffs (actualRows.getD 4 (0,0,0)) (actualCols.getD 14 (0,0,0))) = true from rfl)
  · exact (show same (input 4 15) (entryCoeffs (actualRows.getD 4 (0,0,0)) (actualCols.getD 15 (0,0,0))) = true from rfl)
  · exact (show same (input 4 16) (entryCoeffs (actualRows.getD 4 (0,0,0)) (actualCols.getD 16 (0,0,0))) = true from rfl)
  · exact (show same (input 4 17) (entryCoeffs (actualRows.getD 4 (0,0,0)) (actualCols.getD 17 (0,0,0))) = true from rfl)
  · exact (show same (input 4 18) (entryCoeffs (actualRows.getD 4 (0,0,0)) (actualCols.getD 18 (0,0,0))) = true from rfl)
  · exact (show same (input 4 19) (entryCoeffs (actualRows.getD 4 (0,0,0)) (actualCols.getD 19 (0,0,0))) = true from rfl)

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
  · exact (show same (input 5 6) (entryCoeffs (actualRows.getD 5 (0,0,0)) (actualCols.getD 6 (0,0,0))) = true from rfl)
  · exact (show same (input 5 7) (entryCoeffs (actualRows.getD 5 (0,0,0)) (actualCols.getD 7 (0,0,0))) = true from rfl)
  · exact (show same (input 5 8) (entryCoeffs (actualRows.getD 5 (0,0,0)) (actualCols.getD 8 (0,0,0))) = true from rfl)
  · exact (show same (input 5 9) (entryCoeffs (actualRows.getD 5 (0,0,0)) (actualCols.getD 9 (0,0,0))) = true from rfl)
  · exact (show same (input 5 10) (entryCoeffs (actualRows.getD 5 (0,0,0)) (actualCols.getD 10 (0,0,0))) = true from rfl)
  · exact (show same (input 5 11) (entryCoeffs (actualRows.getD 5 (0,0,0)) (actualCols.getD 11 (0,0,0))) = true from rfl)
  · exact (show same (input 5 12) (entryCoeffs (actualRows.getD 5 (0,0,0)) (actualCols.getD 12 (0,0,0))) = true from rfl)
  · exact (show same (input 5 13) (entryCoeffs (actualRows.getD 5 (0,0,0)) (actualCols.getD 13 (0,0,0))) = true from rfl)
  · exact (show same (input 5 14) (entryCoeffs (actualRows.getD 5 (0,0,0)) (actualCols.getD 14 (0,0,0))) = true from rfl)
  · exact (show same (input 5 15) (entryCoeffs (actualRows.getD 5 (0,0,0)) (actualCols.getD 15 (0,0,0))) = true from rfl)
  · exact (show same (input 5 16) (entryCoeffs (actualRows.getD 5 (0,0,0)) (actualCols.getD 16 (0,0,0))) = true from rfl)
  · exact (show same (input 5 17) (entryCoeffs (actualRows.getD 5 (0,0,0)) (actualCols.getD 17 (0,0,0))) = true from rfl)
  · exact (show same (input 5 18) (entryCoeffs (actualRows.getD 5 (0,0,0)) (actualCols.getD 18 (0,0,0))) = true from rfl)
  · exact (show same (input 5 19) (entryCoeffs (actualRows.getD 5 (0,0,0)) (actualCols.getD 19 (0,0,0))) = true from rfl)

theorem actual_row_6 (j : Fin n) :
    same (input 6 j) (entryCoeffs (actualRows.getD 6 (0,0,0))
      (actualCols.getD j.val (0,0,0))) = true := by
  fin_cases j
  · exact (show same (input 6 0) (entryCoeffs (actualRows.getD 6 (0,0,0)) (actualCols.getD 0 (0,0,0))) = true from rfl)
  · exact (show same (input 6 1) (entryCoeffs (actualRows.getD 6 (0,0,0)) (actualCols.getD 1 (0,0,0))) = true from rfl)
  · exact (show same (input 6 2) (entryCoeffs (actualRows.getD 6 (0,0,0)) (actualCols.getD 2 (0,0,0))) = true from rfl)
  · exact (show same (input 6 3) (entryCoeffs (actualRows.getD 6 (0,0,0)) (actualCols.getD 3 (0,0,0))) = true from rfl)
  · exact (show same (input 6 4) (entryCoeffs (actualRows.getD 6 (0,0,0)) (actualCols.getD 4 (0,0,0))) = true from rfl)
  · exact (show same (input 6 5) (entryCoeffs (actualRows.getD 6 (0,0,0)) (actualCols.getD 5 (0,0,0))) = true from rfl)
  · exact (show same (input 6 6) (entryCoeffs (actualRows.getD 6 (0,0,0)) (actualCols.getD 6 (0,0,0))) = true from rfl)
  · exact (show same (input 6 7) (entryCoeffs (actualRows.getD 6 (0,0,0)) (actualCols.getD 7 (0,0,0))) = true from rfl)
  · exact (show same (input 6 8) (entryCoeffs (actualRows.getD 6 (0,0,0)) (actualCols.getD 8 (0,0,0))) = true from rfl)
  · exact (show same (input 6 9) (entryCoeffs (actualRows.getD 6 (0,0,0)) (actualCols.getD 9 (0,0,0))) = true from rfl)
  · exact (show same (input 6 10) (entryCoeffs (actualRows.getD 6 (0,0,0)) (actualCols.getD 10 (0,0,0))) = true from rfl)
  · exact (show same (input 6 11) (entryCoeffs (actualRows.getD 6 (0,0,0)) (actualCols.getD 11 (0,0,0))) = true from rfl)
  · exact (show same (input 6 12) (entryCoeffs (actualRows.getD 6 (0,0,0)) (actualCols.getD 12 (0,0,0))) = true from rfl)
  · exact (show same (input 6 13) (entryCoeffs (actualRows.getD 6 (0,0,0)) (actualCols.getD 13 (0,0,0))) = true from rfl)
  · exact (show same (input 6 14) (entryCoeffs (actualRows.getD 6 (0,0,0)) (actualCols.getD 14 (0,0,0))) = true from rfl)
  · exact (show same (input 6 15) (entryCoeffs (actualRows.getD 6 (0,0,0)) (actualCols.getD 15 (0,0,0))) = true from rfl)
  · exact (show same (input 6 16) (entryCoeffs (actualRows.getD 6 (0,0,0)) (actualCols.getD 16 (0,0,0))) = true from rfl)
  · exact (show same (input 6 17) (entryCoeffs (actualRows.getD 6 (0,0,0)) (actualCols.getD 17 (0,0,0))) = true from rfl)
  · exact (show same (input 6 18) (entryCoeffs (actualRows.getD 6 (0,0,0)) (actualCols.getD 18 (0,0,0))) = true from rfl)
  · exact (show same (input 6 19) (entryCoeffs (actualRows.getD 6 (0,0,0)) (actualCols.getD 19 (0,0,0))) = true from rfl)

theorem actual_row_7 (j : Fin n) :
    same (input 7 j) (entryCoeffs (actualRows.getD 7 (0,0,0))
      (actualCols.getD j.val (0,0,0))) = true := by
  fin_cases j
  · exact (show same (input 7 0) (entryCoeffs (actualRows.getD 7 (0,0,0)) (actualCols.getD 0 (0,0,0))) = true from rfl)
  · exact (show same (input 7 1) (entryCoeffs (actualRows.getD 7 (0,0,0)) (actualCols.getD 1 (0,0,0))) = true from rfl)
  · exact (show same (input 7 2) (entryCoeffs (actualRows.getD 7 (0,0,0)) (actualCols.getD 2 (0,0,0))) = true from rfl)
  · exact (show same (input 7 3) (entryCoeffs (actualRows.getD 7 (0,0,0)) (actualCols.getD 3 (0,0,0))) = true from rfl)
  · exact (show same (input 7 4) (entryCoeffs (actualRows.getD 7 (0,0,0)) (actualCols.getD 4 (0,0,0))) = true from rfl)
  · exact (show same (input 7 5) (entryCoeffs (actualRows.getD 7 (0,0,0)) (actualCols.getD 5 (0,0,0))) = true from rfl)
  · exact (show same (input 7 6) (entryCoeffs (actualRows.getD 7 (0,0,0)) (actualCols.getD 6 (0,0,0))) = true from rfl)
  · exact (show same (input 7 7) (entryCoeffs (actualRows.getD 7 (0,0,0)) (actualCols.getD 7 (0,0,0))) = true from rfl)
  · exact (show same (input 7 8) (entryCoeffs (actualRows.getD 7 (0,0,0)) (actualCols.getD 8 (0,0,0))) = true from rfl)
  · exact (show same (input 7 9) (entryCoeffs (actualRows.getD 7 (0,0,0)) (actualCols.getD 9 (0,0,0))) = true from rfl)
  · exact (show same (input 7 10) (entryCoeffs (actualRows.getD 7 (0,0,0)) (actualCols.getD 10 (0,0,0))) = true from rfl)
  · exact (show same (input 7 11) (entryCoeffs (actualRows.getD 7 (0,0,0)) (actualCols.getD 11 (0,0,0))) = true from rfl)
  · exact (show same (input 7 12) (entryCoeffs (actualRows.getD 7 (0,0,0)) (actualCols.getD 12 (0,0,0))) = true from rfl)
  · exact (show same (input 7 13) (entryCoeffs (actualRows.getD 7 (0,0,0)) (actualCols.getD 13 (0,0,0))) = true from rfl)
  · exact (show same (input 7 14) (entryCoeffs (actualRows.getD 7 (0,0,0)) (actualCols.getD 14 (0,0,0))) = true from rfl)
  · exact (show same (input 7 15) (entryCoeffs (actualRows.getD 7 (0,0,0)) (actualCols.getD 15 (0,0,0))) = true from rfl)
  · exact (show same (input 7 16) (entryCoeffs (actualRows.getD 7 (0,0,0)) (actualCols.getD 16 (0,0,0))) = true from rfl)
  · exact (show same (input 7 17) (entryCoeffs (actualRows.getD 7 (0,0,0)) (actualCols.getD 17 (0,0,0))) = true from rfl)
  · exact (show same (input 7 18) (entryCoeffs (actualRows.getD 7 (0,0,0)) (actualCols.getD 18 (0,0,0))) = true from rfl)
  · exact (show same (input 7 19) (entryCoeffs (actualRows.getD 7 (0,0,0)) (actualCols.getD 19 (0,0,0))) = true from rfl)

end PaperI.FiniteSlopes.Block9W11
