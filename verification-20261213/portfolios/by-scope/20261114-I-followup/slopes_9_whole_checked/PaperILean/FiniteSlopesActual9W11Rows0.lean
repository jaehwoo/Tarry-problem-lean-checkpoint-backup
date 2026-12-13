import PaperILean.FiniteSlopesActual9W11Data

namespace PaperI.FiniteSlopes.Block9W11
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
  · exact (show same (input 0 16) (entryCoeffs (actualRows.getD 0 (0,0,0)) (actualCols.getD 16 (0,0,0))) = true from rfl)
  · exact (show same (input 0 17) (entryCoeffs (actualRows.getD 0 (0,0,0)) (actualCols.getD 17 (0,0,0))) = true from rfl)
  · exact (show same (input 0 18) (entryCoeffs (actualRows.getD 0 (0,0,0)) (actualCols.getD 18 (0,0,0))) = true from rfl)
  · exact (show same (input 0 19) (entryCoeffs (actualRows.getD 0 (0,0,0)) (actualCols.getD 19 (0,0,0))) = true from rfl)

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
  · exact (show same (input 1 16) (entryCoeffs (actualRows.getD 1 (0,0,0)) (actualCols.getD 16 (0,0,0))) = true from rfl)
  · exact (show same (input 1 17) (entryCoeffs (actualRows.getD 1 (0,0,0)) (actualCols.getD 17 (0,0,0))) = true from rfl)
  · exact (show same (input 1 18) (entryCoeffs (actualRows.getD 1 (0,0,0)) (actualCols.getD 18 (0,0,0))) = true from rfl)
  · exact (show same (input 1 19) (entryCoeffs (actualRows.getD 1 (0,0,0)) (actualCols.getD 19 (0,0,0))) = true from rfl)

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
  · exact (show same (input 2 6) (entryCoeffs (actualRows.getD 2 (0,0,0)) (actualCols.getD 6 (0,0,0))) = true from rfl)
  · exact (show same (input 2 7) (entryCoeffs (actualRows.getD 2 (0,0,0)) (actualCols.getD 7 (0,0,0))) = true from rfl)
  · exact (show same (input 2 8) (entryCoeffs (actualRows.getD 2 (0,0,0)) (actualCols.getD 8 (0,0,0))) = true from rfl)
  · exact (show same (input 2 9) (entryCoeffs (actualRows.getD 2 (0,0,0)) (actualCols.getD 9 (0,0,0))) = true from rfl)
  · exact (show same (input 2 10) (entryCoeffs (actualRows.getD 2 (0,0,0)) (actualCols.getD 10 (0,0,0))) = true from rfl)
  · exact (show same (input 2 11) (entryCoeffs (actualRows.getD 2 (0,0,0)) (actualCols.getD 11 (0,0,0))) = true from rfl)
  · exact (show same (input 2 12) (entryCoeffs (actualRows.getD 2 (0,0,0)) (actualCols.getD 12 (0,0,0))) = true from rfl)
  · exact (show same (input 2 13) (entryCoeffs (actualRows.getD 2 (0,0,0)) (actualCols.getD 13 (0,0,0))) = true from rfl)
  · exact (show same (input 2 14) (entryCoeffs (actualRows.getD 2 (0,0,0)) (actualCols.getD 14 (0,0,0))) = true from rfl)
  · exact (show same (input 2 15) (entryCoeffs (actualRows.getD 2 (0,0,0)) (actualCols.getD 15 (0,0,0))) = true from rfl)
  · exact (show same (input 2 16) (entryCoeffs (actualRows.getD 2 (0,0,0)) (actualCols.getD 16 (0,0,0))) = true from rfl)
  · exact (show same (input 2 17) (entryCoeffs (actualRows.getD 2 (0,0,0)) (actualCols.getD 17 (0,0,0))) = true from rfl)
  · exact (show same (input 2 18) (entryCoeffs (actualRows.getD 2 (0,0,0)) (actualCols.getD 18 (0,0,0))) = true from rfl)
  · exact (show same (input 2 19) (entryCoeffs (actualRows.getD 2 (0,0,0)) (actualCols.getD 19 (0,0,0))) = true from rfl)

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
  · exact (show same (input 3 6) (entryCoeffs (actualRows.getD 3 (0,0,0)) (actualCols.getD 6 (0,0,0))) = true from rfl)
  · exact (show same (input 3 7) (entryCoeffs (actualRows.getD 3 (0,0,0)) (actualCols.getD 7 (0,0,0))) = true from rfl)
  · exact (show same (input 3 8) (entryCoeffs (actualRows.getD 3 (0,0,0)) (actualCols.getD 8 (0,0,0))) = true from rfl)
  · exact (show same (input 3 9) (entryCoeffs (actualRows.getD 3 (0,0,0)) (actualCols.getD 9 (0,0,0))) = true from rfl)
  · exact (show same (input 3 10) (entryCoeffs (actualRows.getD 3 (0,0,0)) (actualCols.getD 10 (0,0,0))) = true from rfl)
  · exact (show same (input 3 11) (entryCoeffs (actualRows.getD 3 (0,0,0)) (actualCols.getD 11 (0,0,0))) = true from rfl)
  · exact (show same (input 3 12) (entryCoeffs (actualRows.getD 3 (0,0,0)) (actualCols.getD 12 (0,0,0))) = true from rfl)
  · exact (show same (input 3 13) (entryCoeffs (actualRows.getD 3 (0,0,0)) (actualCols.getD 13 (0,0,0))) = true from rfl)
  · exact (show same (input 3 14) (entryCoeffs (actualRows.getD 3 (0,0,0)) (actualCols.getD 14 (0,0,0))) = true from rfl)
  · exact (show same (input 3 15) (entryCoeffs (actualRows.getD 3 (0,0,0)) (actualCols.getD 15 (0,0,0))) = true from rfl)
  · exact (show same (input 3 16) (entryCoeffs (actualRows.getD 3 (0,0,0)) (actualCols.getD 16 (0,0,0))) = true from rfl)
  · exact (show same (input 3 17) (entryCoeffs (actualRows.getD 3 (0,0,0)) (actualCols.getD 17 (0,0,0))) = true from rfl)
  · exact (show same (input 3 18) (entryCoeffs (actualRows.getD 3 (0,0,0)) (actualCols.getD 18 (0,0,0))) = true from rfl)
  · exact (show same (input 3 19) (entryCoeffs (actualRows.getD 3 (0,0,0)) (actualCols.getD 19 (0,0,0))) = true from rfl)

end PaperI.FiniteSlopes.Block9W11
