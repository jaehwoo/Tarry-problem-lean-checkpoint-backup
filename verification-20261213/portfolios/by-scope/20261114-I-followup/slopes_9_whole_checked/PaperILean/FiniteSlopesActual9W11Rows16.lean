import PaperILean.FiniteSlopesActual9W11Data

namespace PaperI.FiniteSlopes.Block9W11
open DetCertificate

theorem actual_row_16 (j : Fin n) :
    same (input 16 j) (entryCoeffs (actualRows.getD 16 (0,0,0))
      (actualCols.getD j.val (0,0,0))) = true := by
  fin_cases j
  · exact (show same (input 16 0) (entryCoeffs (actualRows.getD 16 (0,0,0)) (actualCols.getD 0 (0,0,0))) = true from rfl)
  · exact (show same (input 16 1) (entryCoeffs (actualRows.getD 16 (0,0,0)) (actualCols.getD 1 (0,0,0))) = true from rfl)
  · exact (show same (input 16 2) (entryCoeffs (actualRows.getD 16 (0,0,0)) (actualCols.getD 2 (0,0,0))) = true from rfl)
  · exact (show same (input 16 3) (entryCoeffs (actualRows.getD 16 (0,0,0)) (actualCols.getD 3 (0,0,0))) = true from rfl)
  · exact (show same (input 16 4) (entryCoeffs (actualRows.getD 16 (0,0,0)) (actualCols.getD 4 (0,0,0))) = true from rfl)
  · exact (show same (input 16 5) (entryCoeffs (actualRows.getD 16 (0,0,0)) (actualCols.getD 5 (0,0,0))) = true from rfl)
  · exact (show same (input 16 6) (entryCoeffs (actualRows.getD 16 (0,0,0)) (actualCols.getD 6 (0,0,0))) = true from rfl)
  · exact (show same (input 16 7) (entryCoeffs (actualRows.getD 16 (0,0,0)) (actualCols.getD 7 (0,0,0))) = true from rfl)
  · exact (show same (input 16 8) (entryCoeffs (actualRows.getD 16 (0,0,0)) (actualCols.getD 8 (0,0,0))) = true from rfl)
  · exact (show same (input 16 9) (entryCoeffs (actualRows.getD 16 (0,0,0)) (actualCols.getD 9 (0,0,0))) = true from rfl)
  · exact (show same (input 16 10) (entryCoeffs (actualRows.getD 16 (0,0,0)) (actualCols.getD 10 (0,0,0))) = true from rfl)
  · exact (show same (input 16 11) (entryCoeffs (actualRows.getD 16 (0,0,0)) (actualCols.getD 11 (0,0,0))) = true from rfl)
  · exact (show same (input 16 12) (entryCoeffs (actualRows.getD 16 (0,0,0)) (actualCols.getD 12 (0,0,0))) = true from rfl)
  · exact (show same (input 16 13) (entryCoeffs (actualRows.getD 16 (0,0,0)) (actualCols.getD 13 (0,0,0))) = true from rfl)
  · exact (show same (input 16 14) (entryCoeffs (actualRows.getD 16 (0,0,0)) (actualCols.getD 14 (0,0,0))) = true from rfl)
  · exact (show same (input 16 15) (entryCoeffs (actualRows.getD 16 (0,0,0)) (actualCols.getD 15 (0,0,0))) = true from rfl)
  · exact (show same (input 16 16) (entryCoeffs (actualRows.getD 16 (0,0,0)) (actualCols.getD 16 (0,0,0))) = true from rfl)
  · exact (show same (input 16 17) (entryCoeffs (actualRows.getD 16 (0,0,0)) (actualCols.getD 17 (0,0,0))) = true from rfl)
  · exact (show same (input 16 18) (entryCoeffs (actualRows.getD 16 (0,0,0)) (actualCols.getD 18 (0,0,0))) = true from rfl)
  · exact (show same (input 16 19) (entryCoeffs (actualRows.getD 16 (0,0,0)) (actualCols.getD 19 (0,0,0))) = true from rfl)

theorem actual_row_17 (j : Fin n) :
    same (input 17 j) (entryCoeffs (actualRows.getD 17 (0,0,0))
      (actualCols.getD j.val (0,0,0))) = true := by
  fin_cases j
  · exact (show same (input 17 0) (entryCoeffs (actualRows.getD 17 (0,0,0)) (actualCols.getD 0 (0,0,0))) = true from rfl)
  · exact (show same (input 17 1) (entryCoeffs (actualRows.getD 17 (0,0,0)) (actualCols.getD 1 (0,0,0))) = true from rfl)
  · exact (show same (input 17 2) (entryCoeffs (actualRows.getD 17 (0,0,0)) (actualCols.getD 2 (0,0,0))) = true from rfl)
  · exact (show same (input 17 3) (entryCoeffs (actualRows.getD 17 (0,0,0)) (actualCols.getD 3 (0,0,0))) = true from rfl)
  · exact (show same (input 17 4) (entryCoeffs (actualRows.getD 17 (0,0,0)) (actualCols.getD 4 (0,0,0))) = true from rfl)
  · exact (show same (input 17 5) (entryCoeffs (actualRows.getD 17 (0,0,0)) (actualCols.getD 5 (0,0,0))) = true from rfl)
  · exact (show same (input 17 6) (entryCoeffs (actualRows.getD 17 (0,0,0)) (actualCols.getD 6 (0,0,0))) = true from rfl)
  · exact (show same (input 17 7) (entryCoeffs (actualRows.getD 17 (0,0,0)) (actualCols.getD 7 (0,0,0))) = true from rfl)
  · exact (show same (input 17 8) (entryCoeffs (actualRows.getD 17 (0,0,0)) (actualCols.getD 8 (0,0,0))) = true from rfl)
  · exact (show same (input 17 9) (entryCoeffs (actualRows.getD 17 (0,0,0)) (actualCols.getD 9 (0,0,0))) = true from rfl)
  · exact (show same (input 17 10) (entryCoeffs (actualRows.getD 17 (0,0,0)) (actualCols.getD 10 (0,0,0))) = true from rfl)
  · exact (show same (input 17 11) (entryCoeffs (actualRows.getD 17 (0,0,0)) (actualCols.getD 11 (0,0,0))) = true from rfl)
  · exact (show same (input 17 12) (entryCoeffs (actualRows.getD 17 (0,0,0)) (actualCols.getD 12 (0,0,0))) = true from rfl)
  · exact (show same (input 17 13) (entryCoeffs (actualRows.getD 17 (0,0,0)) (actualCols.getD 13 (0,0,0))) = true from rfl)
  · exact (show same (input 17 14) (entryCoeffs (actualRows.getD 17 (0,0,0)) (actualCols.getD 14 (0,0,0))) = true from rfl)
  · exact (show same (input 17 15) (entryCoeffs (actualRows.getD 17 (0,0,0)) (actualCols.getD 15 (0,0,0))) = true from rfl)
  · exact (show same (input 17 16) (entryCoeffs (actualRows.getD 17 (0,0,0)) (actualCols.getD 16 (0,0,0))) = true from rfl)
  · exact (show same (input 17 17) (entryCoeffs (actualRows.getD 17 (0,0,0)) (actualCols.getD 17 (0,0,0))) = true from rfl)
  · exact (show same (input 17 18) (entryCoeffs (actualRows.getD 17 (0,0,0)) (actualCols.getD 18 (0,0,0))) = true from rfl)
  · exact (show same (input 17 19) (entryCoeffs (actualRows.getD 17 (0,0,0)) (actualCols.getD 19 (0,0,0))) = true from rfl)

theorem actual_row_18 (j : Fin n) :
    same (input 18 j) (entryCoeffs (actualRows.getD 18 (0,0,0))
      (actualCols.getD j.val (0,0,0))) = true := by
  fin_cases j
  · exact (show same (input 18 0) (entryCoeffs (actualRows.getD 18 (0,0,0)) (actualCols.getD 0 (0,0,0))) = true from rfl)
  · exact (show same (input 18 1) (entryCoeffs (actualRows.getD 18 (0,0,0)) (actualCols.getD 1 (0,0,0))) = true from rfl)
  · exact (show same (input 18 2) (entryCoeffs (actualRows.getD 18 (0,0,0)) (actualCols.getD 2 (0,0,0))) = true from rfl)
  · exact (show same (input 18 3) (entryCoeffs (actualRows.getD 18 (0,0,0)) (actualCols.getD 3 (0,0,0))) = true from rfl)
  · exact (show same (input 18 4) (entryCoeffs (actualRows.getD 18 (0,0,0)) (actualCols.getD 4 (0,0,0))) = true from rfl)
  · exact (show same (input 18 5) (entryCoeffs (actualRows.getD 18 (0,0,0)) (actualCols.getD 5 (0,0,0))) = true from rfl)
  · exact (show same (input 18 6) (entryCoeffs (actualRows.getD 18 (0,0,0)) (actualCols.getD 6 (0,0,0))) = true from rfl)
  · exact (show same (input 18 7) (entryCoeffs (actualRows.getD 18 (0,0,0)) (actualCols.getD 7 (0,0,0))) = true from rfl)
  · exact (show same (input 18 8) (entryCoeffs (actualRows.getD 18 (0,0,0)) (actualCols.getD 8 (0,0,0))) = true from rfl)
  · exact (show same (input 18 9) (entryCoeffs (actualRows.getD 18 (0,0,0)) (actualCols.getD 9 (0,0,0))) = true from rfl)
  · exact (show same (input 18 10) (entryCoeffs (actualRows.getD 18 (0,0,0)) (actualCols.getD 10 (0,0,0))) = true from rfl)
  · exact (show same (input 18 11) (entryCoeffs (actualRows.getD 18 (0,0,0)) (actualCols.getD 11 (0,0,0))) = true from rfl)
  · exact (show same (input 18 12) (entryCoeffs (actualRows.getD 18 (0,0,0)) (actualCols.getD 12 (0,0,0))) = true from rfl)
  · exact (show same (input 18 13) (entryCoeffs (actualRows.getD 18 (0,0,0)) (actualCols.getD 13 (0,0,0))) = true from rfl)
  · exact (show same (input 18 14) (entryCoeffs (actualRows.getD 18 (0,0,0)) (actualCols.getD 14 (0,0,0))) = true from rfl)
  · exact (show same (input 18 15) (entryCoeffs (actualRows.getD 18 (0,0,0)) (actualCols.getD 15 (0,0,0))) = true from rfl)
  · exact (show same (input 18 16) (entryCoeffs (actualRows.getD 18 (0,0,0)) (actualCols.getD 16 (0,0,0))) = true from rfl)
  · exact (show same (input 18 17) (entryCoeffs (actualRows.getD 18 (0,0,0)) (actualCols.getD 17 (0,0,0))) = true from rfl)
  · exact (show same (input 18 18) (entryCoeffs (actualRows.getD 18 (0,0,0)) (actualCols.getD 18 (0,0,0))) = true from rfl)
  · exact (show same (input 18 19) (entryCoeffs (actualRows.getD 18 (0,0,0)) (actualCols.getD 19 (0,0,0))) = true from rfl)

theorem actual_row_19 (j : Fin n) :
    same (input 19 j) (entryCoeffs (actualRows.getD 19 (0,0,0))
      (actualCols.getD j.val (0,0,0))) = true := by
  fin_cases j
  · exact (show same (input 19 0) (entryCoeffs (actualRows.getD 19 (0,0,0)) (actualCols.getD 0 (0,0,0))) = true from rfl)
  · exact (show same (input 19 1) (entryCoeffs (actualRows.getD 19 (0,0,0)) (actualCols.getD 1 (0,0,0))) = true from rfl)
  · exact (show same (input 19 2) (entryCoeffs (actualRows.getD 19 (0,0,0)) (actualCols.getD 2 (0,0,0))) = true from rfl)
  · exact (show same (input 19 3) (entryCoeffs (actualRows.getD 19 (0,0,0)) (actualCols.getD 3 (0,0,0))) = true from rfl)
  · exact (show same (input 19 4) (entryCoeffs (actualRows.getD 19 (0,0,0)) (actualCols.getD 4 (0,0,0))) = true from rfl)
  · exact (show same (input 19 5) (entryCoeffs (actualRows.getD 19 (0,0,0)) (actualCols.getD 5 (0,0,0))) = true from rfl)
  · exact (show same (input 19 6) (entryCoeffs (actualRows.getD 19 (0,0,0)) (actualCols.getD 6 (0,0,0))) = true from rfl)
  · exact (show same (input 19 7) (entryCoeffs (actualRows.getD 19 (0,0,0)) (actualCols.getD 7 (0,0,0))) = true from rfl)
  · exact (show same (input 19 8) (entryCoeffs (actualRows.getD 19 (0,0,0)) (actualCols.getD 8 (0,0,0))) = true from rfl)
  · exact (show same (input 19 9) (entryCoeffs (actualRows.getD 19 (0,0,0)) (actualCols.getD 9 (0,0,0))) = true from rfl)
  · exact (show same (input 19 10) (entryCoeffs (actualRows.getD 19 (0,0,0)) (actualCols.getD 10 (0,0,0))) = true from rfl)
  · exact (show same (input 19 11) (entryCoeffs (actualRows.getD 19 (0,0,0)) (actualCols.getD 11 (0,0,0))) = true from rfl)
  · exact (show same (input 19 12) (entryCoeffs (actualRows.getD 19 (0,0,0)) (actualCols.getD 12 (0,0,0))) = true from rfl)
  · exact (show same (input 19 13) (entryCoeffs (actualRows.getD 19 (0,0,0)) (actualCols.getD 13 (0,0,0))) = true from rfl)
  · exact (show same (input 19 14) (entryCoeffs (actualRows.getD 19 (0,0,0)) (actualCols.getD 14 (0,0,0))) = true from rfl)
  · exact (show same (input 19 15) (entryCoeffs (actualRows.getD 19 (0,0,0)) (actualCols.getD 15 (0,0,0))) = true from rfl)
  · exact (show same (input 19 16) (entryCoeffs (actualRows.getD 19 (0,0,0)) (actualCols.getD 16 (0,0,0))) = true from rfl)
  · exact (show same (input 19 17) (entryCoeffs (actualRows.getD 19 (0,0,0)) (actualCols.getD 17 (0,0,0))) = true from rfl)
  · exact (show same (input 19 18) (entryCoeffs (actualRows.getD 19 (0,0,0)) (actualCols.getD 18 (0,0,0))) = true from rfl)
  · exact (show same (input 19 19) (entryCoeffs (actualRows.getD 19 (0,0,0)) (actualCols.getD 19 (0,0,0))) = true from rfl)

end PaperI.FiniteSlopes.Block9W11
