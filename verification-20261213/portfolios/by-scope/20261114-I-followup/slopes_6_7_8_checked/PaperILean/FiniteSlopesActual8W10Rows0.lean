import PaperILean.FiniteSlopesActual8W10Data

namespace PaperI.FiniteSlopes.Block8W10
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

end PaperI.FiniteSlopes.Block8W10
