import PaperILean.FiniteSlopesActual9W17Data

namespace PaperI.FiniteSlopes.Block9W17
open DetCertificate

theorem actual_row_0 (j : Fin n) :
    same (input 0 j) (entryCoeffs (actualRows.getD 0 (0,0,0))
      (actualCols.getD j.val (0,0,0))) = true := by
  fin_cases j
  · exact (show same (input 0 0) (entryCoeffs (actualRows.getD 0 (0,0,0)) (actualCols.getD 0 (0,0,0))) = true from rfl)
  · exact (show same (input 0 1) (entryCoeffs (actualRows.getD 0 (0,0,0)) (actualCols.getD 1 (0,0,0))) = true from rfl)

theorem actual_row_1 (j : Fin n) :
    same (input 1 j) (entryCoeffs (actualRows.getD 1 (0,0,0))
      (actualCols.getD j.val (0,0,0))) = true := by
  fin_cases j
  · exact (show same (input 1 0) (entryCoeffs (actualRows.getD 1 (0,0,0)) (actualCols.getD 0 (0,0,0))) = true from rfl)
  · exact (show same (input 1 1) (entryCoeffs (actualRows.getD 1 (0,0,0)) (actualCols.getD 1 (0,0,0))) = true from rfl)

end PaperI.FiniteSlopes.Block9W17
