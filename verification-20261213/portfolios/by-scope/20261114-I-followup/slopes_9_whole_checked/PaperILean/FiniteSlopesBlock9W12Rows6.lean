import PaperILean.FiniteSlopesBlock9W12Data

namespace PaperI.FiniteSlopes.Block9W12

theorem row_6 (j : Fin n) : entryCheck 6 j = true := by
  fin_cases j
  · exact (show entryCheck 6 0 = true from rfl)
  · exact (show entryCheck 6 1 = true from rfl)
  · exact (show entryCheck 6 2 = true from rfl)
  · exact (show entryCheck 6 3 = true from rfl)
  · exact (show entryCheck 6 4 = true from rfl)
  · exact (show entryCheck 6 5 = true from rfl)
  · exact (show entryCheck 6 6 = true from rfl)
  · exact (show entryCheck 6 7 = true from rfl)
  · exact (show entryCheck 6 8 = true from rfl)
  · exact (show entryCheck 6 9 = true from rfl)
  · exact (show entryCheck 6 10 = true from rfl)
  · exact (show entryCheck 6 11 = true from rfl)
  · exact (show entryCheck 6 12 = true from rfl)
  · exact (show entryCheck 6 13 = true from rfl)
  · exact (show entryCheck 6 14 = true from rfl)
  · exact (show entryCheck 6 15 = true from rfl)

theorem row_7 (j : Fin n) : entryCheck 7 j = true := by
  fin_cases j
  · exact (show entryCheck 7 0 = true from rfl)
  · exact (show entryCheck 7 1 = true from rfl)
  · exact (show entryCheck 7 2 = true from rfl)
  · exact (show entryCheck 7 3 = true from rfl)
  · exact (show entryCheck 7 4 = true from rfl)
  · exact (show entryCheck 7 5 = true from rfl)
  · exact (show entryCheck 7 6 = true from rfl)
  · exact (show entryCheck 7 7 = true from rfl)
  · exact (show entryCheck 7 8 = true from rfl)
  · exact (show entryCheck 7 9 = true from rfl)
  · exact (show entryCheck 7 10 = true from rfl)
  · exact (show entryCheck 7 11 = true from rfl)
  · exact (show entryCheck 7 12 = true from rfl)
  · exact (show entryCheck 7 13 = true from rfl)
  · exact (show entryCheck 7 14 = true from rfl)
  · exact (show entryCheck 7 15 = true from rfl)

end PaperI.FiniteSlopes.Block9W12
