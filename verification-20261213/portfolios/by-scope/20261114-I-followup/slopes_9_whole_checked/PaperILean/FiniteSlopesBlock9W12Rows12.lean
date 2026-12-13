import PaperILean.FiniteSlopesBlock9W12Data

namespace PaperI.FiniteSlopes.Block9W12

theorem row_12 (j : Fin n) : entryCheck 12 j = true := by
  fin_cases j
  · exact (show entryCheck 12 0 = true from rfl)
  · exact (show entryCheck 12 1 = true from rfl)
  · exact (show entryCheck 12 2 = true from rfl)
  · exact (show entryCheck 12 3 = true from rfl)
  · exact (show entryCheck 12 4 = true from rfl)
  · exact (show entryCheck 12 5 = true from rfl)
  · exact (show entryCheck 12 6 = true from rfl)
  · exact (show entryCheck 12 7 = true from rfl)
  · exact (show entryCheck 12 8 = true from rfl)
  · exact (show entryCheck 12 9 = true from rfl)
  · exact (show entryCheck 12 10 = true from rfl)
  · exact (show entryCheck 12 11 = true from rfl)
  · exact (show entryCheck 12 12 = true from rfl)
  · exact (show entryCheck 12 13 = true from rfl)
  · exact (show entryCheck 12 14 = true from rfl)
  · exact (show entryCheck 12 15 = true from rfl)

theorem row_13 (j : Fin n) : entryCheck 13 j = true := by
  fin_cases j
  · exact (show entryCheck 13 0 = true from rfl)
  · exact (show entryCheck 13 1 = true from rfl)
  · exact (show entryCheck 13 2 = true from rfl)
  · exact (show entryCheck 13 3 = true from rfl)
  · exact (show entryCheck 13 4 = true from rfl)
  · exact (show entryCheck 13 5 = true from rfl)
  · exact (show entryCheck 13 6 = true from rfl)
  · exact (show entryCheck 13 7 = true from rfl)
  · exact (show entryCheck 13 8 = true from rfl)
  · exact (show entryCheck 13 9 = true from rfl)
  · exact (show entryCheck 13 10 = true from rfl)
  · exact (show entryCheck 13 11 = true from rfl)
  · exact (show entryCheck 13 12 = true from rfl)
  · exact (show entryCheck 13 13 = true from rfl)
  · exact (show entryCheck 13 14 = true from rfl)
  · exact (show entryCheck 13 15 = true from rfl)

end PaperI.FiniteSlopes.Block9W12
