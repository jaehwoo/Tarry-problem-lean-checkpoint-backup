import PaperILean.FiniteSlopesBlock9W12Data

namespace PaperI.FiniteSlopes.Block9W12

theorem row_8 (j : Fin n) : entryCheck 8 j = true := by
  fin_cases j
  · exact (show entryCheck 8 0 = true from rfl)
  · exact (show entryCheck 8 1 = true from rfl)
  · exact (show entryCheck 8 2 = true from rfl)
  · exact (show entryCheck 8 3 = true from rfl)
  · exact (show entryCheck 8 4 = true from rfl)
  · exact (show entryCheck 8 5 = true from rfl)
  · exact (show entryCheck 8 6 = true from rfl)
  · exact (show entryCheck 8 7 = true from rfl)
  · exact (show entryCheck 8 8 = true from rfl)
  · exact (show entryCheck 8 9 = true from rfl)
  · exact (show entryCheck 8 10 = true from rfl)
  · exact (show entryCheck 8 11 = true from rfl)
  · exact (show entryCheck 8 12 = true from rfl)
  · exact (show entryCheck 8 13 = true from rfl)
  · exact (show entryCheck 8 14 = true from rfl)
  · exact (show entryCheck 8 15 = true from rfl)

theorem row_9 (j : Fin n) : entryCheck 9 j = true := by
  fin_cases j
  · exact (show entryCheck 9 0 = true from rfl)
  · exact (show entryCheck 9 1 = true from rfl)
  · exact (show entryCheck 9 2 = true from rfl)
  · exact (show entryCheck 9 3 = true from rfl)
  · exact (show entryCheck 9 4 = true from rfl)
  · exact (show entryCheck 9 5 = true from rfl)
  · exact (show entryCheck 9 6 = true from rfl)
  · exact (show entryCheck 9 7 = true from rfl)
  · exact (show entryCheck 9 8 = true from rfl)
  · exact (show entryCheck 9 9 = true from rfl)
  · exact (show entryCheck 9 10 = true from rfl)
  · exact (show entryCheck 9 11 = true from rfl)
  · exact (show entryCheck 9 12 = true from rfl)
  · exact (show entryCheck 9 13 = true from rfl)
  · exact (show entryCheck 9 14 = true from rfl)
  · exact (show entryCheck 9 15 = true from rfl)

end PaperI.FiniteSlopes.Block9W12
