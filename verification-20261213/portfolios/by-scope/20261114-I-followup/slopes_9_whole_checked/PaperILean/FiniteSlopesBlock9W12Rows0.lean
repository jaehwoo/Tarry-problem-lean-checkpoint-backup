import PaperILean.FiniteSlopesBlock9W12Data

namespace PaperI.FiniteSlopes.Block9W12

theorem row_0 (j : Fin n) : entryCheck 0 j = true := by
  fin_cases j
  · exact (show entryCheck 0 0 = true from rfl)
  · exact (show entryCheck 0 1 = true from rfl)
  · exact (show entryCheck 0 2 = true from rfl)
  · exact (show entryCheck 0 3 = true from rfl)
  · exact (show entryCheck 0 4 = true from rfl)
  · exact (show entryCheck 0 5 = true from rfl)
  · exact (show entryCheck 0 6 = true from rfl)
  · exact (show entryCheck 0 7 = true from rfl)
  · exact (show entryCheck 0 8 = true from rfl)
  · exact (show entryCheck 0 9 = true from rfl)
  · exact (show entryCheck 0 10 = true from rfl)
  · exact (show entryCheck 0 11 = true from rfl)
  · exact (show entryCheck 0 12 = true from rfl)
  · exact (show entryCheck 0 13 = true from rfl)
  · exact (show entryCheck 0 14 = true from rfl)
  · exact (show entryCheck 0 15 = true from rfl)

theorem row_1 (j : Fin n) : entryCheck 1 j = true := by
  fin_cases j
  · exact (show entryCheck 1 0 = true from rfl)
  · exact (show entryCheck 1 1 = true from rfl)
  · exact (show entryCheck 1 2 = true from rfl)
  · exact (show entryCheck 1 3 = true from rfl)
  · exact (show entryCheck 1 4 = true from rfl)
  · exact (show entryCheck 1 5 = true from rfl)
  · exact (show entryCheck 1 6 = true from rfl)
  · exact (show entryCheck 1 7 = true from rfl)
  · exact (show entryCheck 1 8 = true from rfl)
  · exact (show entryCheck 1 9 = true from rfl)
  · exact (show entryCheck 1 10 = true from rfl)
  · exact (show entryCheck 1 11 = true from rfl)
  · exact (show entryCheck 1 12 = true from rfl)
  · exact (show entryCheck 1 13 = true from rfl)
  · exact (show entryCheck 1 14 = true from rfl)
  · exact (show entryCheck 1 15 = true from rfl)

end PaperI.FiniteSlopes.Block9W12
