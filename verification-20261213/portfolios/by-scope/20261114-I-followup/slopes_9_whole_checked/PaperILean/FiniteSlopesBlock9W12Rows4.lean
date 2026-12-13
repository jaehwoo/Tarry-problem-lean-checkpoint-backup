import PaperILean.FiniteSlopesBlock9W12Data

namespace PaperI.FiniteSlopes.Block9W12

theorem row_4 (j : Fin n) : entryCheck 4 j = true := by
  fin_cases j
  · exact (show entryCheck 4 0 = true from rfl)
  · exact (show entryCheck 4 1 = true from rfl)
  · exact (show entryCheck 4 2 = true from rfl)
  · exact (show entryCheck 4 3 = true from rfl)
  · exact (show entryCheck 4 4 = true from rfl)
  · exact (show entryCheck 4 5 = true from rfl)
  · exact (show entryCheck 4 6 = true from rfl)
  · exact (show entryCheck 4 7 = true from rfl)
  · exact (show entryCheck 4 8 = true from rfl)
  · exact (show entryCheck 4 9 = true from rfl)
  · exact (show entryCheck 4 10 = true from rfl)
  · exact (show entryCheck 4 11 = true from rfl)
  · exact (show entryCheck 4 12 = true from rfl)
  · exact (show entryCheck 4 13 = true from rfl)
  · exact (show entryCheck 4 14 = true from rfl)
  · exact (show entryCheck 4 15 = true from rfl)

theorem row_5 (j : Fin n) : entryCheck 5 j = true := by
  fin_cases j
  · exact (show entryCheck 5 0 = true from rfl)
  · exact (show entryCheck 5 1 = true from rfl)
  · exact (show entryCheck 5 2 = true from rfl)
  · exact (show entryCheck 5 3 = true from rfl)
  · exact (show entryCheck 5 4 = true from rfl)
  · exact (show entryCheck 5 5 = true from rfl)
  · exact (show entryCheck 5 6 = true from rfl)
  · exact (show entryCheck 5 7 = true from rfl)
  · exact (show entryCheck 5 8 = true from rfl)
  · exact (show entryCheck 5 9 = true from rfl)
  · exact (show entryCheck 5 10 = true from rfl)
  · exact (show entryCheck 5 11 = true from rfl)
  · exact (show entryCheck 5 12 = true from rfl)
  · exact (show entryCheck 5 13 = true from rfl)
  · exact (show entryCheck 5 14 = true from rfl)
  · exact (show entryCheck 5 15 = true from rfl)

end PaperI.FiniteSlopes.Block9W12
