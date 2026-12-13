import PaperILean.FiniteSlopesBlock9W12Data

namespace PaperI.FiniteSlopes.Block9W12

theorem row_10 (j : Fin n) : entryCheck 10 j = true := by
  fin_cases j
  · exact (show entryCheck 10 0 = true from rfl)
  · exact (show entryCheck 10 1 = true from rfl)
  · exact (show entryCheck 10 2 = true from rfl)
  · exact (show entryCheck 10 3 = true from rfl)
  · exact (show entryCheck 10 4 = true from rfl)
  · exact (show entryCheck 10 5 = true from rfl)
  · exact (show entryCheck 10 6 = true from rfl)
  · exact (show entryCheck 10 7 = true from rfl)
  · exact (show entryCheck 10 8 = true from rfl)
  · exact (show entryCheck 10 9 = true from rfl)
  · exact (show entryCheck 10 10 = true from rfl)
  · exact (show entryCheck 10 11 = true from rfl)
  · exact (show entryCheck 10 12 = true from rfl)
  · exact (show entryCheck 10 13 = true from rfl)
  · exact (show entryCheck 10 14 = true from rfl)
  · exact (show entryCheck 10 15 = true from rfl)

theorem row_11 (j : Fin n) : entryCheck 11 j = true := by
  fin_cases j
  · exact (show entryCheck 11 0 = true from rfl)
  · exact (show entryCheck 11 1 = true from rfl)
  · exact (show entryCheck 11 2 = true from rfl)
  · exact (show entryCheck 11 3 = true from rfl)
  · exact (show entryCheck 11 4 = true from rfl)
  · exact (show entryCheck 11 5 = true from rfl)
  · exact (show entryCheck 11 6 = true from rfl)
  · exact (show entryCheck 11 7 = true from rfl)
  · exact (show entryCheck 11 8 = true from rfl)
  · exact (show entryCheck 11 9 = true from rfl)
  · exact (show entryCheck 11 10 = true from rfl)
  · exact (show entryCheck 11 11 = true from rfl)
  · exact (show entryCheck 11 12 = true from rfl)
  · exact (show entryCheck 11 13 = true from rfl)
  · exact (show entryCheck 11 14 = true from rfl)
  · exact (show entryCheck 11 15 = true from rfl)

end PaperI.FiniteSlopes.Block9W12
