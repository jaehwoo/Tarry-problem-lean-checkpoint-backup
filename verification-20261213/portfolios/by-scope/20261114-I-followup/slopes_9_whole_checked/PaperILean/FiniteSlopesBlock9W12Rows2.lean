import PaperILean.FiniteSlopesBlock9W12Data

namespace PaperI.FiniteSlopes.Block9W12

theorem row_2 (j : Fin n) : entryCheck 2 j = true := by
  fin_cases j
  · exact (show entryCheck 2 0 = true from rfl)
  · exact (show entryCheck 2 1 = true from rfl)
  · exact (show entryCheck 2 2 = true from rfl)
  · exact (show entryCheck 2 3 = true from rfl)
  · exact (show entryCheck 2 4 = true from rfl)
  · exact (show entryCheck 2 5 = true from rfl)
  · exact (show entryCheck 2 6 = true from rfl)
  · exact (show entryCheck 2 7 = true from rfl)
  · exact (show entryCheck 2 8 = true from rfl)
  · exact (show entryCheck 2 9 = true from rfl)
  · exact (show entryCheck 2 10 = true from rfl)
  · exact (show entryCheck 2 11 = true from rfl)
  · exact (show entryCheck 2 12 = true from rfl)
  · exact (show entryCheck 2 13 = true from rfl)
  · exact (show entryCheck 2 14 = true from rfl)
  · exact (show entryCheck 2 15 = true from rfl)

theorem row_3 (j : Fin n) : entryCheck 3 j = true := by
  fin_cases j
  · exact (show entryCheck 3 0 = true from rfl)
  · exact (show entryCheck 3 1 = true from rfl)
  · exact (show entryCheck 3 2 = true from rfl)
  · exact (show entryCheck 3 3 = true from rfl)
  · exact (show entryCheck 3 4 = true from rfl)
  · exact (show entryCheck 3 5 = true from rfl)
  · exact (show entryCheck 3 6 = true from rfl)
  · exact (show entryCheck 3 7 = true from rfl)
  · exact (show entryCheck 3 8 = true from rfl)
  · exact (show entryCheck 3 9 = true from rfl)
  · exact (show entryCheck 3 10 = true from rfl)
  · exact (show entryCheck 3 11 = true from rfl)
  · exact (show entryCheck 3 12 = true from rfl)
  · exact (show entryCheck 3 13 = true from rfl)
  · exact (show entryCheck 3 14 = true from rfl)
  · exact (show entryCheck 3 15 = true from rfl)

end PaperI.FiniteSlopes.Block9W12
