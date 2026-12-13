import PaperILean.FiniteSlopesBlock7W13Data

namespace PaperI.FiniteSlopes.Block7W13

theorem row_0 (j : Fin n) : entryCheck 0 j = true := by
  fin_cases j
  · exact (show entryCheck 0 0 = true from rfl)
  · exact (show entryCheck 0 1 = true from rfl)

theorem row_1 (j : Fin n) : entryCheck 1 j = true := by
  fin_cases j
  · exact (show entryCheck 1 0 = true from rfl)
  · exact (show entryCheck 1 1 = true from rfl)

end PaperI.FiniteSlopes.Block7W13
