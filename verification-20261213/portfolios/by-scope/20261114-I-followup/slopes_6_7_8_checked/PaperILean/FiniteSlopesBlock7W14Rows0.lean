import PaperILean.FiniteSlopesBlock7W14Data

namespace PaperI.FiniteSlopes.Block7W14

theorem row_0 (j : Fin n) : entryCheck 0 j = true := by
  fin_cases j
  · exact (show entryCheck 0 0 = true from rfl)

end PaperI.FiniteSlopes.Block7W14
