import PaperILean.FiniteSlopesBlock9W18Data

namespace PaperI.FiniteSlopes.Block9W18

theorem row_0 (j : Fin n) : entryCheck 0 j = true := by
  fin_cases j
  · exact (show entryCheck 0 0 = true from rfl)

end PaperI.FiniteSlopes.Block9W18
