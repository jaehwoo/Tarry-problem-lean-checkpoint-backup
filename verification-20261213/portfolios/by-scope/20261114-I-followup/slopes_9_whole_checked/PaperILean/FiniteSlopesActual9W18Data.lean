import PaperILean.FiniteSlopesActualData
import PaperILean.FiniteSlopesBlock9W18Data

namespace PaperI.FiniteSlopes.Block9W18

noncomputable def actualRows : List Index := [(0,9,9)]
noncomputable def actualCols : List Index := [(9,0,0)]
theorem actualRows_eq : blockRows 9 18 = actualRows := by rfl
theorem actualCols_eq : blockCols 9 18 = actualCols := by rfl
theorem rows_size : blockSize 9 18 = n := by rfl
theorem cols_size : (blockCols 9 18).length = n := by rfl

end PaperI.FiniteSlopes.Block9W18
