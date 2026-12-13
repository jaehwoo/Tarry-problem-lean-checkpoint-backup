import PaperILean.FiniteSlopesActualData
import PaperILean.FiniteSlopesBlock9W1Data

namespace PaperI.FiniteSlopes.Block9W1

noncomputable def actualRows : List Index := [(0,0,1), (0,1,0)]
noncomputable def actualCols : List Index := [(0,0,1), (0,1,0)]
theorem actualRows_eq : blockRows 9 1 = actualRows := by rfl
theorem actualCols_eq : blockCols 9 1 = actualCols := by rfl
theorem rows_size : blockSize 9 1 = n := by rfl
theorem cols_size : (blockCols 9 1).length = n := by rfl

end PaperI.FiniteSlopes.Block9W1
