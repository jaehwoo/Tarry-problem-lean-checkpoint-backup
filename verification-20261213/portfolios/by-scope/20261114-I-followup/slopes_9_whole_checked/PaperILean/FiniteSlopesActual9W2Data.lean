import PaperILean.FiniteSlopesActualData
import PaperILean.FiniteSlopesBlock9W2Data

namespace PaperI.FiniteSlopes.Block9W2

noncomputable def actualRows : List Index := [(0,0,2), (0,1,1), (0,2,0), (1,0,0)]
noncomputable def actualCols : List Index := [(1,0,0), (0,0,2), (0,1,1), (0,2,0)]
theorem actualRows_eq : blockRows 9 2 = actualRows := by rfl
theorem actualCols_eq : blockCols 9 2 = actualCols := by rfl
theorem rows_size : blockSize 9 2 = n := by rfl
theorem cols_size : (blockCols 9 2).length = n := by rfl

end PaperI.FiniteSlopes.Block9W2
