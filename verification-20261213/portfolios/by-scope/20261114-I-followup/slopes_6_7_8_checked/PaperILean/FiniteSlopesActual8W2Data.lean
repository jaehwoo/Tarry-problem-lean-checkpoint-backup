import PaperILean.FiniteSlopesActualData
import PaperILean.FiniteSlopesBlock8W2Data

namespace PaperI.FiniteSlopes.Block8W2

noncomputable def actualRows : List Index := [(0,0,2), (0,1,1), (0,2,0), (1,0,0)]
noncomputable def actualCols : List Index := [(1,0,0), (0,0,2), (0,1,1), (0,2,0)]
theorem actualRows_eq : blockRows 8 2 = actualRows := by rfl
theorem actualCols_eq : blockCols 8 2 = actualCols := by rfl
theorem rows_size : blockSize 8 2 = n := by rfl
theorem cols_size : (blockCols 8 2).length = n := by rfl

end PaperI.FiniteSlopes.Block8W2
