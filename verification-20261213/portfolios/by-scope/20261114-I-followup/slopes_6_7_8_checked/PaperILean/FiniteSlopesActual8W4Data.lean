import PaperILean.FiniteSlopesActualData
import PaperILean.FiniteSlopesBlock8W4Data

namespace PaperI.FiniteSlopes.Block8W4

noncomputable def actualRows : List Index := [(0,0,4), (0,1,3), (0,2,2), (0,3,1), (0,4,0), (2,0,0), (1,0,2), (1,1,1), (1,2,0)]
noncomputable def actualCols : List Index := [(2,0,0), (1,0,2), (1,1,1), (1,2,0), (0,0,4), (0,1,3), (0,2,2), (0,3,1), (0,4,0)]
theorem actualRows_eq : blockRows 8 4 = actualRows := by rfl
theorem actualCols_eq : blockCols 8 4 = actualCols := by rfl
theorem rows_size : blockSize 8 4 = n := by rfl
theorem cols_size : (blockCols 8 4).length = n := by rfl

end PaperI.FiniteSlopes.Block8W4
