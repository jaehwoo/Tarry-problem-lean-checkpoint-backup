import PaperILean.FiniteSlopesActualData
import PaperILean.FiniteSlopesBlock8W12Data

namespace PaperI.FiniteSlopes.Block8W12

noncomputable def actualRows : List Index := [(0,4,8), (0,5,7), (0,6,6), (0,7,5), (0,8,4), (2,3,5), (2,4,4), (2,5,3), (1,5,5)]
noncomputable def actualCols : List Index := [(6,0,0), (5,0,2), (5,1,1), (5,2,0), (4,0,4), (4,1,3), (4,2,2), (4,3,1), (4,4,0)]
theorem actualRows_eq : blockRows 8 12 = actualRows := by rfl
theorem actualCols_eq : blockCols 8 12 = actualCols := by rfl
theorem rows_size : blockSize 8 12 = n := by rfl
theorem cols_size : (blockCols 8 12).length = n := by rfl

end PaperI.FiniteSlopes.Block8W12
