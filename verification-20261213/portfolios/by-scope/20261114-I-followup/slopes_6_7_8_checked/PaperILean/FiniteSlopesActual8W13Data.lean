import PaperILean.FiniteSlopesActualData
import PaperILean.FiniteSlopesBlock8W13Data

namespace PaperI.FiniteSlopes.Block8W13

noncomputable def actualRows : List Index := [(0,5,8), (0,6,7), (0,7,6), (0,8,5), (2,4,5), (2,5,4)]
noncomputable def actualCols : List Index := [(6,0,1), (6,1,0), (5,0,3), (5,1,2), (5,2,1), (5,3,0)]
theorem actualRows_eq : blockRows 8 13 = actualRows := by rfl
theorem actualCols_eq : blockCols 8 13 = actualCols := by rfl
theorem rows_size : blockSize 8 13 = n := by rfl
theorem cols_size : (blockCols 8 13).length = n := by rfl

end PaperI.FiniteSlopes.Block8W13
