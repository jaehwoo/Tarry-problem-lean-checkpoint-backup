import PaperILean.FiniteSlopesActualData
import PaperILean.FiniteSlopesBlock8W10Data

namespace PaperI.FiniteSlopes.Block8W10

noncomputable def actualRows : List Index := [(0,2,8), (0,3,7), (0,4,6), (0,5,5), (0,6,4), (0,7,3), (0,8,2), (2,1,5), (2,2,4), (2,3,3), (2,4,2), (2,5,1), (1,3,5), (1,4,4), (1,5,3), (3,2,2)]
noncomputable def actualCols : List Index := [(5,0,0), (4,0,2), (4,1,1), (4,2,0), (3,0,4), (3,1,3), (3,2,2), (3,3,1), (3,4,0), (2,0,6), (2,1,5), (2,2,4), (2,3,3), (2,4,2), (2,5,1), (2,6,0)]
theorem actualRows_eq : blockRows 8 10 = actualRows := by rfl
theorem actualCols_eq : blockCols 8 10 = actualCols := by rfl
theorem rows_size : blockSize 8 10 = n := by rfl
theorem cols_size : (blockCols 8 10).length = n := by rfl

end PaperI.FiniteSlopes.Block8W10
