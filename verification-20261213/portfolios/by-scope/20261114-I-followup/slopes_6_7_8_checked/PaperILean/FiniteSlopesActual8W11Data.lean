import PaperILean.FiniteSlopesActualData
import PaperILean.FiniteSlopesBlock8W11Data

namespace PaperI.FiniteSlopes.Block8W11

noncomputable def actualRows : List Index := [(0,3,8), (0,4,7), (0,5,6), (0,6,5), (0,7,4), (0,8,3), (2,2,5), (2,3,4), (2,4,3), (2,5,2), (1,4,5), (1,5,4)]
noncomputable def actualCols : List Index := [(5,0,1), (5,1,0), (4,0,3), (4,1,2), (4,2,1), (4,3,0), (3,0,5), (3,1,4), (3,2,3), (3,3,2), (3,4,1), (3,5,0)]
theorem actualRows_eq : blockRows 8 11 = actualRows := by rfl
theorem actualCols_eq : blockCols 8 11 = actualCols := by rfl
theorem rows_size : blockSize 8 11 = n := by rfl
theorem cols_size : (blockCols 8 11).length = n := by rfl

end PaperI.FiniteSlopes.Block8W11
