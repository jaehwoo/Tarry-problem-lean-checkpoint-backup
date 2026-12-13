import PaperILean.FiniteSlopesActualData
import PaperILean.FiniteSlopesBlock9W13Data

namespace PaperI.FiniteSlopes.Block9W13

noncomputable def actualRows : List Index := [(0,4,9), (0,5,8), (0,6,7), (0,7,6), (0,8,5), (0,9,4), (2,3,6), (2,4,5), (2,5,4), (2,6,3), (1,5,6), (1,6,5)]
noncomputable def actualCols : List Index := [(6,0,1), (6,1,0), (5,0,3), (5,1,2), (5,2,1), (5,3,0), (4,0,5), (4,1,4), (4,2,3), (4,3,2), (4,4,1), (4,5,0)]
theorem actualRows_eq : blockRows 9 13 = actualRows := by rfl
theorem actualCols_eq : blockCols 9 13 = actualCols := by rfl
theorem rows_size : blockSize 9 13 = n := by rfl
theorem cols_size : (blockCols 9 13).length = n := by rfl

end PaperI.FiniteSlopes.Block9W13
