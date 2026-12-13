import PaperILean.FiniteSlopesActualData
import PaperILean.FiniteSlopesBlock9W12Data

namespace PaperI.FiniteSlopes.Block9W12

noncomputable def actualRows : List Index := [(0,3,9), (0,4,8), (0,5,7), (0,6,6), (0,7,5), (0,8,4), (0,9,3), (2,2,6), (2,3,5), (2,4,4), (2,5,3), (2,6,2), (1,4,6), (1,5,5), (1,6,4), (3,3,3)]
noncomputable def actualCols : List Index := [(6,0,0), (5,0,2), (5,1,1), (5,2,0), (4,0,4), (4,1,3), (4,2,2), (4,3,1), (4,4,0), (3,0,6), (3,1,5), (3,2,4), (3,3,3), (3,4,2), (3,5,1), (3,6,0)]
theorem actualRows_eq : blockRows 9 12 = actualRows := by rfl
theorem actualCols_eq : blockCols 9 12 = actualCols := by rfl
theorem rows_size : blockSize 9 12 = n := by rfl
theorem cols_size : (blockCols 9 12).length = n := by rfl

end PaperI.FiniteSlopes.Block9W12
