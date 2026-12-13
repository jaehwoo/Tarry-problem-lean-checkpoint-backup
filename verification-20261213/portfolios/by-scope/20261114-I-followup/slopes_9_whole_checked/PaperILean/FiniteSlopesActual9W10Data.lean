import PaperILean.FiniteSlopesActualData
import PaperILean.FiniteSlopesBlock9W10Data

namespace PaperI.FiniteSlopes.Block9W10

noncomputable def actualRows : List Index := [(0,1,9), (0,2,8), (0,3,7), (0,4,6), (0,5,5), (0,6,4), (0,7,3), (0,8,2), (0,9,1), (2,0,6), (2,1,5), (2,2,4), (2,3,3), (2,4,2), (2,5,1), (2,6,0), (1,2,6), (1,3,5), (1,4,4), (1,5,3), (1,6,2), (3,1,3), (3,2,2), (3,3,1), (4,1,1)]
noncomputable def actualCols : List Index := [(5,0,0), (4,0,2), (4,1,1), (4,2,0), (3,0,4), (3,1,3), (3,2,2), (3,3,1), (3,4,0), (2,0,6), (2,1,5), (2,2,4), (2,3,3), (2,4,2), (2,5,1), (2,6,0), (1,0,8), (1,1,7), (1,2,6), (1,3,5), (1,4,4), (1,5,3), (1,6,2), (1,7,1), (1,8,0)]
theorem actualRows_eq : blockRows 9 10 = actualRows := by rfl
theorem actualCols_eq : blockCols 9 10 = actualCols := by rfl
theorem rows_size : blockSize 9 10 = n := by rfl
theorem cols_size : (blockCols 9 10).length = n := by rfl

end PaperI.FiniteSlopes.Block9W10
