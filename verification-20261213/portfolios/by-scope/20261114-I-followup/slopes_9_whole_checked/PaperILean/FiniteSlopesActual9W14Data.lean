import PaperILean.FiniteSlopesActualData
import PaperILean.FiniteSlopesBlock9W14Data

namespace PaperI.FiniteSlopes.Block9W14

noncomputable def actualRows : List Index := [(0,5,9), (0,6,8), (0,7,7), (0,8,6), (0,9,5), (2,4,6), (2,5,5), (2,6,4), (1,6,6)]
noncomputable def actualCols : List Index := [(7,0,0), (6,0,2), (6,1,1), (6,2,0), (5,0,4), (5,1,3), (5,2,2), (5,3,1), (5,4,0)]
theorem actualRows_eq : blockRows 9 14 = actualRows := by rfl
theorem actualCols_eq : blockCols 9 14 = actualCols := by rfl
theorem rows_size : blockSize 9 14 = n := by rfl
theorem cols_size : (blockCols 9 14).length = n := by rfl

end PaperI.FiniteSlopes.Block9W14
