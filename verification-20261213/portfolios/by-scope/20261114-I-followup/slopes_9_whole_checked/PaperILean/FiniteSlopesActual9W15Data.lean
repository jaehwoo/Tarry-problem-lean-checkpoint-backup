import PaperILean.FiniteSlopesActualData
import PaperILean.FiniteSlopesBlock9W15Data

namespace PaperI.FiniteSlopes.Block9W15

noncomputable def actualRows : List Index := [(0,6,9), (0,7,8), (0,8,7), (0,9,6), (2,5,6), (2,6,5)]
noncomputable def actualCols : List Index := [(7,0,1), (7,1,0), (6,0,3), (6,1,2), (6,2,1), (6,3,0)]
theorem actualRows_eq : blockRows 9 15 = actualRows := by rfl
theorem actualCols_eq : blockCols 9 15 = actualCols := by rfl
theorem rows_size : blockSize 9 15 = n := by rfl
theorem cols_size : (blockCols 9 15).length = n := by rfl

end PaperI.FiniteSlopes.Block9W15
