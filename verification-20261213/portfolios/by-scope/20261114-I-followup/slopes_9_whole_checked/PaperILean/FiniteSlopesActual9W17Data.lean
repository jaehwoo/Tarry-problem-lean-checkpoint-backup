import PaperILean.FiniteSlopesActualData
import PaperILean.FiniteSlopesBlock9W17Data

namespace PaperI.FiniteSlopes.Block9W17

noncomputable def actualRows : List Index := [(0,8,9), (0,9,8)]
noncomputable def actualCols : List Index := [(8,0,1), (8,1,0)]
theorem actualRows_eq : blockRows 9 17 = actualRows := by rfl
theorem actualCols_eq : blockCols 9 17 = actualCols := by rfl
theorem rows_size : blockSize 9 17 = n := by rfl
theorem cols_size : (blockCols 9 17).length = n := by rfl

end PaperI.FiniteSlopes.Block9W17
