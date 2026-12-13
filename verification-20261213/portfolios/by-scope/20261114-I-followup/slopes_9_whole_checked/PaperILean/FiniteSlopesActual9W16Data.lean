import PaperILean.FiniteSlopesActualData
import PaperILean.FiniteSlopesBlock9W16Data

namespace PaperI.FiniteSlopes.Block9W16

noncomputable def actualRows : List Index := [(0,7,9), (0,8,8), (0,9,7), (2,6,6)]
noncomputable def actualCols : List Index := [(8,0,0), (7,0,2), (7,1,1), (7,2,0)]
theorem actualRows_eq : blockRows 9 16 = actualRows := by rfl
theorem actualCols_eq : blockCols 9 16 = actualCols := by rfl
theorem rows_size : blockSize 9 16 = n := by rfl
theorem cols_size : (blockCols 9 16).length = n := by rfl

end PaperI.FiniteSlopes.Block9W16
