import PaperILean.FiniteSlopesActualData
import PaperILean.FiniteSlopesBlock8W14Data

namespace PaperI.FiniteSlopes.Block8W14

noncomputable def actualRows : List Index := [(0,6,8), (0,7,7), (0,8,6), (2,5,5)]
noncomputable def actualCols : List Index := [(7,0,0), (6,0,2), (6,1,1), (6,2,0)]
theorem actualRows_eq : blockRows 8 14 = actualRows := by rfl
theorem actualCols_eq : blockCols 8 14 = actualCols := by rfl
theorem rows_size : blockSize 8 14 = n := by rfl
theorem cols_size : (blockCols 8 14).length = n := by rfl

end PaperI.FiniteSlopes.Block8W14
