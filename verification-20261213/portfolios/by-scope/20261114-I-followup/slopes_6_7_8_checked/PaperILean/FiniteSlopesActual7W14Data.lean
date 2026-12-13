import PaperILean.FiniteSlopesActualData
import PaperILean.FiniteSlopesBlock7W14Data

namespace PaperI.FiniteSlopes.Block7W14

noncomputable def actualRows : List Index := [(0,7,7)]
noncomputable def actualCols : List Index := [(7,0,0)]
theorem actualRows_eq : blockRows 7 14 = actualRows := by rfl
theorem actualCols_eq : blockCols 7 14 = actualCols := by rfl
theorem rows_size : blockSize 7 14 = n := by rfl
theorem cols_size : (blockCols 7 14).length = n := by rfl

end PaperI.FiniteSlopes.Block7W14
