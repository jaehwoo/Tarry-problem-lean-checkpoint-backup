import PaperILean.FiniteSlopesActualData
import PaperILean.FiniteSlopesBlock7W1Data

namespace PaperI.FiniteSlopes.Block7W1

noncomputable def actualRows : List Index := [(0,0,1), (0,1,0)]
noncomputable def actualCols : List Index := [(0,0,1), (0,1,0)]
theorem actualRows_eq : blockRows 7 1 = actualRows := by rfl
theorem actualCols_eq : blockCols 7 1 = actualCols := by rfl
theorem rows_size : blockSize 7 1 = n := by rfl
theorem cols_size : (blockCols 7 1).length = n := by rfl

end PaperI.FiniteSlopes.Block7W1
