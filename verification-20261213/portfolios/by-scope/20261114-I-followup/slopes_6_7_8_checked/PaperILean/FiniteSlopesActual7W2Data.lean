import PaperILean.FiniteSlopesActualData
import PaperILean.FiniteSlopesBlock7W2Data

namespace PaperI.FiniteSlopes.Block7W2

noncomputable def actualRows : List Index := [(0,0,2), (0,1,1), (0,2,0), (1,0,0)]
noncomputable def actualCols : List Index := [(1,0,0), (0,0,2), (0,1,1), (0,2,0)]
theorem actualRows_eq : blockRows 7 2 = actualRows := by rfl
theorem actualCols_eq : blockCols 7 2 = actualCols := by rfl
theorem rows_size : blockSize 7 2 = n := by rfl
theorem cols_size : (blockCols 7 2).length = n := by rfl

end PaperI.FiniteSlopes.Block7W2
