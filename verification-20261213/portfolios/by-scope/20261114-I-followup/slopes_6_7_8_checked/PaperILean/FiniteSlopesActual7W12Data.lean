import PaperILean.FiniteSlopesActualData
import PaperILean.FiniteSlopesBlock7W12Data

namespace PaperI.FiniteSlopes.Block7W12

noncomputable def actualRows : List Index := [(0,5,7), (0,6,6), (0,7,5), (2,4,4)]
noncomputable def actualCols : List Index := [(6,0,0), (5,0,2), (5,1,1), (5,2,0)]
theorem actualRows_eq : blockRows 7 12 = actualRows := by rfl
theorem actualCols_eq : blockCols 7 12 = actualCols := by rfl
theorem rows_size : blockSize 7 12 = n := by rfl
theorem cols_size : (blockCols 7 12).length = n := by rfl

end PaperI.FiniteSlopes.Block7W12
