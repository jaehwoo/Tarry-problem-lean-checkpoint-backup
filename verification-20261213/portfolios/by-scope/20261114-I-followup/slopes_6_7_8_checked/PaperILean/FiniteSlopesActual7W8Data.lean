import PaperILean.FiniteSlopesActualData
import PaperILean.FiniteSlopesBlock7W8Data

namespace PaperI.FiniteSlopes.Block7W8

noncomputable def actualRows : List Index := [(0,1,7), (0,2,6), (0,3,5), (0,4,4), (0,5,3), (0,6,2), (0,7,1), (2,0,4), (2,1,3), (2,2,2), (2,3,1), (2,4,0), (1,2,4), (1,3,3), (1,4,2), (3,1,1)]
noncomputable def actualCols : List Index := [(4,0,0), (3,0,2), (3,1,1), (3,2,0), (2,0,4), (2,1,3), (2,2,2), (2,3,1), (2,4,0), (1,0,6), (1,1,5), (1,2,4), (1,3,3), (1,4,2), (1,5,1), (1,6,0)]
theorem actualRows_eq : blockRows 7 8 = actualRows := by rfl
theorem actualCols_eq : blockCols 7 8 = actualCols := by rfl
theorem rows_size : blockSize 7 8 = n := by rfl
theorem cols_size : (blockCols 7 8).length = n := by rfl

end PaperI.FiniteSlopes.Block7W8
