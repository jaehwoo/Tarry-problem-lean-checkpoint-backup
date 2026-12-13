import PaperILean.FiniteSlopesActualData
import PaperILean.FiniteSlopesBlock7W7Data

namespace PaperI.FiniteSlopes.Block7W7

noncomputable def actualRows : List Index := [(0,0,7), (0,1,6), (0,2,5), (0,3,4), (0,4,3), (0,5,2), (0,6,1), (0,7,0), (2,0,3), (2,1,2), (2,2,1), (2,3,0), (1,1,4), (1,2,3), (1,3,2), (1,4,1), (1,5,0), (1,0,5), (3,0,1), (3,1,0)]
noncomputable def actualCols : List Index := [(3,0,1), (3,1,0), (2,0,3), (2,1,2), (2,2,1), (2,3,0), (1,0,5), (1,1,4), (1,2,3), (1,3,2), (1,4,1), (1,5,0), (0,0,7), (0,1,6), (0,2,5), (0,3,4), (0,4,3), (0,5,2), (0,6,1), (0,7,0)]
theorem actualRows_eq : blockRows 7 7 = actualRows := by rfl
theorem actualCols_eq : blockCols 7 7 = actualCols := by rfl
theorem rows_size : blockSize 7 7 = n := by rfl
theorem cols_size : (blockCols 7 7).length = n := by rfl

end PaperI.FiniteSlopes.Block7W7
