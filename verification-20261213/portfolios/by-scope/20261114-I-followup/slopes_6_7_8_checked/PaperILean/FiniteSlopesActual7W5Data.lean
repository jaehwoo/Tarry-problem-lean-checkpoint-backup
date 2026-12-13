import PaperILean.FiniteSlopesActualData
import PaperILean.FiniteSlopesBlock7W5Data

namespace PaperI.FiniteSlopes.Block7W5

noncomputable def actualRows : List Index := [(0,0,5), (0,1,4), (0,2,3), (0,3,2), (0,4,1), (0,5,0), (2,0,1), (2,1,0), (1,0,3), (1,1,2), (1,2,1), (1,3,0)]
noncomputable def actualCols : List Index := [(2,0,1), (2,1,0), (1,0,3), (1,1,2), (1,2,1), (1,3,0), (0,0,5), (0,1,4), (0,2,3), (0,3,2), (0,4,1), (0,5,0)]
theorem actualRows_eq : blockRows 7 5 = actualRows := by rfl
theorem actualCols_eq : blockCols 7 5 = actualCols := by rfl
theorem rows_size : blockSize 7 5 = n := by rfl
theorem cols_size : (blockCols 7 5).length = n := by rfl

end PaperI.FiniteSlopes.Block7W5
