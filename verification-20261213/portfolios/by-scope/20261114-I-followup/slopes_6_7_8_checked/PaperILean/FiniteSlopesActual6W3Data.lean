import PaperILean.FiniteSlopesActualData
import PaperILean.FiniteSlopesBlock6W3Data

namespace PaperI.FiniteSlopes.Block6W3

noncomputable def actualRows : List Index := [(0,0,3), (0,1,2), (0,2,1), (0,3,0), (1,0,1), (1,1,0)]
noncomputable def actualCols : List Index := [(1,0,1), (1,1,0), (0,0,3), (0,1,2), (0,2,1), (0,3,0)]
theorem actualRows_eq : blockRows 6 3 = actualRows := by rfl
theorem actualCols_eq : blockCols 6 3 = actualCols := by rfl
theorem rows_size : blockSize 6 3 = n := by rfl
theorem cols_size : (blockCols 6 3).length = n := by rfl

end PaperI.FiniteSlopes.Block6W3
