import PaperILean.FiniteSlopesActualData
import PaperILean.FiniteSlopesBlock6W8Data

namespace PaperI.FiniteSlopes.Block6W8

noncomputable def actualRows : List Index := [(0,2,6), (0,3,5), (0,4,4), (0,5,3), (0,6,2), (2,1,3), (2,2,2), (2,3,1), (1,3,3)]
noncomputable def actualCols : List Index := [(4,0,0), (3,0,2), (3,1,1), (3,2,0), (2,0,4), (2,1,3), (2,2,2), (2,3,1), (2,4,0)]
theorem actualRows_eq : blockRows 6 8 = actualRows := by rfl
theorem actualCols_eq : blockCols 6 8 = actualCols := by rfl
theorem rows_size : blockSize 6 8 = n := by rfl
theorem cols_size : (blockCols 6 8).length = n := by rfl

end PaperI.FiniteSlopes.Block6W8
