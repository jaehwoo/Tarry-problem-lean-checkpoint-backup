import PaperILean.FiniteSlopesActualData
import PaperILean.FiniteSlopesBlock6W6Data

namespace PaperI.FiniteSlopes.Block6W6

noncomputable def actualRows : List Index := [(0,0,6), (0,1,5), (0,2,4), (0,3,3), (0,4,2), (0,5,1), (0,6,0), (2,0,2), (2,1,1), (2,2,0), (1,0,4), (1,1,3), (1,2,2), (1,3,1), (1,4,0), (3,0,0)]
noncomputable def actualCols : List Index := [(3,0,0), (2,0,2), (2,1,1), (2,2,0), (1,0,4), (1,1,3), (1,2,2), (1,3,1), (1,4,0), (0,0,6), (0,1,5), (0,2,4), (0,3,3), (0,4,2), (0,5,1), (0,6,0)]
theorem actualRows_eq : blockRows 6 6 = actualRows := by rfl
theorem actualCols_eq : blockCols 6 6 = actualCols := by rfl
theorem rows_size : blockSize 6 6 = n := by rfl
theorem cols_size : (blockCols 6 6).length = n := by rfl

end PaperI.FiniteSlopes.Block6W6
