import PaperILean.FiniteSlopesActualData
import PaperILean.FiniteSlopesBlock6W9Data

namespace PaperI.FiniteSlopes.Block6W9

noncomputable def actualRows : List Index := [(0,3,6), (0,4,5), (0,5,4), (0,6,3), (2,2,3), (2,3,2)]
noncomputable def actualCols : List Index := [(4,0,1), (4,1,0), (3,0,3), (3,1,2), (3,2,1), (3,3,0)]
theorem actualRows_eq : blockRows 6 9 = actualRows := by rfl
theorem actualCols_eq : blockCols 6 9 = actualCols := by rfl
theorem rows_size : blockSize 6 9 = n := by rfl
theorem cols_size : (blockCols 6 9).length = n := by rfl

end PaperI.FiniteSlopes.Block6W9
