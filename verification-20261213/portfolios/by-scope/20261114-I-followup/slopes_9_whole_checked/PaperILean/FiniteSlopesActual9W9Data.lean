import PaperILean.FiniteSlopesActualData
import PaperILean.FiniteSlopesBlock9W9Data

namespace PaperI.FiniteSlopes.Block9W9

noncomputable def actualRows : List Index := [(0,0,9), (0,1,8), (0,2,7), (0,3,6), (0,4,5), (0,5,4), (0,6,3), (0,7,2), (0,8,1), (0,9,0), (2,0,5), (2,1,4), (2,2,3), (2,3,2), (2,4,1), (2,5,0), (1,1,6), (1,2,5), (1,3,4), (1,4,3), (1,5,2), (1,6,1), (1,7,0), (1,0,7), (3,0,3), (3,1,2), (3,2,1), (3,3,0), (4,0,1), (4,1,0)]
noncomputable def actualCols : List Index := [(4,0,1), (4,1,0), (3,0,3), (3,1,2), (3,2,1), (3,3,0), (2,0,5), (2,1,4), (2,2,3), (2,3,2), (2,4,1), (2,5,0), (1,0,7), (1,1,6), (1,2,5), (1,3,4), (1,4,3), (1,5,2), (1,6,1), (1,7,0), (0,0,9), (0,1,8), (0,2,7), (0,3,6), (0,4,5), (0,5,4), (0,6,3), (0,7,2), (0,8,1), (0,9,0)]
theorem actualRows_eq : blockRows 9 9 = actualRows := by rfl
theorem actualCols_eq : blockCols 9 9 = actualCols := by rfl
theorem rows_size : blockSize 9 9 = n := by rfl
theorem cols_size : (blockCols 9 9).length = n := by rfl

end PaperI.FiniteSlopes.Block9W9
