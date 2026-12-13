import PaperILean.FiniteSlopesActualData
import PaperILean.FiniteSlopesBlock7W10Data

namespace PaperI.FiniteSlopes.Block7W10

noncomputable def actualRows : List Index := [(0,3,7), (0,4,6), (0,5,5), (0,6,4), (0,7,3), (2,2,4), (2,3,3), (2,4,2), (1,4,4)]
noncomputable def actualCols : List Index := [(5,0,0), (4,0,2), (4,1,1), (4,2,0), (3,0,4), (3,1,3), (3,2,2), (3,3,1), (3,4,0)]
theorem actualRows_eq : blockRows 7 10 = actualRows := by rfl
theorem actualCols_eq : blockCols 7 10 = actualCols := by rfl
theorem rows_size : blockSize 7 10 = n := by rfl
theorem cols_size : (blockCols 7 10).length = n := by rfl

end PaperI.FiniteSlopes.Block7W10
