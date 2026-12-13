import PaperILean.FiniteSlopesActualData
import PaperILean.FiniteSlopesBlock6W10Data

namespace PaperI.FiniteSlopes.Block6W10

noncomputable def actualRows : List Index := [(0,4,6), (0,5,5), (0,6,4), (2,3,3)]
noncomputable def actualCols : List Index := [(5,0,0), (4,0,2), (4,1,1), (4,2,0)]
theorem actualRows_eq : blockRows 6 10 = actualRows := by rfl
theorem actualCols_eq : blockCols 6 10 = actualCols := by rfl
theorem rows_size : blockSize 6 10 = n := by rfl
theorem cols_size : (blockCols 6 10).length = n := by rfl

end PaperI.FiniteSlopes.Block6W10
