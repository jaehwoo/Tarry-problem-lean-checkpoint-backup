import PaperILean.FiniteSlopesActualData
import PaperILean.FiniteSlopesBlock6W1Data

namespace PaperI.FiniteSlopes.Block6W1

noncomputable def actualRows : List Index := [(0,0,1), (0,1,0)]
noncomputable def actualCols : List Index := [(0,0,1), (0,1,0)]
theorem actualRows_eq : blockRows 6 1 = actualRows := by rfl
theorem actualCols_eq : blockCols 6 1 = actualCols := by rfl
theorem rows_size : blockSize 6 1 = n := by rfl
theorem cols_size : (blockCols 6 1).length = n := by rfl

end PaperI.FiniteSlopes.Block6W1
