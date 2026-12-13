import PaperILean.FiniteSlopesActualData
import PaperILean.FiniteSlopesBlock6W12Data

namespace PaperI.FiniteSlopes.Block6W12

noncomputable def actualRows : List Index := [(0,6,6)]
noncomputable def actualCols : List Index := [(6,0,0)]
theorem actualRows_eq : blockRows 6 12 = actualRows := by rfl
theorem actualCols_eq : blockCols 6 12 = actualCols := by rfl
theorem rows_size : blockSize 6 12 = n := by rfl
theorem cols_size : (blockCols 6 12).length = n := by rfl

end PaperI.FiniteSlopes.Block6W12
