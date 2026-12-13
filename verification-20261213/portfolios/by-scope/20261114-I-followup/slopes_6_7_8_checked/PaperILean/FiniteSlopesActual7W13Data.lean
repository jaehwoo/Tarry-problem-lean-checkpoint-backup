import PaperILean.FiniteSlopesActualData
import PaperILean.FiniteSlopesBlock7W13Data

namespace PaperI.FiniteSlopes.Block7W13

noncomputable def actualRows : List Index := [(0,6,7), (0,7,6)]
noncomputable def actualCols : List Index := [(6,0,1), (6,1,0)]
theorem actualRows_eq : blockRows 7 13 = actualRows := by rfl
theorem actualCols_eq : blockCols 7 13 = actualCols := by rfl
theorem rows_size : blockSize 7 13 = n := by rfl
theorem cols_size : (blockCols 7 13).length = n := by rfl

end PaperI.FiniteSlopes.Block7W13
