import PaperILean.FiniteSlopesActualData
import PaperILean.FiniteSlopesBlock8W15Data

namespace PaperI.FiniteSlopes.Block8W15

noncomputable def actualRows : List Index := [(0,7,8), (0,8,7)]
noncomputable def actualCols : List Index := [(7,0,1), (7,1,0)]
theorem actualRows_eq : blockRows 8 15 = actualRows := by rfl
theorem actualCols_eq : blockCols 8 15 = actualCols := by rfl
theorem rows_size : blockSize 8 15 = n := by rfl
theorem cols_size : (blockCols 8 15).length = n := by rfl

end PaperI.FiniteSlopes.Block8W15
