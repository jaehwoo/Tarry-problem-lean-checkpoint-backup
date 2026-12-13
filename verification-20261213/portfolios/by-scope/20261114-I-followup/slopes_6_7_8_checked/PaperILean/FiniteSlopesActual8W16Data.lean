import PaperILean.FiniteSlopesActualData
import PaperILean.FiniteSlopesBlock8W16Data

namespace PaperI.FiniteSlopes.Block8W16

noncomputable def actualRows : List Index := [(0,8,8)]
noncomputable def actualCols : List Index := [(8,0,0)]
theorem actualRows_eq : blockRows 8 16 = actualRows := by rfl
theorem actualCols_eq : blockCols 8 16 = actualCols := by rfl
theorem rows_size : blockSize 8 16 = n := by rfl
theorem cols_size : (blockCols 8 16).length = n := by rfl

end PaperI.FiniteSlopes.Block8W16
