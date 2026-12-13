import PaperILean.FiniteSlopesActualData
import PaperILean.FiniteSlopesBlock6W11Data

namespace PaperI.FiniteSlopes.Block6W11

noncomputable def actualRows : List Index := [(0,5,6), (0,6,5)]
noncomputable def actualCols : List Index := [(5,0,1), (5,1,0)]
theorem actualRows_eq : blockRows 6 11 = actualRows := by rfl
theorem actualCols_eq : blockCols 6 11 = actualCols := by rfl
theorem rows_size : blockSize 6 11 = n := by rfl
theorem cols_size : (blockCols 6 11).length = n := by rfl

end PaperI.FiniteSlopes.Block6W11
