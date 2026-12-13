import PaperILean.FiniteSlopesActualData
import PaperILean.FiniteSlopesBlock7W11Data

namespace PaperI.FiniteSlopes.Block7W11

noncomputable def actualRows : List Index := [(0,4,7), (0,5,6), (0,6,5), (0,7,4), (2,3,4), (2,4,3)]
noncomputable def actualCols : List Index := [(5,0,1), (5,1,0), (4,0,3), (4,1,2), (4,2,1), (4,3,0)]
theorem actualRows_eq : blockRows 7 11 = actualRows := by rfl
theorem actualCols_eq : blockCols 7 11 = actualCols := by rfl
theorem rows_size : blockSize 7 11 = n := by rfl
theorem cols_size : (blockCols 7 11).length = n := by rfl

end PaperI.FiniteSlopes.Block7W11
