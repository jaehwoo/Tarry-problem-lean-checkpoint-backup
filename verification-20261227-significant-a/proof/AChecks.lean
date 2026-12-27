import ACheckPa
import ACheckCe
import ACheckMe
import ACheckLe
import ACheckMd
import ACheckCd

namespace PaperII.AChart

theorem exact_table (m : Model) :
    |(minorMatrix m (modelStates m)).det| = expected m := by
  cases m
  · exact PaperI.IntegerRows.ResidualPa.actual_abs_det
  · exact PaperI.IntegerRows.ResidualCe.actual_abs_det
  · exact PaperI.IntegerRows.ResidualMe.actual_abs_det
  · exact PaperI.IntegerRows.ResidualLe.actual_abs_det
  · exact PaperI.IntegerRows.ResidualMd.actual_abs_det
  · exact PaperI.IntegerRows.ResidualCd.actual_abs_det

#print axioms exact_table
end PaperII.AChart
