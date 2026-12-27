import RQCheckMf
import RQCheckPf
import RQCheckCf
import RQCheckPa
import RQCheckMe
import RQCheckLe
import RQCheckCe
import RQCheckMd
import RQCheckCd

namespace PaperII.RChart

theorem exact_table (m : Model) :
    |(minorMatrix m (modelStates m)).det| = expected m := by
  cases m
  · exact PaperI.IntegerRows.Residual5Mf.actual_abs_det
  · exact PaperI.IntegerRows.Residual5Pf.actual_abs_det
  · exact PaperI.IntegerRows.Residual5Cf.actual_abs_det
  · exact PaperI.IntegerRows.Residual5Pa.actual_abs_det
  · exact PaperI.IntegerRows.Residual5Me.actual_abs_det
  · exact PaperI.IntegerRows.Residual5Le.actual_abs_det
  · exact PaperI.IntegerRows.Residual5Ce.actual_abs_det
  · exact PaperI.IntegerRows.Residual5Md.actual_abs_det
  · exact PaperI.IntegerRows.Residual5Cd.actual_abs_det

#print axioms exact_table
end PaperII.RChart
