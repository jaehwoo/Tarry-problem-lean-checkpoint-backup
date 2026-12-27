import SXCheckMf
import SXCheckPf
import SXCheckCf
import SXCheckPa
import SXCheckMe
import SXCheckLe
import SXCheckCe
import SXCheckMd
import SXCheckCd

namespace PaperII.SRChart

theorem exact_table (m : Model) :
    |(minorMatrix m (modelStates m)).det| = expected m := by
  cases m
  · exact PaperI.IntegerRows.SexticMf.actual_abs_det
  · exact PaperI.IntegerRows.SexticPf.actual_abs_det
  · exact PaperI.IntegerRows.SexticCf.actual_abs_det
  · exact PaperI.IntegerRows.SexticPa.actual_abs_det
  · exact PaperI.IntegerRows.SexticMe.actual_abs_det
  · exact PaperI.IntegerRows.SexticLe.actual_abs_det
  · exact PaperI.IntegerRows.SexticCe.actual_abs_det
  · exact PaperI.IntegerRows.SexticMd.actual_abs_det
  · exact PaperI.IntegerRows.SexticCd.actual_abs_det

#print axioms exact_table
end PaperII.SRChart
