import SXVCheckL4
import SXVCheckQ3
import SXVCheckP4
import SXVCheckM5
import SXVCheckL5
import SXVCheckR4
import SXVCheckQ4

namespace PaperII.SVChart

theorem exact_table (m : Model) :
    |(minorMatrix m (modelStates m)).det| = expected m := by
  cases m
  · exact PaperI.IntegerRows.SexticL4.actual_abs_det
  · exact PaperI.IntegerRows.SexticQ3.actual_abs_det
  · exact PaperI.IntegerRows.SexticP4.actual_abs_det
  · exact PaperI.IntegerRows.SexticM5.actual_abs_det
  · exact PaperI.IntegerRows.SexticL5.actual_abs_det
  · exact PaperI.IntegerRows.SexticR4.actual_abs_det
  · exact PaperI.IntegerRows.SexticQ4.actual_abs_det

#print axioms exact_table
end PaperII.SVChart
