import VCheckL4
import VCheckQ3
import VCheckP4
import VCheckM5
import VCheckL5
import VCheckR4
import VCheckQ4

namespace PaperII.VChart

theorem exact_table (m : Model) :
    |(minorMatrix m (modelStates m)).det| = expected m := by
  cases m
  · exact PaperI.IntegerRows.QuinticL4.actual_abs_det
  · exact PaperI.IntegerRows.QuinticQ3.actual_abs_det
  · exact PaperI.IntegerRows.QuinticP4.actual_abs_det
  · exact PaperI.IntegerRows.QuinticM5.actual_abs_det
  · exact PaperI.IntegerRows.QuinticL5.actual_abs_det
  · exact PaperI.IntegerRows.QuinticR4.actual_abs_det
  · exact PaperI.IntegerRows.QuinticQ4.actual_abs_det

#print axioms exact_table
end PaperII.VChart
