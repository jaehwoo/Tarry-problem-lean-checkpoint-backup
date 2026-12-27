import HEMatch7_07
import HEColumn7_21

namespace PaperII.Finite78.C7_21

theorem matched : checkMatrix 7 21 A = true := by
  exact PaperII.Finite78.C7_07.matched

#print axioms matched
end PaperII.Finite78.C7_21
