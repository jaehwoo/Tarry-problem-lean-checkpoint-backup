import HEMatch7_10
import HEColumn7_11

namespace PaperII.Finite78.C7_11

theorem matched : checkMatrix 7 11 A = true := by
  exact PaperII.Finite78.C7_10.matched

#print axioms matched
end PaperII.Finite78.C7_11
