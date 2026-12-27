import HEMatch7_17
import HEColumn7_18

namespace PaperII.Finite78.C7_18

theorem matched : checkMatrix 7 18 A = true := by
  exact PaperII.Finite78.C7_17.matched

#print axioms matched
end PaperII.Finite78.C7_18
