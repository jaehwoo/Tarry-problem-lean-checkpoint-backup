import HEMatch8_10
import HEColumn8_11

namespace PaperII.Finite78.C8_11

theorem matched : checkMatrix 8 11 A = true := by
  exact PaperII.Finite78.C8_10.matched

#print axioms matched
end PaperII.Finite78.C8_11
