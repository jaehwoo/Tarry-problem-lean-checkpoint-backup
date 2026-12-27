import HEMatch8_17
import HEColumn8_18

namespace PaperII.Finite78.C8_18

theorem matched : checkMatrix 8 18 A = true := by
  exact PaperII.Finite78.C8_17.matched

#print axioms matched
end PaperII.Finite78.C8_18
