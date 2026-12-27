import HEMatch8_07
import HEColumn8_21

namespace PaperII.Finite78.C8_21

theorem matched : checkMatrix 8 21 A = true := by
  exact PaperII.Finite78.C8_07.matched

#print axioms matched
end PaperII.Finite78.C8_21
