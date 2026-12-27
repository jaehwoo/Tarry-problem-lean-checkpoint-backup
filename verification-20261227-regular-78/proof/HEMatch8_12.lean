import HEFast
import HEColumn8_12

namespace PaperII.Finite78.C8_12

theorem matched : checkMatrix 8 12 A = true := by decide +kernel

#print axioms matched
end PaperII.Finite78.C8_12
