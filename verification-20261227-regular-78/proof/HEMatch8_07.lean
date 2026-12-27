import HEFast
import HEColumn8_07

namespace PaperII.Finite78.C8_07

theorem matched : checkMatrix 8 7 A = true := by decide +kernel

#print axioms matched
end PaperII.Finite78.C8_07
