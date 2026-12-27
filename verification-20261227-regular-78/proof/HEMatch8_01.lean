import HEFast
import HEColumn8_01

namespace PaperII.Finite78.C8_01

theorem matched : checkMatrix 8 1 A = true := by decide +kernel

#print axioms matched
end PaperII.Finite78.C8_01

