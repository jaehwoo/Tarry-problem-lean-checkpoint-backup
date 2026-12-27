import HEFast
import HEColumn8_13

namespace PaperII.Finite78.C8_13

theorem matched : checkMatrix 8 13 A = true := by decide +kernel

#print axioms matched
end PaperII.Finite78.C8_13
