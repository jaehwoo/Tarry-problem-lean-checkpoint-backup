import HEFast
import HEColumn8_15

namespace PaperII.Finite78.C8_15

theorem matched : checkMatrix 8 15 A = true := by decide +kernel

#print axioms matched
end PaperII.Finite78.C8_15
