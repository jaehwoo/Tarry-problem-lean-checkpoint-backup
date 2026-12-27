import HEFast
import HEColumn8_05

namespace PaperII.Finite78.C8_05

theorem matched : checkMatrix 8 5 A = true := by decide +kernel

#print axioms matched
end PaperII.Finite78.C8_05
