import HEFast
import HEColumn8_06

namespace PaperII.Finite78.C8_06

theorem matched : checkMatrix 8 6 A = true := by decide +kernel

#print axioms matched
end PaperII.Finite78.C8_06
