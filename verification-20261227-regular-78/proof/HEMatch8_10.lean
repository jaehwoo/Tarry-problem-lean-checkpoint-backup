import HEFast
import HEColumn8_10

namespace PaperII.Finite78.C8_10

theorem matched : checkMatrix 8 10 A = true := by decide +kernel

#print axioms matched
end PaperII.Finite78.C8_10
