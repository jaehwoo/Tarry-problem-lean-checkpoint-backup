import HEFast
import HEColumn8_08

namespace PaperII.Finite78.C8_08

theorem matched : checkMatrix 8 8 A = true := by decide +kernel

#print axioms matched
end PaperII.Finite78.C8_08
