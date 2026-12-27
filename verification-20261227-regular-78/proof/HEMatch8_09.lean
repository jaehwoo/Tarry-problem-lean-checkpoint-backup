import HEFast
import HEColumn8_09

namespace PaperII.Finite78.C8_09

theorem matched : checkMatrix 8 9 A = true := by decide +kernel

#print axioms matched
end PaperII.Finite78.C8_09
