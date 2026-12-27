import HEFast
import HEColumn8_04

namespace PaperII.Finite78.C8_04

theorem matched : checkMatrix 8 4 A = true := by decide +kernel

#print axioms matched
end PaperII.Finite78.C8_04
