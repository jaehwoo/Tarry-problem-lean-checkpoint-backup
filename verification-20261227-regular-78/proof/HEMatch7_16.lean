import HEFast
import HEColumn7_16

namespace PaperII.Finite78.C7_16

theorem matched : checkMatrix 7 16 A = true := by decide +kernel

#print axioms matched
end PaperII.Finite78.C7_16
