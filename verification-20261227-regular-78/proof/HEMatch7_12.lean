import HEFast
import HEColumn7_12

namespace PaperII.Finite78.C7_12

theorem matched : checkMatrix 7 12 A = true := by decide +kernel

#print axioms matched
end PaperII.Finite78.C7_12
