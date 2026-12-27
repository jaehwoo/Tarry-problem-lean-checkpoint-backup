import HEFast
import HEColumn7_01

namespace PaperII.Finite78.C7_01

theorem matched : checkMatrix 7 1 A = true := by decide +kernel

#print axioms matched
end PaperII.Finite78.C7_01
