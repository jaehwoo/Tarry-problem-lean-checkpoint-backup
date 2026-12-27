import HEFast
import HEColumn7_02

namespace PaperII.Finite78.C7_02

theorem matched : checkMatrix 7 2 A = true := by decide +kernel

#print axioms matched
end PaperII.Finite78.C7_02
