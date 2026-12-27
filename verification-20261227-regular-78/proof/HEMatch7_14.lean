import HEFast
import HEColumn7_14

namespace PaperII.Finite78.C7_14

theorem matched : checkMatrix 7 14 A = true := by decide +kernel

#print axioms matched
end PaperII.Finite78.C7_14
