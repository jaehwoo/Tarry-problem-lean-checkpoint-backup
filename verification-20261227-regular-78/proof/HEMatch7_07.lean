import HEFast
import HEColumn7_07

namespace PaperII.Finite78.C7_07

theorem matched : checkMatrix 7 7 A = true := by decide +kernel

#print axioms matched
end PaperII.Finite78.C7_07
