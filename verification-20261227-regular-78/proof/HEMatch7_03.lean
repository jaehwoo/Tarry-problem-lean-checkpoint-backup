import HEFast
import HEColumn7_03

namespace PaperII.Finite78.C7_03

theorem matched : checkMatrix 7 3 A = true := by decide +kernel

#print axioms matched
end PaperII.Finite78.C7_03
