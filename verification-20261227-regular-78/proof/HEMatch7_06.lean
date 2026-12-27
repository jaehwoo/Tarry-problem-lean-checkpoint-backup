import HEFast
import HEColumn7_06

namespace PaperII.Finite78.C7_06

theorem matched : checkMatrix 7 6 A = true := by decide +kernel

#print axioms matched
end PaperII.Finite78.C7_06
