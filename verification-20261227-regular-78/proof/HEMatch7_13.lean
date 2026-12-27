import HEFast
import HEColumn7_13

namespace PaperII.Finite78.C7_13

theorem matched : checkMatrix 7 13 A = true := by decide +kernel

#print axioms matched
end PaperII.Finite78.C7_13
