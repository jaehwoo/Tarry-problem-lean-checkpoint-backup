import HEFast
import HEColumn7_15

namespace PaperII.Finite78.C7_15

theorem matched : checkMatrix 7 15 A = true := by decide +kernel

#print axioms matched
end PaperII.Finite78.C7_15
