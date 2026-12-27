import HEFast
import HEColumn7_05

namespace PaperII.Finite78.C7_05

theorem matched : checkMatrix 7 5 A = true := by decide +kernel

#print axioms matched
end PaperII.Finite78.C7_05
