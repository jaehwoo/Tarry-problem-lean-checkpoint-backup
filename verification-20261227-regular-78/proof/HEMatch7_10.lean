import HEFast
import HEColumn7_10

namespace PaperII.Finite78.C7_10

theorem matched : checkMatrix 7 10 A = true := by decide +kernel

#print axioms matched
end PaperII.Finite78.C7_10
