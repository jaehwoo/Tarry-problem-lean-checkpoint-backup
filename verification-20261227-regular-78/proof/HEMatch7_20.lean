import HEFast
import HEColumn7_20

namespace PaperII.Finite78.C7_20

theorem matched : checkMatrix 7 20 A = true := by decide +kernel

#print axioms matched
end PaperII.Finite78.C7_20
