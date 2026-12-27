import HEFast
import HEColumn7_22

namespace PaperII.Finite78.C7_22

theorem matched : checkMatrix 7 22 A = true := by decide +kernel

#print axioms matched
end PaperII.Finite78.C7_22
