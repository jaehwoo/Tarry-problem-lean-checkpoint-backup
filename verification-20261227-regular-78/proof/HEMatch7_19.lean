import HEFast
import HEColumn7_19

namespace PaperII.Finite78.C7_19

theorem matched : checkMatrix 7 19 A = true := by decide +kernel

#print axioms matched
end PaperII.Finite78.C7_19
