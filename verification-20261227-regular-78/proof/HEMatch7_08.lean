import HEFast
import HEColumn7_08

namespace PaperII.Finite78.C7_08

theorem matched : checkMatrix 7 8 A = true := by decide +kernel

#print axioms matched
end PaperII.Finite78.C7_08
