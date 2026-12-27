import HEFast
import HEColumn7_09

namespace PaperII.Finite78.C7_09

theorem matched : checkMatrix 7 9 A = true := by decide +kernel

#print axioms matched
end PaperII.Finite78.C7_09
