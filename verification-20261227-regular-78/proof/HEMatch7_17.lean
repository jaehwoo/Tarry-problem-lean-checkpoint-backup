import HEFast
import HEColumn7_17

namespace PaperII.Finite78.C7_17

theorem matched : checkMatrix 7 17 A = true := by decide +kernel

#print axioms matched
end PaperII.Finite78.C7_17
