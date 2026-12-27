import HEFast
import HEColumn7_04

namespace PaperII.Finite78.C7_04

theorem matched : checkMatrix 7 4 A = true := by decide +kernel

#print axioms matched
end PaperII.Finite78.C7_04
