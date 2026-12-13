import PaperILean.FiniteSlopesRoot6Data

namespace PaperI.FiniteSlopes.Root6
open Polynomial DetCertificate RootCertificate
open scoped BigOperators

theorem separable_0 : (factor 0).Separable := by
  apply separable_of_check (s := []) (t := [1]) (c := 2)
  · decide
  · rfl

theorem coprime_row_0 (j : Fin n) (h : 0 < j.val) : IsCoprime (factor 0) (factor j) := by
  fin_cases j
  · exact (False.elim (by simpa using h))
  · apply bezout (s := [-3]) (t := [1]) (c := 4)
    · decide
    · rfl
  · apply bezout (s := [-1, -2]) (t := [1]) (c := 2)
    · decide
    · rfl
  · apply bezout (s := [0, -1]) (t := [1]) (c := 1)
    · decide
    · rfl
  · apply bezout (s := [-7, -2]) (t := [2]) (c := 9)
    · decide
    · rfl
  · apply bezout (s := [-9, 22, -4]) (t := [8]) (c := 1)
    · decide
    · rfl
  · apply bezout (s := [1, -18, -12]) (t := [4]) (c := 3)
    · decide
    · rfl
  · apply bezout (s := [-40, -50, -10]) (t := [1]) (c := 41)
    · decide
    · rfl
  · apply bezout (s := [-21, -50, 60, -120]) (t := [4]) (c := 25)
    · decide
    · rfl
  · apply bezout (s := [-705, -1290, -1300, -1000, 400]) (t := [-8]) (c := 713)
    · decide
    · rfl
  · apply bezout (s := [-7, -62, 20, 168, 1296, -288]) (t := [16]) (c := 23)
    · decide
    · rfl

end PaperI.FiniteSlopes.Root6
