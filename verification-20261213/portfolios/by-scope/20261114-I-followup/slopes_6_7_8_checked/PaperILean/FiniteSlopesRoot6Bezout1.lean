import PaperILean.FiniteSlopesRoot6Data

namespace PaperI.FiniteSlopes.Root6
open Polynomial DetCertificate RootCertificate
open scoped BigOperators

theorem separable_1 : (factor 1).Separable := by
  apply separable_of_check (s := []) (t := [1]) (c := 6)
  · decide
  · rfl

theorem coprime_row_1 (j : Fin n) (h : 1 < j.val) : IsCoprime (factor 1) (factor j) := by
  fin_cases j
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · apply bezout (s := [1, -6]) (t := [9]) (c := 10)
    · decide
    · rfl
  · apply bezout (s := [2, -3]) (t := [9]) (c := 11)
    · decide
    · rfl
  · apply bezout (s := [-17, -6]) (t := [18]) (c := 1)
    · decide
    · rfl
  · apply bezout (s := [217, -222, 36]) (t := [-216]) (c := 433)
    · decide
    · rfl
  · apply bezout (s := [35, -30, -36]) (t := [36]) (c := 71)
    · decide
    · rfl
  · apply bezout (s := [70, 390, 90]) (t := [-27]) (c := 43)
    · decide
    · rfl
  · apply bezout (s := [191, -930, 1260, -1080]) (t := [108]) (c := 299)
    · decide
    · rfl
  · apply bezout (s := [2455, -43890, -47700, -102600, 32400]) (t := [-1944]) (c := 4399)
    · decide
    · rfl
  · apply bezout (s := [1015, -2202, 1548, -19656, 40176, -7776]) (t := [1296]) (c := 2311)
    · decide
    · rfl

end PaperI.FiniteSlopes.Root6
