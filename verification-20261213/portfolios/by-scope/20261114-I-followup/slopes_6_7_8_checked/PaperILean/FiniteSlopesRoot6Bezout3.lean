import PaperILean.FiniteSlopesRoot6Data

namespace PaperI.FiniteSlopes.Root6
open Polynomial DetCertificate RootCertificate
open scoped BigOperators

theorem separable_3 : (factor 3).Separable := by
  apply separable_of_check (s := [8]) (t := [1, -4]) (c := 7)
  · decide
  · rfl

theorem coprime_row_3 (j : Fin n) (h : 3 < j.val) : IsCoprime (factor 3) (factor j) := by
  fin_cases j
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · apply bezout (s := [6, 2]) (t := [1, -2]) (c := 7)
    · decide
    · rfl
  · apply bezout (s := [10, -7, 1]) (t := [3, -2]) (c := 7)
    · decide
    · rfl
  · apply bezout (s := [17, 0, -6]) (t := [-3, 2]) (c := 14)
    · decide
    · rfl
  · apply bezout (s := [225, 260, 50]) (t := [-1, -5]) (c := 224)
    · decide
    · rfl
  · apply bezout (s := [44, 60, -240, 180]) (t := [5, -6]) (c := 49)
    · decide
    · rfl
  · apply bezout (s := [2865, 3200, 1000, -2400, 500]) (t := [23, -10]) (c := 2842)
    · decide
    · rfl
  · apply bezout (s := [354, 319, -284, -852, 360, -36]) (t := [-11, 2]) (c := 343)
    · decide
    · rfl

end PaperI.FiniteSlopes.Root6
