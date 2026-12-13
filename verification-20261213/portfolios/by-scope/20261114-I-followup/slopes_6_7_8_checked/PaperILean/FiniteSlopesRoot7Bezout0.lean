import PaperILean.FiniteSlopesRoot7Data

namespace PaperI.FiniteSlopes.Root7
open Polynomial DetCertificate RootCertificate
open scoped BigOperators

theorem separable_0 : (factor 0).Separable := by
  apply separable_of_check (s := []) (t := [1]) (c := 1)
  · decide
  · rfl

theorem coprime_row_0 (j : Fin n) (h : 0 < j.val) : IsCoprime (factor 0) (factor j) := by
  fin_cases j
  · exact (False.elim (by simpa using h))
  · apply bezout (s := [2]) (t := [-1]) (c := 3)
    · decide
    · rfl
  · apply bezout (s := [4, -1]) (t := [1]) (c := 5)
    · decide
    · rfl
  · apply bezout (s := [6, -2]) (t := [1]) (c := 7)
    · decide
    · rfl
  · apply bezout (s := [9, -6]) (t := [1]) (c := 10)
    · decide
    · rfl
  · apply bezout (s := [6, 6]) (t := [-1]) (c := 5)
    · decide
    · rfl
  · apply bezout (s := [0, -10]) (t := [1]) (c := 1)
    · decide
    · rfl
  · apply bezout (s := [10, -10, 4]) (t := [-1]) (c := 11)
    · decide
    · rfl
  · apply bezout (s := [24, -27, 9]) (t := [-1]) (c := 25)
    · decide
    · rfl
  · apply bezout (s := [28, -70, -140]) (t := [1]) (c := 29)
    · decide
    · rfl
  · apply bezout (s := [62, -68, 80, -60]) (t := [1]) (c := 61)
    · decide
    · rfl
  · apply bezout (s := [680, -680, 600, -500, 200]) (t := [-1]) (c := 681)
    · decide
    · rfl
  · apply bezout (s := [100, -92, 68, -36, 16, -16]) (t := [1]) (c := 101)
    · decide
    · rfl
  · apply bezout (s := [1716, -1740, 1380, -2500, 400, -400]) (t := [1]) (c := 1717)
    · decide
    · rfl
  · apply bezout (s := [3592, -3592, 3576, -3640, 3280, -2000, 400, -400]) (t := [1]) (c := 3593)
    · decide
    · rfl

end PaperI.FiniteSlopes.Root7
