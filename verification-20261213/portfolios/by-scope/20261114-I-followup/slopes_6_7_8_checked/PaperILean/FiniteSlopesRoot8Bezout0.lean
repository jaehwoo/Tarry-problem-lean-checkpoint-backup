import PaperILean.FiniteSlopesRoot8Data

namespace PaperI.FiniteSlopes.Root8
open Polynomial DetCertificate RootCertificate
open scoped BigOperators

theorem separable_0 : (factor 0).Separable := by
  apply separable_of_check (s := []) (t := [1]) (c := 2)
  · decide
  · rfl

theorem coprime_row_0 (j : Fin n) (h : 0 < j.val) : IsCoprime (factor 0) (factor j) := by
  fin_cases j
  · exact (False.elim (by simpa using h))
  · apply bezout (s := [3]) (t := [-2]) (c := 5)
    · decide
    · rfl
  · apply bezout (s := [3]) (t := [-2]) (c := 1)
    · decide
    · rfl
  · apply bezout (s := [1]) (t := [-2]) (c := 3)
    · decide
    · rfl
  · apply bezout (s := [5, 30]) (t := [-2]) (c := 3)
    · decide
    · rfl
  · apply bezout (s := [43, -38, 4]) (t := [-8]) (c := 51)
    · decide
    · rfl
  · apply bezout (s := [2, -1, -1]) (t := [1]) (c := 3)
    · decide
    · rfl
  · apply bezout (s := [-5, -110, -20]) (t := [8]) (c := 3)
    · decide
    · rfl
  · apply bezout (s := [33, -54, 36]) (t := [-4]) (c := 37)
    · decide
    · rfl
  · apply bezout (s := [73, -90, 60, -40]) (t := [8]) (c := 81)
    · decide
    · rfl
  · apply bezout (s := [37, -90, 60, -40]) (t := [8]) (c := 45)
    · decide
    · rfl
  · apply bezout (s := [91, -630, -2100, -280]) (t := [8]) (c := 99)
    · decide
    · rfl
  · apply bezout (s := [65, -66, 36, -72]) (t := [16]) (c := 81)
    · decide
    · rfl
  · apply bezout (s := [53, -138, 36, -72]) (t := [4]) (c := 57)
    · decide
    · rfl
  · apply bezout (s := [457, -1010, 2260, -3400, 2000, 800]) (t := [-16]) (c := 441)
    · decide
    · rfl
  · apply bezout (s := [599, -1210, 1820, -3500, 2800, -1400]) (t := [4]) (c := 603)
    · decide
    · rfl
  · apply bezout (s := [29113, -62706, 34020, -574280, -294000, -352800, 78400]) (t := [-128]) (c := 29241)
    · decide
    · rfl
  · apply bezout (s := [5515, -9878, 15148, -20696, 28720, -51680, 88000, -60800, 6400]) (t := [-128]) (c := 5643)
    · decide
    · rfl
  · apply bezout (s := [104315, -209910, 408300, -893400, 1287600, -1596000, 600000, -1200000, 2400000, -320000]) (t := [256]) (c := 104571)
    · decide
    · rfl

end PaperI.FiniteSlopes.Root8
