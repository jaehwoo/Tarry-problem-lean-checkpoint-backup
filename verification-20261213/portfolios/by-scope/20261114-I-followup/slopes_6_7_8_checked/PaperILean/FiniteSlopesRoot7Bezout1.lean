import PaperILean.FiniteSlopesRoot7Data

namespace PaperI.FiniteSlopes.Root7
open Polynomial DetCertificate RootCertificate
open scoped BigOperators

theorem separable_1 : (factor 1).Separable := by
  apply separable_of_check (s := []) (t := [1]) (c := 2)
  · decide
  · rfl

theorem coprime_row_1 (j : Fin n) (h : 1 < j.val) : IsCoprime (factor 1) (factor j) := by
  fin_cases j
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · apply bezout (s := [-5, 2]) (t := [-4]) (c := 1)
    · decide
    · rfl
  · apply bezout (s := [-3, 2]) (t := [-2]) (c := 1)
    · decide
    · rfl
  · apply bezout (s := [0, -3]) (t := [1]) (c := 1)
    · decide
    · rfl
  · apply bezout (s := [-15, -6]) (t := [2]) (c := 17)
    · decide
    · rfl
  · apply bezout (s := [-15, -10]) (t := [2]) (c := 17)
    · decide
    · rfl
  · apply bezout (s := [-1, -2, 2]) (t := [-1]) (c := 2)
    · decide
    · rfl
  · apply bezout (s := [-39, -54, 36]) (t := [-8]) (c := 47)
    · decide
    · rfl
  · apply bezout (s := [-91, -140, -70]) (t := [1]) (c := 92)
    · decide
    · rfl
  · apply bezout (s := [-5, 14, -20, -120]) (t := [4]) (c := 1)
    · decide
    · rfl
  · apply bezout (s := [-20, -40, 0, -100, 100]) (t := [-1]) (c := 21)
    · decide
    · rfl
  · apply bezout (s := [1, -14, 20, -24, -8, -16]) (t := [2]) (c := 1)
    · decide
    · rfl
  · apply bezout (s := [-759, -1470, -2220, -2200, -200, -400]) (t := [2]) (c := 761)
    · decide
    · rfl
  · apply bezout (s := [-337, -674, -1092, -1160, 3440, -13600, -1600, -3200]) (t := [16]) (c := 353)
    · decide
    · rfl

end PaperI.FiniteSlopes.Root7
