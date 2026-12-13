import PaperILean.FiniteSlopesRoot9Data

namespace PaperI.FiniteSlopes.Root9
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
  · apply bezout (s := [-5, 2]) (t := [-4]) (c := 1)
    · decide
    · rfl
  · apply bezout (s := [-1, -2]) (t := [1]) (c := 2)
    · decide
    · rfl
  · apply bezout (s := [-5, 10]) (t := [-4]) (c := 1)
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
  · apply bezout (s := [-259, -350, -140]) (t := [8]) (c := 267)
    · decide
    · rfl
  · apply bezout (s := [1, -18, -12]) (t := [4]) (c := 3)
    · decide
    · rfl
  · apply bezout (s := [-40, -50, -10]) (t := [1]) (c := 41)
    · decide
    · rfl
  · apply bezout (s := [5, -38, 20, 120]) (t := [-16]) (c := 11)
    · decide
    · rfl
  · apply bezout (s := [-3795, -7014, -7980, -2520]) (t := [8]) (c := 3803)
    · decide
    · rfl
  · apply bezout (s := [-21, -50, 60, -120]) (t := [4]) (c := 25)
    · decide
    · rfl
  · apply bezout (s := [-435, -710, -300, -600, 400]) (t := [-32]) (c := 467)
    · decide
    · rfl
  · apply bezout (s := [-705, -1290, -1300, -1000, 400]) (t := [-8]) (c := 713)
    · decide
    · rfl
  · apply bezout (s := [-59, 170, -620, 200, -2000, 800]) (t := [-32]) (c := 27)
    · decide
    · rfl
  · apply bezout (s := [-7, -62, 20, 168, 1296, -288]) (t := [16]) (c := 23)
    · decide
    · rfl
  · apply bezout (s := [-355, -1030, -1100, 10600, -36400, 28000, 56000]) (t := [-64]) (c := 419)
    · decide
    · rfl
  · apply bezout (s := [-20055, -39662, -62300, -99960, 19600, -117600, 78400]) (t := [-64]) (c := 20119)
    · decide
    · rfl
  · apply bezout (s := [207, -2658, 9532, -17800, 14320, -7200, -1600, -3200]) (t := [256]) (c := 49)
    · decide
    · rfl
  · apply bezout (s := [-497577, -992082, -1901732, -3101000, -3218320, -1920800, -78400, -156800]) (t := [64]) (c := 497641)
    · decide
    · rfl
  · apply bezout (s := [-7585, -23362, -9860, -101640, -29200, -58400, 702400, -10064000, 13280000, -9280000, -640000, -1280000]) (t := [1024]) (c := 8609)
    · decide
    · rfl
  · apply bezout (s := [-8943985, -17838818, -35161540, -65735560, -94422800, -170413600, -107150400, 26544000, 117600000, -768320000, -31360000, -62720000]) (t := [4096]) (c := 8948081)
    · decide
    · rfl

end PaperI.FiniteSlopes.Root9
