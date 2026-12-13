import PaperILean.FiniteSlopesRoot8Data

namespace PaperI.FiniteSlopes.Root8
open Polynomial DetCertificate RootCertificate
open scoped BigOperators

theorem separable_3 : (factor 3).Separable := by
  apply separable_of_check (s := []) (t := [1]) (c := 1)
  · decide
  · rfl

theorem coprime_row_3 (j : Fin n) (h : 3 < j.val) : IsCoprime (factor 3) (factor j) := by
  fin_cases j
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · apply bezout (s := [-50, -30]) (t := [1]) (c := 51)
    · decide
    · rfl
  · apply bezout (s := [-2, -8, 1]) (t := [-1]) (c := 3)
    · decide
    · rfl
  · apply bezout (s := [-2, -5, -2]) (t := [1]) (c := 3)
    · decide
    · rfl
  · apply bezout (s := [-50, -35, -5]) (t := [1]) (c := 51)
    · decide
    · rfl
  · apply bezout (s := [-3, 0, -18]) (t := [1]) (c := 2)
    · decide
    · rfl
  · apply bezout (s := [-8, -15, 0, -10]) (t := [1]) (c := 9)
    · decide
    · rfl
  · apply bezout (s := [-17, -15, 0, -10]) (t := [1]) (c := 18)
    · decide
    · rfl
  · apply bezout (s := [-1106, -1050, -630, -70]) (t := [1]) (c := 1107)
    · decide
    · rfl
  · apply bezout (s := [-11, -15, -9, -9]) (t := [1]) (c := 12)
    · decide
    · rfl
  · apply bezout (s := [-104, -96, -36, -36]) (t := [1]) (c := 105)
    · decide
    · rfl
  · apply bezout (s := [-179, -185, -170, -100, -400, -100]) (t := [1]) (c := 180)
    · decide
    · rfl
  · apply bezout (s := [-818, -815, -665, -700, 350, -700]) (t := [1]) (c := 819)
    · decide
    · rfl
  · apply bezout (s := [-26999, -26964, -26250, -22295, -11025, -3675, 1225]) (t := [-1]) (c := 27000)
    · decide
    · rfl
  · apply bezout (s := [-26, -35, 1, -74, 25, -20, 100, -800, 100]) (t := [-1]) (c := 27)
    · decide
    · rfl
  · apply bezout (s := [-6400, -6405, -6450, -6750, -8700, -4875, -15000, -15000, -15000, 2500]) (t := [-1]) (c := 6399)
    · decide
    · rfl

end PaperI.FiniteSlopes.Root8
