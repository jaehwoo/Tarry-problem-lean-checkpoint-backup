import PaperILean.FiniteSlopesRoot7Data

namespace PaperI.FiniteSlopes.Root7
open Polynomial DetCertificate RootCertificate
open scoped BigOperators

theorem separable_7 : (factor 7).Separable := by
  apply separable_of_check (s := [-18, 12]) (t := [-1, 8, -4]) (c := 18)
  · decide
  · rfl

theorem coprime_row_7 (j : Fin n) (h : 7 < j.val) : IsCoprime (factor 7) (factor j) := by
  fin_cases j
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · apply bezout (s := [-6903, -7560, 5022]) (t := [1772, 2244, -2232]) (c := 5131)
    · decide
    · rfl
  · apply bezout (s := [-29827, -38465, -12740]) (t := [-916, 7, 364]) (c := 28911)
    · decide
    · rfl
  · apply bezout (s := [-271, 234, 610, -1020]) (t := [19, -120, 68]) (c := 252)
    · decide
    · rfl
  · apply bezout (s := [-275, -50, -150, -2500, 2000]) (t := [23, 50, -40]) (c := 252)
    · decide
    · rfl
  · apply bezout (s := [-157, 306, -290, 112, -88, 96]) (t := [-31, 58, -24]) (c := 126)
    · decide
    · rfl
  · apply bezout (s := [-726871, 103630, 6206170, 11668000, -46600, 2290400]) (t := [2867, 34822, -22904]) (c := 729738)
    · decide
    · rfl
  · apply bezout (s := [-20589, 2281, 131144, -22490, -449780, 633700, 20000, 165400]) (t := [579, 2281, -1654]) (c := 21168)
    · decide
    · rfl

end PaperI.FiniteSlopes.Root7
