import PaperILean.FiniteSlopesRoot6Data

namespace PaperI.FiniteSlopes.Root6
open Polynomial DetCertificate RootCertificate
open scoped BigOperators

theorem separable_4 : (factor 4).Separable := by
  apply separable_of_check (s := [-4]) (t := [3, 2]) (c := 14)
  · decide
  · rfl

theorem coprime_row_4 (j : Fin n) (h : 4 < j.val) : IsCoprime (factor 4) (factor j) := by
  fin_cases j
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · apply bezout (s := [99, -110, 18]) (t := [-104, -36]) (c := 203)
    · decide
    · rfl
  · apply bezout (s := [10, -9, -12]) (t := [11, 4]) (c := 21)
    · decide
    · rfl
  · apply bezout (s := [35, 215, 50]) (t := [-14, -5]) (c := 21)
    · decide
    · rfl
  · apply bezout (s := [379, -1930, 2610, -2220]) (t := [209, 74]) (c := 588)
    · decide
    · rfl
  · apply bezout (s := [515, -8725, -9350, -20650, 6500]) (t := [-367, -130]) (c := 882)
    · decide
    · rfl
  · apply bezout (s := [439, -1073, 877, -9717, 19476, -3762]) (t := [590, 209]) (c := 1029)
    · decide
    · rfl

end PaperI.FiniteSlopes.Root6
