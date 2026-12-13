import PaperILean.FiniteSlopesRoot6Data

namespace PaperI.FiniteSlopes.Root6
open Polynomial DetCertificate RootCertificate
open scoped BigOperators

theorem separable_2 : (factor 2).Separable := by
  apply separable_of_check (s := [2]) (t := [0, -1]) (c := 2)
  · decide
  · rfl

theorem coprime_row_2 (j : Fin n) (h : 2 < j.val) : IsCoprime (factor 2) (factor j) := by
  fin_cases j
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · apply bezout (s := [0, -1]) (t := [1, 2]) (c := 1)
    · decide
    · rfl
  · apply bezout (s := [35, 12]) (t := [2, -24]) (c := 37)
    · decide
    · rfl
  · apply bezout (s := [409, -464, 76]) (t := [32, -304]) (c := 377)
    · decide
    · rfl
  · apply bezout (s := [181, -144, -156]) (t := [-8, 104]) (c := 173)
    · decide
    · rfl
  · apply bezout (s := [1280, 1340, 250]) (t := [-43, -50]) (c := 1237)
    · decide
    · rfl
  · apply bezout (s := [1201, 40, -1860, 3120]) (t := [-84, -208]) (c := 1117)
    · decide
    · rfl
  · apply bezout (s := [18255, 5600, -17100, -76800, 22000]) (t := [432, -880]) (c := 17823)
    · decide
    · rfl
  · apply bezout (s := [17365, -2672, -61444, -30720, 182736, -37440]) (t := [496, 4160]) (c := 17861)
    · decide
    · rfl

end PaperI.FiniteSlopes.Root6
