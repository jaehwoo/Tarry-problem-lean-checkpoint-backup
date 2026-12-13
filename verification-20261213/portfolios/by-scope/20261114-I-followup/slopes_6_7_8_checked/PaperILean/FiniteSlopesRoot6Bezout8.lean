import PaperILean.FiniteSlopesRoot6Data

namespace PaperI.FiniteSlopes.Root6
open Polynomial DetCertificate RootCertificate
open scoped BigOperators

theorem separable_8 : (factor 8).Separable := by
  apply separable_of_check (s := [640, -1410, 1560]) (t := [26, -305, 450, -390]) (c := 588)
  · decide
  · rfl

theorem coprime_row_8 (j : Fin n) (h : 8 < j.val) : IsCoprime (factor 8) (factor j) := by
  fin_cases j
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · apply bezout (s := [7360, 38515, 52025, 58900, -20750]) (t := [1186, 6005, -10440, 12450]) (c := 6174)
    · decide
    · rfl
  · apply bezout (s := [4679, -18561, -41555, -63996, 336438, -69264]) (t := [9727, 57100, -98970, 115440]) (c := 14406)
    · decide
    · rfl

end PaperI.FiniteSlopes.Root6
