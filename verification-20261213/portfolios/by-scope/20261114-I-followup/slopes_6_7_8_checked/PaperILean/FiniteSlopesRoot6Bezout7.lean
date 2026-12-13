import PaperILean.FiniteSlopesRoot6Data

namespace PaperI.FiniteSlopes.Root6
open Polynomial DetCertificate RootCertificate
open scoped BigOperators

theorem separable_7 : (factor 7).Separable := by
  apply separable_of_check (s := [-84, -30]) (t := [7, 43, 10]) (c := 126)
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
  · apply bezout (s := [3, -365, 564, -570]) (t := [291, 857, 190]) (c := 294)
    · decide
    · rfl
  · apply bezout (s := [-1190, -15240, -19315, -29700, 9850]) (t := [-2807, -8835, -1970]) (c := 1617)
    · decide
    · rfl
  · apply bezout (s := [447344, -2410395, -12278385, -24008580, 99895950, -20339100]) (t := [20952475, 51847500, 11299500]) (c := 21399819)
    · decide
    · rfl

end PaperI.FiniteSlopes.Root6
