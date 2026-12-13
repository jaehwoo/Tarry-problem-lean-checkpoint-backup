import PaperILean.FiniteSlopesRoot6Data

namespace PaperI.FiniteSlopes.Root6
open Polynomial DetCertificate RootCertificate
open scoped BigOperators

theorem separable_6 : (factor 6).Separable := by
  apply separable_of_check (s := [27, 27]) (t := [4, -12, -9]) (c := 7)
  · decide
  · rfl

theorem coprime_row_6 (j : Fin n) (h : 6 < j.val) : IsCoprime (factor 6) (factor j) := by
  fin_cases j
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · apply bezout (s := [2530, 5375, 1150]) (t := [256, -405, -345]) (c := 2786)
    · decide
    · rfl
  · apply bezout (s := [39, 400, -690, 780]) (t := [59, -87, -78]) (c := 98)
    · decide
    · rfl
  · apply bezout (s := [756825, 3078600, 3882800, 4145000, -1485500]) (t := [-54223, 107820, 89130]) (c := 811048)
    · decide
    · rfl
  · apply bezout (s := [-22, 211, 320, 582, -2808, 576]) (t := [71, -108, -96]) (c := 49)
    · decide
    · rfl

end PaperI.FiniteSlopes.Root6
