import PaperILean.FiniteSlopesRoot6Data

namespace PaperI.FiniteSlopes.Root6
open Polynomial DetCertificate RootCertificate
open scoped BigOperators

theorem separable_5 : (factor 5).Separable := by
  apply separable_of_check (s := [63, -18]) (t := [14, -33, 6]) (c := 7)
  · decide
  · rfl

theorem coprime_row_5 (j : Fin n) (h : 5 < j.val) : IsCoprime (factor 5) (factor j) := by
  fin_cases j
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · apply bezout (s := [59, -144, -114]) (t := [66, -109, 19]) (c := 7)
    · decide
    · rfl
  · apply bezout (s := [-113580, -251700, -54200]) (t := [11069, -15870, 2710]) (c := 124649)
    · decide
    · rfl
  · apply bezout (s := [-8468, -84500, 153480, -183360]) (t := [12161, -17838, 3056]) (c := 20629)
    · decide
    · rfl
  · apply bezout (s := [-1394375, -5690300, -7047200, -7291000, 2634500]) (t := [-95568, 151945, -26345]) (c := 1489943)
    · decide
    · rfl
  · apply bezout (s := [57, -261, 32, 456, 6732, -1476]) (t := [106, -228, 41]) (c := 49)
    · decide
    · rfl

end PaperI.FiniteSlopes.Root6
