import PaperILean.FiniteSlopesRoot7Data

namespace PaperI.FiniteSlopes.Root7
open Polynomial DetCertificate RootCertificate
open scoped BigOperators

theorem separable_12 : (factor 12).Separable := by
  apply separable_of_check (s := [14192, -40200, 47920, 15264, 53328]) (t := [1711, -8951, 14528, -11690, -2544, -8888]) (c := 504)
  · decide
  · rfl

theorem coprime_row_12 (j : Fin n) (h : 12 < j.val) : IsCoprime (factor 12) (factor j) := by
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
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · apply bezout (s := [6775838633, 47268657410, 123078251490, 175307825500, 5699279800, 33344350800]) (t := [353950135, -1556751586, 2390870062, -1677216892, -227971192, -1333774032]) (c := 7129788768)
    · decide
    · rfl
  · apply bezout (s := [48627603, 1128454416, 3878557828, 6688777440, -39313253060, 63323218400, 2762822400, 15743148800]) (t := [178827849, -739433592, 1120769444, -801182368, -110512896, -629725952]) (c := 227455452)
    · decide
    · rfl

end PaperI.FiniteSlopes.Root7
