import PaperILean.FiniteSlopesRoot7Data

namespace PaperI.FiniteSlopes.Root7
open Polynomial DetCertificate RootCertificate
open scoped BigOperators

theorem separable_6 : (factor 6).Separable := by
  apply separable_of_check (s := [-4]) (t := [1, 2]) (c := 6)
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
  · apply bezout (s := [-1, -15, 10]) (t := [-25, -25]) (c := 24)
    · decide
    · rfl
  · apply bezout (s := [-4419, -43110, 20790]) (t := [-21400, -23100]) (c := 16981)
    · decide
    · rfl
  · apply bezout (s := [63, 665, 490]) (t := [-30, -35]) (c := 33)
    · decide
    · rfl
  · apply bezout (s := [47, -60, -290, 600]) (t := [-85, -100]) (c := 132)
    · decide
    · rfl
  · apply bezout (s := [191, -2140, 3090, -7400, 4600]) (t := [-205, -230]) (c := 396)
    · decide
    · rfl
  · apply bezout (s := [201909, -592340, 755310, -447700, 31400, -362000]) (t := [206625, 226250]) (c := 408534)
    · decide
    · rfl
  · apply bezout (s := [623, -45300, -155030, -368300, 7800, -70000]) (t := [1555, 1750]) (c := 2178)
    · decide
    · rfl
  · apply bezout (s := [202, -7145, -3370, -268050, 748200, -822500, 23000, -205000]) (t := [4550, 5125]) (c := 4752)
    · decide
    · rfl

end PaperI.FiniteSlopes.Root7
