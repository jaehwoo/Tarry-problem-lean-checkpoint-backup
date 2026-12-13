import PaperILean.FiniteSlopesRoot7Data

namespace PaperI.FiniteSlopes.Root7
open Polynomial DetCertificate RootCertificate
open scoped BigOperators

theorem separable_13 : (factor 13).Separable := by
  apply separable_of_check (s := [522480, 2630520, 6758160, -21600, 1933200]) (t := [-11969, -273015, -883200, -1690210, 3600, -322200]) (c := 235224)
  · decide
  · rfl

theorem coprime_row_13 (j : Fin n) (h : 13 < j.val) : IsCoprime (factor 13) (factor j) := by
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
  · exact (False.elim (by simpa using h))
  · apply bezout (s := [-21880295, 22516880, -859847684, 5033860000, -9717513260, 7519997600, -941043200, 1858041600]) (t := [528173819, 502610200, -254432340, -9842549600, 941043200, -1858041600]) (c := 506293524)
    · decide
    · rfl

end PaperI.FiniteSlopes.Root7
