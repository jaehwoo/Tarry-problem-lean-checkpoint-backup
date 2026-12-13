import PaperILean.FiniteSlopesRoot6Data

namespace PaperI.FiniteSlopes.Root6
open Polynomial DetCertificate RootCertificate
open scoped BigOperators

theorem separable_9 : (factor 9).Separable := by
  apply separable_of_check (s := [-3603, -7010, -15080, 6200]) (t := [103, 1873, 2370, 3760, -1240]) (c := 2058)
  · decide
  · rfl

theorem coprime_row_9 (j : Fin n) (h : 9 < j.val) : IsCoprime (factor 9) (factor j) := by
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
  · apply bezout (s := [15523, 133655, 805745, -133950, -3412350, 735300]) (t := [1340875, 4389125, 6393750, 5393750, -2042500]) (c := 1325352)
    · decide
    · rfl

end PaperI.FiniteSlopes.Root6
