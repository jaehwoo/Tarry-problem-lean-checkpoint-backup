import PaperILean.FiniteSlopesRoot8Data

namespace PaperI.FiniteSlopes.Root8
open Polynomial DetCertificate RootCertificate
open scoped BigOperators

theorem separable_14 : (factor 14).Separable := by
  apply separable_of_check (s := [3210, 5970, -45180, 49800, 20400]) (t := [238, -1025, -2270, 11030, -10000, -3400]) (c := 1782)
  · decide
  · rfl

theorem coprime_row_14 (j : Fin n) (h : 14 < j.val) : IsCoprime (factor 14) (factor j) := by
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
  · exact (False.elim (by simpa using h))
  · apply bezout (s := [25222, 169723, 137410, 1082900, -1146460, 841400]) (t := [4181, -30934, -31750, 311860, -377120, -120200]) (c := 29403)
    · decide
    · rfl
  · apply bezout (s := [14921083125961131, 88699503020798236, 315944722644011650, 451881465311717455, 298895016532421225, 117292682261490575, -34887066869662525]) (t := [-78408481951329, 1917301133327965, -3557932144590670, -3138344441087100, 10360553944991600, 2847923826094900]) (c := 14999491607912460)
    · decide
    · rfl
  · apply bezout (s := [234499, -1043135, 2428326, -3474929, 444025, -2646420, 29760100, -29861300, 3317100]) (t := [178366, -844835, -1820070, 10133900, -9943900, -3317100]) (c := 56133)
    · decide
    · rfl
  · apply bezout (s := [85680, 609235, 2800525, 4855825, -5483525, 42006250, -1190000, -17457500, -69687500, 10315000]) (t := [2529, -107800, -5120, 929100, -1338500, -412600]) (c := 88209)
    · decide
    · rfl

end PaperI.FiniteSlopes.Root8
