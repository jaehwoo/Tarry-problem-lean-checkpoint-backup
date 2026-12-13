import PaperILean.FiniteSlopesRoot7Data

namespace PaperI.FiniteSlopes.Root7
open Polynomial DetCertificate RootCertificate
open scoped BigOperators

theorem separable_4 : (factor 4).Separable := by
  apply separable_of_check (s := [8]) (t := [1, -4]) (c := 5)
  · decide
  · rfl

theorem coprime_row_4 (j : Fin n) (h : 4 < j.val) : IsCoprime (factor 4) (factor j) := by
  fin_cases j
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · apply bezout (s := [4, 2]) (t := [1, -2]) (c := 5)
    · decide
    · rfl
  · apply bezout (s := [470, 450]) (t := [123, -270]) (c := 593)
    · decide
    · rfl
  · apply bezout (s := [2, 78, -48]) (t := [-45, 72]) (c := 47)
    · decide
    · rfl
  · apply bezout (s := [18, 51, -27]) (t := [-7, 18]) (c := 25)
    · decide
    · rfl
  · apply bezout (s := [70868, 178710, 99960]) (t := [909, -4284]) (c := 71777)
    · decide
    · rfl
  · apply bezout (s := [236, 1320, -480, -4500]) (t := [-27, 450]) (c := 263)
    · decide
    · rfl
  · apply bezout (s := [37270, 124500, 13800, 479700, -423000]) (t := [-1701, 12690]) (c := 38971)
    · decide
    · rfl
  · apply bezout (s := [806, -1200, -12, 2412, 2016, 1296]) (t := [-513, -486]) (c := 293)
    · decide
    · rfl
  · apply bezout (s := [30336998, 93982560, 147197940, 110328300, 17416800, 19990800]) (t := [-111321, -299862]) (c := 30225677)
    · decide
    · rfl
  · apply bezout (s := [10296646, 33716028, 36357600, -60048360, -285159600, 763052400, 81658800, 188406000]) (t := [188163, -2826090]) (c := 10484809)
    · decide
    · rfl

end PaperI.FiniteSlopes.Root7
