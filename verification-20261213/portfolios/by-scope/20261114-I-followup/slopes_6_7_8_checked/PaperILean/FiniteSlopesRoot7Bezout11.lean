import PaperILean.FiniteSlopesRoot7Data

namespace PaperI.FiniteSlopes.Root7
open Polynomial DetCertificate RootCertificate
open scoped BigOperators

theorem separable_11 : (factor 11).Separable := by
  apply separable_of_check (s := [-8316, 19840, -68720, 54100]) (t := [-124, 4355, -6360, 16990, -10820]) (c := 8316)
  · decide
  · rfl

theorem coprime_row_11 (j : Fin n) (h : 11 < j.val) : IsCoprime (factor 11) (factor j) := by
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
  · apply bezout (s := [-437502101, 1719556250, -2504205670, 1590654900, 96025400, 1305930800]) (t := [447707875, 5301219250, -5839608750, 23285885000, -16324135000]) (c := 885209976)
    · decide
    · rfl
  · apply bezout (s := [-103383, -640230, -1699330, -1993500, -120600, -381200]) (t := [-24975, -40830, 950, -225600, 190600]) (c := 78408)
    · decide
    · rfl
  · apply bezout (s := [181987, 2168800, 11342090, -7094700, -38560500, 86972800, 7865000, 21842000]) (t := [1579075, 2168800, 635850, 12449000, -10921000]) (c := 1397088)
    · decide
    · rfl

end PaperI.FiniteSlopes.Root7
