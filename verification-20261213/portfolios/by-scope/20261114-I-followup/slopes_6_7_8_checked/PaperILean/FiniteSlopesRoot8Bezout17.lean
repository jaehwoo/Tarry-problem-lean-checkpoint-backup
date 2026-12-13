import PaperILean.FiniteSlopesRoot8Data

namespace PaperI.FiniteSlopes.Root8
open Polynomial DetCertificate RootCertificate
open scoped BigOperators

theorem separable_17 : (factor 17).Separable := by
  apply separable_of_check (s := [-1797363, 5330502, -16961733, 476190, 715140, 203286600, -243468900, 30562200]) (t := [-175650, 984441, -2137813, 3872547, -303150, 781460, -29264700, 30447900, -3395800]) (c := 216513)
  · decide
  · rfl

theorem coprime_row_17 (j : Fin n) (h : 17 < j.val) : IsCoprime (factor 17) (factor j) := by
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
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · apply bezout (s := [-1199877350, -11319444600, -50349209625, -119911083375, 166736595000, -866596995000, 23434286250, 272302275000, 1455109762500, -213497500000]) (t := [301351621, -2027306555, 4905917005, -7983677450, 3243713800, 2724383050, 62817190000, -75284190500, 8539900000]) (c := 1501228971)
    · decide
    · rfl

end PaperI.FiniteSlopes.Root8
