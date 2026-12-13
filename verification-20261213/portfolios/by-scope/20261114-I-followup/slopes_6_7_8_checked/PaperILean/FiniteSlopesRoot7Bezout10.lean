import PaperILean.FiniteSlopesRoot7Data

namespace PaperI.FiniteSlopes.Root7
open Polynomial DetCertificate RootCertificate
open scoped BigOperators

theorem separable_10 : (factor 10).Separable := by
  apply separable_of_check (s := [-648, -1050, 2280]) (t := [-66, 209, 310, -570]) (c := 252)
  · decide
  · rfl

theorem coprime_row_10 (j : Fin n) (h : 10 < j.val) : IsCoprime (factor 10) (factor j) := by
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
  · apply bezout (s := [-650, -5075, 4950, -21550, 15500]) (t := [-358, 1175, 1040, -4650]) (c := 1008)
    · decide
    · rfl
  · apply bezout (s := [-3127, 8668, -12178, 4336, -1880, 4608]) (t := [-2623, 6446, 12810, -17280]) (c := 504)
    · decide
    · rfl
  · apply bezout (s := [-934329057, -5100876040, -13063223710, -17236495800, -738516200, -3279663200]) (t := [26569767, -132576106, -53205730, 491949480]) (c := 960898824)
    · decide
    · rfl
  · apply bezout (s := [-18195, -206914, -706798, -1027480, 6679860, -10267400, -390200, -2568800]) (t := [24141, -97744, -69910, 385320]) (c := 42336)
    · decide
    · rfl

end PaperI.FiniteSlopes.Root7
