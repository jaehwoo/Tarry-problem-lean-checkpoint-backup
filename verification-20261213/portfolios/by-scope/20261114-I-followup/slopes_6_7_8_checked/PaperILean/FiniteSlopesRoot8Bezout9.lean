import PaperILean.FiniteSlopesRoot8Data

namespace PaperI.FiniteSlopes.Root8
open Polynomial DetCertificate RootCertificate
open scoped BigOperators

theorem separable_9 : (factor 9).Separable := by
  apply separable_of_check (s := [170, -130, 280]) (t := [23, -90, 50, -70]) (c := 9)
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
  · apply bezout (s := [2, 15, -10, 10]) (t := [7, -15, 10, -10]) (c := 9)
    · decide
    · rfl
  · apply bezout (s := [95900630, 441823494, 505631490, 62112400]) (t := [4311463, -11961012, 7625730, -8873200]) (c := 100212093)
    · decide
    · rfl
  · apply bezout (s := [-343541, -40056, -258021, 201843]) (t := [483914, -429075, 510960, -224270]) (c := 140373)
    · decide
    · rfl
  · apply bezout (s := [3081215, 14420544, 499158, 8935416]) (t := [1325167, -3453375, 2343405, -2482060]) (c := 4406382)
    · decide
    · rfl
  · apply bezout (s := [-146, 845, 1320, -10750, 10900, 3600]) (t := [227, -505, 350, -360]) (c := 81)
    · decide
    · rfl
  · apply bezout (s := [1281386, 8951340, 7256305, 48460650, -51381400, 38760400]) (t := [252979, -740575, 457160, -553720]) (c := 1534365)
    · decide
    · rfl
  · apply bezout (s := [18420337206047, 120720598912704, 412539075204165, 810122198703020, 519996465934575, 288735100467975, -76256363319850]) (t := [-258417050677, 822835244070, -489518453130, 622500925060]) (c := 18678754256724)
    · decide
    · rfl
  · apply bezout (s := [-6553, 31142, -58618, 109094, 29465, 117320, -835600, 695600, -75100]) (t := [-7282, 11475, -9480, 7510]) (c := 729)
    · decide
    · rfl
  · apply bezout (s := [102595340, 685609410, 2699758350, 6684111675, -7153456875, 44424565875, -2765427000, -16148467500, -74750152500, 11016287500]) (t := [18158893, -58236495, 34609710, -44065150]) (c := 120754233)
    · decide
    · rfl

end PaperI.FiniteSlopes.Root8
