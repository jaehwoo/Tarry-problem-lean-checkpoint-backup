import PaperILean.FiniteSlopesRoot8Data

namespace PaperI.FiniteSlopes.Root8
open Polynomial DetCertificate RootCertificate
open scoped BigOperators

theorem separable_16 : (factor 16).Separable := by
  apply separable_of_check (s := [-443146831, -3923345510, -15024416610, -12267531500, -9817245550, 2862780900]) (t := [7976180, 229814273, 1312462550, 3757927390, 2453430700, 1636160050, -408968700]) (c := 163980531)
  · decide
  · rfl

theorem coprime_row_16 (j : Fin n) (h : 16 < j.val) : IsCoprime (factor 16) (factor j) := by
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
  · apply bezout (s := [-5101745220532171773601, 34791013203397514263445, -86807946537851849991541, 148755836122771005495626, -62091589852921781250910, -69006337546579948194820, -1127025136166075063304100, 1373632010023118467055000, -156086965086360028323400]) (t := [-303318480803450097177164, -2586096257715822376781886, -9843632438639288395536990, -20015971517561789359271780, -12966943026644276172794025, -7266665511243649486615500, 1912065322307910346961650]) (c := 308420226023982268950765)
    · decide
    · rfl
  · apply bezout (s := [-160064656286595, -1156663822964475, -565871693760800, -167654480309420650, 342221247795813750, -668170158875623250, 8699243136290000, -156813662385555000, 1177112804261695000, -164984049657175000]) (t := [2146975630566564, -17493804945828120, -164480148732501035, -680844397746365650, -440884362715533450, -334258721092183300, 80842184332015750]) (c := 2307040286853159)
    · decide
    · rfl

end PaperI.FiniteSlopes.Root8
