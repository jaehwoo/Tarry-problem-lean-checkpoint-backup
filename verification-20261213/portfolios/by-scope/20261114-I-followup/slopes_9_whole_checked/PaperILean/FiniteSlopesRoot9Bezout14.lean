import PaperILean.FiniteSlopesRoot9Data

namespace PaperI.FiniteSlopes.Root9
open Polynomial DetCertificate RootCertificate
open scoped BigOperators

theorem separable_14 : (factor 14).Separable := by
  apply separable_of_check (s := [-11038, 3375, -37980, 22175]) (t := [320, 5883, -875, 9370, -4435]) (c := 9438)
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
  · apply bezout (s := [-116994857, 348777520, 326231120, 1191394600, -355540100]) (t := [24357983, -129172980, 65018695, -208963625, 88885025]) (c := 92636874)
    · decide
    · rfl
  · apply bezout (s := [-3912, 14885, -22595, 39825, -78550, 26050]) (t := [2490, 17735, -175, 26250, -13025]) (c := 6402)
    · decide
    · rfl
  · apply bezout (s := [-228005400482058, 1074964596401665, 4317785393352080, 4608863401171200, -27975649234280400, 5784995251455300]) (t := [1759524244786125, 5213510328349750, 1517232140462500, 7375460749940625, -4017357813510625]) (c := 1987529645268183)
    · decide
    · rfl
  · apply bezout (s := [-205103, 991955, 1377695, -12402725, 24744475, -1415750, -26395250]) (t := [-106351, -498195, -54575, -733925, 377075]) (c := 311454)
    · decide
    · rfl
  · apply bezout (s := [-249048282, 1294055455, -3815401170, 29405767300, -27008883300, 39509947050, -17410851500]) (t := [29057940, -252219625, 97939100, -403162725, 177661750]) (c := 219990342)
    · decide
    · rfl
  · apply bezout (s := [-97434174, 515079295, -1248381910, 1633828600, -1142533050, 392745575, -16855375, 198366625]) (t := [19983225, 267707125, -29723075, 413588625, -198366625]) (c := 117417399)
    · decide
    · rfl
  · apply bezout (s := [-1750263732948, 17939678463840, 223601385470680, 629593255795700, 831764810332400, 486459369152400, 20237803698000, 40892570152000]) (t := [186248939575, 248410699500, 228199388100, 314017023500, -208635562000]) (c := 1936512672523)
    · decide
    · rfl
  · apply bezout (s := [-52979566, 295087735, -693855950, 809183925, 2891389150, 2984567425, -91762899250, 263906277375, -279617565000, 136485545000, -836945000, 19560737500]) (t := [29244290, 264144225, -12342725, 399584200, -195607375]) (c := 82223856)
    · decide
    · rfl
  · apply bezout (s := [-12632144262, 49345691170, 31098257825, -3647614262775, 1999079228675, -20106922595900, -25944842274750, -22892704065875, 131990307535625, -160092421138125, 2107313416250, -13346737446875]) (t := [105701430, -15083447300, 3384651925, -23510847600, 10895295875]) (c := 12737845692)
    · decide
    · rfl

end PaperI.FiniteSlopes.Root9
