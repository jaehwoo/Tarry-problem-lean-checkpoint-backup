import PaperILean.FiniteSlopesRoot8Data

namespace PaperI.FiniteSlopes.Root8
open Polynomial DetCertificate RootCertificate
open scoped BigOperators

theorem separable_11 : (factor 11).Separable := by
  apply separable_of_check (s := [-5940, -14840, -2520]) (t := [198, 3235, 4970, 630]) (c := 5148)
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
  · apply bezout (s := [113999838451, -276211718160, -127385151264, -415869468336]) (t := [8358290359454, 27325382202720, 26867095872960, 3234540309280]) (c := 8472290197905)
    · decide
    · rfl
  · apply bezout (s := [-842668779242, -142256322096, -486982606824, -127149454656]) (t := [4801057695371, 8923246396680, 2924791030140, 247235050720]) (c := 3958388916129)
    · decide
    · rfl
  · apply bezout (s := [206278321, -1435069300, 1660595580, 3347651300, -6609530900, -1918320600]) (t := [3808262066, 12733055720, 11340793730, 1342824420]) (c := 4014540387)
    · decide
    · rfl
  · apply bezout (s := [-20043, -321130, -11090, -2327100, 2363200, -1607200]) (t := [147456, 1001170, 1290520, 160720]) (c := 127413)
    · decide
    · rfl
  · apply bezout (s := [-9643851, -219557884, -1255103360, -3519325320, -2302051850, -1519588000, 380847600]) (t := [-17925696, -132214180, -174319040, -21762720]) (c := 8281845)
    · decide
    · rfl
  · apply bezout (s := [43612102351642369, -237889417230229100, 547031455905855424, -757638423961097924, 167257306294907290, -275576176516506320, 6758549376601170400, -7298768976500036000, 818305502507596600]) (t := [-666899980114419716, -3797711506568033880, -4628697196290374340, -572813851755317620]) (c := 710512082466062085)
    · decide
    · rfl
  · apply bezout (s := [-3963291764475, 3046774722880, -202173550217800, 43636634840400, -43674410680250, -1373854234406500, -172641663936000, 1007195167090000, 2277550509605000, -345426296250000]) (t := [26017062811068, 88812250032380, 81307630156060, 9671936295000]) (c := 22053771046593)
    · decide
    · rfl

end PaperI.FiniteSlopes.Root8
