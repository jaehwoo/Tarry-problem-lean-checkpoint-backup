import PaperILean.FiniteSlopesRoot8Data

namespace PaperI.FiniteSlopes.Root8
open Polynomial DetCertificate RootCertificate
open scoped BigOperators

theorem separable_10 : (factor 10).Separable := by
  apply separable_of_check (s := [590, -670, 680]) (t := [2, -285, 210, -170]) (c := 594)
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
  · apply bezout (s := [57777748, 25851420, -91826490, -13134940]) (t := [-2612671, 4902660, -3769710, 1876420]) (c := 55165077)
    · decide
    · rfl
  · apply bezout (s := [1699375, -2665761, -366129, -4352517]) (t := [1829561, 6585255, -4429320, 4836130]) (c := 3528936)
    · decide
    · rfl
  · apply bezout (s := [9183163, 866442, 5292126, 1092168]) (t := [-2564086, 1279920, -1166655, -303380]) (c := 6619077)
    · decide
    · rfl
  · apply bezout (s := [523, -1190, -2710, 12200, -11200, -3800]) (t := [71, 570, -400, 380]) (c := 594)
    · decide
    · rfl
  · apply bezout (s := [102098, -168295, 1188740, -1208550, 751800, -37800]) (t := [-16067, 12300, -10470, 540]) (c := 86031)
    · decide
    · rfl
  · apply bezout (s := [38528445053, -144229306956, -1716295014630, -3955349454805, -2716273089075, -1535199134175, 400962601025]) (t := [-1803316813, -4056328395, 2712745560, -3273164090]) (c := 40331761866)
    · decide
    · rfl
  · apply bezout (s := [8485, -32059, 59504, -57383, 20135, -183640, 703000, -595900, 64700]) (t := [466, -10895, 7830, -6470]) (c := 8019)
    · decide
    · rfl
  · apply bezout (s := [871450, -2106945, -12758175, 41560275, -79684875, 32150250, -14818500, 118777500, -80527500, 9125000]) (t := [98849, -130200, 103110, -36500]) (c := 970299)
    · decide
    · rfl

end PaperI.FiniteSlopes.Root8
