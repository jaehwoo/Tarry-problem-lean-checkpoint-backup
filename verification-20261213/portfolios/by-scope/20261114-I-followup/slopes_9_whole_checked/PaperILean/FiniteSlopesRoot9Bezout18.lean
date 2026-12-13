import PaperILean.FiniteSlopesRoot9Data

namespace PaperI.FiniteSlopes.Root9
open Polynomial DetCertificate RootCertificate
open scoped BigOperators

theorem separable_18 : (factor 18).Separable := by
  apply separable_of_check (s := [-1205662, -2338465, 32615060, -81347875, 4008200, 121056950]) (t := [-54260, 412409, 1207745, -8323760, 16068115, -572600, -17293850]) (c := 934362)
  · decide
  · rfl

theorem coprime_row_18 (j : Fin n) (h : 18 < j.val) : IsCoprime (factor 18) (factor j) := by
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
  · exact (False.elim (by simpa using h))
  · apply bezout (s := [-72329096, -426756925, -1384508720, -3517832500, 1661217600, -5309657150, 2984786000]) (t := [-551140, 68969425, -522200, -667560775, 1921461500, -471367750, -2131990000]) (c := 72880236)
    · decide
    · rfl
  · apply bezout (s := [-44913635089322, 251053111287115, -597968664445420, 747411408161750, -503441001300400, 149729827302675, -25114759107625, 80669461284875]) (t := [-28092594816725, 138510148933025, 764553539345525, -4383955437746375, 5894812729642375, 1758033137533750, -5646862289941250]) (c := 16821040272597)
    · decide
    · rfl
  · apply bezout (s := [-6393349306807376076, -31070880112486588080, -57946312615815151360, 484238507956556097500, 996165255575882744800, 1141627422840026991400, -30886992103980446000, 94959233575965654000]) (t := [50858470402012825, -1545340157746323300, 10178466038538147700, -27153809818201628500, 29766675103546409000, 11031068608564445000, -33914011991416305000]) (c := 6444207777209388901)
    · decide
    · rfl
  · apply bezout (s := [-374651228, 2208292115, -4869675040, 16763475675, 3104728700, -44970486475, -626832965000, 2421646499625, -2798930145000, 1478793010000, 23308160000, 211501062500]) (t := [-127979660, 3057710975, 7538051525, -60705568700, 134445768625, -16315712000, -148050743750]) (c := 246671568)
    · decide
    · rfl
  · apply bezout (s := [-9917754276, -66949967320, -339733130355, -138211409775, -2365488436475, -544429156950, 2036591340000, 8627018379875, -21744685318125, 10921614073125, -1198156636250, 920107453125]) (t := [-1099245720, -4170247300, 34798320425, -88319601900, 54158404125, 68466093500, -52577568750]) (c := 8818508556)
    · decide
    · rfl

end PaperI.FiniteSlopes.Root9
