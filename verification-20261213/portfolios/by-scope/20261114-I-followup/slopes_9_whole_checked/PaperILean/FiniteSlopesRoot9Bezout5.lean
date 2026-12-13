import PaperILean.FiniteSlopesRoot9Data

namespace PaperI.FiniteSlopes.Root9
open Polynomial DetCertificate RootCertificate
open scoped BigOperators

theorem separable_5 : (factor 5).Separable := by
  apply separable_of_check (s := [8]) (t := [1, -4]) (c := 7)
  · decide
  · rfl

theorem coprime_row_5 (j : Fin n) (h : 5 < j.val) : IsCoprime (factor 5) (factor j) := by
  fin_cases j
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · apply bezout (s := [6, 2]) (t := [1, -2]) (c := 7)
    · decide
    · rfl
  · apply bezout (s := [10, -7, 1]) (t := [3, -2]) (c := 7)
    · decide
    · rfl
  · apply bezout (s := [1736, 2135, 735]) (t := [-17, -42]) (c := 1719)
    · decide
    · rfl
  · apply bezout (s := [17, 0, -6]) (t := [-3, 2]) (c := 14)
    · decide
    · rfl
  · apply bezout (s := [225, 260, 50]) (t := [-1, -5]) (c := 224)
    · decide
    · rfl
  · apply bezout (s := [441, 370, -440, -525]) (t := [47, 70]) (c := 394)
    · decide
    · rfl
  · apply bezout (s := [4896348, 5367810, 423990, -519750]) (t := [-6571, 1650]) (c := 4889777)
    · decide
    · rfl
  · apply bezout (s := [44, 60, -240, 180]) (t := [5, -6]) (c := 49)
    · decide
    · rfl
  · apply bezout (s := [6715, 8850, 10025, -1725, -2125]) (t := [393, 170]) (c := 6322)
    · decide
    · rfl
  · apply bezout (s := [2865, 3200, 1000, -2400, 500]) (t := [23, -10]) (c := 2842)
    · decide
    · rfl
  · apply bezout (s := [11881, 7250, -2220, -34825, 800, 5050]) (t := [-537, -202]) (c := 11344)
    · decide
    · rfl
  · apply bezout (s := [354, 319, -284, -852, 360, -36]) (t := [-11, 2]) (c := 343)
    · decide
    · rfl
  · apply bezout (s := [4412345, 4496550, -4580775, -16941525, 7377125, 14729750, -8750]) (t := [-16839, 10]) (c := 4429184)
    · decide
    · rfl
  · apply bezout (s := [10065314, 10121615, -6695605, -31832850, 13122200, -86066050, 46390750]) (t := [13453, -37870]) (c := 10051861)
    · decide
    · rfl
  · apply bezout (s := [7986, 19968, -46306, 8690, 42265, -30025, -20225, -13275]) (t := [1087, 1062]) (c := 9073)
    · decide
    · rfl
  · apply bezout (s := [17894349834, 17863279812, -18779278504, -62618787840, -64759490740, -28168527100, -2703236900, -2331905100]) (t := [627463, 951798]) (c := 17894977297)
    · decide
    · rfl
  · apply bezout (s := [494417009, 489078915, -476109195, -1504858425, -445508825, 2582447325, 4018003375, -8684596875, 4284705000, 1330680000, 917897500, 134112500]) (t := [-680673, -107290]) (c := 493736336)
    · decide
    · rfl
  · apply bezout (s := [1315361140426, 1314607100880, -1323908824430, -4020804598050, -1911123559425, 6563115886425, 6779561060125, -5738367210625, -15543651283125, 14312308110625, -435730325625, 1263493328125]) (t := [69712783, -82513850]) (c := 1315430853209)
    · decide
    · rfl

end PaperI.FiniteSlopes.Root9
