import PaperILean.FiniteSlopesRoot8Data

namespace PaperI.FiniteSlopes.Root8
open Polynomial DetCertificate RootCertificate
open scoped BigOperators

theorem separable_4 : (factor 4).Separable := by
  apply separable_of_check (s := [-6]) (t := [1, 3]) (c := 14)
  · decide
  · rfl

theorem coprime_row_4 (j : Fin n) (h : 4 < j.val) : IsCoprime (factor 4) (factor j) := by
  fin_cases j
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · apply bezout (s := [60751, -99920, 11170]) (t := [-241700, -335100]) (c := 302451)
    · decide
    · rfl
  · apply bezout (s := [5057, -6490, -3760]) (t := [50350, 56400]) (c := 55407)
    · decide
    · rfl
  · apply bezout (s := [-1679, -3200, -530]) (t := [2240, 3180]) (c := 561)
    · decide
    · rfl
  · apply bezout (s := [6, -45, 45]) (t := [-50, -75]) (c := 56)
    · decide
    · rfl
  · apply bezout (s := [10034, -23235, 15855, -15950]) (t := [32185, 47850]) (c := 42219)
    · decide
    · rfl
  · apply bezout (s := [-5537, -28650, 19560, -19750]) (t := [40070, 59250]) (c := 34533)
    · decide
    · rfl
  · apply bezout (s := [88921, 1076460, 1696170, 215600]) (t := [-49330, -92400]) (c := 39591)
    · decide
    · rfl
  · apply bezout (s := [13907, -23340, -2610, -39600]) (t := [96700, 132000]) (c := 110607)
    · decide
    · rfl
  · apply bezout (s := [-836, -8205, 180, -4950]) (t := [2600, 4125]) (c := 1764)
    · decide
    · rfl
  · apply bezout (s := [80314, -118985, -1752170, 6055175, -5578150, -1900750]) (t := [342920, 570225]) (c := 423234)
    · decide
    · rfl
  · apply bezout (s := [2458327, -111741380, 66775240, -811401850, 797185550, -513551500]) (t := [13521830, 22009350]) (c := 15980157)
    · decide
    · rfl
  · apply bezout (s := [-8835295679, -650849522820, -4138271395230, -13377102880400, -8703446537100, -6101843874000, 1505211253000]) (t := [-22591232000, -36862316400]) (c := 13755936321)
    · decide
    · rfl
  · apply bezout (s := [27620007049, -116819633480, 240474175630, -303411015200, 142657420600, -502985871500, 2980611779500, -2864623685000, 316669165000]) (t := [-58953473000, -95000749500]) (c := 86573480049)
    · decide
    · rfl
  · apply bezout (s := [-8229755011, -60982818480, -341564969970, -4041063874200, 8089802054100, -18738757264500, 88442959500, -1764564705000, 32638005315000, -4626818300000]) (t := [34011219820, 55521819600]) (c := 25781464809)
    · decide
    · rfl

end PaperI.FiniteSlopes.Root8
