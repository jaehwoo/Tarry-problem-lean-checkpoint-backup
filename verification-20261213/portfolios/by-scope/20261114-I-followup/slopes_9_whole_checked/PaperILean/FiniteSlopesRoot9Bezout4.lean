import PaperILean.FiniteSlopesRoot9Data

namespace PaperI.FiniteSlopes.Root9
open Polynomial DetCertificate RootCertificate
open scoped BigOperators

theorem separable_4 : (factor 4).Separable := by
  apply separable_of_check (s := [-4]) (t := [-1, 2]) (c := 1)
  · decide
  · rfl

theorem coprime_row_4 (j : Fin n) (h : 4 < j.val) : IsCoprime (factor 4) (factor j) := by
  fin_cases j
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · apply bezout (s := [-11, 10]) (t := [40, -25]) (c := 29)
    · decide
    · rfl
  · apply bezout (s := [234, 80]) (t := [215, -200]) (c := 449)
    · decide
    · rfl
  · apply bezout (s := [-24, 30, -5]) (t := [-25, 25]) (c := 1)
    · decide
    · rfl
  · apply bezout (s := [3766, 9030, 4165]) (t := [495, -595]) (c := 4261)
    · decide
    · rfl
  · apply bezout (s := [-479, 1080, 870]) (t := [550, -725]) (c := 71)
    · decide
    · rfl
  · apply bezout (s := [5846, 12660, 2720]) (t := [575, -680]) (c := 6421)
    · decide
    · rfl
  · apply bezout (s := [-8, 15, -20, -75]) (t := [-10, 25]) (c := 2)
    · decide
    · rfl
  · apply bezout (s := [146256, 592494, 930762, 321300]) (t := [1963, -2550]) (c := 148219)
    · decide
    · rfl
  · apply bezout (s := [384, 3640, -6420, 7800]) (t := [535, -650]) (c := 919)
    · decide
    · rfl
  · apply bezout (s := [601, 2100, 570, 2675, -1475]) (t := [-240, 295]) (c := 841)
    · decide
    · rfl
  · apply bezout (s := [25281, 101460, 125020, 130600, -47100]) (t := [-1820, 2355]) (c := 27101)
    · decide
    · rfl
  · apply bezout (s := [-86, 505, -870, 925, -3400, 1250]) (t := [90, -125]) (c := 4)
    · decide
    · rfl
  · apply bezout (s := [-35573, 273885, 192040, 143400, -5060700, 1084500]) (t := [100375, -150625]) (c := 64802)
    · decide
    · rfl
  · apply bezout (s := [71, 2220, 4320, -41275, 116025, -43750, -145250]) (t := [-290, 415]) (c := 361)
    · decide
    · rfl
  · apply bezout (s := [7127974, 34295520, 74830105, 196269500, -85142400, 273346500, -156836750]) (t := [-237775, 320075]) (c := 7365749)
    · decide
    · rfl
  · apply bezout (s := [-721, 6095, -19970, 32075, -25150, 10375, 1375, 5000]) (t := [725, -1000]) (c := 4)
    · decide
    · rfl
  · apply bezout (s := [19092900756, 93570154580, 322728976920, 771395645300, 958550230400, 656182201500, 14565225500, 54374320000]) (t := [40621525, -55484000]) (c := 19133522281)
    · decide
    · rfl
  · apply bezout (s := [-164154, 1744405, -3321305, 10134950, -9399475, -33518375, -339374500, 1835539375, -2274152500, 1335025000, 51950000, 188687500]) (t := [273475, -377375]) (c := 109321)
    · decide
    · rfl
  · apply bezout (s := [1688459906, 8215901705, 30304041645, 90268671950, 139921520150, 417741772875, 305311052375, -141428463750, -844168661875, 2169713415625, 49173950000, 179706734375]) (t := [21311475, -29339875]) (c := 1709771381)
    · decide
    · rfl

end PaperI.FiniteSlopes.Root9
