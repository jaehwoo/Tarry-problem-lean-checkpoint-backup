import PaperILean.FiniteSlopesRoot9Data

namespace PaperI.FiniteSlopes.Root9
open Polynomial DetCertificate RootCertificate
open scoped BigOperators

theorem separable_3 : (factor 3).Separable := by
  apply separable_of_check (s := [2]) (t := [0, -1]) (c := 2)
  · decide
  · rfl

theorem coprime_row_3 (j : Fin n) (h : 3 < j.val) : IsCoprime (factor 3) (factor j) := by
  fin_cases j
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · apply bezout (s := [105, -100]) (t := [-4, 80]) (c := 101)
    · decide
    · rfl
  · apply bezout (s := [0, -1]) (t := [1, 2]) (c := 1)
    · decide
    · rfl
  · apply bezout (s := [35, 12]) (t := [2, -24]) (c := 37)
    · decide
    · rfl
  · apply bezout (s := [409, -464, 76]) (t := [32, -304]) (c := 377)
    · decide
    · rfl
  · apply bezout (s := [20881, 22960, 6860]) (t := [-1056, -784]) (c := 19825)
    · decide
    · rfl
  · apply bezout (s := [181, -144, -156]) (t := [-8, 104]) (c := 173)
    · decide
    · rfl
  · apply bezout (s := [1280, 1340, 250]) (t := [-43, -50]) (c := 1237)
    · decide
    · rfl
  · apply bezout (s := [2053, -2192, -2740, 4080]) (t := [368, -1088]) (c := 1685)
    · decide
    · rfl
  · apply bezout (s := [115893, 22848, -270900, -120960]) (t := [-328, 768]) (c := 115565)
    · decide
    · rfl
  · apply bezout (s := [1201, 40, -1860, 3120]) (t := [-84, -208]) (c := 1117)
    · decide
    · rfl
  · apply bezout (s := [29665, 27200, 64700, 14400, -22000]) (t := [4736, 3520]) (c := 24929)
    · decide
    · rfl
  · apply bezout (s := [18255, 5600, -17100, -76800, 22000]) (t := [432, -880]) (c := 17823)
    · decide
    · rfl
  · apply bezout (s := [22541, -31200, 55180, -213600, 306800, -91200]) (t := [-2656, 7296]) (c := 19885)
    · decide
    · rfl
  · apply bezout (s := [17365, -2672, -61444, -30720, 182736, -37440]) (t := [496, 4160]) (c := 17861)
    · decide
    · rfl
  · apply bezout (s := [19630065, -918400, -76344900, 56355200, 145866000, -105728000, -126840000]) (t := [241664, 289920]) (c := 19388401)
    · decide
    · rfl
  · apply bezout (s := [63776153, -2909312, -339743460, -324764160, 21187600, -842643200, 512030400]) (t := [-296192, -835968]) (c := 64072345)
    · decide
    · rfl
  · apply bezout (s := [4202241, -570368, -21214724, 41410560, -33549040, 10931200, 817600, 6246400]) (t := [-130816, -999424]) (c := 4071425)
    · decide
    · rfl
  · apply bezout (s := [14743474321, -325864448, -67569325124, -65773783040, 24020242960, 101051955200, -8495502400, 8600166400]) (t := [6935104, -7020544]) (c := 14750409425)
    · decide
    · rfl
  · apply bezout (s := [11271697393, 900702208, -49324482500, 6775029760, 175060490000, -18137088000, -785039809600, 1301897216000, -908508640000, 222428160000, -66248320000, 32952320000]) (t := [105997312, -52723712]) (c := 11377694705)
    · decide
    · rfl
  · apply bezout (s := [7190931904651, 32968523776, -28433182163500, 2604931153920, 134767882574000, -88363505664000, -379686265963200, -28196159488000, 963224744160000, -937035796480000, 27680248960000, -79747727360000]) (t := [-3615379456, 10416029696]) (c := 7187316525195)
    · decide
    · rfl

end PaperI.FiniteSlopes.Root9
