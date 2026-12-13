import PaperILean.FiniteSlopesRoot9Data

namespace PaperI.FiniteSlopes.Root9
open Polynomial DetCertificate RootCertificate
open scoped BigOperators

theorem separable_6 : (factor 6).Separable := by
  apply separable_of_check (s := [-4]) (t := [3, 2]) (c := 14)
  · decide
  · rfl

theorem coprime_row_6 (j : Fin n) (h : 6 < j.val) : IsCoprime (factor 6) (factor j) := by
  fin_cases j
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · apply bezout (s := [99, -110, 18]) (t := [-104, -36]) (c := 203)
    · decide
    · rfl
  · apply bezout (s := [4109, 27790, 15190]) (t := [-2456, -868]) (c := 1653)
    · decide
    · rfl
  · apply bezout (s := [10, -9, -12]) (t := [11, 4]) (c := 21)
    · decide
    · rfl
  · apply bezout (s := [35, 215, 50]) (t := [-14, -5]) (c := 21)
    · decide
    · rfl
  · apply bezout (s := [9835, -13502, -23570, 45780]) (t := [-17204, -6104]) (c := 27039)
    · decide
    · rfl
  · apply bezout (s := [70155, -2902242, -9527490, -3825360]) (t := [34294, 12144]) (c := 104449)
    · decide
    · rfl
  · apply bezout (s := [379, -1930, 2610, -2220]) (t := [209, 74]) (c := 588)
    · decide
    · rfl
  · apply bezout (s := [50465, -1750950, 459250, -2606600, 1197500]) (t := [-270472, -95800]) (c := 320937)
    · decide
    · rfl
  · apply bezout (s := [515, -8725, -9350, -20650, 6500]) (t := [-367, -130]) (c := 882)
    · decide
    · rfl
  · apply bezout (s := [437863, -1194850, 1851490, -3024700, 4660900, -1467100]) (t := [165668, 58684]) (c := 603531)
    · decide
    · rfl
  · apply bezout (s := [439, -1073, 877, -9717, 19476, -3762]) (t := [590, 209]) (c := 1029)
    · decide
    · rfl
  · apply bezout (s := [-33560695, 372338950, -2653762250, 7621858400, -9908909500, -2020553500, 11407550000]) (t := [-36802396, -13037200]) (c := 3241701)
    · decide
    · rfl
  · apply bezout (s := [1881002165, -12950575526, 13173672050, -161609934080, 136095584100, -213839537800, 98221274200]) (t := [-226340272, -80180632]) (c := 2107342437)
    · decide
    · rfl
  · apply bezout (s := [209723065, -726121238, 1480918130, -1791345280, 1205825900, -411011400, 35823800, -202360000]) (t := [45700496, 16188800]) (c := 255423561)
    · decide
    · rfl
  · apply bezout (s := [3960135005, -56437483438, -551186590150, -4305668420480, -7195902060900, -7056552847400, 103885399800, -586512752000]) (t := [675776676, 239392960]) (c := 4635911681)
    · decide
    · rfl
  · apply bezout (s := [359867452925, -1246223986142, 2797248899290, -6261061729440, 15056210407900, -85006293427400, 384397175761400, -832816898664000, 806119277655000, -371791832800000, 9365650510000, -52876135580000]) (t := [119410204984, 42300908464]) (c := 479277657909)
    · decide
    · rfl
  · apply bezout (s := [474726523827665, -4060225082870758, 10635181078809410, -169933268958772160, 72158355628791100, -848810053490810600, -804036923756235400, -1228479250528096000, 5390722937113850000, -6401883779889500000, 94247718878740000, -532099184630720000]) (t := [98093050449856, 34749334506496]) (c := 572819574277521)
    · decide
    · rfl

end PaperI.FiniteSlopes.Root9
