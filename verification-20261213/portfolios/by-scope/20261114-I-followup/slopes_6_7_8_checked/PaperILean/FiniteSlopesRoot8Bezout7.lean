import PaperILean.FiniteSlopesRoot8Data

namespace PaperI.FiniteSlopes.Root8
open Polynomial DetCertificate RootCertificate
open scoped BigOperators

theorem separable_7 : (factor 7).Separable := by
  apply separable_of_check (s := [-111, -30]) (t := [14, 57, 10]) (c := 99)
  · decide
  · rfl

theorem coprime_row_7 (j : Fin n) (h : 7 < j.val) : IsCoprime (factor 7) (factor j) := by
  fin_cases j
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · apply bezout (s := [606897, -4961520, 4992030]) (t := [-4156820, -8328525, -1386675]) (c := 4763717)
    · decide
    · rfl
  · apply bezout (s := [25651, -60675, 41490, -42190]) (t := [64430, 126920, 21095]) (c := 90081)
    · decide
    · rfl
  · apply bezout (s := [-25, -114, 78, -80]) (t := [124, 241, 40]) (c := 99)
    · decide
    · rfl
  · apply bezout (s := [2772, 45290, 69580, 8820]) (t := [-1485, -3710, -630]) (c := 1287)
    · decide
    · rfl
  · apply bezout (s := [4608029, -7947435, -1403370, -13813245]) (t := [26999200, 46823800, 7674025]) (c := 31607229)
    · decide
    · rfl
  · apply bezout (s := [-6116056, -70706460, 2180880, -42649920]) (t := [15901075, 35238700, 5923600]) (c := 9785019)
    · decide
    · rfl
  · apply bezout (s := [711, 400, -28900, 87900, -76900, -26600]) (t := [3150, 7835, 1330]) (c := 3861)
    · decide
    · rfl
  · apply bezout (s := [78301, -2111550, 1554350, -15507100, 15132600, -9623600]) (t := [176525, 407460, 68740]) (c := 254826)
    · decide
    · rfl
  · apply bezout (s := [-90216, -63836955, -429576385, -1471163750, -955577175, -684353600, 167898500]) (t := [-1746585, -4059720, -685300]) (c := 1656369)
    · decide
    · rfl
  · apply bezout (s := [2534294866, -10923129315, 22388199195, -27435413930, 11404724250, -47706873300, 282889805500, -270517467000, 29882337000]) (t := [-3997463675, -8885879400, -1494116850]) (c := 6531758541)
    · decide
    · rfl
  · apply bezout (s := [-2000595, -15489270, -61682215, -1125114575, 2252857425, -4949675500, 47639500, -671374500, 8647752500, -1221830000]) (t := [6205224, 14472075, 2443660]) (c := 4204629)
    · decide
    · rfl

end PaperI.FiniteSlopes.Root8
