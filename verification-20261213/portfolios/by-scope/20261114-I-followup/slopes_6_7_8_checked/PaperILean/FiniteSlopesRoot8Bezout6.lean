import PaperILean.FiniteSlopesRoot8Data

namespace PaperI.FiniteSlopes.Root8
open Polynomial DetCertificate RootCertificate
open scoped BigOperators

theorem separable_6 : (factor 6).Separable := by
  apply separable_of_check (s := [18, 12]) (t := [3, -8, -4]) (c := 9)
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
  · apply bezout (s := [9670, 13650, 2175]) (t := [1127, -1545, -870]) (c := 10797)
    · decide
    · rfl
  · apply bezout (s := [63, 756, -810]) (t := [-142, 141, 90]) (c := 205)
    · decide
    · rfl
  · apply bezout (s := [21, 75, -10, 70]) (t := [-3, -33, -14]) (c := 18)
    · decide
    · rfl
  · apply bezout (s := [52, 135, -90, 110]) (t := [29, -37, -22]) (c := 81)
    · decide
    · rfl
  · apply bezout (s := [62254136, 161230230, 152640390, 18300520]) (t := [473119, -962486, -522872]) (c := 62727255)
    · decide
    · rfl
  · apply bezout (s := [1739, 10140, 7569, 9891]) (t := [-14, -4979, -2198]) (c := 1725)
    · decide
    · rfl
  · apply bezout (s := [1345568, 3304572, 595764, 1987128]) (t := [116353, -198692, -110396]) (c := 1461921)
    · decide
    · rfl
  · apply bezout (s := [2194, 7785, 19970, -30400, -158100, -38900]) (t := [533, 1995, 778]) (c := 2727)
    · decide
    · rfl
  · apply bezout (s := [1727681, 5179965, 6432930, 13573525, -15033900, 14472150]) (t := [28057, -81093, -41349]) (c := 1755738)
    · decide
    · rfl
  · apply bezout (s := [826428142211, 2475623272374, 4895790761085, 6131987484770, 3601095518475, 1430424604875, -429349461100]) (t := [-148032859, 1519995806, 700978712]) (c := 826576175070)
    · decide
    · rfl
  · apply bezout (s := [1511, 27910, -32904, 104384, -86615, -167880, -672400, 979000, -113100]) (t := [-2134, 4171, 2262]) (c := 3645)
    · decide
    · rfl
  · apply bezout (s := [16347686550, 49556374950, 103586682350, 157806587875, 250423032375, 191362619375, -384603830000, -647238157500, -488625737500, 84197837500]) (t := [-66334119, -181644705, -67358270]) (c := 16281352431)
    · decide
    · rfl

end PaperI.FiniteSlopes.Root8
