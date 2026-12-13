import PaperILean.FiniteSlopesRoot8Data

namespace PaperI.FiniteSlopes.Root8
open Polynomial DetCertificate RootCertificate
open scoped BigOperators

theorem separable_1 : (factor 1).Separable := by
  apply separable_of_check (s := []) (t := [1]) (c := 3)
  · decide
  · rfl

theorem coprime_row_1 (j : Fin n) (h : 1 < j.val) : IsCoprime (factor 1) (factor j) := by
  fin_cases j
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · apply bezout (s := [-1]) (t := [1]) (c := 2)
    · decide
    · rfl
  · apply bezout (s := [1]) (t := [-3]) (c := 2)
    · decide
    · rfl
  · apply bezout (s := [-10, -10]) (t := [1]) (c := 11)
    · decide
    · rfl
  · apply bezout (s := [-28, 78, -9]) (t := [27]) (c := 1)
    · decide
    · rfl
  · apply bezout (s := [16, -33, -18]) (t := [27]) (c := 11)
    · decide
    · rfl
  · apply bezout (s := [-230, -285, -45]) (t := [27]) (c := 257)
    · decide
    · rfl
  · apply bezout (s := [-1, -12, 18]) (t := [-3]) (c := 4)
    · decide
    · rfl
  · apply bezout (s := [74, -345, 180, -270]) (t := [81]) (c := 7)
    · decide
    · rfl
  · apply bezout (s := [-169, -345, 180, -270]) (t := [81]) (c := 250)
    · decide
    · rfl
  · apply bezout (s := [-7042, -16590, -15750, -1890]) (t := [81]) (c := 7123)
    · decide
    · rfl
  · apply bezout (s := [5, -21, -9, -27]) (t := [9]) (c := 4)
    · decide
    · rfl
  · apply bezout (s := [-88, -192, -36, -108]) (t := [9]) (c := 97)
    · decide
    · rfl
  · apply bezout (s := [53, -4215, -1710, 45900, -81000, -24300]) (t := [729]) (c := 676)
    · decide
    · rfl
  · apply bezout (s := [-18934, -54615, -54495, -189000, 198450, -170100]) (t := [729]) (c := 19663)
    · decide
    · rfl
  · apply bezout (s := [-903287, -2633316, -6338430, -10365705, -6449625, -3274425, 893025]) (t := [-2187]) (c := 905474)
    · decide
    · rfl
  · apply bezout (s := [16840, -126627, 328707, -490104, 478305, 549180, 4009500, -5686200, 656100]) (t := [-19683]) (c := 2843)
    · decide
    · rfl
  · apply bezout (s := [-2311960, -6640635, -17264700, -34079400, 12907350, -187140375, 36450000, 109350000, 328050000, -49207500]) (t := [59049]) (c := 2371009)
    · decide
    · rfl

end PaperI.FiniteSlopes.Root8
