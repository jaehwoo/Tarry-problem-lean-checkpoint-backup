import PaperILean.FiniteSlopesRoot8Data

namespace PaperI.FiniteSlopes.Root8
open Polynomial DetCertificate RootCertificate
open scoped BigOperators

theorem separable_2 : (factor 2).Separable := by
  apply separable_of_check (s := []) (t := [1]) (c := 3)
  · decide
  · rfl

theorem coprime_row_2 (j : Fin n) (h : 2 < j.val) : IsCoprime (factor 2) (factor j) := by
  fin_cases j
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · apply bezout (s := [1]) (t := [-3]) (c := 4)
    · decide
    · rfl
  · apply bezout (s := [10, 30]) (t := [-3]) (c := 7)
    · decide
    · rfl
  · apply bezout (s := [82, -84, 9]) (t := [-27]) (c := 109)
    · decide
    · rfl
  · apply bezout (s := [34, -21, -18]) (t := [27]) (c := 61)
    · decide
    · rfl
  · apply bezout (s := [50, 255, 45]) (t := [-27]) (c := 23)
    · decide
    · rfl
  · apply bezout (s := [11, -24, 18]) (t := [-3]) (c := 14)
    · decide
    · rfl
  · apply bezout (s := [364, -525, 360, -270]) (t := [81]) (c := 445)
    · decide
    · rfl
  · apply bezout (s := [121, -525, 360, -270]) (t := [81]) (c := 202)
    · decide
    · rfl
  · apply bezout (s := [658, -6510, -14490, -1890]) (t := [81]) (c := 739)
    · decide
    · rfl
  · apply bezout (s := [19, -21, 9, -27]) (t := [9]) (c := 28)
    · decide
    · rfl
  · apply bezout (s := [40, -192, 36, -108]) (t := [9]) (c := 49)
    · decide
    · rfl
  · apply bezout (s := [2717, -12525, 48510, -94500, 64800, 24300]) (t := [-729]) (c := 1988)
    · decide
    · rfl
  · apply bezout (s := [25666, -79185, 128205, -359100, 311850, -170100]) (t := [729]) (c := 26395)
    · decide
    · rfl
  · apply bezout (s := [81697, -321636, -596610, -6859755, -4068225, -3869775, 893025]) (t := [-2187]) (c := 83884)
    · decide
    · rfl
  · apply bezout (s := [234298, -525747, 868653, -1129734, 1440585, -3436020, 7946100, -6123600, 656100]) (t := [-19683]) (c := 253981)
    · decide
    · rfl
  · apply bezout (s := [2766880, -8595885, 23130450, -87106050, 146172600, -212655375, 40095000, -120285000, 360855000, -49207500]) (t := [59049]) (c := 2825929)
    · decide
    · rfl

end PaperI.FiniteSlopes.Root8
