import PaperILean.FiniteSlopesRoot7Data

namespace PaperI.FiniteSlopes.Root7
open Polynomial DetCertificate RootCertificate
open scoped BigOperators

theorem separable_2 : (factor 2).Separable := by
  apply separable_of_check (s := [-4]) (t := [-3, 2]) (c := 5)
  · decide
  · rfl

theorem coprime_row_2 (j : Fin n) (h : 2 < j.val) : IsCoprime (factor 2) (factor j) := by
  fin_cases j
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · apply bezout (s := [6, -4]) (t := [-5, 2]) (c := 1)
    · decide
    · rfl
  · apply bezout (s := [-3, 18]) (t := [8, -3]) (c := 5)
    · decide
    · rfl
  · apply bezout (s := [78, 36]) (t := [17, -6]) (c := 95)
    · decide
    · rfl
  · apply bezout (s := [490, 400]) (t := [111, -40]) (c := 601)
    · decide
    · rfl
  · apply bezout (s := [2, 8, -8]) (t := [-5, 2]) (c := 7)
    · decide
    · rfl
  · apply bezout (s := [18, 36, -27]) (t := [-7, 3]) (c := 25)
    · decide
    · rfl
  · apply bezout (s := [220654, 464380, 250880]) (t := [4747, -1792]) (c := 225401)
    · decide
    · rfl
  · apply bezout (s := [-2092, 11600, -3140, -64200]) (t := [-2801, 1070]) (c := 709)
    · decide
    · rfl
  · apply bezout (s := [125580, 382000, -80300, 1173800, -1052000]) (t := [-13759, 5260]) (c := 139339)
    · decide
    · rfl
  · apply bezout (s := [-5848, 38020, -59444, 56544, 15472, 40512]) (t := [6629, -2532]) (c := 781)
    · decide
    · rfl
  · apply bezout (s := [42483736, 120536420, 216409580, 241021600, 17007600, 44705600]) (t := [292773, -111764]) (c := 42776509)
    · decide
    · rfl
  · apply bezout (s := [3413792, 10429016, 20013240, 21172880, -121336000, 311170800, 28667600, 75056000]) (t := [491251, -187640]) (c := 3905043)
    · decide
    · rfl

end PaperI.FiniteSlopes.Root7
