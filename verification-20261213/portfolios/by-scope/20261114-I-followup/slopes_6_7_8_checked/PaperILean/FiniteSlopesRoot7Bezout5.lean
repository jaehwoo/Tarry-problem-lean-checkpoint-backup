import PaperILean.FiniteSlopesRoot7Data

namespace PaperI.FiniteSlopes.Root7
open Polynomial DetCertificate RootCertificate
open scoped BigOperators

theorem separable_5 : (factor 5).Separable := by
  apply separable_of_check (s := [-2]) (t := [1, 1]) (c := 10)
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
  · apply bezout (s := [-70, -75]) (t := [87, 45]) (c := 17)
    · decide
    · rfl
  · apply bezout (s := [1, -381, 246]) (t := [-720, -369]) (c := 721)
    · decide
    · rfl
  · apply bezout (s := [-33, -336, 162]) (t := [-208, -108]) (c := 175)
    · decide
    · rfl
  · apply bezout (s := [8659, 70980, 49980]) (t := [-4113, -2142]) (c := 4546)
    · decide
    · rfl
  · apply bezout (s := [3289, -5115, -13920, 32850]) (t := [-6273, -3285]) (c := 9562)
    · decide
    · rfl
  · apply bezout (s := [396440, -5094375, 7160100, -17830350, 11236500]) (t := [-644922, -337095]) (c := 1041362)
    · decide
    · rfl
  · apply bezout (s := [214717, -606630, 769026, -459396, 31032, -366768]) (t := [263439, 137538]) (c := 478156)
    · decide
    · rfl
  · apply bezout (s := [-191219, -190373430, -641357070, -1439568900, 23844600, -273812400]) (t := [7856703, 4107186]) (c := 7665484)
    · decide
    · rfl
  · apply bezout (s := [18213739, -386837508, -617402850, -13563185040, 39814352100, -44957624400, 977308200, -11218176000]) (t := [321885657, 168272640]) (c := 340099396)
    · decide
    · rfl

end PaperI.FiniteSlopes.Root7
