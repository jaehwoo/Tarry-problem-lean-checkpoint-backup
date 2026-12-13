import PaperILean.FiniteSlopesRoot7Data

namespace PaperI.FiniteSlopes.Root7
open Polynomial DetCertificate RootCertificate
open scoped BigOperators

theorem separable_3 : (factor 3).Separable := by
  apply separable_of_check (s := [-2]) (t := [-1, 1]) (c := 2)
  · decide
  · rfl

theorem coprime_row_3 (j : Fin n) (h : 3 < j.val) : IsCoprime (factor 3) (factor j) := by
  fin_cases j
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · apply bezout (s := [-15, 54]) (t := [32, -18]) (c := 17)
    · decide
    · rfl
  · apply bezout (s := [75, 36]) (t := [23, -12]) (c := 98)
    · decide
    · rfl
  · apply bezout (s := [85, 75]) (t := [28, -15]) (c := 113)
    · decide
    · rfl
  · apply bezout (s := [0, 1, -2]) (t := [-1, 1]) (c := 1)
    · decide
    · rfl
  · apply bezout (s := [225, 576, -270]) (t := [-128, 60]) (c := 353)
    · decide
    · rfl
  · apply bezout (s := [11613, 29260, 16660]) (t := [415, -238]) (c := 12028)
    · decide
    · rfl
  · apply bezout (s := [-21, 107, 20, -510]) (t := [-29, 17]) (c := 8)
    · decide
    · rfl
  · apply bezout (s := [455, 1875, -850, 6550, -5500]) (t := [-93, 55]) (c := 548)
    · decide
    · rfl
  · apply bezout (s := [-66, 337, -528, 438, 96, 328]) (t := [70, -41]) (c := 4)
    · decide
    · rfl
  · apply bezout (s := [350656, 1281145, 2628380, 3232550, 175600, 606600]) (t := [5188, -3033]) (c := 355844)
    · decide
    · rfl
  · apply bezout (s := [1589, 6660, 15158, 18960, -121860, 248400, 17800, 60800]) (t := [519, -304]) (c := 2108)
    · decide
    · rfl

end PaperI.FiniteSlopes.Root7
