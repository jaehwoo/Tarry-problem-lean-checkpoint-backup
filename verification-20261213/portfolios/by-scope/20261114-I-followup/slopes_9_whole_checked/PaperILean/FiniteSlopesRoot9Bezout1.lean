import PaperILean.FiniteSlopesRoot9Data

namespace PaperI.FiniteSlopes.Root9
open Polynomial DetCertificate RootCertificate
open scoped BigOperators

theorem separable_1 : (factor 1).Separable := by
  apply separable_of_check (s := []) (t := [1]) (c := 6)
  · decide
  · rfl

theorem coprime_row_1 (j : Fin n) (h : 1 < j.val) : IsCoprime (factor 1) (factor j) := by
  fin_cases j
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · apply bezout (s := [19, -6]) (t := [36]) (c := 55)
    · decide
    · rfl
  · apply bezout (s := [1, -6]) (t := [9]) (c := 10)
    · decide
    · rfl
  · apply bezout (s := [35, -30]) (t := [36]) (c := 71)
    · decide
    · rfl
  · apply bezout (s := [2, -3]) (t := [9]) (c := 11)
    · decide
    · rfl
  · apply bezout (s := [-17, -6]) (t := [18]) (c := 1)
    · decide
    · rfl
  · apply bezout (s := [217, -222, 36]) (t := [-216]) (c := 433)
    · decide
    · rfl
  · apply bezout (s := [371, 2310, 1260]) (t := [-216]) (c := 155)
    · decide
    · rfl
  · apply bezout (s := [35, -30, -36]) (t := [36]) (c := 71)
    · decide
    · rfl
  · apply bezout (s := [70, 390, 90]) (t := [-27]) (c := 43)
    · decide
    · rfl
  · apply bezout (s := [91, -114, -180, 360]) (t := [-144]) (c := 235)
    · decide
    · rfl
  · apply bezout (s := [41, -1974, -6300, -2520]) (t := [24]) (c := 65)
    · decide
    · rfl
  · apply bezout (s := [191, -930, 1260, -1080]) (t := [108]) (c := 299)
    · decide
    · rfl
  · apply bezout (s := [1405, -47310, 11700, -70200, 32400]) (t := [-7776]) (c := 9181)
    · decide
    · rfl
  · apply bezout (s := [2455, -43890, -47700, -102600, 32400]) (t := [-1944]) (c := 4399)
    · decide
    · rfl
  · apply bezout (s := [61117, -156750, 240660, -394200, 615600, -194400]) (t := [23328]) (c := 84445)
    · decide
    · rfl
  · apply bezout (s := [1015, -2202, 1548, -19656, 40176, -7776]) (t := [1296]) (c := 2311)
    · decide
    · rfl
  · apply bezout (s := [-79315, 1175730, -9153900, 26929800, -35607600, -6804000, 40824000]) (t := [-139968]) (c := 60653)
    · decide
    · rfl
  · apply bezout (s := [1051897, -7291158, 6515460, -92980440, 77792400, -123832800, 57153600]) (t := [-139968]) (c := 1191865)
    · decide
    · rfl
  · apply bezout (s := [7469809, -24663462, 50563044, -61513560, 41556240, -14191200, 1166400, -6998400]) (t := [1679616]) (c := 9149425)
    · decide
    · rfl
  · apply bezout (s := [2151721, -33065718, -342442044, -2554214040, -4250640240, -4124584800, 57153600, -342921600]) (t := [419904]) (c := 2571625)
    · decide
    · rfl
  · apply bezout (s := [1586449921, -5165134854, 11399768100, -24862961880, 56664522000, -339987132000, 1604566324800, -3532407408000, 3440063520000, -1593535680000, 37791360000, -226748160000]) (t := [544195584]) (c := 2130645505)
    · decide
    · rfl
  · apply bezout (s := [8201657329, -75331332006, 177713417700, -3504276722520, 1336664106000, -17815505148000, -17292401380800, -24240393072000, 111158036640000, -133636547520000, 1851776640000, -11110659840000]) (t := [2176782336]) (c := 10378439665)
    · decide
    · rfl

end PaperI.FiniteSlopes.Root9
