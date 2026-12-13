import PaperILean.FiniteSlopesRoot9Data

namespace PaperI.FiniteSlopes.Root9
open Polynomial DetCertificate RootCertificate
open scoped BigOperators

theorem separable_8 : (factor 8).Separable := by
  apply separable_of_check (s := [-235, -210]) (t := [18, 125, 70]) (c := 143)
  · decide
  · rfl

theorem coprime_row_8 (j : Fin n) (h : 8 < j.val) : IsCoprime (factor 8) (factor j) := by
  fin_cases j
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · apply bezout (s := [25885, -47880, -19614]) (t := [177884, 393715, 114415]) (c := 203769)
    · decide
    · rfl
  · apply bezout (s := [143460, 24220, -2520]) (t := [-99449, -53410, 4410]) (c := 44011)
    · decide
    · rfl
  · apply bezout (s := [324, -1316, 105, 1890]) (t := [-5341, -10535, -4410]) (c := 5665)
    · decide
    · rfl
  · apply bezout (s := [1716, 40446, 107100, 41580]) (t := [-1001, -4410, -2310]) (c := 715)
    · decide
    · rfl
  · apply bezout (s := [9812868, -810816860, 1252429080, -1257140640]) (t := [432332929, 1469412490, 733332040]) (c := 442145797)
    · decide
    · rfl
  · apply bezout (s := [-2920, -12915, -1400, -19075, 9800]) (t := [-9212, -28175, -13720]) (c := 6292)
    · decide
    · rfl
  · apply bezout (s := [-1232635015, -20216776020, -25409395200, -40519047800, 13354308100]) (t := [-2460915926, -9188372445, -4674007835]) (c := 1228280911)
    · decide
    · rfl
  · apply bezout (s := [303001666, -1164349900, 1765974805, -3141756100, 6506511550, -2177501200]) (t := [918375689, 3066696115, 1524250840]) (c := 1221377355)
    · decide
    · rfl
  · apply bezout (s := [430001154675, -2722225799167, -23290003810752, -33462500913576, 157945633892676, -32331362830956]) (t := [24260809736156, 66474630759460, 31433269418985]) (c := 24690810890831)
    · decide
    · rfl
  · apply bezout (s := [-88, 3955, -62440, 216475, -325850, -31850, 367500]) (t := [-3234, -14063, -7350]) (c := 3146)
    · decide
    · rfl
  · apply bezout (s := [25997, -2490768, -2217040, -36185240, 27457150, -51165800, 24960600]) (t := [-178493, -695380, -356580]) (c := 204490)
    · decide
    · rfl
  · apply bezout (s := [1929900270489, -10565776077822, 26659372356554, -36044370682635, 25778483513965, -9106257255200, 77951906025, -4578759153150]) (t := [3556126880236, 12711392960385, 6410262814410]) (c := 5486027150725)
    · decide
    · rfl
  · apply bezout (s := [-213576, -33160512, -360737356, -1799085260, -2825008760, -2465008700, 11054400, -205388400]) (t := [724801, 2855160, 1467060]) (c := 511225)
    · decide
    · rfl
  · apply bezout (s := [14815081217861, -78827478659594, 155562973040825, -215698475207180, -651584546224500, -1861027972673625, 32804947655539675, -93867251952641125, 99727850199407500, -49201817187880000, 175491725097500, -7037407405822500]) (t := [53359968765894, 194590523211665, 98523703681515]) (c := 68175049983755)
    · decide
    · rfl
  · apply bezout (s := [-65534076, -604137681, -4510844275, -64636825645, -10562746250, -388759777000, -414488418925, -220860143875, 1922438468125, -2659277713750, 12498705625, -221558277500]) (t := [124018216, 492134685, 253209460]) (c := 58484140)
    · decide
    · rfl

end PaperI.FiniteSlopes.Root9
