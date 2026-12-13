import PaperILean.FiniteSlopesRoot9Data

namespace PaperI.FiniteSlopes.Root9
open Polynomial DetCertificate RootCertificate
open scoped BigOperators

theorem separable_11 : (factor 11).Separable := by
  apply separable_of_check (s := [-1416, -1125, 2580]) (t := [-142, 473, 335, -645]) (c := 990)
  · decide
  · rfl

theorem coprime_row_11 (j : Fin n) (h : 11 < j.val) : IsCoprime (factor 11) (factor j) := by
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
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · apply bezout (s := [-16543890, -50513904, -75187980, -25901820]) (t := [-9185, -220914, -59940, 616710]) (c := 16534705)
    · decide
    · rfl
  · apply bezout (s := [-1217884, -6305320, 11426640, -13001280]) (t := [511715, -1628238, -689780, 3250320]) (c := 1729599)
    · decide
    · rfl
  · apply bezout (s := [-5040, -14725, -5125, -19950, 11125]) (t := [-768, 3445, 845, -6675]) (c := 5808)
    · decide
    · rfl
  · apply bezout (s := [-2269538655, -6904140400, -9042055600, -7244122600, 2800074500]) (t := [-8421711, 221850100, -33411410, -420011175]) (c := 2277960366)
    · decide
    · rfl
  · apply bezout (s := [-1396, -1425, 670, 4100, 11700, -5300]) (t := [-406, -891, 730, 1590]) (c := 990)
    · decide
    · rfl
  · apply bezout (s := [-12014824, -32525985, -30229232, 67605312, 117111816, -28086084]) (t := [-3510292, -7012389, 5815240, 11702535]) (c := 8504532)
    · decide
    · rfl
  · apply bezout (s := [-1610, -9055, -3175, 153700, -315875, -35000, 285250]) (t := [-568, 1385, 1115, -2445]) (c := 2178)
    · decide
    · rfl
  · apply bezout (s := [-140472563, -434315175, -908526640, -358425200, -782743150, -184036650, 459620000]) (t := [1666808, 1229830, -3563245, -2814000]) (c := 138805755)
    · decide
    · rfl
  · apply bezout (s := [537, -172496, 659957, -1092155, 862845, -331975, -37300, -167075]) (t := [10437, -48863, -11035, 100245]) (c := 9900)
    · decide
    · rfl
  · apply bezout (s := [-11121507003318436, -33826368156375592, -46777659386995236, 30831319969553740, 114761182379531940, 125846784179314800, -3161631335441600, 10662991577019600]) (t := [-9961128960111, 16287043665044, 20559066921780, -32641810950060]) (c := 11111545874358325)
    · decide
    · rfl
  · apply bezout (s := [-3384949, -6334836, -13936535, 36874480, 141692525, 73427100, -1304073925, 1100723000, -11695000, -786830000, -207392500, -102840000]) (t := [-509989, -259901, 1038675, 617040]) (c := 2874960)
    · decide
    · rfl
  · apply bezout (s := [-4733772377681, -14330319720901, -15750106533850, 54059730030455, 201149782733125, 1044251686528750, 813033814241950, -733496736112000, -2447746908000625, 5079538622020625, 81291226043125, 425359631016250]) (t := [-19812169856, 108743450414, 29630359655, -208339411110]) (c := 4713960207825)
    · decide
    · rfl

end PaperI.FiniteSlopes.Root9
