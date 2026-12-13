import PaperILean.FiniteSlopesRoot8Data

namespace PaperI.FiniteSlopes.Root8
open Polynomial DetCertificate RootCertificate
open scoped BigOperators

theorem separable_8 : (factor 8).Separable := by
  apply separable_of_check (s := [-27, 27]) (t := [-2, 12, -9]) (c := 21)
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
  · apply bezout (s := [-80524, 151575, -113310, 102420]) (t := [-27027, 203958, -184356]) (c := 53497)
    · decide
    · rfl
  · apply bezout (s := [-47567, -643335, 458640, -414810]) (t := [162459, -825552, 746658]) (c := 210026)
    · decide
    · rfl
  · apply bezout (s := [-20744058748, -79179761640, -82073835270, -9951257610]) (t := [-268254153, -1925352828, 2558894814]) (c := 20475804595)
    · decide
    · rfl
  · apply bezout (s := [-143, 195, 27, 333]) (t := [-3, 612, -666]) (c := 140)
    · decide
    · rfl
  · apply bezout (s := [-193, -762, -54, -468]) (t := [3, -207, 234]) (c := 196)
    · decide
    · rfl
  · apply bezout (s := [-21666761, 5925585, 157918320, -312309900, 100458900, 50309100]) (t := [-8797653, 18139950, -9055638]) (c := 12869108)
    · decide
    · rfl
  · apply bezout (s := [-19672467338, -70437215445, -182216453265, -291047692950, 361699893450, -330397760700]) (t := [-2122310079, -5052883194, 8495942418]) (c := 17550157259)
    · decide
    · rfl
  · apply bezout (s := [-45147351080006273, -156292784166189552, -50925604886421930, 763838529630400665, 537758483049224325, 489181231906754625, -112852228905440325]) (t := [658971129982203, -2213258623206372, 1658236832896266]) (c := 44488379950024070)
    · decide
    · rfl
  · apply bezout (s := [-9192605026, 35524984065, -77333861151, 69946090956, 8409540015, 233574328080, -835833743100, 663621822000, -71267112900]) (t := [5141723751, -16827285384, 12828080322]) (c := 4050881275)
    · decide
    · rfl
  · apply bezout (s := [-2677821758678450, -8269919027599425, 15130343758859100, 107544976460091000, -352517896752405750, 589361947544525625, 86932293885720000, 195601049099055000, -1055826490650300000, 146589347102962500]) (t := [-301148937879651, 1269290937834180, -1055443299141330]) (c := 2376672820798799)
    · decide
    · rfl

end PaperI.FiniteSlopes.Root8
